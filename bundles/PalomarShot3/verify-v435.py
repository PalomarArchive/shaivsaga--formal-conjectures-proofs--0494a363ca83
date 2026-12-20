#!/usr/bin/env python3
"""Run the pinned Comparator and write a fail-closed receipt outside the bundle."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|ofReduceBool|bv_decide|unsafe|implemented_by|extern)\b"
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify(output, receipt):
    config = json.loads((ROOT / "comparator.json").read_text())
    if set(config["permitted_axioms"]) != STANDARD_AXIOMS:
        raise ValueError("Unexpected permitted axioms")
    theorems = config["theorem_names"]
    definitions = config["definition_names"]
    names = theorems + definitions
    if not theorems or len(names) != len(set(names)):
        raise ValueError("Empty theorem roster or duplicate declarations")
    originals = json.loads((ROOT / "source-inputs.json").read_text())
    for name, entry in originals.items():
        path = ROOT / "source-inputs" / (name + ".input")
        if hashlib.sha256(path.read_bytes()).hexdigest() != entry["sha256"]:
            raise ValueError(f"Input hash mismatch for {name}")
    for source in list(ROOT.rglob("*.lean")) + list((ROOT / "source-inputs").glob("*.lean.input")):
        if ".lake" in source.relative_to(ROOT).parts:
            continue
        match = FORBIDDEN.search(source.read_text())
        if match:
            raise ValueError(f"{source.relative_to(ROOT)} contains {match[0]}")

    def run(label, *args):
        result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        receipt["exit_codes"][label] = result.returncode
        (output / f"{label}.log").write_bytes(result.stdout)
        result.check_returncode()
        return result.stdout

    def lean_check(label, source):
        path = output / f"{label}.lean"
        path.write_text(source)
        return run(label, "lake", "env", "lean", "-DwarningAsError=true", str(path))

    receipt["commit"] = run("head", "git", "rev-parse", "HEAD").decode().strip()
    version = run("version", "lean", "--version").decode()
    if not re.search(r"\bversion 4\.35\.0(?:,|\s|$)", version):
        raise ValueError(f"Unexpected toolchain {version.strip()}")
    run("cache", "lake", "exe", "cache", "get")
    challenge = config["challenge_module"]
    solution = config["solution_module"]
    build = run("build", "lake", "build", challenge, solution)
    if re.search(rb"(?im)^warning:", build):
        raise ValueError("Warnings in the Lake build")

    for module in [challenge, solution]:
        sources = [f"import {module}", "set_option pp.all true"]
        for index, name in enumerate(names):
            command = f"#check @{name}" if name in theorems else f"#print {name}"
            sources += [f'#eval IO.println "<<<PALOMAR_PP_{index}>>>"', command]
        sources.append('#eval IO.println "<<<PALOMAR_PP_END>>>"')
        rendered = lean_check(f"{module}-pp-all", "\n".join(sources) + "\n")
        blocks = re.split(rb"(?m)^<<<PALOMAR_PP_(\d+|END)>>>\r?\n", rendered)
        if len(blocks) != 2 * len(names) + 3 or blocks[-2] != b"END":
            raise ValueError(f"Missing statement delimiters in {module}")
        hashes = {}
        for index, name in enumerate(names):
            if blocks[2 * index + 1] != str(index).encode() or not blocks[2 * index + 2].strip():
                raise ValueError(f"Missing statement output for {module}.{name}")
            hashes[name] = hashlib.sha256(blocks[2 * index + 2]).hexdigest()
        receipt["pp_all_sha256"][module] = hashes

        axiom_commands = "\n".join(f"#print axioms {name}" for name in names)
        axiom_log = lean_check(f"{module}-axioms", f"import {module}\n{axiom_commands}\n").decode()
        receipt["axioms"][module] = {}
        for name in names:
            pattern = rf"(?m)^'{re.escape(name)}' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            match = re.search(pattern, axiom_log)
            if not match:
                raise ValueError(f"Missing axiom output for {module}.{name}")
            used = [axiom.strip() for axiom in (match[1] or "").split(",") if axiom.strip()]
            receipt["axioms"][module][name] = used
            if set(used) - STANDARD_AXIOMS:
                raise ValueError(f"Nonstandard axioms for {module}.{name}")

    if receipt["pp_all_sha256"][challenge] != receipt["pp_all_sha256"][solution]:
        raise ValueError("Challenge and Solution pp.all hashes differ")
    config["external_kernels"] = {"con-ron": ["con-ron"], "nanoda": ["nanoda_bin"]}
    comparator_config = output / "kernel-config.json"
    comparator_config.write_text(json.dumps(config, indent=2, ensure_ascii=False) + "\n")
    lake = Path(run("lake-toolchain", "elan", "which", "lake").decode().strip())
    comparator = run(
        "comparator", "env", "-u", "LEAN_PATH", "-u", "LEAN_SRC_PATH", "-u", "LEAN_SYSROOT",
        "-u", "LAKE_HOME", "-u", "ELAN_TOOLCHAIN",
        f"PATH={lake.parent}{os.pathsep}{os.environ['PATH']}", str(lake),
        "comparator", "--config", str(comparator_config),
    ).decode()
    receipt["kernel_verdicts"] = {
        kernel: f"{kernel} kernel accepts the solution" in comparator
        for kernel in ("Lean default", "con-ron", "nanoda")
    }
    if "Your solution is okay!" not in comparator or not all(receipt["kernel_verdicts"].values()):
        raise ValueError("Missing a successful Comparator or external-kernel verdict")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt_directory", type=Path)
    args = parser.parse_args()
    output = args.receipt_directory.resolve()
    if output.is_relative_to(ROOT):
        parser.error("use a receipt directory outside the bundle")
    output.mkdir(parents=True, exist_ok=False)
    receipt = {"status": "FAIL", "exit_codes": {}, "pp_all_sha256": {}, "axioms": {}}
    try:
        verify(output, receipt)
        receipt["status"] = "PASS"
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        receipt["error"] = str(error)
        raise
    finally:
        (output / "receipt.json").write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
