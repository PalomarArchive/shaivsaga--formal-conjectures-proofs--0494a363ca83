#!/usr/bin/env python3
"""Validate Palomar monorepo invariants on main without running lake build."""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

try:
    import yaml
except ImportError:
    yaml = None

ROOT = Path(__file__).resolve().parents[1]
MAX_LEAN_SOURCE_LINES = 10_000
MAX_CHALLENGE_LINES = 1_000
MAX_CHALLENGE_BYTES = 100 * 1024
MAX_REPO_BYTES = 500 * 1024 * 1024
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPARATOR_KEYS = {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"}

COMMENT_MARKER = re.compile(r"/-|-/")
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")

FORBIDDEN_SOL_RE = re.compile(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|trustCompiler|axiom)\b")
SENSITIVE_RE = re.compile(
    r"(?:/home/[A-Za-z0-9._-]+|/Users/[A-Za-z0-9._-]+|"
    r"(?:gh[pousr]_|github_pat_|sk-)[A-Za-z0-9_-]{8,}|"
    r"-----BEGIN [A-Z ]*PRIVATE KEY-----|"
    r"[A-Za-z0-9._%+-]+@(?!users\.noreply\.github\.com)[A-Za-z0-9.-]+\.[A-Za-z]{2,})"
)


def has_module_header(text: str) -> bool:
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", index) and (
                IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


def check_license_hygiene() -> None:
    lic = ROOT / "LICENSE"
    assert lic.is_file() and not lic.is_symlink(), "Missing root LICENSE file"
    assert "Apache License" in lic.read_text(encoding="utf-8"), "Root LICENSE must be Apache-2.0"
    for p in ROOT.rglob("*"):
        if ".git" in p.parts:
            continue
        if p == lic:
            continue
        if re.fullmatch(r"(?i)(LICEN[CS]E|COPYING|UNLICENSE|OFL)(?:[._-].*)?", p.name):
            raise AssertionError(f"Conflicting license file found outside root: {p.relative_to(ROOT)}")


def check_repo_tree_hygiene() -> int:
    total_bytes = 0
    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
        rel_dir = Path(dirpath).relative_to(ROOT)
        for dn in list(dirnames):
            dp = Path(dirpath) / dn
            assert not dp.is_symlink(), f"Symlink directory forbidden: {dp.relative_to(ROOT)}"
            if dn == ".git":
                dirnames.remove(dn)
                continue
            assert dn != ".lake", f".lake cache directory forbidden: {dp.relative_to(ROOT)}"
        if rel_dir.parts and rel_dir.parts[0] == "staging":
            raise AssertionError("staging/ directory must not exist on main branch")
        for fn in sorted(filenames):
            fp = Path(dirpath) / fn
            assert not fp.is_symlink(), f"Symlink file forbidden: {fp.relative_to(ROOT)}"
            assert not fn.endswith((".olean", ".ilean", ".rs")), f"Forbidden artifact: {fp.relative_to(ROOT)}"
            assert fn not in {"Cargo.toml", "Cargo.lock", ".env", "auth.json"}, f"Forbidden file: {fp.relative_to(ROOT)}"
            total_bytes += fp.stat().st_size
            txt = fp.read_bytes().decode("utf-8")
            m = SENSITIVE_RE.search(txt)
            assert not m, f"Sensitive pattern {m.group(0)!r} in {fp.relative_to(ROOT)}"
    assert total_bytes < MAX_REPO_BYTES, f"Repo too large: {total_bytes} bytes"
    return total_bytes


def check_lean_sources() -> int:
    lean_files = []
    for dirpath, dirnames, filenames in os.walk(ROOT, followlinks=False):
        dirnames[:] = sorted(d for d in dirnames if d not in {".git", ".lake"})
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                lean_files.append(Path(dirpath) / fn)
    assert lean_files, "No .lean files found"
    for fp in lean_files:
        rel = fp.relative_to(ROOT).as_posix()
        text = fp.read_bytes().decode("utf-8")
        lines = physical_lines(text)
        assert lines <= MAX_LEAN_SOURCE_LINES, f"{rel} has {lines} lines > {MAX_LEAN_SOURCE_LINES}"
        if fp.name != "lakefile.lean":
            assert has_module_header(text), f"{rel} missing `module` header"
    return len(lean_files)


def check_subprojects() -> int:
    proofs_dir = ROOT / "proofs"
    proof_subprojects = sorted({p.parent for p in proofs_dir.rglob("lakefile.toml")})
    bundles_dir = ROOT / "bundles"
    bundle_subprojects = (
        sorted({p.parent for p in bundles_dir.rglob("lakefile.toml")})
        if bundles_dir.is_dir()
        else []
    )
    status = json.loads((ROOT / "STATUS.json").read_text(encoding="utf-8"))
    expected_main = status["summary"]["by_stage_bundles"]["AZURE_TRIPLE_VERIFIED_MAIN"]
    assert len(proof_subprojects) == expected_main and len(proof_subprojects) >= 21, (
        f"Expected {expected_main} subprojects on main, found {len(proof_subprojects)}"
    )
    subprojects = proof_subprojects + bundle_subprojects
    for proj in subprojects:
        rel = proj.relative_to(ROOT).as_posix()
        tc = (proj / "lean-toolchain").read_text(encoding="utf-8").strip()
        assert tc == "leanprover/lean4:v4.35.0", f"{rel}: unexpected toolchain {tc!r}"
        assert (proj / "lake-manifest.json").is_file(), f"{rel}: missing lake-manifest.json"
        lake_tbl = tomllib.loads((proj / "lakefile.toml").read_text(encoding="utf-8"))
        assert lake_tbl.get("name"), f"{rel}: invalid lakefile.toml"

        comp = json.loads((proj / "comparator.json").read_text(encoding="utf-8"))
        assert set(comp.keys()) == COMPARATOR_KEYS, f"{rel}: unexpected comparator keys {set(comp.keys())}"
        assert "external_kernels" not in comp, f"{rel}: comparator.json must not contain external_kernels"
        assert set(comp["permitted_axioms"]) <= STANDARD_AXIOMS, f"{rel}: non-standard permitted_axioms"

        ch_path = proj / f"{comp['challenge_module']}.lean"
        sol_path = proj / f"{comp['solution_module']}.lean"
        assert ch_path.is_file() and sol_path.is_file(), f"{rel}: missing Challenge or Solution"
        ch_txt = ch_path.read_text(encoding="utf-8")
        sol_txt = sol_path.read_text(encoding="utf-8")
        assert physical_lines(ch_txt) < MAX_CHALLENGE_LINES, f"{rel}: Challenge.lean >= 1000 lines"
        assert len(ch_txt.encode("utf-8")) < MAX_CHALLENGE_BYTES, f"{rel}: Challenge.lean >= 100 KiB"
        imps = re.findall(r"(?m)^(?:public |meta )?import (.*)$", ch_txt)
        assert imps and all(i == "Mathlib" or i.startswith("Mathlib.") for i in imps), f"{rel}: bad Challenge imports {imps}"
        assert not re.search(r"(?m)^.*import .*\bChallenge\b", sol_txt), f"{rel}: Solution imports Challenge"

        for lf in sorted(proj.rglob("*.lean")):
            rel_parts = lf.relative_to(proj).parts
            if lf.name == ch_path.name or "audit" in rel_parts:
                continue
            m = FORBIDDEN_SOL_RE.search(lf.read_text(encoding="utf-8"))
            assert not m, f"{rel}/{lf.relative_to(proj).as_posix()}: forbidden token {m.group(0)!r}"

        fy_path = proj / "formalization.yaml"
        assert fy_path.is_file(), f"{rel}: missing formalization.yaml"
        fy_txt = fy_path.read_text(encoding="utf-8")
        if yaml is not None:
            meta = yaml.safe_load(fy_txt)
            assert meta["project"]["license"] == "Apache-2.0", f"{rel}: project.license != Apache-2.0"
        else:
            assert re.search(r'(?m)^\s*license:\s*["\']?Apache-2\.0["\']?\s*$', fy_txt), f"{rel}: license != Apache-2.0"
    return len(subprojects)


def check_status_and_readme() -> None:
    status = json.loads((ROOT / "STATUS.json").read_text(encoding="utf-8"))
    decls = status["declarations"]
    summary = status["summary"]
    allowed_loc_types = {"external_repo", "main_subproject"}
    for k, v in decls.items():
        assert k == v["declaration"], f"Key mismatch: {k} != {v['declaration']}"
        assert v["location_type"] in allowed_loc_types, (
            f"Disallowed non-public location_type {v['location_type']!r} for {k}"
        )
        if v["location_type"] == "main_subproject":
            assert (ROOT / v["location"]).is_dir(), f"Missing main subproject: {v['location']}"
    assert len(decls) == summary["total_declarations"], (
        f"Declaration count mismatch: {len(decls)} != {summary['total_declarations']}"
    )
    bundle_ids = {v["bundle_id"] for v in decls.values()}
    assert len(bundle_ids) == summary["total_bundles"], (
        f"Bundle count mismatch: {len(bundle_ids)} != {summary['total_bundles']}"
    )
    subprocess.run([sys.executable, str(ROOT / "scripts" / "render_scoreboard.py"), "--check"], check=True)


def main() -> None:
    check_license_hygiene()
    total_bytes = check_repo_tree_hygiene()
    lean_count = check_lean_sources()
    proj_count = check_subprojects()
    check_status_and_readme()
    print(
        f"MONOREPO VALIDATION PASS: {proj_count} v4.35.0 module subprojects, "
        f"{lean_count} .lean files all module-clean, {total_bytes:,} bytes total."
    )


if __name__ == "__main__":
    main()
