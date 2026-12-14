#!/usr/bin/env python3
"""Render README.md deterministically from STATUS.json."""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STATUS_PATH = ROOT / "STATUS.json"
README_PATH = ROOT / "README.md"


def format_origin_tag(tag: str) -> str:
    return {
        "published_literature_formalization": "Published literature formalization",
        "known_counterexample_formalization": "Known counterexample formalization",
        "original_partial_result": "Original partial result",
        "folklore_or_elementary": "Folklore / elementary",
    }.get(tag, tag)


def format_stage_label(stage: str) -> str:
    return {
        "DEEPMIND_MERGED": "Merged",
        "PALOMAR_REGISTERED": "Palomar Registered",
        "AZURE_TRIPLE_VERIFIED": "Triple-Kernel Verified",
        "LOCAL_V4_33_1_VERIFIED": "Local v4.33.1 Verified",
        "QUARANTINED": "Quarantined",
    }.get(stage, stage)


def format_pr_status(status: str | None) -> str:
    if not status:
        return "—"
    mapping = {
        "PENDING_REGISTRATION (coordinate with #8773, #10262)": "Pending registration (#8773, #10262)",
        "MERGED (2026-12-12)": "Merged 2026-12-12",
        "OPEN (approved, awaiting merge)": "Open — approved, awaiting merge",
    }
    return mapping.get(status, status)


def render_markdown(status: dict) -> str:
    decls: dict[str, dict] = status["declarations"]
    summary = status["summary"]

    # Group declarations by bundle_id while preserving order
    bundles: dict[str, list[dict]] = defaultdict(list)
    for item in decls.values():
        bundles[item["bundle_id"]].append(item)

    locked_bundles = [
        items for items in bundles.values() if items[0]["location_type"] == "external_repo"
    ]
    main_bundles = [
        items for items in bundles.values() if items[0]["location_type"] == "main_subproject"
    ]
    wave3_bundles = [
        items for items in bundles.values() if items[0]["location_type"] == "staging_wave3_branch"
    ]
    quarantined_bundles = [
        items for items in bundles.values() if items[0]["stage"] == "QUARANTINED"
    ]

    active_bundles = summary["total_bundles"] - summary["by_stage_bundles"]["QUARANTINED"]
    active_declarations = summary["total_declarations"] - summary["by_stage_declarations"]["QUARANTINED"]

    lines: list[str] = [
        "# Formal Conjectures Proofs (`shaivsaga/formal-conjectures-proofs`)",
        "",
        "Canonical Lean 4 proof repository for verified solutions, partial results, and counterexamples targeting [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), built for reproducible [Palomar Registry](https://palomar-registry.org/) verification.",
        "",
        f"> **Upstream baseline audited:** `google-deepmind/formal-conjectures` `main` `@` `{status['upstream_main_sha_audited']}` (plus pinned snapshot `{status['upstream_snapshot_sha']}`).",
        "",
        "## Live Scoreboard Summary",
        "",
        "| Bucket / Stage | Bundles | Declarations | Branch / Location | Verification Bar |",
        "| --- | ---: | ---: | --- | --- |",
        f"| **DeepMind Merged (Locked External)** | {summary['by_stage_bundles']['DEEPMIND_MERGED']} | {summary['by_stage_declarations']['DEEPMIND_MERGED']} | External repo | Lean `v4.35.0` triple-kernel + Palomar registered + upstream merged |",
        f"| **Palomar Registered (Locked External)** | {summary['by_stage_bundles']['PALOMAR_REGISTERED']} | {summary['by_stage_declarations']['PALOMAR_REGISTERED']} | External repo | Lean `v4.35.0` triple-kernel + Palomar registered |",
        f"| **Triple-Kernel Verified (Locked External)** | {summary['by_stage_bundles']['AZURE_TRIPLE_VERIFIED_EXTERNAL']} | {summary['by_stage_declarations']['AZURE_TRIPLE_VERIFIED_EXTERNAL']} | External repo | Lean `v4.35.0` triple-kernel (`con-ron`, `nanoda`, Lean default) |",
        f"| **Triple-Kernel Verified (`main` Monorepo)** | {summary['by_stage_bundles']['AZURE_TRIPLE_VERIFIED_MAIN']} | {summary['by_stage_declarations']['AZURE_TRIPLE_VERIFIED_MAIN']} | `main` (`proofs/`) | Lean `v4.35.0` `module` + triple-kernel Comparator + `0` warnings |",
        f"| **Local `v4.33.1` Verified (Wave 3 Queue)** | {summary['by_stage_bundles']['LOCAL_V4_33_1_VERIFIED']} | {summary['by_stage_declarations']['LOCAL_V4_33_1_VERIFIED']} | `staging/wave3-v4.33.1` | Lean `v4.33.1` `-DautoImplicit=false`, `0` warnings, awaiting `v4.35.0` migration |",
        f"| **Active Verified Total** | **{active_bundles}** | **{active_declarations}** | — | Single root `Apache-2.0` license; zero `sorry`/`native_decide` |",
        "",
        "---",
        "",
        "## Locked External Repositories (Untouched)",
        "",
        "These three existing public repositories remain standalone and are linked here verbatim:",
        "",
        "| Repository | Domain | Declarations | Stage | Palomar Registry | Upstream PR |",
        "| --- | --- | --- | --- | --- | --- |",
    ]

    for items in locked_bundles:
        head = items[0]
        repo_name = head["bundle_id"]
        repo_url = head["location"]
        decl_str = "<br>".join(f"`{x['declaration']}`" for x in items)
        pal_id = head["palomar_id"] or "—"
        pal_cell = (
            f"[`{pal_id}`]({head['palomar_url']})"
            if head["palomar_url"] and str(pal_id).startswith("PALOMAR-")
            else pal_id
        )
        pr_status = format_pr_status(head["deepmind_pr_status"])
        pr_cell = (
            f"[PR #{head['deepmind_pr'].rstrip('/').split('/')[-1]}]({head['deepmind_pr']}) ({pr_status})"
            if head["deepmind_pr"]
            else pr_status
        )
        stage_label = format_stage_label(head["stage"])
        lines.append(
            f"| [`shaivsaga/{repo_name}`]({repo_url}) | `{head['domain']}` | {decl_str} | {stage_label} | {pal_cell} | {pr_cell} |"
        )

    lines.extend([
        "",
        "---",
        "",
        "## Verified `main` Subprojects (Lean `v4.35.0` Triple-Kernel)",
        "",
        "Every subproject under `proofs/` on `main` is `module`-compliant, carries its pinned `lake-manifest.json`, imports only `Mathlib` in `Challenge.lean` (`< 1,000` lines / `< 100 KiB`), passes `pp.all` statement equality, uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and cleared Lean's default kernel, `con-ron`, and `nanoda`.",
        "",
        "| Subproject | Domain | Declarations | `Challenge` / Total Lines | Origin | Primary Source |",
        "| --- | --- | --- | ---: | --- | --- |",
    ])

    for items in sorted(main_bundles, key=lambda xs: xs[0]["location"]):
        head = items[0]
        loc = head["location"]
        decl_str = "<br>".join(f"`{x['declaration']}`" for x in items)
        l_str = f"{head['challenge_lines']}L / {head['line_count']}L"
        orig = format_origin_tag(head["honest_origin_tag"])
        cite = head["honest_origin_citation"]
        lines.append(
            f"| [`{loc}`]({loc}) | `{head['domain']}` | {decl_str} | {l_str} | {orig} | {cite} |"
        )

    wave3_decl_count = sum(len(xs) for xs in wave3_bundles)
    lines.extend([
        "",
        "---",
        "",
        "## Wave 3 Verified Queue (`staging/wave3-v4.33.1`)",
        "",
        f"These {len(wave3_bundles)} collision-free bundles ({wave3_decl_count} declarations) compiled locally with zero warnings under Lean `v4.33.1` (`-DautoImplicit=false -DrelaxedAutoImplicit=false`) and standard axioms only. They live on branch `staging/wave3-v4.33.1` — strictly separated from `main` so `main` stays 100% Palomar `v4.35.0` `module`-clean — until ported to `v4.35.0` and triple-kernel verified.",
        "",
        "<details>",
        f"<summary>Expand all {len(wave3_bundles)} Wave 3 bundles ({wave3_decl_count} declarations)</summary>",
        "",
        "| Domain | Bundle | Declarations | Proof Lines | Origin | Primary Source |",
        "| --- | --- | --- | ---: | --- | --- |",
    ])

    for items in sorted(wave3_bundles, key=lambda xs: (xs[0]["domain"], xs[0]["bundle_id"])):
        head = items[0]
        decl_str = "<br>".join(f"`{x['declaration']}`" for x in items)
        l_str = f"{head['solution_lines']}L"
        orig = format_origin_tag(head["honest_origin_tag"])
        cite = head["honest_origin_citation"]
        bundle_url = (
            f"https://github.com/shaivsaga/formal-conjectures-proofs/tree/"
            f"staging/wave3-v4.33.1/staging/wave3/{head['domain']}/{head['bundle_id']}"
        )
        lines.append(
            f"| `{head['domain']}` | [`{head['bundle_id']}`]({bundle_url}) | {decl_str} | {l_str} | {orig} | {cite} |"
        )

    lines.extend([
        "",
        "</details>",
        "",
        "---",
        "",
        "## Quarantined Bundles",
        "",
        "<details>",
        f"<summary>Quarantined Bundles ({len(quarantined_bundles)} excluded for formal / prior-art collisions)</summary>",
        "",
        "| Bundle | Declaration | Upstream File | Quarantine Reason |",
        "| --- | --- | --- | --- |",
    ])

    for items in sorted(quarantined_bundles, key=lambda xs: xs[0]["bundle_id"]):
        head = items[0]
        lines.append(
            f"| `{head['bundle_id']}` | `{head['declaration']}` | `{head['upstream_file']}` | {head['quarantine_reason']} |"
        )

    lines.extend([
        "",
        "</details>",
        "",
        "---",
        "",
        "## Verification Methodology & Monorepo Invariants",
        "",
        "1. **Triple-Kernel Comparator Gate (`main`):** Each subproject under `proofs/` was checked on Lean `v4.35.0` using `lake comparator` with Lean's default kernel, `con-ron`, and `nanoda`, verifying `pp.all` challenge-solution statement equality, empty `sorry` / `native_decide` scans, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.",
        "2. **Palomar Source & Layout Gate (`main`):** Every `.lean` file on `main` begins with the `module` header keyword and contains at most 10,000 physical lines; every `Challenge.lean` stays under 1,000 lines and 100 KiB and imports only `Mathlib`; every `comparator.json` omits `external_kernels`; and every `lake-manifest.json` is committed.",
        "3. **Single License Hygiene:** A single `Apache-2.0` `LICENSE` resides at repository root, and every `formalization.yaml` declares `project.license: Apache-2.0`.",
        "4. **Reproducible Scoreboard:** Regenerate this file from `STATUS.json` with `python3 scripts/render_scoreboard.py`, and run `python3 scripts/validate_monorepo.py` to verify all structural and policy invariants.",
        "",
    ])
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Render README.md from STATUS.json")
    parser.add_argument("--check", action="store_true", help="Verify README.md matches rendered output")
    args = parser.parse_args()

    status = json.loads(STATUS_PATH.read_text(encoding="utf-8"))
    rendered = render_markdown(status)
    if args.check:
        if not README_PATH.exists() or README_PATH.read_text(encoding="utf-8") != rendered:
            raise SystemExit("README.md is out of date with STATUS.json; run scripts/render_scoreboard.py")
        print("README.md matches STATUS.json deterministically.")
    else:
        README_PATH.write_text(rendered, encoding="utf-8")
        print(f"Wrote {README_PATH} ({len(rendered.splitlines())} lines).")


if __name__ == "__main__":
    main()
