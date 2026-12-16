# Formal Conjectures Proofs (`shaivsaga/formal-conjectures-proofs`)

Canonical Lean 4 proof repository for verified solutions, partial results, and counterexamples targeting [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), built for reproducible [Palomar Registry](https://palomar-registry.org/) verification.

> **Upstream baseline audited:** `google-deepmind/formal-conjectures` `main` `@` `3a717b71b67443671ba09d555b9dbf2a22bcc1ea` (plus pinned snapshot `8d74a57aadafa82413b97f04af34c2b363427eef`).

## Live Scoreboard Summary

| Bucket / Stage | Bundles | Declarations | Branch / Location | Verification Bar |
| --- | ---: | ---: | --- | --- |
| **DeepMind Merged (Locked External)** | 1 | 1 | External repo | Lean `v4.35.0` triple-kernel + Palomar registered + upstream merged |
| **Palomar Registered (Locked External)** | 1 | 2 | External repo | Lean `v4.35.0` triple-kernel + Palomar registered |
| **Triple-Kernel Verified (Locked External)** | 1 | 6 | External repo | Lean `v4.35.0` triple-kernel (`con-ron`, `nanoda`, Lean default) |
| **Triple-Kernel Verified (`main` Monorepo)** | 21 | 41 | `main` (`proofs/`) | Lean `v4.35.0` `module` + triple-kernel Comparator + `0` warnings |
| **Public Verified Total** | **24** | **50** | — | Single root `Apache-2.0` license; zero `sorry`/`native_decide` |

---

## Locked External Repositories (Untouched)

These three existing public repositories remain standalone and are linked here verbatim:

| Repository | Domain | Declarations | Stage | Palomar Registry | Upstream PR |
| --- | --- | --- | --- | --- | --- |
| [`shaivsaga/oeis-a363102-lean`](https://github.com/shaivsaga/oeis-a363102-lean) | `OEIS` | `OeisA363102.a_eq_one_or_prime` | Merged | [`PALOMAR-2026-12-09-000050`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000050&version=1) | [PR #10111](https://github.com/google-deepmind/formal-conjectures/pull/10111) (Merged 2026-12-12) |
| [`shaivsaga/erdos-886-rosenfeld-lean`](https://github.com/shaivsaga/erdos-886-rosenfeld-lean) | `ErdosProblems` | `Erdos886.erdos_886.variants.rosenfeld_infinite`<br>`Erdos886.erdos_886.variants.rosenfeld_bound` | Palomar Registered | [`PALOMAR-2026-12-09-000029`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000029&version=1) | [PR #9930](https://github.com/google-deepmind/formal-conjectures/pull/9930) (Open — approved, awaiting merge) |
| [`shaivsaga/oeis-a224-partial-lean`](https://github.com/shaivsaga/oeis-a224-partial-lean) | `OEIS` | `OeisA224.omega_two`<br>`OeisA224.conjecture.variants.at_most_two_prime_factors`<br>`OeisA224.conjecture.variants.finite_composite_solutions`<br>`OeisA224.finite_fixed_count`<br>`OeisA224.finite_fixed_count_iff`<br>`OeisA224.finite_fixed_support` | Triple-Kernel Verified | In verification | Pending registration (#8773, #10262) |

---

## Verified `main` Subprojects (Lean `v4.35.0` Triple-Kernel)

Every subproject under `proofs/` on `main` is `module`-compliant, carries its pinned `lake-manifest.json`, imports only `Mathlib` in `Challenge.lean` (`< 1,000` lines / `< 100 KiB`), passes `pp.all` statement equality, uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and cleared Lean's default kernel, `con-ron`, and `nanoda`.

| Subproject | Domain | Declarations | `Challenge` / Total Lines | Origin | Upstream PR | Primary Source |
| --- | --- | --- | ---: | --- | --- | --- |
| [`proofs/Arxiv/MargulisHuangShi`](proofs/Arxiv/MargulisHuangShi) | `Arxiv` | `Margulis.huang_shi_theorem_1_2` | 55L / 987L | Published literature formalization | — | Qianlin Huang and Ronggang Shi (2025), Bounded diagonal orbits in homogeneous spaces over function fields, arXiv:2504.17644v3, Theorem 1.2 (adapting Lai–Sprang arXiv:2606.00633) |
| [`proofs/Arxiv/VisiblyPushdownGroups`](proofs/Arxiv/VisiblyPushdownGroups) | `Arxiv` | `Arxiv.«2604.22375».isRegular_preimage_of_isVPLOver_of_not_isSymmetric` | 87L / 726L | Published literature formalization | — | Laura Ciobanu and Daniel Turaev (2026), Visibly Pushdown Languages in Groups, arXiv:2604.22375, Theorem 2 |
| [`proofs/ErdosProblems/Erdos778`](proofs/ErdosProblems/Erdos778) | `ErdosProblems` | `Erdos778.erdos_778.variants.clique_succ`<br>`Erdos778.erdos_778.variants.clique_add_three`<br>`Erdos778.erdos_778.variants.clique_density`<br>`Erdos778.clique_three` | 85L / 1030L | Published literature formalization | — | Alexandru Malekshahian and Sam Spiro (2024), arXiv:2410.18304, Propositions 5–6 |
| [`proofs/ErdosProblems/Erdos781`](proofs/ErdosProblems/Erdos781) | `ErdosProblems` | `Erdos781.erdos_781.variants.brown_erdos_freedman` | 410L / 860L | Published literature formalization | — | T. C. Brown, P. Erdős and A. R. Freedman (1990), Quasi-progressions and descending waves, doi:10.1016/0097-3165(90)90021-N |
| [`proofs/GreensOpenProblems/Green14HunterVDW`](proofs/GreensOpenProblems/Green14HunterVDW) | `GreensOpenProblems` | `Green14.green_14_lower_bound_hunter`<br>`Green14.green_14_lower_bound_green`<br>`Green14.green_14_lower_bound_brown_landman_robertson`<br>`Green14.green_14_lower_bound_li_shu`<br>`Green14.green_14_quadratic`<br>`Green14.green_14_polynomial_k_eq_3`<br>`Green14.green_14_polynomial` | 60L / 855L | Published literature formalization | [PR #10519](https://github.com/google-deepmind/formal-conjectures/pull/10519) (Draft) | Zach Hunter, Improved lower bounds for van der Waerden numbers, Combinatorica 42, Suppl. 2 (2022), 1231–1252. |
| [`proofs/GreensOpenProblems/Green56U3CharTwo`](proofs/GreensOpenProblems/Green56U3CharTwo) | `GreensOpenProblems` | `Green56.green_56.variants.s_two_char_two` | 39L / 1036L | Published literature formalization | — | W. T. Gowers, Ben Green, Freddie Manners, and Terence Tao (2025), On a conjecture of Marton, Ann. of Math. 201, 515–549, Corollary 1.6 |
| [`proofs/Kourovka/Kourovka16_22`](proofs/Kourovka/Kourovka16_22) | `Kourovka` | `Kourovka.«16.22».kourovka_16_22.variants.suslin` | 22L / 824L | Published literature formalization | [PR #10518](https://github.com/google-deepmind/formal-conjectures/pull/10518) (Draft) | A. A. Suslin (1977), On the structure of the special linear group over polynomial rings, Math. USSR Izvestiya 11, 221–238, doi:10.1070/IM1977v011n02ABEH001709 |
| [`proofs/OEIS/A002426`](proofs/OEIS/A002426) | `OEIS` | `OeisA2426.conjecture.variants.prime_dilation` | 186L / 411L | Published literature formalization | — | Hao Pan and Zhi-Wei Sun (2026), Supercongruences for central trinomial coefficients, arXiv:2012.05121, Frontiers in Combinatorics and Number Theory 2, 55–62 |
| [`proofs/OEIS/A005258`](proofs/OEIS/A005258) | `OEIS` | `OeisA5258.conjecture.variants.prime_power`<br>`OeisA5258.conjecture.variants.two_pow` | 34L / 295L | Folklore / elementary | — | Zhi-Wei Sun, OEIS A005258, 2013-03-21, https://oeis.org/A005258 |
| [`proofs/OEIS/A105020`](proofs/OEIS/A105020) | `OEIS` | `OeisA105020.conjecture.variants.prime_half`<br>`OeisA105020.conjecture.variants.iff_goldbach` | 232L / 503L | Folklore / elementary | — | Michael Hiebl, OEIS A105020, 2007-07-15, https://oeis.org/A105020 |
| [`proofs/OEIS/A108866`](proofs/OEIS/A108866) | `OEIS` | `OeisA108866.conjecture.variants.prime_direction`<br>`OeisA108866.odd_num_of_even`<br>`OeisA108866.conjecture.variants.even_exclusion`<br>`OeisA108866.three_not_dvd_num`<br>`OeisA108866.conjecture.variants.multiple_three_exclusion` | 44L / 566L | Folklore / elementary | — | Thomas Ordowski, OEIS A108866 (2020-03-02) and A332786 (2020-02-24), https://oeis.org/A332786 |
| [`proofs/OEIS/A259667`](proofs/OEIS/A259667) | `OEIS` | `OeisA259667.mersenne_residue`<br>`OeisA259667.conjectures_iff_ternary`<br>`OeisA259667.exceptional_count` | 41L / 336L | Published literature formalization | — | Emeric Deutsch and Bruce E. Sagan (2006), Congruences for Catalan and Motzkin numbers and related sequences, arXiv:math/0407326, Theorems 2.1 and 5.2 |
| [`proofs/OEIS/A261680`](proofs/OEIS/A261680) | `OEIS` | `OeisA261680.conjecture` | 394L / 827L | Published literature formalization | — | Aayush Rajasekaran, Jeffrey Shallit and Tim Smith (2017), Sums of Palindromes: an Approach via Automata, arXiv:1706.10206, Corollary 2 |
| [`proofs/Paper/EisenbudGreenHarris`](proofs/Paper/EisenbudGreenHarris) | `Paper` | `EisenbudGreenHarris.eisenbud_green_harris.variants.macaulay`<br>`EisenbudGreenHarris.eisenbud_green_harris.variants.clements_lindstrom` | 52L / 913L | Published literature formalization | — | F. S. Macaulay, Some properties of enumeration in the theory of modular systems, Proc. London Math. Soc. (2) 26 (1927), 531–555. https://doi.org/10.1112/plms/s2-26.1.531 |
| [`proofs/Wikipedia/MeynielConjecture`](proofs/Wikipedia/MeynielConjecture) | `Wikipedia` | `MeynielConjecture.meyniel_conjecture.variants.girth_five_lower_bound`<br>`MeynielConjecture.meyniel_conjecture.variants.affine_exact`<br>`MeynielConjecture.meyniel_conjecture.variants.all_orders` | 70L / 577L | Published literature formalization | — | Martin Aigner and Michael Fromme (1984), A game of cops and robbers, doi:10.1016/0166-218X(84)90073-8 |
| [`proofs/Wikipedia/NiemenmaaConjecture`](proofs/Wikipedia/NiemenmaaConjecture) | `Wikipedia` | `NiemenmaaConjecture.csorgo_abelian_inner_mapping_class_three` | 58L / 610L | Known counterexample formalization | — | Piroska Csörgő (2007), Abelian inner mappings and nilpotency class greater than two, doi:10.1016/j.ejc.2005.12.002 |
| [`proofs/Wikipedia/RotaBasisConjecture`](proofs/Wikipedia/RotaBasisConjecture) | `Wikipedia` | `RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three` | 24L / 969L | Published literature formalization | — | W. Chan (1995), An exchange property of matroid, doi:10.1016/0012-365X(94)00090-6 |
| [`proofs/Wikipedia/TightClosureBrennerMonsky`](proofs/Wikipedia/TightClosureBrennerMonsky) | `Wikipedia` | `TightClosure.brenner_monsky_tight_closure_localization` | 32L / 985L | Published literature formalization | — | Holger Brenner and Paul Monsky (2010), Tight closure does not commute with localization, Ann. of Math. 171, 2171–2188 |
| [`proofs/WrittenOnTheWallII/GraphConjecture184`](proofs/WrittenOnTheWallII/GraphConjecture184) | `WrittenOnTheWallII` | `WrittenOnTheWallII.GraphConjecture184.conjecture184` | 53L / 353L | Known counterexample formalization | [PR #10520](https://github.com/google-deepmind/formal-conjectures/pull/10520) (Draft) | Full disproof with a 15-vertex witness distinct from and smaller than the 17-vertex witness of Mattia Calzavara (2026), A 17-vertex counterexample to Written on the Wall II Conjecture 184, doi:10.5281/zenodo.24659187 |
| [`proofs/WrittenOnTheWallII/GraphConjecture269`](proofs/WrittenOnTheWallII/GraphConjecture269) | `WrittenOnTheWallII` | `WrittenOnTheWallII.GraphConjecture269.conjecture269` | 58L / 588L | Known counterexample formalization | — | Qirui Zhu and Jiayuan Wang (2026), Disproof of Written on the Wall II Conjecture 269, doi:10.5281/zenodo.24724578 |
| [`proofs/WrittenOnTheWallII/GraphConjecture422c`](proofs/WrittenOnTheWallII/GraphConjecture422c) | `WrittenOnTheWallII` | `WrittenOnTheWallII.GraphConjecture422c.conjecture422c` | 46L / 325L | Known counterexample formalization | — | Zixuan He (2026), Disproof of Written on the Wall II Conjecture 422c, doi:10.5281/zenodo.24670208 |

---

## Private Staging Queue

Additional locally verified `v4.33.1` bundles are staged privately and promoted here once ported to Lean `v4.35.0` `module` syntax and triple-kernel verified (`con-ron`, `nanoda`, Lean default).

---

## Verification Methodology & Monorepo Invariants

1. **Triple-Kernel Comparator Gate (`main`):** Each subproject under `proofs/` was checked on Lean `v4.35.0` using `lake comparator` with Lean's default kernel, `con-ron`, and `nanoda`, verifying `pp.all` challenge-solution statement equality, empty `sorry` / `native_decide` scans, and axioms strictly within `[propext, Classical.choice, Quot.sound]`.
2. **Palomar Source & Layout Gate (`main`):** Every `.lean` file on `main` begins with the `module` header keyword and contains at most 10,000 physical lines; every `Challenge.lean` stays under 1,000 lines and 100 KiB and imports only `Mathlib`; every `comparator.json` omits `external_kernels`; and every `lake-manifest.json` is committed.
3. **Single License Hygiene:** A single `Apache-2.0` `LICENSE` resides at repository root, and every `formalization.yaml` declares `project.license: Apache-2.0`.
4. **Reproducible Scoreboard:** Regenerate this file from `STATUS.json` with `python3 scripts/render_scoreboard.py`, and run `python3 scripts/validate_monorepo.py` to verify all structural and policy invariants.
