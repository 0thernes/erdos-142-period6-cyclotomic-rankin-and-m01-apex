# Sharp Period-Six Lagrange Exclusions, Multi-Degree Cyclotomic Peeling and Repeated-Root Rankin Bounds, and a Sub-1.635 Weighted-Sampling Certificate for Erdős Problem #142

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0%20(zero%20Mathlib)-blue.svg)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art`  
**Paper:** [`paper/main.pdf`](paper/main.pdf) · **Epistemic Boundaries:** [`CLAIMS.md`](CLAIMS.md)

---

## Executive Summary

This repository delivers three machine-verified quantitative improvements surrounding **Erdős Problem #142** (note: Erdős Problem #142 itself remains strictly **open**; see [`CLAIMS.md`](CLAIMS.md) for explicit verification boundaries):

1. **Pillar 1 — Exact Modulo-9 Period-Six Lagrange Exclusions (`D = 2`, `k = 62..67`):**
   - Formalized in zero-Mathlib Lean `4.36.0` (`Wave9Apex/PeriodSixMod9.lean`): exact mod-9 third-difference periodicity (`b6r_shift3`, `b6r_period9`), universal bucket-8 surjectivity over all `1,458` aligned orbits (`mod9_hits_bucket8_in_1_to_9`), and all 18 three-point quadratic Lagrange certificates (`lagrange_all9_L57`, `lagrange_all9_L60`).
   - Improves `ZachL111/erdos-142/period-six-lifts` (`dfe780e9`, `139/234 ≈ 0.594017`) to:
     - `ρ₂(62..64) = 8176/13455 ≈ 0.607655` (`M = 4/115`, `+0.013638`, `> 160x` Lewis's margin over `CampaignV67`)
     - `ρ₂(65..67) = 14446/23751 ≈ 0.608227` (`M = 85/2639`)
     - `ρ₂(k ≥ 68) = 8/13 ≈ 0.615385` (optimal Sturmian-13 asymptote).

2. **Pillar 2 — All-Degree Cyclotomic Peeling, Universal Integrality & Repeated-Root Rankin Lifting (`D = 4..512`, `k = 62..1024` AND `k ≥ 1025 → ∞`):**
   - Formalized in Lean `4.36.0` (`Wave9Apex/CyclotomicPeeling.lean`, `Wave9Apex/RankinRecords.lean`): universal `Φ₂` / `Φ₃` / `Φ₄` / Fejér telescoping peeling, universal cyclotomic integrality `H(T) - H(1) = (T - 1) Q(T)` (eliminating `lcm(S)` length barriers), exact periodic-pulse obstructions at `D = 4, 8, 16`, confluent-Vandermonde repeated-root lifting (`K_rep`), all **22 landmark strict wins**, and **strict asymptotic dominance for ALL `k ≥ 1025 → ∞`** (`asymptotic_all_k_ge_1025_dominance`).
   - Verified in pure-stdlib, zero-float, zero-`ast.Div` Python (`scripts/verify_rankin_apex.py`, `88` `SF` chains / `841` steps + `275` `RP` chains / `3,932` steps, `8/8` negative controls rejected):
     - **Pure-Squarefree (`SF`, existing simple-root lift theorem only):** **963/963 strict wins** on `k = 62..1024` (up to `-11.293553` at `k = 786`; `105.648130` vs `116.676852` at `k = 1024`) + strict dominance for all `k ≥ 1025 → ∞`.
     - **Repeated-Root (`RP`, confluent-Vandermonde `K_rep`):** **963/963 strict wins** on `k = 62..1024` (up to `-28.893961` at `k = 848`; `89.223247` vs `116.676852` at `k = 1024`) + strict dominance for all `k ≥ 1025 → ∞`.

3. **Pillar 3 — Exact Weighted-Sampling Certificate Breaching `β = 11/40 = 0.275` (`A = 1.635`, `β < 200/727`):**
   - Preserves 100% of every analytic inequality, width table, grid/mask/marginal/trace check, and `GAP = 1/8000` of Z. J. Lewis's `recorded-products/verify.py` (`c0163026`, 24 Dec 2026) verbatim while optimizing `A` from `1.637` (`β < 1000/3637 ≈ 0.274952`) to **`A = 1.635` (`β < 200/727 ≈ 0.275103 > 11/40 = 0.275`)**.
   - Terminal `last_column` (`n = 0.184`, `t = 0.95325`, `a = 0.545`, exact price excess `1/1000 > 0.0007 > 1/8000`) and all 6 column grids + unconditional multi-term slope-allocation elimination theorem (`slope_allocation_elimination`) are Lean-4 kernel-checked (`Wave9Apex/M01WeightedSampling.lean`).
   - All 6 mixed columns (`data/m01_cuts.tsv`, `data/m01_weights.tsv`) are certified strictly positive over **24,446 exact rational terminal triangles** (max depth `24`, 13/13 negative and bisection controls passed) by `scripts/verify_m01_apex.py`.
   - **Conditional Scope:** The asymptotic density conclusion $r_3(N) \le N \exp(-c_\beta (\log N)^\beta)$ for $\beta < 200/727$ is conditional on the five analytic weighted-sampling inequalities of Lewis (`recorded-products`, Dec 2026).

---

## Landmark Rankin Head-to-Head Summary (`audit_artifacts/rankin_summary_table.txt`)

| $k$ | $n$ | $\gamma$ | Zach $C_k$ (lo) | Our `SF` (hi) | `SF` $\Delta$ | Our `RP` (hi) | `RP` $\Delta$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 62 | 6 | 3/5 | 14.814413 | 14.704770 | `-0.109643` | 14.704770 | `-0.109643` |
| 64 | 6 | 1/2 | 14.371020 | 14.264658 | `-0.106362` | 14.264658 | `-0.106362` |
| 65 | 7 | 1 | 29.598756 | 29.402947 | `-0.195809` | 29.402947 | `-0.195809` |
| 86 | 7 | 5/6 | 28.180637 | 27.719534 | `-0.461103` | 27.719534 | `-0.461103` |
| 99 | 7 | 3/4 | 27.379461 | 26.040095 | `-1.339366` | 25.814742 | `-1.564719` |
| 128 | 7 | 1/2 | 25.555798 | 24.081916 | `-1.473882` | 23.929639 | `-1.626159` |
| 256 | 8 | 1/2 | 43.431117 | 40.022801 | `-3.408316` | 38.012753 | `-5.418364` |
| 512 | 9 | 1/2 | 71.791490 | 65.020196 | `-6.771293` | 57.854061 | `-13.937428` |
| 1024 | 10 | 1/2 | 116.676852 | 105.648130 | `-11.028722` | 89.223247 | `-27.453605` |

---

## Independent Reproduction

All Lean proofs build in ~10 seconds with **zero Mathlib** on pinned Lean `v4.36.0`:

```bash
# 1. Build all Lean 4.36.0 targets (autoImplicit=false, warningAsError=true)
lake build Wave9Apex Challenge Solution VerifyAxioms

# 2. Fresh independent kernel re-check
lake env leanchecker --fresh Wave9Apex
lake env leanchecker --fresh Solution

# 3. Verify exact #print axioms parity with README.md
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. Run full AST zero-float, zero-ast.Div oracle (Rankin + M01 + live Lean sorry-tamper test)
python3 -I -B scripts/verify_wave9_apex.py

# 5. Verify SHA-256 cryptographic manifest
sha256sum -c CHECKSUMS.sha256
```

---

## Verbatim Lean `4.36.0` `#print axioms` Audit (`audit_artifacts/verify_axioms_output.txt`)

Every audited declaration in `Wave9Apex` and `Solution` depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`):

<!-- AXIOM_AUDIT_START -->
```text
'Wave9Apex.QRat.ln2_fp_enclosure_tight' does not depend on any axioms
'Wave9Apex.QRat.log2_two_fp_exact' does not depend on any axioms
'Wave9Apex.PeriodSixMod9.orbit12_third_diff_exact' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.b6r_shift3' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.b6r_period9' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.b6rNat_eq_b6rClosed_all_states' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.PeriodSixMod9.all_1458_mod9_orbits_pos' does not depend on any axioms
'Wave9Apex.PeriodSixMod9.all_1458_mod9_orbits_neg' does not depend on any axioms
'Wave9Apex.PeriodSixMod9.mod9_hits_bucket8_in_1_to_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.PeriodSixMod9.lagrange_3pt_upper' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.lagrange_all9_L57' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.lagrange_all9_L60' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.reflection_duality_s_neg' depends on axioms: [propext, Quot.sound]
'Wave9Apex.PeriodSixMod9.measure_identities_and_strict_order' does not depend on any axioms
'Wave9Apex.CyclotomicPeeling.altSum_telescoping' depends on axioms: [propext, Quot.sound]
'Wave9Apex.CyclotomicPeeling.universal_phi2_telescoping_peel' depends on axioms: [propext, Quot.sound]
'Wave9Apex.CyclotomicPeeling.phi3_adjacent_gap_ge_two' depends on axioms: [propext, Quot.sound]
'Wave9Apex.CyclotomicPeeling.universal_phi3_telescoping_peel' depends on axioms: [propext, Quot.sound]
'Wave9Apex.CyclotomicPeeling.cyclotomic_integrality_identity' depends on axioms: [propext, Quot.sound]
'Wave9Apex.CyclotomicPeeling.cyclotomic_product_identities' does not depend on any axioms
'Wave9Apex.CyclotomicPeeling.central_binomial_l1_compression_verified' does not depend on any axioms
'Wave9Apex.RankinRecords.obstruction_D4_period4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinRecords.obstruction_D8_period5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinRecords.obstruction_D16_period3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinRecords.sturmian13_has_five_ones' does not depend on any axioms
'Wave9Apex.RankinRecords.repeated_root_freq1_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinRecords.krep_phi2_power' depends on axioms: [propext, Quot.sound]
'Wave9Apex.RankinRecords.phi4_step2_telescoping' depends on axioms: [propext, Quot.sound]
'Wave9Apex.RankinRecords.fejer2_telescoping_double' depends on axioms: [propext, Quot.sound]
'Wave9Apex.RankinRecords.landmark_k62_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k64_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k65_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k67_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k68_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k85_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k86_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k94_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k98_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k99_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k128_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k194_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k256_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k386_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k512_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k770_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.landmark_k1024_strict_win' does not depend on any axioms
'Wave9Apex.RankinRecords.asymptotic_all_k_ge_1025_dominance' depends on axioms: [propext, Quot.sound]
'Wave9Apex.M01WeightedSampling.m01_exponent_breaches_0275' does not depend on any axioms
'Wave9Apex.M01WeightedSampling.last_column_admissible_1635' does not depend on any axioms
'Wave9Apex.M01WeightedSampling.col0_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.col1_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.col2_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.col3_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.col4_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.col5_grid_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.M01WeightedSampling.hinge_term_dominance' depends on axioms: [propext, Quot.sound]
'Wave9Apex.M01WeightedSampling.slope_allocation_elimination' depends on axioms: [propext, Quot.sound]
'Wave9Apex.Solution.challenge_mod9_surjectivity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.Solution.challenge_period6_measure_records' does not depend on any axioms
'Wave9Apex.Solution.challenge_universal_phi2_telescoping_peel' depends on axioms: [propext, Quot.sound]
'Wave9Apex.Solution.challenge_universal_phi3_telescoping_peel' depends on axioms: [propext, Quot.sound]
'Wave9Apex.Solution.challenge_cyclotomic_integrality' depends on axioms: [propext, Quot.sound]
'Wave9Apex.Solution.challenge_rankin_obstructions_and_asymptotic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Apex.Solution.challenge_m01_breach_0275' does not depend on any axioms
'Wave9Apex.Solution.challenge_slope_allocation_elimination' depends on axioms: [propext, Quot.sound]
```
<!-- AXIOM_AUDIT_END -->

---

## AI-Assistance Disclosure

Large language model assistance was used during optimization search, Lean 4 proof drafting, and exposition. All formal theorems, exact rational tables, negative controls, and cryptographic manifests are independently verified by the Lean `4.36.0` kernel (`leanchecker --fresh`) and deterministic zero-float Python scripts; the author takes full responsibility for all mathematical claims and verification boundaries.
