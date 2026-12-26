# Verification Boundaries & Epistemic Claims Ledger

Every claim in this repository is classified into one of four explicit verification tiers so that machine-checked theorems, exact finite rational certificates, conditional analytic consequences, and open conjectures are never conflated.

## Tier 1 — Unconditionally Machine-Checked in Lean `4.36.0` (Zero Mathlib, Zero `sorry`, Zero `native_decide`)

Verified by `lake build Wave9Apex Challenge Solution VerifyAxioms`, `lake env leanchecker --fresh Wave9Apex`, `lake env leanchecker --fresh Solution`, and `lake env lean VerifyAxioms.lean` (every audited declaration strictly within `[propext, Classical.choice, Quot.sound]`):

1. **Outward-Rounded Fixed-Point Logarithm Bounds (`Wave9Apex/RatLog.lean`):**
   - Tight rational and $10^{18}$ fixed-point enclosures for $\ln 2$ and $\log_2(1/x)$, verified by `ln2_fp_enclosure_tight` and `log2_two_fp_exact`.
2. **Exact Modulo-9 Period-6 Orbit Surjectivity & Quadratic Lagrange Cuts (`Wave9Apex/PeriodSixMod9.lean`):**
   - Exact closed-form mod-9 third-difference evolution (`orbit12_third_diff_exact`, `b6r_shift3`, `b6r_period9`, `b6rNat_eq_b6rClosed_all_states`).
   - Exhaustive verification over all $1{,}458$ aligned states and universal $\mathbb{Z}^3$ bucket-8 surjectivity (`all_1458_mod9_orbits_pos`, `all_1458_mod9_orbits_neg`, `mod9_hits_bucket8_in_1_to_9`, `reflection_duality_s_neg`).
   - Exact 3-point Lagrange inequality lemma (`lagrange_3pt_upper`) and all 18 certificates at $L = 57$ ($k \in \{62,63,64\}$, $M = 4/115$, $\rho_2 = 8176/13455$) and $L = 60$ ($k \in \{65,66,67\}$, $M = 85/2639$, $\rho_2 = 14446/23751$), strictly improving `period-six-lifts` ($139/234$) (`lagrange_all9_L57`, `lagrange_all9_L60`, `measure_identities_and_strict_order`).
3. **Universal Cyclotomic Peeling & Integrality (`Wave9Apex/CyclotomicPeeling.lean`):**
   - Universal $\Phi_2$ alternating telescoping peeling theorem for all $M, Q, B, c, z$ (`altSum_telescoping`, `universal_phi2_telescoping_peel`).
   - Universal $\Phi_3$ adjacent-gap $\ge 2$ and $3m$-step telescoping peeling theorem (`phi3_adjacent_gap_ge_two`, `universal_phi3_telescoping_peel`).
   - Universal cyclotomic integrality polynomial identity $H(T) - H(1) = (T-1) Q(T)$ (`cyclotomic_integrality_identity`) and exact cyclotomic product / central-binomial $\ell^1$-compression identities (`cyclotomic_product_identities`, `central_binomial_l1_compression_verified`).
4. **Periodic-Pulse Obstructions, Repeated-Root Lifting Core, 22 Landmark Wins & All-$k \ge 1025$ Asymptotic Dominance (`Wave9Apex/RankinRecords.lean`):**
   - Exact periodic-pulse obstructions at $D = 4$ (period 4, density $1/4$), $D = 8$ (period 5, density $1/25$), $D = 16$ (period 3, density $1/6561$), and optimal Sturmian-13 support (`obstruction_D4_period4`, `obstruction_D8_period5`, `obstruction_D16_period3`, `sturmian13_has_five_ones`).
   - Repeated-root frequency-1 nonnegativity, $K_{\mathrm{rep}}(\Phi_2^m)$ power bound, $\Phi_4$ step-2 telescoping, and Fejér double telescoping (`repeated_root_freq1_nonneg`, `krep_phi2_power`, `phi4_step2_telescoping`, `fejer2_telescoping_double`).
   - All 22 landmark strict Rankin exponent wins ($k = 62, 64, 65, 67, 68, 85, 86, 94, 98, 99, 128, 194, 256, 386, 512, 770, 1024$) and strict asymptotic dominance for all $k \ge 1025 \to \infty$ (`asymptotic_all_k_ge_1025_dominance`).
5. **M01 Weighted-Sampling Core, `last_column` Admissibility & Slope-Allocation Elimination (`Wave9Apex/M01WeightedSampling.lean`):**
   - Exact rational ordering $1000/3637 < 11/40 < 200/727$ (`m01_exponent_breaches_0275`).
   - Exact admissibility of `last_column` at $A = 1.635, n = 0.184, t = 0.95325$ with exact price excess $1/1000 > 7/10000 > 1/8000$ (`last_column_admissible_1635`) and all 6 column grids (`col0_grid_admissible` through `col5_grid_admissible`).
   - Unconditional multi-term algebraic slope-allocation elimination theorem (`hinge_term_dominance`, `slope_allocation_elimination`).

## Tier 2 — Unconditionally Verified by Pure-Stdlib Zero-Float, Zero-`ast.Div` Exact Rational Arithmetic

Verified by `python3 -I -B scripts/verify_wave9_apex.py` (with AST self-audit rejecting all float literals, `float()` calls, and `/` `ast.Div` operators, plus 21 adversarial negative controls):

1. **Complete Rankin Head-to-Head Verification (`scripts/verify_rankin_apex.py`):**
   - All 88 Pure-Squarefree (`SF`, 841 peeling steps) chains and all 275 Repeated-Root (`RP`, 3,932 peeling steps) chains in `data/best_chains.json`, checked from first principles via exact polynomial arithmetic and Euclidean coprimality.
   - Provable 53-term outward-rounded rational $\operatorname{atanh}$ interval arithmetic proving **963/963 strict wins** across $k = 62,\dots,1024$ for BOTH `SF` and `RP` against `ZachL111/erdos-142/period-six-lifts` (`dfe780e9`), plus exact asymptotic dominance for all $k \ge 1025 \to \infty$.
   - Note on lifting tracks: `SF` uses solely the existing squarefree simple-root lifting theorem ($K_{\mathrm{mixed,simple}}$); `RP` uses the repeated-root confluent-Vandermonde generalization ($K_{\mathrm{rep}}$) proved in Section 3 of `paper/main.tex`. Both tracks are reported independently.
2. **Complete M01 6-Column Closed-Polygon Subdivision Certificate (`scripts/verify_m01_apex.py`):**
   - Verbatim preservation of every analytic inequality, width set, trace/mask/marginal/bonus condition, $\mathrm{GAP} = 1/8000$, and triangle subdivision rule of Z. J. Lewis's `recorded-products/verify.py` (`c0163026`, 24 Dec 2026) at $A = 1.635$.
   - Certifies `last_column` ($n = 0.184, t = 0.95325$, price excess $1/1000$) and all 6 mixed columns in **24,446 exact terminal triangles** (max depth 24: `(3828,19), (4504,20), (6649,24), (4423,20), (2146,17), (2896,19)`), with all 13 negative and positive bisection controls passing.

## Tier 3 — Conditional Analytic Consequences (Explicitly Scoped)

- **Asymptotic Roth-Type Exponent $\beta < 200/727 \approx 0.275103 > 11/40 = 0.275$:** The deduction that $r_3(N) \le N \exp(-c_\beta (\log N)^\beta)$ for every $\beta < 200/727$ is **conditional** on the five analytic weighted-sampling inequalities proved in Z. J. Lewis's *Weighted sampling for three-term progressions* (`recorded-products`, Dec 2026), which are not themselves formalized in Lean in this repository. Only the finite rational column parameters, admissibility inequalities, slope-allocation elimination theorem, and exact 24,446-triangle closed-polygon subdivision certificate are verified here.
- **Asymptotic Rankin Density Constructions via `RP` ($K_{\mathrm{rep}}$):** The bridge from exact verified peeling chains and repeated-root cyclotomic lower bounds to the asymptotic $k$-AP-free density lower bound $r_k(N) \ge N \exp(-C_k (\log N)^{1/\lceil \log_2 k \rceil})$ relies on the standard Rankin–Behrend higher-degree lift argument (Section 3 of `paper/main.tex`, generalizing Lemma 5 of `periodic-lifts`).

## Tier 4 — Open Problems (Explicitly NOT Claimed Solved)

- **Erdős Problem \#142** ($\sum_{a \in A} 1/a = \infty \implies A$ contains arbitrarily long arithmetic progressions) remains **OPEN**; neither our Rankin lower-bound sharpenings nor our conditional Roth-type exponent improvement $\beta < 200/727$ resolves the conjecture.
- **Peer Review & Priority:** Public repository publication, green CI, and archival registration establish cryptographic integrity and reproducibility, not formal peer review.
