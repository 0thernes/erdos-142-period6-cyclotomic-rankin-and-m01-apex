/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Transitive `#print axioms` audit for every flagship declaration in Wave-9 Apex (`Wave9Apex` + `Solution`).
Every declaration MUST use strictly a subset of `[propext, Classical.choice, Quot.sound]`.
-/

import Wave9Apex
import Solution

-- Module 1: RatLog
#print axioms Wave9Apex.QRat.ln2_fp_enclosure_tight
#print axioms Wave9Apex.QRat.log2_two_fp_exact

-- Module 2: PeriodSixMod9
#print axioms Wave9Apex.PeriodSixMod9.orbit12_third_diff_exact
#print axioms Wave9Apex.PeriodSixMod9.b6r_shift3
#print axioms Wave9Apex.PeriodSixMod9.b6r_period9
#print axioms Wave9Apex.PeriodSixMod9.b6rNat_eq_b6rClosed_all_states
#print axioms Wave9Apex.PeriodSixMod9.all_1458_mod9_orbits_pos
#print axioms Wave9Apex.PeriodSixMod9.all_1458_mod9_orbits_neg
#print axioms Wave9Apex.PeriodSixMod9.mod9_hits_bucket8_in_1_to_9
#print axioms Wave9Apex.PeriodSixMod9.lagrange_3pt_upper
#print axioms Wave9Apex.PeriodSixMod9.lagrange_all9_L57
#print axioms Wave9Apex.PeriodSixMod9.lagrange_all9_L60
#print axioms Wave9Apex.PeriodSixMod9.reflection_duality_s_neg
#print axioms Wave9Apex.PeriodSixMod9.measure_identities_and_strict_order

-- Module 3: CyclotomicPeeling
#print axioms Wave9Apex.CyclotomicPeeling.altSum_telescoping
#print axioms Wave9Apex.CyclotomicPeeling.universal_phi2_telescoping_peel
#print axioms Wave9Apex.CyclotomicPeeling.phi3_adjacent_gap_ge_two
#print axioms Wave9Apex.CyclotomicPeeling.universal_phi3_telescoping_peel
#print axioms Wave9Apex.CyclotomicPeeling.cyclotomic_integrality_identity
#print axioms Wave9Apex.CyclotomicPeeling.cyclotomic_product_identities
#print axioms Wave9Apex.CyclotomicPeeling.central_binomial_l1_compression_verified

-- Module 4: RankinRecords (Obstructions, Repeated-Root Lifting, All 22 Landmarks, Asymptotic Dominance)
#print axioms Wave9Apex.RankinRecords.obstruction_D4_period4
#print axioms Wave9Apex.RankinRecords.obstruction_D8_period5
#print axioms Wave9Apex.RankinRecords.obstruction_D16_period3
#print axioms Wave9Apex.RankinRecords.sturmian13_has_five_ones
#print axioms Wave9Apex.RankinRecords.repeated_root_freq1_nonneg
#print axioms Wave9Apex.RankinRecords.krep_phi2_power
#print axioms Wave9Apex.RankinRecords.phi4_step2_telescoping
#print axioms Wave9Apex.RankinRecords.fejer2_telescoping_double
#print axioms Wave9Apex.RankinRecords.landmark_k62_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k64_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k65_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k67_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k68_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k85_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k86_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k94_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k98_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k99_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k128_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k194_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k256_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k386_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k512_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k770_strict_win
#print axioms Wave9Apex.RankinRecords.landmark_k1024_strict_win
#print axioms Wave9Apex.RankinRecords.asymptotic_all_k_ge_1025_dominance

-- Module 5: M01WeightedSampling
#print axioms Wave9Apex.M01WeightedSampling.m01_exponent_breaches_0275
#print axioms Wave9Apex.M01WeightedSampling.last_column_admissible_1635
#print axioms Wave9Apex.M01WeightedSampling.col0_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.col1_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.col2_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.col3_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.col4_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.col5_grid_admissible
#print axioms Wave9Apex.M01WeightedSampling.hinge_term_dominance
#print axioms Wave9Apex.M01WeightedSampling.slope_allocation_elimination

-- Solution Discharges
#print axioms Wave9Apex.Solution.challenge_mod9_surjectivity
#print axioms Wave9Apex.Solution.challenge_period6_measure_records
#print axioms Wave9Apex.Solution.challenge_universal_phi2_telescoping_peel
#print axioms Wave9Apex.Solution.challenge_universal_phi3_telescoping_peel
#print axioms Wave9Apex.Solution.challenge_cyclotomic_integrality
#print axioms Wave9Apex.Solution.challenge_rankin_obstructions_and_asymptotic
#print axioms Wave9Apex.Solution.challenge_m01_breach_0275
#print axioms Wave9Apex.Solution.challenge_slope_allocation_elimination
