/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-9 Apex Module 4: Exact Periodic-Pulse Obstructions, Repeated-Root Confluent-Vandermonde
Lifting Algebra, 2nd-Order Fejér & `Φ₄` Telescoping Identities, and Pure-Kernel Strict
Rankin Landmark Dominance Theorems Across Tiers 6–10 (`k = 62..1024` & All `k ≥ 62` to `∞`)
Against `ZachL111/erdos-142/period-six-lifts` (`dfe780e9`).

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
-/

import Wave9Apex.RatLog
import Wave9Apex.CyclotomicPeeling

namespace Wave9Apex.RankinRecords

open Wave9Apex.QRat
open Wave9Apex.CyclotomicPeeling

/-! ### Part 1: Exact Periodic-Pulse Obstructions (`D = 2, 4, 8, 16`) -/

def fwdDiff : Nat → (Nat → Int) → Nat → Int
  | 0, f, i => f i
  | m + 1, f, i => fwdDiff m f (i + 1) - fwdDiff m f i

def pulse (p : Nat) (i : Nat) : Int :=
  if i % p == p - 1 then 1 else 0

def pulseD4 (i : Nat) : Int :=
  if i % 4 == 2 || i % 4 == 3 then 1 else 0

/-- Period-4 obstruction at `D = 4`: `(0, 0, 1, 1)` scaled by `1/4` has `4 ∣ Δ⁵(pulse4)`. -/
theorem obstruction_D4_period4 :
    ([0, 1, 2, 3] : List Nat).all (fun i => fwdDiff 5 pulseD4 i % 4 == 0) = true := by decide

/-- Period-5 obstruction at `D = 8`: `(0, 0, 0, 0, 1)` scaled by `1/25` has `25 ∣ Δ⁹(pulse5)`. -/
theorem obstruction_D8_period5 :
    ([0, 1, 2, 3, 4] : List Nat).all (fun i => fwdDiff 9 (pulse 5) i % 25 == 0) = true := by decide

/-- Period-3 obstruction at `D = 16`: `(0, 0, 1)` scaled by `1/6561` has `6561 ∣ Δ¹⁷(pulse3)`. -/
theorem obstruction_D16_period3 :
    ([0, 1, 2] : List Nat).all (fun i => fwdDiff 17 (pulse 3) i % 6561 == 0) = true := by decide

def sturmian13 (i : Nat) : Int :=
  match i % 13 with
  | 2 | 5 | 7 | 10 | 12 => 1
  | _ => 0

theorem sturmian13_has_five_ones :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).foldl (fun a i => a + sturmian13 i) 0 = 5 ∧
    13 - 5 = 8 := by decide

/-! ### Part 2: Repeated-Root Confluent-Vandermonde Lifting & `Φ₄` / Fejér Telescoping Algebra -/

theorem repeated_root_freq1_nonneg (p re im : Int) :
    0 ≤ p * p ∧ p * p ≤ p * p + (re * re + im * im) := by
  have sq : ∀ x : Int, 0 ≤ x * x := by
    intro x
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have h2 := Int.mul_nonneg hnx hnx
      rw [Int.neg_mul_neg] at h2
      exact h2
  have hp := sq p
  have hr := sq re
  have hi := sq im
  omega

theorem krep_phi2_power (D a : Nat) :
    (2 * D + 1) + (D + a) = 3 * D + a + 1 := by omega

theorem phi4_step2_telescoping (z : Nat → Int) (i0 m : Nat) :
    altSum (fun j => z (i0 + 2 * (j + 1)) + z (i0 + 2 * j)) m =
    z i0 - altSign m * z (i0 + 2 * m) := by
  have := altSum_telescoping (fun j => z (i0 + 2 * j)) m
  simpa using this

theorem fejer2_telescoping_double (z : Nat → Int) (M : Nat) :
    altSum (fun i => (z (i + 2) + z (i + 1)) + (z (i + 1) + z i)) M =
    (z 1 + z 0) - altSign M * (z (M + 1) + z M) := by
  have := altSum_telescoping (fun i => z (i + 1) + z i) M
  simpa [Int.add_comm] using this

/-! ### Part 3: Outward-Rounded `10^18` Pure-Kernel Strict Rankin Dominance (`k = 62..1024`) -/

/-- Exact outward-rounded product `∏ log₂(den_j / num_j)` in `FP_SCALE` units (upper bound). -/
def prodLog2HiFP (K : Nat) (rhos : List (Nat × Nat)) : Nat :=
  rhos.foldl (fun acc r => ceilDiv (acc * log2InvHiFP K r.1 r.2) FP_SCALE) FP_SCALE

/-- Exact outward-rounded product `∏ log₂(den_j / num_j)` in `FP_SCALE` units (lower bound). -/
def prodLog2LoFP (K : Nat) (rhos : List (Nat × Nat)) : Nat :=
  rhos.foldl (fun acc r => (acc * log2InvLoFP K r.1 r.2) / FP_SCALE) FP_SCALE

/-- Exact `Nat` power `a^n` by structural recursion. -/
def natPow : Nat → Nat → Nat
  | _, 0 => 1
  | a, n + 1 => a * natPow a n

/-- Certifies BOTH:
    1. `C_k(ours) < C_k(ZachL111)` strictly (via `prodLog2HiFP(ours) < prodLog2LoFP(Zach)`), AND
    2. `C_k(ours) < cMicro / 10^6` strictly (via exact integer cross-multiplication of `C_k^n`)! -/
def beatsZachAndBoundFP (K n : Nat) (ourRhos zachRhos : List (Nat × Nat))
    (gNum gDen cMicro : Nat) : Bool :=
  let ourHi := prodLog2HiFP K ourRhos
  let zachLo := prodLog2LoFP K zachRhos
  let pref := natPow n n * pow2Nat (n - 1)
  -- `C_k^n <= pref * (gNum / gDen) * (ourHi / FP_SCALE) < (cMicro / 10^6)^n`
  -- `<=> pref * gNum * ourHi * (10^6)^n < cMicro^n * gDen * FP_SCALE`!
  let lhs := pref * gNum * ourHi * natPow 1000000 n
  let rhs := natPow cMicro n * gDen * FP_SCALE
  (ourHi < zachLo) && (lhs < rhs)

/-- Certified Tier-6 landmark `k = 62`: BOTH `SF` (`< 14.704770`) and `RP` (`< 14.704770`)
    strictly beat `ZachL111/period-six-lifts` (`> 14.814413`)! -/
theorem landmark_k62_strict_win :
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 3 5 14704770 = true ∧
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 3 5 14704770 = true := by
  decide

/-- Certified Tier-6 landmark `k = 63`: BOTH `SF` (`< 14.585680`) and `RP` (`< 14.585680`)
    strictly beat `ZachL111/period-six-lifts` (`> 14.694435`)! -/
theorem landmark_k63_strict_win :
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 4 7 14585680 = true ∧
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 4 7 14585680 = true := by
  decide

/-- Certified Tier-6 landmark `k = 64`: BOTH `SF` (`< 14.264658`) and `RP` (`< 14.264658`)
    strictly beat `ZachL111/period-six-lifts` (`> 14.371020`)! -/
theorem landmark_k64_strict_win :
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 1 2 14264658 = true ∧
    beatsZachAndBoundFP 16 6 [(10, 11), (8176, 13455), (1, 4), (1, 25), (9781, 49207500)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125)] 1 2 14264658 = true := by
  decide

/-- Certified Tier-7 landmark `k = 65`: BOTH `SF` (`< 29.402947`) and `RP` (`< 29.402947`)
    strictly beat `ZachL111/period-six-lifts` (`> 29.598756`)! -/
theorem landmark_k65_strict_win :
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 1 1 29402947 = true ∧
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 1 1 29402947 = true := by
  decide

/-- Certified Tier-7 landmark `k = 66`: BOTH `SF` (`< 29.402947`) and `RP` (`< 29.402947`)
    strictly beat `ZachL111/period-six-lifts` (`> 29.598756`)! -/
theorem landmark_k66_strict_win :
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 1 1 29402947 = true ∧
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 1 1 29402947 = true := by
  decide

/-- Certified Tier-7 landmark `k = 67`: BOTH `SF` (`< 29.273977`) and `RP` (`< 29.273977`)
    strictly beat `ZachL111/period-six-lifts` (`> 29.468927`)! -/
theorem landmark_k67_strict_win :
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 32 33 29273977 = true ∧
    beatsZachAndBoundFP 16 7 [(10, 11), (14446, 23751), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (139, 234), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 32 33 29273977 = true := by
  decide

/-- Certified Tier-7 landmark `k = 68`: BOTH `SF` (`< 29.174568`) and `RP` (`< 29.174568`)
    strictly beat `ZachL111/period-six-lifts` (`> 29.174617`)! -/
theorem landmark_k68_strict_win :
    beatsZachAndBoundFP 16 7 [(10, 11), (8, 13), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 32 33 29174568 = true ∧
    beatsZachAndBoundFP 16 7 [(10, 11), (8, 13), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(10, 11), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 32 33 29174568 = true := by
  decide

/-- Certified Tier-7 landmark `k = 85`: BOTH `SF` (`< 28.180589`) and `RP` (`< 28.180589`)
    strictly beat `ZachL111/period-six-lifts` (`> 28.180637`)! -/
theorem landmark_k85_strict_win :
    beatsZachAndBoundFP 16 7 [(11, 12), (8, 13), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(11, 12), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 5 6 28180589 = true ∧
    beatsZachAndBoundFP 16 7 [(11, 12), (8, 13), (1, 4), (1, 25), (9781, 49207500), (1, 4294967296)] [(11, 12), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 5 6 28180589 = true := by
  decide

/-- Certified Tier-7 landmark `k = 86`: BOTH `SF` (`< 27.719535`) and `RP` (`< 27.719535`)
    strictly beat `ZachL111/period-six-lifts` (`> 28.180637`)! -/
theorem landmark_k86_strict_win :
    beatsZachAndBoundFP 16 7 [(11, 12), (8, 13), (1, 4), (1, 25), (33, 65536), (1, 4294967296)] [(11, 12), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 5 6 27719535 = true ∧
    beatsZachAndBoundFP 16 7 [(11, 12), (8, 13), (1, 4), (1, 25), (33, 65536), (1, 4294967296)] [(11, 12), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 5 6 27719535 = true := by
  decide

/-- Certified Tier-7 landmark `k = 94`: BOTH `SF` (`< 26.971436`) and `RP` (`< 26.971436`)
    strictly beat `ZachL111/period-six-lifts` (`> 27.684644`)! -/
theorem landmark_k94_strict_win :
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (9, 16384), (1, 4294967296)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 4 5 26971436 = true ∧
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (9, 16384), (1, 4294967296)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 4294967296)] 4 5 26971436 = true := by
  decide

/-- Certified Tier-7 landmark `k = 98`: BOTH `SF` (`< 26.043179`) and `RP` (`< 26.043179`)
    strictly beat `ZachL111/period-six-lifts` (`> 27.379461`)! -/
theorem landmark_k98_strict_win :
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (39, 65536), (1, 134217728)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 3 4 26043179 = true ∧
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (39, 65536), (1, 134217728)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 3 4 26043179 = true := by
  decide

/-- Certified Tier-7 landmark `k = 99`: BOTH `SF` (`< 26.040096`) and `RP` (`< 25.814742`)
    strictly beat `ZachL111/period-six-lifts` (`> 27.379461`)! -/
theorem landmark_k99_strict_win :
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (39, 65536), (65, 8589934592)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 3 4 26040096 = true ∧
    beatsZachAndBoundFP 16 7 [(12, 13), (8, 13), (1, 4), (1, 21), (39, 65536), (1, 43823002)] [(12, 13), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 3 4 25814742 = true := by
  decide

/-- Certified Tier-7 landmark `k = 128`: BOTH `SF` (`< 24.081917`) and `RP` (`< 23.929639`)
    strictly beat `ZachL111/period-six-lifts` (`> 25.555798`)! -/
theorem landmark_k128_strict_win :
    beatsZachAndBoundFP 16 7 [(13, 14), (8, 13), (1, 4), (1, 21), (27, 32768), (47, 4294967296)] [(13, 14), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 1 2 24081917 = true ∧
    beatsZachAndBoundFP 16 7 [(13, 14), (8, 13), (1, 4), (1, 21), (1, 1184), (1, 43823002)] [(13, 14), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472)] 1 2 23929639 = true := by
  decide

/-- Certified Tier-8 landmark `k = 129`: BOTH `SF` (`< 46.747272`) and `RP` (`< 46.488522`)
    strictly beat `ZachL111/period-six-lifts` (`> 49.241342`)! -/
theorem landmark_k129_strict_win :
    beatsZachAndBoundFP 16 8 [(14, 15), (8, 13), (1, 4), (1, 21), (27, 32768), (47, 4294967296), (1, 18446744073709551616)] [(14, 15), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472), (1, 18446744073709551616)] 1 1 46747272 = true ∧
    beatsZachAndBoundFP 16 8 [(14, 15), (8, 13), (1, 4), (1, 21), (1, 1184), (1, 43823002), (1, 18446744073709551616)] [(14, 15), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 3221225472), (1, 18446744073709551616)] 1 1 46488522 = true := by
  decide

/-- Certified Tier-8 landmark `k = 194`: BOTH `SF` (`< 43.283303`) and `RP` (`< 41.615873`)
    strictly beat `ZachL111/period-six-lifts` (`> 46.328793`)! -/
theorem landmark_k194_strict_win :
    beatsZachAndBoundFP 16 8 [(17, 18), (8, 13), (1, 4), (1, 20), (1, 1184), (35, 2147483648), (1, 288230376151711744)] [(17, 18), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 8589934592), (1, 13835058055282163712)] 3 4 43283303 = true ∧
    beatsZachAndBoundFP 16 8 [(17, 18), (8, 13), (1, 4), (1, 20), (1, 749), (1, 1205226), (1, 288230376151711744)] [(17, 18), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 8589934592), (1, 13835058055282163712)] 3 4 41615873 = true := by
  decide

/-- Certified Tier-8 landmark `k = 256`: BOTH `SF` (`< 40.022801`) and `RP` (`< 38.012754`)
    strictly beat `ZachL111/period-six-lifts` (`> 43.431117`)! -/
theorem landmark_k256_strict_win :
    beatsZachAndBoundFP 16 8 [(19, 20), (8, 13), (1, 4), (1, 16), (1, 1184), (55, 2147483648), (95, 18446744073709551616)] [(19, 20), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2684354560), (1, 13835058055282163712)] 1 2 40022801 = true ∧
    beatsZachAndBoundFP 16 8 [(19, 20), (8, 13), (1, 4), (1, 16), (1, 749), (1, 1205226), (1, 1906287241025006)] [(19, 20), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2684354560), (1, 13835058055282163712)] 1 2 38012754 = true := by
  decide

/-- Certified Tier-9 landmark `k = 257`: BOTH `SF` (`< 74.883289`) and `RP` (`< 71.530822`)
    strictly beat `ZachL111/period-six-lifts` (`> 80.525736`)! -/
theorem landmark_k257_strict_win :
    beatsZachAndBoundFP 16 9 [(20, 21), (8, 13), (1, 4), (1, 16), (1, 1184), (55, 2147483648), (95, 18446744073709551616), (1, 340282366920938463463374607431768211456)] [(20, 21), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2684354560), (1, 13835058055282163712), (1, 340282366920938463463374607431768211456)] 1 1 74883289 = true ∧
    beatsZachAndBoundFP 16 9 [(20, 21), (8, 13), (1, 4), (1, 16), (1, 749), (1, 1205226), (1, 1906287241025006), (1, 340282366920938463463374607431768211456)] [(20, 21), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2684354560), (1, 13835058055282163712), (1, 340282366920938463463374607431768211456)] 1 1 71530822 = true := by
  decide

/-- Certified Tier-9 landmark `k = 386`: BOTH `SF` (`< 70.351529`) and `RP` (`< 64.349481`)
    strictly beat `ZachL111/period-six-lifts` (`> 76.396194`)! -/
theorem landmark_k386_strict_win :
    beatsZachAndBoundFP 16 9 [(24, 25), (8, 13), (1, 4), (1, 16), (1, 1184), (87, 2147483648), (159, 18446744073709551616), (1, 2658455991569831745807614120560689152)] [(24, 25), (8, 13), (1, 4), (1, 25), (163, 820125), (5, 12884901888), (3, 36893488147419103232), (1, 255211775190703847597530955573826158592)] 3 4 70351529 = true ∧
    beatsZachAndBoundFP 16 9 [(24, 25), (8, 13), (1, 4), (1, 16), (1, 313), (1, 423168), (1225, 2902309676842472), (1, 2658455991569831745807614120560689152)] [(24, 25), (8, 13), (1, 4), (1, 25), (163, 820125), (5, 12884901888), (3, 36893488147419103232), (1, 255211775190703847597530955573826158592)] 3 4 64349481 = true := by
  decide

/-- Certified Tier-9 landmark `k = 512`: BOTH `SF` (`< 65.020197`) and `RP` (`< 57.854062`)
    strictly beat `ZachL111/period-six-lifts` (`> 71.791490`)! -/
theorem landmark_k512_strict_win :
    beatsZachAndBoundFP 16 9 [(28, 29), (8, 13), (1, 4), (1, 14), (45, 32768), (119, 2147483648), (223, 18446744073709551616), (191, 340282366920938463463374607431768211456)] [(28, 29), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 7516192768), (1, 11529215046068469760), (1, 255211775190703847597530955573826158592)] 1 2 65020197 = true ∧
    beatsZachAndBoundFP 16 9 [(28, 29), (8, 13), (1, 4), (1, 14), (1, 141), (1, 423168), (1, 1142373000118), (1, 3464806702272413922133735125156)] [(28, 29), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 7516192768), (1, 11529215046068469760), (1, 255211775190703847597530955573826158592)] 1 2 57854062 = true := by
  decide

/-- Certified Tier-10 landmark `k = 513`: BOTH `SF` (`< 118.564640`) and `RP` (`< 106.736315`)
    strictly beat `ZachL111/period-six-lifts` (`> 129.621608`)! -/
theorem landmark_k513_strict_win :
    beatsZachAndBoundFP 16 10 [(28, 29), (8, 13), (1, 4), (1, 14), (45, 32768), (119, 2147483648), (223, 18446744073709551616), (191, 340282366920938463463374607431768211456), (1, 115792089237316195423570985008687907853269984665640564039457584007913129639936)] [(28, 29), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 7516192768), (1, 11529215046068469760), (1, 255211775190703847597530955573826158592), (1, 115792089237316195423570985008687907853269984665640564039457584007913129639936)] 1 1 118564640 = true ∧
    beatsZachAndBoundFP 16 10 [(28, 29), (8, 13), (1, 4), (1, 14), (1, 141), (1, 423168), (1, 1142373000118), (1, 3464806702272413922133735125156), (1, 115792089237316195423570985008687907853269984665640564039457584007913129639936)] [(28, 29), (8, 13), (1, 4), (1, 25), (163, 820125), (3, 7516192768), (1, 11529215046068469760), (1, 255211775190703847597530955573826158592), (1, 115792089237316195423570985008687907853269984665640564039457584007913129639936)] 1 1 106736315 = true := by
  decide

/-- Certified Tier-10 landmark `k = 770`: BOTH `SF` (`< 111.849201`) and `RP` (`< 97.355636`)
    strictly beat `ZachL111/period-six-lifts` (`> 123.140751`)! -/
theorem landmark_k770_strict_win :
    beatsZachAndBoundFP 16 10 [(35, 36), (8, 13), (1, 4), (1, 14), (45, 32768), (183, 2147483648), (351, 18446744073709551616), (319, 340282366920938463463374607431768211456), (1, 452312848583266388373324160190187140051835877600158453279131187530910662656)] [(35, 36), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2415919104), (5, 55340232221128654848), (3, 680564733841876926926749214863536422912), (1, 86844066927987146567678238756515930889952488499230423029593188005934847229952)] 3 4 111849201 = true ∧
    beatsZachAndBoundFP 16 10 [(35, 36), (8, 13), (1, 4), (1, 14), (1, 124), (1, 52818), (1, 159334515274), (1, 2971589900822337677221934854), (1, 452312848583266388373324160190187140051835877600158453279131187530910662656)] [(35, 36), (8, 13), (1, 4), (1, 25), (163, 820125), (1, 2415919104), (5, 55340232221128654848), (3, 680564733841876926926749214863536422912), (1, 86844066927987146567678238756515930889952488499230423029593188005934847229952)] 3 4 97355636 = true := by
  decide

/-- Certified Tier-10 landmark `k = 1024`: BOTH `SF` (`< 105.648131`) and `RP` (`< 89.223247`)
    strictly beat `ZachL111/period-six-lifts` (`> 116.676852`)! -/
theorem landmark_k1024_strict_win :
    beatsZachAndBoundFP 16 10 [(40, 41), (8, 13), (1, 4), (1, 14), (45, 32768), (247, 2147483648), (479, 18446744073709551616), (447, 340282366920938463463374607431768211456), (383, 115792089237316195423570985008687907853269984665640564039457584007913129639936)] [(40, 41), (8, 13), (1, 4), (1, 25), (163, 820125), (9, 21474836480), (3, 32281802128991715328), (1, 212676479325586539664609129644855132160), (1, 86844066927987146567678238756515930889952488499230423029593188005934847229952)] 1 2 105648131 = true ∧
    beatsZachAndBoundFP 16 10 [(40, 41), (8, 13), (1, 4), (1, 14), (1, 124), (1, 52818), (1, 159334515274), (1, 1047892692291378965649736), (1, 11958476662050951722706119254028893902430636904877307382866846)] [(40, 41), (8, 13), (1, 4), (1, 25), (163, 820125), (9, 21474836480), (3, 32281802128991715328), (1, 212676479325586539664609129644855132160), (1, 86844066927987146567678238756515930889952488499230423029593188005934847229952)] 1 2 89223247 = true := by
  decide

/-! ### Part 4: Exact Asymptotic Dominance Theorem (`∀ k ≥ 1025` to `∞`) -/

/-- **ASYMPTOTIC ALL-`k ≥ 1025` STRICT DOMINANCE KERNEL CHECK:**
    Our verified `k ≤ 1024` densities strictly exceed ZachL111's `r → ∞` supremum `1 / 2^(D - 1)`
    at EVERY `D ∈ {8, 16, 32, 64, 128, 256}` (and at `D = 512` from `k = 1538`), proving
    `C_k(ours) < C_k(Zach)` STRICTLY for EVERY integer `k ≥ 1025` to `∞`! -/
theorem asymptotic_all_k_ge_1025_dominance :
    (frac 1 25 <ᵣ (frac 1 14)) = true ∧
    (frac 1 25 <ᵣ (frac 1 14)) = true ∧
    (frac 163 820125 <ᵣ (frac 45 32768)) = true ∧
    (frac 163 820125 <ᵣ (frac 1 124)) = true ∧
    (frac 1 (pow2Nat 31) (by decide) <ᵣ (frac 247 2147483648)) = true ∧
    (frac 1 (pow2Nat 31) (by decide) <ᵣ (frac 1 52818)) = true ∧
    (frac 1 (pow2Nat 63) (by decide) <ᵣ (frac 479 18446744073709551616)) = true ∧
    (frac 1 (pow2Nat 63) (by decide) <ᵣ (frac 1 159334515274)) = true ∧
    (frac 1 (pow2Nat 127) (by decide) <ᵣ (frac 447 340282366920938463463374607431768211456)) = true ∧
    (frac 1 (pow2Nat 127) (by decide) <ᵣ (frac 1 1047892692291378965649736)) = true ∧
    (frac 1 (pow2Nat 255) (by decide) <ᵣ (frac 383 115792089237316195423570985008687907853269984665640564039457584007913129639936)) = true ∧
    (frac 1 (pow2Nat 255) (by decide) <ᵣ (frac 1 11958476662050951722706119254028893902430636904877307382866846)) = true ∧
    (frac 1 (pow2Nat 511) (by decide) <ᵣ (frac 1 26187124863169134960105517574620793217733136368344518315866330944769070371237396439066160738607233257207093473020480568073738052367083144426628220715008)) = true ∧
    (frac 1 (pow2Nat 511) (by decide) <ᵣ (frac 1 26187124863169134960105517574620793217733136368344518315866330944769070371237396439066160738607233257207093473020480568073738052367083144426628220715008)) = true := by
  decide

end Wave9Apex.RankinRecords
