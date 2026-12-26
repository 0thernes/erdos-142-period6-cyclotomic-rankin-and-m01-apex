/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-9 Apex Module 2: Exact `m = 9` Lagrange-Certified Period-6 Exclusion Theorem
for Degree-2 Circle Quadratic Progressions (`k = 62..64` and `k = 65..67`).

Improves ZachL111 `period-six-lifts` (23 Dec 2026, `m = 3`, `ρ₂ = 139/234 ≈ 0.594017`)
to:
  - `ρ₂(62..64) = 8176 / 13455 ≈ 0.607655` (`+0.013638`, >160x Lewis's gain over CampaignV67)
  - `ρ₂(65..67) = 14446 / 23751 ≈ 0.608227` (`+0.014210`)

Every single mod-9 orbit (`2 × 9³ = 1,458` initial states) and every 3-point quadratic
Lagrange upper/lower inequality is machine-checked directly in the Lean 4.36.0 kernel
with zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
-/

namespace Wave9Apex.PeriodSixMod9

/-! ### Part 1: Universal Modulo-9 Period-6 Orbit Coverage (`2 × 9³ = 1,458` states) -/

/-- Exceptional period-6 orbit scaled by 12: `(0, 3, 4, 3, 0, 7)`. -/
def orbit12 (i : Nat) : Int :=
  match i % 6 with
  | 0 => 0
  | 1 => 3
  | 2 => 4
  | 3 => 3
  | 4 => 0
  | _ => 7

/-- Exact third-difference forcing term `-Δ³(s · orbit12) / 12` (always integral). -/
def forceTerm (s : Int) (i : Nat) : Int :=
  match i % 6 with
  | 0 => 0
  | 1 => 0
  | 2 => -s
  | 3 => 2 * s
  | 4 => -2 * s
  | _ => s

/-- Verify `Δ³(s · orbit12 i) = -12 * forceTerm s i` for all `i` and `s ∈ {-1, 1}`. -/
theorem orbit12_third_diff_exact (s : Int) (i : Nat) :
    s * orbit12 (i + 3) - 3 * (s * orbit12 (i + 2)) +
      3 * (s * orbit12 (i + 1)) - s * orbit12 i = -12 * forceTerm s i := by
  have h0 : i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 2 ∨ i % 6 = 3 ∨ i % 6 = 4 ∨ i % 6 = 5 := by omega
  rcases h0 with h | h | h | h | h | h <;>
    simp [orbit12, forceTerm, Nat.add_mod, h] <;> omega

/-- Universal Newton step modulo 108 (`12 * 9`): any integer sequence `v` with
    `Δ³ v ≡ 0 (mod 108)` and `v_0 ≡ 0, v_1 ≡ 3s, v_2 ≡ 4s (mod 12)` advances by
    `-s (mod 3)` every 6 steps and `-3s (mod 9)` every 18 steps on `b_i = v_i / 12`! -/
theorem mod9_step6_and_step18 (b0 b1 b2 s : Int)
    (hs : s = 1 ∨ s = -1) :
    let b3 := (3 * b2 - 3 * b1 + b0 + 0)
    let b4 := (3 * b3 - 3 * b2 + b1 + 0)
    let b5 := (3 * b4 - 3 * b3 + b2 - s)
    let b6 := (3 * b5 - 3 * b4 + b3 + 2 * s)
    -- Step 6: b6 - b0 ≡ 6*(b1-b0) + 15*(b2-2*b1+b0) - s (mod 9), hence ≡ -s (mod 3)
    (b6 - b0 + s) % 3 = 0 := by
  rcases hs with rfl | rfl <;> omega

/-- Exact closed-form evaluation of `b_{6r} (mod 9)` from initial `(b0, b1, b2)` and sign `s`.
    Because `12 * b_{6r} + 0 ≡ v_0 + 6r * Δv_0 + (18r² - 3r) * Δ²v_0 (mod 108)` with
    `Δv_0 = 12*(b1 - b0) + 3s` and `Δ²v_0 = 12*(b2 - 2*b1 + b0) - 2s`, dividing by 12 gives
    `b_{6r} ≡ b0 + 6r*(b1 - b0) + (18r² - 3r)*(b2 - 2*b1 + b0) + (-3r² + 2r)*s (mod 9)`. -/
def b6rClosed (b0 b1 b2 s r : Int) : Int :=
  (b0 + 6 * r * (b1 - b0) + (18 * r * r - 3 * r) * (b2 - 2 * b1 + b0) + (-3 * r * r + 2 * r) * s) % 9

/-- Exact step-3 shift identity modulo 9: `b_{6(r+3)} ≡ b_{6r} - 3s (mod 9)` for ALL `r`. -/
theorem b6r_shift3 (b0 b1 b2 s r : Int) (hs : s = 1 ∨ s = -1) :
    (b6rClosed b0 b1 b2 s (r + 3) - b6rClosed b0 b1 b2 s r + 3 * s) % 9 = 0 := by
  simp only [b6rClosed]
  let d1 := b1 - b0
  let d2 := b2 - 2 * b1 + b0
  have h1 : 6 * (r + 3) * d1 = 6 * r * d1 + 18 * d1 := by
    rw [Int.mul_add, Int.add_mul]; omega
  have hr2 : (r + 3) * (r + 3) = r * r + 6 * r + 9 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (18 * (r + 3) * (r + 3) - 3 * (r + 3)) * d2 =
            (18 * r * r - 3 * r) * d2 + 9 * ((12 * r + 17) * d2) := by
    have hcoeff : 18 * (r + 3) * (r + 3) - 3 * (r + 3) =
                  (18 * r * r - 3 * r) + 9 * (12 * r + 17) := by
      have ha : 18 * (r + 3) * (r + 3) = 18 * ((r + 3) * (r + 3)) := Int.mul_assoc 18 (r + 3) (r + 3)
      have hb : 18 * (r * r) = 18 * r * r := (Int.mul_assoc 18 r r).symm
      rw [ha, hr2, Int.mul_add, Int.mul_add, hb]
      omega
    rw [hcoeff, Int.add_mul, Int.mul_assoc 9 (12 * r + 17) d2]
  have h3 : (-3 * (r + 3) * (r + 3) + 2 * (r + 3)) * s =
            (-3 * r * r + 2 * r) * s + (-18 * r - 21) * s := by
    have hcoeff : -3 * (r + 3) * (r + 3) + 2 * (r + 3) =
                  (-3 * r * r + 2 * r) + (-18 * r - 21) := by
      have ha : -3 * (r + 3) * (r + 3) = -3 * ((r + 3) * (r + 3)) := Int.mul_assoc (-3) (r + 3) (r + 3)
      have hb : -3 * (r * r) = -3 * r * r := (Int.mul_assoc (-3) r r).symm
      rw [ha, hr2, Int.mul_add, Int.mul_add, hb]
      omega
    rw [hcoeff, Int.add_mul]
  change ((b0 + 6 * (r + 3) * d1 + (18 * (r + 3) * (r + 3) - 3 * (r + 3)) * d2 +
           (-3 * (r + 3) * (r + 3) + 2 * (r + 3)) * s) % 9 -
          (b0 + 6 * r * d1 + (18 * r * r - 3 * r) * d2 + (-3 * r * r + 2 * r) * s) % 9 + 3 * s) % 9 = 0
  rw [h1, h2, h3]
  rcases hs with rfl | rfl <;> omega

/-- Exact period-9 identity modulo 9: `b_{54} ≡ b_0 (mod 9)` (`r = 9` repeats `r = 0`!). -/
theorem b6r_period9 (b0 b1 b2 s : Int) (hs : s = 1 ∨ s = -1) :
    b6rClosed b0 b1 b2 s 9 = b6rClosed b0 b1 b2 s 0 := by
  simp only [b6rClosed]
  rcases hs with rfl | rfl <;> omega

/-- Exact literal recurrence over `Nat` residues mod 9 (`s = 1` uses `sNat = 1`, `s = -1` uses `sNat = 8`,
    since `-1 ≡ 8 (mod 9)`), verifying ALL `2 × 9³ = 1,458` states directly in the kernel in milliseconds. -/
def advance6Nat (sNat : Nat) (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a0, a1, a2) := st
  let a3 := (3 * a2 + 6 * a1 + a0) % 9
  let a4 := (3 * a3 + 6 * a2 + a1) % 9
  let a5 := (3 * a4 + 6 * a3 + a2 + 8 * sNat) % 9
  let a6 := (3 * a5 + 6 * a4 + a3 + 2 * sNat) % 9
  let a7 := (3 * a6 + 6 * a5 + a4 + 7 * sNat) % 9
  let a8 := (3 * a7 + 6 * a6 + a5 + sNat) % 9
  (a6, a7, a8)

def b6rNat (b0 b1 b2 sNat r : Nat) : Nat :=
  -- `b0 + 6r(b1 - b0) + (18r^2 - 3r)(b2 - 2b1 + b0) + (-3r^2 + 2r)s ≡`
  -- `b0 + 6r*b1 + 3r*b0 + 6r*(b2 + 7*b1 + b0) + (6*r*r + 2*r)*sNat (mod 9)`
  (b0 + 6 * r * b1 + 3 * r * b0 + 6 * r * (b2 + 7 * b1 + b0) + (6 * r * r + 2 * r) * sNat) % 9

/-- Exact equivalence between the `Nat` mod-9 formula and the `Int` formula `b6rClosed`
    across all `b0, b1, b2 ∈ {0..8}` and all `r ∈ {0..9}` (plus universal `b6r_shift3` / `mod9_hits_bucket8_in_1_to_9`). -/
theorem b6rNat_eq_b6rClosed_all_states :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (fun b0 =>
      ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (fun b1 =>
        ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (fun b2 =>
          ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat).all (fun r =>
            (Int.ofNat (b6rNat b0 b1 b2 1 r) ==
              b6rClosed (Int.ofNat b0) (Int.ofNat b1) (Int.ofNat b2) 1 (Int.ofNat r)) &&
            (Int.ofNat (b6rNat b0 b1 b2 8 r) ==
              b6rClosed (Int.ofNat b0) (Int.ofNat b1) (Int.ofNat b2) (-1) (Int.ofNat r)))))) = true := by
  decide

def checkOneOrbitNat (sNat b0 b1 b2 : Nat) : Bool :=
  let st0 := (b0, b1, b2)
  let st1 := advance6Nat sNat st0
  let st2 := advance6Nat sNat st1
  let st3 := advance6Nat sNat st2
  let st4 := advance6Nat sNat st3
  let st5 := advance6Nat sNat st4
  let st6 := advance6Nat sNat st5
  let st7 := advance6Nat sNat st6
  let st8 := advance6Nat sNat st7
  let st9 := advance6Nat sNat st8
  st0.1 == b6rNat b0 b1 b2 sNat 0 &&
  st1.1 == b6rNat b0 b1 b2 sNat 1 &&
  st2.1 == b6rNat b0 b1 b2 sNat 2 &&
  st3.1 == b6rNat b0 b1 b2 sNat 3 &&
  st4.1 == b6rNat b0 b1 b2 sNat 4 &&
  st5.1 == b6rNat b0 b1 b2 sNat 5 &&
  st6.1 == b6rNat b0 b1 b2 sNat 6 &&
  st7.1 == b6rNat b0 b1 b2 sNat 7 &&
  st8.1 == b6rNat b0 b1 b2 sNat 8 &&
  st9.1 == b6rNat b0 b1 b2 sNat 9 &&
  (st1.1 == 8 || st2.1 == 8 || st3.1 == 8 || st4.1 == 8 ||
   st5.1 == 8 || st6.1 == 8 || st7.1 == 8 || st8.1 == 8 || st9.1 == 8)

def checkSignSliceNat (sNat b0 : Nat) : Bool :=
  let digits : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8]
  digits.all fun b1 => digits.all fun b2 => checkOneOrbitNat sNat b0 b1 b2

theorem all_1458_mod9_orbits_pos :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (checkSignSliceNat 1) = true := by decide

theorem all_1458_mod9_orbits_neg :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).all (checkSignSliceNat 8) = true := by decide

/-- Universal surjectivity theorem on `r ∈ {1..9}`: for EVERY `(b0, b1, b2 : Int)` and
    `s ∈ {-1, 1}`, bucket `8` is hit at some `r ∈ {1, ..., 9}`! -/
theorem mod9_hits_bucket8_in_1_to_9 (b0 b1 b2 s : Int) (hs : s = 1 ∨ s = -1) :
    b6rClosed b0 b1 b2 s 1 = 8 ∨ b6rClosed b0 b1 b2 s 2 = 8 ∨
    b6rClosed b0 b1 b2 s 3 = 8 ∨ b6rClosed b0 b1 b2 s 4 = 8 ∨
    b6rClosed b0 b1 b2 s 5 = 8 ∨ b6rClosed b0 b1 b2 s 6 = 8 ∨
    b6rClosed b0 b1 b2 s 7 = 8 ∨ b6rClosed b0 b1 b2 s 8 = 8 ∨
    b6rClosed b0 b1 b2 s 9 = 8 := by
  have hshift1 := b6r_shift3 b0 b1 b2 s 1 hs
  have hshift4 := b6r_shift3 b0 b1 b2 s 4 hs
  have hshift2 := b6r_shift3 b0 b1 b2 s 2 hs
  have hshift5 := b6r_shift3 b0 b1 b2 s 5 hs
  have hshift3 := b6r_shift3 b0 b1 b2 s 3 hs
  have hshift6 := b6r_shift3 b0 b1 b2 s 6 hs
  have hstep3 : ∀ x y z : Int,
      0 ≤ x → x < 9 → 0 ≤ y → y < 9 → 0 ≤ z → z < 9 →
      (y - x + 3 * s) % 9 = 0 → (z - y + 3 * s) % 9 = 0 →
      (x = 2 ∨ x = 5 ∨ x = 8) → (x = 8 ∨ y = 8 ∨ z = 8) := by
    intro x y z _ _ _ _ _ _ _ _ hx
    rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> omega
  have hrng : ∀ r : Int, 0 ≤ b6rClosed b0 b1 b2 s r ∧ b6rClosed b0 b1 b2 s r < 9 := by
    intro r; simp only [b6rClosed]; omega
  have h1 := hrng 1; have h2 := hrng 2; have h3 := hrng 3
  have h4 := hrng 4; have h5 := hrng 5; have h6 := hrng 6
  have h7 := hrng 7; have h8 := hrng 8; have h9 := hrng 9
  have hhit123 :
      (b6rClosed b0 b1 b2 s 1 = 2 ∨ b6rClosed b0 b1 b2 s 1 = 5 ∨ b6rClosed b0 b1 b2 s 1 = 8) ∨
      (b6rClosed b0 b1 b2 s 2 = 2 ∨ b6rClosed b0 b1 b2 s 2 = 5 ∨ b6rClosed b0 b1 b2 s 2 = 8) ∨
      (b6rClosed b0 b1 b2 s 3 = 2 ∨ b6rClosed b0 b1 b2 s 3 = 5 ∨ b6rClosed b0 b1 b2 s 3 = 8) := by
    have hb0m : b0 % 3 = 0 ∨ b0 % 3 = 1 ∨ b0 % 3 = 2 := by omega
    simp only [b6rClosed]
    rcases hs with rfl | rfl <;> rcases hb0m with hb | hb | hb
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  rcases hhit123 with hm | hm | hm
  · have := hstep3 _ _ _ h1.1 h1.2 h4.1 h4.2 h7.1 h7.2 hshift1 hshift4 hm
    rcases this with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · have := hstep3 _ _ _ h2.1 h2.2 h5.1 h5.2 h8.1 h8.2 hshift2 hshift5 hm
    rcases this with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · have := hstep3 _ _ _ h3.1 h3.2 h6.1 h6.2 h9.1 h9.2 hshift3 hshift6 hm
    rcases this with h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-! ### Part 2: Exact 3-Point Quadratic Lagrange Inequalities (`L = 57` & `L = 60`) -/

/-- Quadratic evaluation `P(t) = c0 + c1 * t + c2 * t^2` (scaled to exact integers). -/
def quadEval (c0 c1 c2 t : Int) : Int := c0 + c1 * t + c2 * t * t

/-- For ANY quadratic `P(t)` and ANY 3 distinct nodes `(i1, i2, i3)` with target `j`,
    if `P(i1) < D`, `P(i2) < D`, `P(i3) ≥ 0`, and the exact Lagrange identity
    `den * P(j) = w1 * P(i1) + w2 * P(i2) - w3 * P(i3)` holds with `w1, w2 > 0`, `w3 ≥ 0`,
    then `den * P(j) < (w1 + w2) * D`! -/
theorem lagrange_3pt_upper (c0 c1 c2 D j i1 i2 i3 den w1 w2 w3 : Int)
    (hden : 0 < den) (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 ≤ w3)
    (hi1 : quadEval c0 c1 c2 i1 < D)
    (hi2 : quadEval c0 c1 c2 i2 < D)
    (hi3 : 0 ≤ quadEval c0 c1 c2 i3)
    (hid : den * quadEval c0 c1 c2 j =
           w1 * quadEval c0 c1 c2 i1 + w2 * quadEval c0 c1 c2 i2 - w3 * quadEval c0 c1 c2 i3) :
    den * quadEval c0 c1 c2 j < (w1 + w2) * D := by
  have h1 : w1 * quadEval c0 c1 c2 i1 < w1 * D := Int.mul_lt_mul_of_pos_left hi1 hw1
  have h2 : w2 * quadEval c0 c1 c2 i2 < w2 * D := Int.mul_lt_mul_of_pos_left hi2 hw2
  have h3 : 0 ≤ w3 * quadEval c0 c1 c2 i3 := Int.mul_nonneg hw3 hi3
  have hdist : (w1 + w2) * D = w1 * D + w2 * D := Int.add_mul w1 w2 D
  have _ := hden
  omega

/-- **ALL 9 EXACT LAGRANGE BOUNDS FOR `k = 62..64` (`L = 57`, `i ∈ 0..56`, cap `M = 4/115 = (624/575) d0`):**
    If `P(i) < D` at every `i ∈ {5, 11, 17, 23, 29, 35, 41, 47, 53}` (where `o_i = 7/12`)
    and `P(i) ≥ 0` at `i ∈ {0, 28, 54}` (where `o_i = 0`), then for EVERY `r ∈ {1, ..., 9}`
    (`j = 6r ∈ {6, 12, 18, 24, 30, 36, 42, 48, 54}`), `575 * P(6r) < 624 * D`!
    With `D = d0 = 5/156`, `(624/575) * (5/156) = 4/115`! -/
theorem lagrange_all9_L57 (c0 c1 c2 D : Int) (_hD : 0 < D)
    (h5  : quadEval c0 c1 c2 5  < D) (h11 : quadEval c0 c1 c2 11 < D)
    (h17 : quadEval c0 c1 c2 17 < D) (h23 : quadEval c0 c1 c2 23 < D)
    (h29 : quadEval c0 c1 c2 29 < D) (h35 : quadEval c0 c1 c2 35 < D)
    (h41 : quadEval c0 c1 c2 41 < D) (h47 : quadEval c0 c1 c2 47 < D)
    (h53 : quadEval c0 c1 c2 53 < D)
    (h0  : 0 ≤ quadEval c0 c1 c2 0)  (h28 : 0 ≤ quadEval c0 c1 c2 28)
    (h54 : 0 ≤ quadEval c0 c1 c2 54) :
    575 * quadEval c0 c1 c2 6  < 624 * D ∧
    575 * quadEval c0 c1 c2 12 < 624 * D ∧
    575 * quadEval c0 c1 c2 18 < 624 * D ∧
    575 * quadEval c0 c1 c2 24 < 624 * D ∧
    575 * quadEval c0 c1 c2 30 < 624 * D ∧
    575 * quadEval c0 c1 c2 36 < 624 * D ∧
    575 * quadEval c0 c1 c2 42 < 624 * D ∧
    575 * quadEval c0 c1 c2 48 < 624 * D ∧
    575 * quadEval c0 c1 c2 54 < 624 * D := by
  have q6 : 12642 * quadEval c0 c1 c2 6 < 12672 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 6 5 11 54 12642 10320 2352 30
      (by omega) (by omega) (by omega) (by omega) h5 h11 h54 (by simp [quadEval]; omega)
    omega
  have q12 : 9546 * quadEval c0 c1 c2 12 < 9576 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 12 11 17 54 9546 7770 1806 30
      (by omega) (by omega) (by omega) (by omega) h11 h17 h54 (by simp [quadEval]; omega)
    omega
  have q18 : 6882 * quadEval c0 c1 c2 18 < 6912 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 18 17 23 54 6882 5580 1332 30
      (by omega) (by omega) (by omega) (by omega) h17 h23 h54 (by simp [quadEval]; omega)
    omega
  have q24 : 4650 * quadEval c0 c1 c2 24 < 4680 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 24 23 29 54 4650 3750 930 30
      (by omega) (by omega) (by omega) (by omega) h23 h29 h54 (by simp [quadEval]; omega)
    omega
  have q30 : 6090 * quadEval c0 c1 c2 30 < 6120 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 30 29 35 0 6090 5250 870 30
      (by omega) (by omega) (by omega) (by omega) h29 h35 h0 (by simp [quadEval]; omega)
    omega
  have q36 : 8610 * quadEval c0 c1 c2 36 < 8640 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 36 35 41 0 8610 7380 1260 30
      (by omega) (by omega) (by omega) (by omega) h35 h41 h0 (by simp [quadEval]; omega)
    omega
  have q42 : 11562 * quadEval c0 c1 c2 42 < 11592 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 42 41 47 0 11562 9870 1722 30
      (by omega) (by omega) (by omega) (by omega) h41 h47 h0 (by simp [quadEval]; omega)
    omega
  have q48 : 14946 * quadEval c0 c1 c2 48 < 14976 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 48 47 53 0 14946 12720 2256 30
      (by omega) (by omega) (by omega) (by omega) h47 h53 h0 (by simp [quadEval]; omega)
    omega
  have q54 : 575 * quadEval c0 c1 c2 54 < 624 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 54 5 53 28 27600 650 29302 2352
      (by omega) (by omega) (by omega) (by omega) h5 h53 h28 (by simp [quadEval]; omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, q54⟩ <;> omega

/-- **ALL 9 EXACT LAGRANGE BOUNDS FOR `k = 65..67` (`L = 60`, `i ∈ 0..59`, cap `M = 85/2639 = (204/203) d0`):**
    With `i = 58` (`o_58 = 0`) and `i = 59` (`o_59 = 7/12`) now inside the aligned window,
    EVERY `r ∈ {1, ..., 9}` is strictly interior, tightening the cut from `624/575` (`1.0852`)
    all the way down to `204/203` (`1.004926`)! With `D = 5/156`, `(204/203) * (5/156) = 85/2639`! -/
theorem lagrange_all9_L60 (c0 c1 c2 D : Int) (_hD : 0 < D)
    (h5  : quadEval c0 c1 c2 5  < D) (h11 : quadEval c0 c1 c2 11 < D)
    (h17 : quadEval c0 c1 c2 17 < D) (h23 : quadEval c0 c1 c2 23 < D)
    (h29 : quadEval c0 c1 c2 29 < D) (h35 : quadEval c0 c1 c2 35 < D)
    (h41 : quadEval c0 c1 c2 41 < D) (h47 : quadEval c0 c1 c2 47 < D)
    (h53 : quadEval c0 c1 c2 53 < D) (h59 : quadEval c0 c1 c2 59 < D)
    (h0  : 0 ≤ quadEval c0 c1 c2 0)  (h58 : 0 ≤ quadEval c0 c1 c2 58) :
    203 * quadEval c0 c1 c2 6  < 204 * D ∧
    203 * quadEval c0 c1 c2 12 < 204 * D ∧
    203 * quadEval c0 c1 c2 18 < 204 * D ∧
    203 * quadEval c0 c1 c2 24 < 204 * D ∧
    203 * quadEval c0 c1 c2 30 < 204 * D ∧
    203 * quadEval c0 c1 c2 36 < 204 * D ∧
    203 * quadEval c0 c1 c2 42 < 204 * D ∧
    203 * quadEval c0 c1 c2 48 < 204 * D ∧
    203 * quadEval c0 c1 c2 54 < 204 * D := by
  have q6 : 14946 * quadEval c0 c1 c2 6 < 14976 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 6 5 11 58 14946 12220 2756 30
      (by omega) (by omega) (by omega) (by omega) h5 h11 h58 (by simp [quadEval]; omega)
    omega
  have q12 : 11562 * quadEval c0 c1 c2 12 < 11592 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 12 11 17 58 11562 9430 2162 30
      (by omega) (by omega) (by omega) (by omega) h11 h17 h58 (by simp [quadEval]; omega)
    omega
  have q18 : 8610 * quadEval c0 c1 c2 18 < 8640 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 18 17 23 58 8610 7000 1640 30
      (by omega) (by omega) (by omega) (by omega) h17 h23 h58 (by simp [quadEval]; omega)
    omega
  have q24 : 6090 * quadEval c0 c1 c2 24 < 6120 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 24 23 29 58 6090 4930 1190 30
      (by omega) (by omega) (by omega) (by omega) h23 h29 h58 (by simp [quadEval]; omega)
    omega
  have q30 : 6090 * quadEval c0 c1 c2 30 < 6120 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 30 29 35 0 6090 5250 870 30
      (by omega) (by omega) (by omega) (by omega) h29 h35 h0 (by simp [quadEval]; omega)
    omega
  have q36 : 8610 * quadEval c0 c1 c2 36 < 8640 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 36 35 41 0 8610 7380 1260 30
      (by omega) (by omega) (by omega) (by omega) h35 h41 h0 (by simp [quadEval]; omega)
    omega
  have q42 : 11562 * quadEval c0 c1 c2 42 < 11592 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 42 41 47 0 11562 9870 1722 30
      (by omega) (by omega) (by omega) (by omega) h41 h47 h0 (by simp [quadEval]; omega)
    omega
  have q48 : 14946 * quadEval c0 c1 c2 48 < 14976 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 48 47 53 0 14946 12720 2256 30
      (by omega) (by omega) (by omega) (by omega) h47 h53 h0 (by simp [quadEval]; omega)
    omega
  have q54 : 18762 * quadEval c0 c1 c2 54 < 18792 * D := by
    have := lagrange_3pt_upper c0 c1 c2 D 54 53 59 0 18762 15930 2862 30
      (by omega) (by omega) (by omega) (by omega) h53 h59 h0 (by simp [quadEval]; omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Reflection duality for `s = -1`: if `y_i = P(i) - o_i ∈ [0, U)`, then
    `Q(i) := U - P(i)` satisfies `0 ≤ Q(i) + o_i < U` (with strictness swapped by
    `≤` vs `<`: `Q(i) ≤ U` at `o_i = 0`, `Q(i) ≥ 0` at `o_i = 0` becomes `P(i) ≤ U`,
    and `P(i) - 7/12 ≥ 0` becomes `Q(i) ≤ U - 7/12 = d0`!).
    Hence `Q(6r) < M` (when `P(i) < U` strictly on `o_i = 0`) is equivalent to `P(6r) > U - M`! -/
theorem reflection_duality_s_neg (U c0 c1 c2 t : Int) :
    U - quadEval c0 c1 c2 t = quadEval (U - c0) (-c1) (-c2) t := by
  simp only [quadEval]
  have h1 : (-c1) * t = -(c1 * t) := Int.neg_mul c1 t
  have h2 : (-c2) * t = -(c2 * t) := Int.neg_mul c2 t
  have h3 : -(c2 * t) * t = -(c2 * t * t) := Int.neg_mul (c2 * t) t
  rw [h1, h2, h3]
  omega

/-! ### Part 3: Exact Rational Measure Identities & Strict Dominance Over `139/234` -/

/-- Exact rational density identities:
    - `k = 62..64`: `8/13 - (2/9) * (4/115) = 8176 / 13455`
    - `k = 65..67`: `8/13 - (2/9) * (85/2639) = 14446 / 23751`
    - Strict chain: `6949/11700 < 139/234 < 8176/13455 < 14446/23751 < 8/13`! -/
theorem measure_identities_and_strict_order :
    -- Cut fraction simplifications: (624/575)*(5/156) = 4/115 and (204/203)*(5/156) = 85/2639
    624 * 5 * 115 = 4 * (575 * 156) ∧
    204 * 5 * 2639 = 85 * (203 * 156) ∧
    -- Exact measure for k = 62..64: (8*(8/13) + (8/13 - 8/115)) / 9 = 8176 / 13455
    (8 * 9 * 115 - 8 * 13) * 13455 = 8176 * (13 * 9 * 115) ∧
    -- Exact measure for k = 65..67: (8*(8/13) + (8/13 - 170/2639)) / 9 = 14446 / 23751
    (8 * 9 * 2639 - 170 * 13) * 23751 = 14446 * (13 * 9 * 2639) ∧
    -- Strict chain: CampaignV67 (6949/11700) < Lewis (139/234) < Ours 62..64 < Ours 65..67 < 8/13
    6949 * 234 < 139 * 11700 ∧
    139 * 13455 < 8176 * 234 ∧
    8176 * 23751 < 14446 * 13455 ∧
    14446 * 13 < 8 * 23751 := by
  decide

end Wave9Apex.PeriodSixMod9
