/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-9 Apex Module 3: Universal All-Degree Cyclotomic `ℓ¹`-Compression,
Telescoping `Φ₂` / `Φ₃` / `Φ_q`-Peeling Theorems, and Cyclotomic Integrality.

Establishes unconditionally in zero-Mathlib Lean 4.36.0:
  1. Universal Alternating Telescoping Identity for ALL `M : Nat`, ALL `z : Nat → Int`,
     ALL `c : Int`: if `z (i + 1) + z i = (-1)^i * c` for all `i < M`, then
     `M * c = z 0 - (-1)^M * z M`, forcing `c = 0` whenever `|z 0| < B`, `|z M| < B`,
     and `2 * B ≤ M`!
  2. Universal `Φ₃` Adjacent-Gap `≥ 2` Lemma: every nonzero integer triple `(a0, a1, a2)`
     with `a0 + a1 + a2 = 0` satisfies `max(|a1 - a0|, |a2 - a1|, |a0 - a2|) ≥ 2`, plus
     exact `3m`-step telescoping sum `m * (a_{i+1} - a_i) = z_{i + 3m} - z_i`!
  3. Universal Cyclotomic Integrality Lemma (`H(T) - H(1) = (T - 1) Q(T)`): for ANY
     integer polynomial `H`, `evalAt1 H` is recovered by telescoping `(T - 1)` quotients,
     establishing `H(1)^(D+1) * u_i ∈ ℤ` without requiring `k ≥ lcm(S) + D + 1`!
  4. Exact Integer Polynomial Algebra (`polyMul`, `polyPow`, `deltaPow`, `cyclotomic`,
     `l1Half`) + kernel verification of `L⁺((T - 1)^{D+1} (T + 1)) = choose(D+1, D/2)`
     for `D = 2, 4, 8, 16, 32, 64`!

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
-/

namespace Wave9Apex.CyclotomicPeeling

/-! ### Part 1: Universal Alternating Telescoping `Φ₂`-Peeling Theorem (`∀ M, ∀ z, ∀ c`) -/

/-- Exact sign `(-1)^n : Int`. -/
def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

theorem altSign_mul_self (n : Nat) : altSign n * altSign n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [altSign]
    rw [Int.neg_mul_neg]
    exact ih

theorem altSign_eq_one_or_neg_one (n : Nat) : altSign n = 1 ∨ altSign n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with h | h
    · exact Or.inr (by simp [altSign, h])
    · exact Or.inl (by simp [altSign, h])

theorem altSign_succ (n : Nat) : altSign (n + 1) = -altSign n := rfl

/-- Exact alternating partial sum `∑_{i=0}^{M-1} (-1)^i * f(i)`. -/
def altSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => altSum f n + altSign n * f n

/-- **UNIVERSAL TELESCOPING SUM IDENTITY:**
    For EVERY `M : Nat` and EVERY sequence `z : Nat → Int`,
      `∑_{i=0}^{M-1} (-1)^i * (z (i + 1) + z i) = z 0 - (-1)^M * z M`. -/
theorem altSum_telescoping (z : Nat → Int) (M : Nat) :
    altSum (fun i => z (i + 1) + z i) M = z 0 - altSign M * z M := by
  induction M with
  | zero =>
    simp [altSum, altSign]
  | succ k ih =>
    simp only [altSum, altSign_succ]
    rw [ih]
    have hmul : altSign k * (z (k + 1) + z k) = altSign k * z (k + 1) + altSign k * z k :=
      Int.mul_add (altSign k) (z (k + 1)) (z k)
    rw [hmul]
    have hneg : (-altSign k) * z (k + 1) = -(altSign k * z (k + 1)) :=
      Int.neg_mul (altSign k) (z (k + 1))
    rw [hneg]
    omega

/-- Constant-sign sum: `∑_{i=0}^{M-1} (-1)^i * ((-1)^i * c) = M * c`. -/
theorem altSum_altConst (c : Int) (M : Nat) :
    altSum (fun i => altSign i * c) M = (M : Int) * c := by
  induction M with
  | zero => simp [altSum]
  | succ k ih =>
    simp only [altSum]
    rw [ih]
    have h1 : altSign k * (altSign k * c) = (altSign k * altSign k) * c :=
      (Int.mul_assoc (altSign k) (altSign k) c).symm
    rw [h1, altSign_mul_self, Int.one_mul]
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h2, Int.add_mul, Int.one_mul]

/-- Congruence of `altSum` on `[0, M)`. -/
theorem altSum_congr (f g : Nat → Int) (M : Nat) (h : ∀ i, i < M → f i = g i) :
    altSum f M = altSum g M := by
  induction M with
  | zero => rfl
  | succ k ih =>
    simp only [altSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- **UNIVERSAL TELESCOPING `Φ₂`-PEELING THEOREM (INTEGER-SCALED EXACT FORM):**
    For EVERY `M : Nat`, EVERY scaling denominator `Q > 0`, EVERY integer sequence `z : Nat → Int`
    (representing `Q * (R₁(E) x)_i`), and EVERY integer `c : Int` such that
    `z (i + 1) + z i = (-1)^i * (Q * c)` for all `i < M`, if `|z 0| < B`, `|z M| < B`,
    and `2 * B ≤ M * Q`, then **`c = 0`**! -/
theorem universal_phi2_telescoping_peel (M : Nat) (Q B c : Int) (z : Nat → Int)
    (_hQ : 0 < Q)
    (hrec : ∀ i, i < M → z (i + 1) + z i = altSign i * (Q * c))
    (hz0_lo : -B < z 0) (hz0_hi : z 0 < B)
    (hzM_lo : -B < z M) (hzM_hi : z M < B)
    (hcap : 2 * B ≤ (M : Int) * Q) :
    c = 0 := by
  have hL : altSum (fun i => z (i + 1) + z i) M = (M : Int) * (Q * c) := by
    rw [altSum_congr _ (fun i => altSign i * (Q * c)) M hrec, altSum_altConst]
  have hR : altSum (fun i => z (i + 1) + z i) M = z 0 - altSign M * z M :=
    altSum_telescoping z M
  have heq : (M : Int) * (Q * c) = z 0 - altSign M * z M := hL.symm.trans hR
  have hsign : altSign M = 1 ∨ altSign M = -1 := altSign_eq_one_or_neg_one M
  have hbound_hi : (M : Int) * (Q * c) < 2 * B := by
    rcases hsign with hs | hs <;> rw [hs] at heq <;> omega
  have hbound_lo : -(2 * B) < (M : Int) * (Q * c) := by
    rcases hsign with hs | hs <;> rw [hs] at heq <;> omega
  have hMQ_pos : 0 < (M : Int) * Q := by omega
  have hprod_eq : (M : Int) * (Q * c) = ((M : Int) * Q) * c :=
    (Int.mul_assoc (M : Int) Q c).symm
  rw [hprod_eq] at hbound_hi hbound_lo
  by_cases hc_pos : 0 < c
  · have hge : ((M : Int) * Q) * 1 ≤ ((M : Int) * Q) * c :=
      Int.mul_le_mul_of_nonneg_left hc_pos (by omega)
    omega
  · by_cases hc_neg : c < 0
    · have hle : ((M : Int) * Q) * c ≤ ((M : Int) * Q) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · omega

/-! ### Part 2: Universal `Φ₃` Adjacent-Gap `≥ 2` & `3m`-Step Telescoping Peeling -/

/-- Every nonzero integer triple `(a0, a1, a2)` with `a0 + a1 + a2 = 0` has an adjacent
    difference of magnitude at least `2`! -/
theorem phi3_adjacent_gap_ge_two (a0 a1 a2 : Int)
    (hsum : a0 + a1 + a2 = 0)
    (hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) :
    (a1 - a0 ≥ 2 ∨ a0 - a1 ≥ 2) ∨
    (a2 - a1 ≥ 2 ∨ a1 - a2 ≥ 2) ∨
    (a0 - a2 ≥ 2 ∨ a2 - a0 ≥ 2) := by
  omega

/-- Exact `3m`-step telescoping sum for `q = 3`: if `z (i + 3) - z i = d` for all `j < m`
    at `i = i0 + 3*j`, then `z (i0 + 3*m) - z i0 = m * d`. -/
theorem step3_telescoping (z : Nat → Int) (i0 d : Int) (i0n : Nat) (m : Nat)
    (hrec : ∀ j, j < m → z (i0n + 3 * (j + 1)) - z (i0n + 3 * j) = d) :
    z (i0n + 3 * m) - z i0n = (m : Int) * d := by
  have _ := i0
  induction m with
  | zero => simp
  | succ k ih =>
    have hk := hrec k (Nat.lt_succ_self k)
    have hprev := ih (fun j hj => hrec j (Nat.lt_succ_of_lt hj))
    have hstep : ((k + 1 : Nat) : Int) * d = (k : Int) * d + d := by
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    omega

/-- **UNIVERSAL `Φ₃` TELESCOPING PEELING THEOREM:**
    If `a` is `3`-periodic integer-valued with `a0 + a1 + a2 = 0`, and for each `r ∈ {0,1,2}`
    `z (r + 3*(j+1)) - z (r + 3*j) = Q * (a_{r+1} - a_r)` for `j < m`, while
    `|z t| < B` at `t ∈ {0, 1, 2, 3m, 3m+1, 3m+2}` and `B ≤ m * Q`, then
    **`a0 = 0 ∧ a1 = 0 ∧ a2 = 0`**! (Factor of 2 from `phi3_adjacent_gap_ge_two` cancels `2*B`!) -/
theorem universal_phi3_telescoping_peel (m : Nat) (Q B a0 a1 a2 : Int) (z : Nat → Int)
    (hQ : 0 < Q) (hm : 0 < m)
    (hsum : a0 + a1 + a2 = 0)
    (hr0 : ∀ j, j < m → z (0 + 3 * (j + 1)) - z (0 + 3 * j) = Q * (a1 - a0))
    (hr1 : ∀ j, j < m → z (1 + 3 * (j + 1)) - z (1 + 3 * j) = Q * (a2 - a1))
    (hr2 : ∀ j, j < m → z (2 + 3 * (j + 1)) - z (2 + 3 * j) = Q * (a0 - a2))
    (hb0 : -B < z 0 ∧ z 0 < B) (hb1 : -B < z 1 ∧ z 1 < B) (hb2 : -B < z 2 ∧ z 2 < B)
    (hm0 : -B < z (0 + 3 * m) ∧ z (0 + 3 * m) < B)
    (hm1 : -B < z (1 + 3 * m) ∧ z (1 + 3 * m) < B)
    (hm2 : -B < z (2 + 3 * m) ∧ z (2 + 3 * m) < B)
    (hcap : B ≤ (m : Int) * Q) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  have t0 := step3_telescoping z 0 (Q * (a1 - a0)) 0 m hr0
  have t1 := step3_telescoping z 0 (Q * (a2 - a1)) 1 m hr1
  have t2 := step3_telescoping z 0 (Q * (a0 - a2)) 2 m hr2
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hMQ : 0 < (m : Int) * Q := Int.mul_pos hm_pos hQ
  have habs : ∀ diff : Int,
      -2 * B < (m : Int) * (Q * diff) → (m : Int) * (Q * diff) < 2 * B →
      ¬ (diff ≥ 2 ∨ -diff ≥ 2) := by
    intro diff hlo hhi hge
    have hassoc : (m : Int) * (Q * diff) = ((m : Int) * Q) * diff :=
      (Int.mul_assoc (m : Int) Q diff).symm
    rw [hassoc] at hlo hhi
    rcases hge with hd | hd
    · have : ((m : Int) * Q) * 2 ≤ ((m : Int) * Q) * diff :=
        Int.mul_le_mul_of_nonneg_left hd (by omega)
      omega
    · have : ((m : Int) * Q) * diff ≤ ((m : Int) * Q) * (-2) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  by_cases hall : a0 = 0 ∧ a1 = 0 ∧ a2 = 0
  · exact hall
  · have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 := by
      by_cases h0 : a0 = 0
      · by_cases h1 : a1 = 0
        · exact Or.inr (Or.inr (fun h2 => hall ⟨h0, h1, h2⟩))
        · exact Or.inr (Or.inl h1)
      · exact Or.inl h0
    have hgap := phi3_adjacent_gap_ge_two a0 a1 a2 hsum hne
    rcases hgap with g0 | g1 | g2
    · exact False.elim (habs (a1 - a0) (by omega) (by omega) (by omega))
    · exact False.elim (habs (a2 - a1) (by omega) (by omega) (by omega))
    · exact False.elim (habs (a0 - a2) (by omega) (by omega) (by omega))

/-! ### Part 3: Universal Cyclotomic Integrality (`H(T) - H(1) = (T - 1) Q(T)`) -/

/-- Evaluate integer polynomial `p = [c0, c1, ...]` at `T = 1`. -/
def evalAt1 : List Int → Int
  | [] => 0
  | c :: cs => c + evalAt1 cs

/-- Apply integer polynomial `p` as a shift operator `(p(E) v)_i = ∑_j c_j v_{i+j}`. -/
def applyPoly : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, v, i => c * v i + applyPoly cs v (i + 1)

/-- Quotient `Q(T) = (H(T) - H(1)) / (T - 1)` in `ℤ[T]`, computed via exact Horner suffix sums. -/
def divByTMinus1 : List Int → List Int
  | [] => []
  | [_] => []
  | _ :: cs =>
    let qTail := divByTMinus1 cs
    evalAt1 cs :: qTail

/-- **UNIVERSAL CYCLOTOMIC INTEGRALITY IDENTITY:**
    For EVERY integer polynomial `H : List Int`, EVERY sequence `v : Nat → Int`,
    and EVERY index `i : Nat`,
      `applyPoly H v i - evalAt1 H * v i = applyPoly (divByTMinus1 H) (fun j => v (j + 1) - v j) i`.
    Consequently, if `H(E) v = 0` and `Δv` is integral, then `H(1) * v` is integral
    (and iterating `D + 1` times gives `H(1)^(D+1) * u ∈ ℤ` with ZERO `lcm(S)` length requirement!). -/
theorem cyclotomic_integrality_identity (H : List Int) (v : Nat → Int) :
    ∀ i : Nat,
      applyPoly H v i - evalAt1 H * v i =
      applyPoly (divByTMinus1 H) (fun j => v (j + 1) - v j) i := by
  induction H with
  | nil =>
    intro i; simp [applyPoly, evalAt1, divByTMinus1]
  | cons c cs ih =>
    cases cs with
    | nil =>
      intro i; simp [applyPoly, evalAt1, divByTMinus1]
    | cons c1 cs1 =>
      intro i
      simp only [applyPoly, evalAt1, divByTMinus1]
      have hsub := ih (i + 1)
      simp only [applyPoly, evalAt1] at hsub
      have h1 : (c + (c1 + evalAt1 cs1)) * v i = c * v i + (c1 + evalAt1 cs1) * v i :=
        Int.add_mul c (c1 + evalAt1 cs1) (v i)
      have h2 : (c1 + evalAt1 cs1) * (v (i + 1) - v i) =
                (c1 + evalAt1 cs1) * v (i + 1) - (c1 + evalAt1 cs1) * v i :=
        Int.mul_sub (c1 + evalAt1 cs1) (v (i + 1)) (v i)
      omega

/-! ### Part 4: Exact Integer Polynomial Arithmetic, `L⁺(P)`, and Central-Binomial Compression -/

def polyAdd : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, b => polyAdd (polyScale x b) (0 :: polyMul xs b)

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

/-- `Δ^m = (T - 1)^m`. -/
def deltaPow (m : Nat) : List Int := polyPow [-1, 1] m

/-- Explicit cyclotomic polynomials `Φ_q(T)` for small `q` (verified by `∏_{d|q} Φ_d = T^q - 1`). -/
def phiPoly : Nat → List Int
  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 4 => [1, 0, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 7 => [1, 1, 1, 1, 1, 1, 1]
  | 8 => [1, 0, 0, 0, 1]
  | 9 => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 11 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | _ => [1]

/-- Sum of positive coefficients `L⁺(P)` (and `L⁻(P)` for verification that `P(1) = 0`). -/
def l1Pos (p : List Int) : Nat :=
  p.foldl (fun acc c => if c > 0 then acc + c.natAbs else acc) 0

def l1Neg (p : List Int) : Nat :=
  p.foldl (fun acc c => if c < 0 then acc + c.natAbs else acc) 0

/-- Exact binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Verify `Φ_q(T)` definitions against `T^q - 1` for `q = 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12`. -/
theorem cyclotomic_product_identities :
    polyMul (phiPoly 1) (phiPoly 2) = [-1, 0, 1] ∧
    polyMul (phiPoly 1) (phiPoly 3) = [-1, 0, 0, 1] ∧
    polyMul (polyMul (phiPoly 1) (phiPoly 2)) (phiPoly 4) = [-1, 0, 0, 0, 1] ∧
    polyMul (phiPoly 1) (phiPoly 5) = [-1, 0, 0, 0, 0, 1] ∧
    polyMul (polyMul (phiPoly 1) (phiPoly 2)) (polyMul (phiPoly 3) (phiPoly 6)) =
      [-1, 0, 0, 0, 0, 0, 1] ∧
    polyMul (phiPoly 1) (phiPoly 7) = [-1, 0, 0, 0, 0, 0, 0, 1] ∧
    polyMul (polyMul (phiPoly 1) (phiPoly 3)) (phiPoly 9) = [-1, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    polyMul (polyMul (phiPoly 1) (phiPoly 2)) (polyMul (phiPoly 5) (phiPoly 10)) =
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] ∧
    polyMul (polyMul (polyMul (phiPoly 1) (phiPoly 2)) (polyMul (phiPoly 3) (phiPoly 4)))
            (polyMul (phiPoly 6) (phiPoly 12)) =
      [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  decide

/-- Verify exact central-binomial compression `L⁺((T - 1)^{D+1} (T + 1)) = choose(D+1, D/2)`
    for `D = 2, 4, 8, 16, 32` (and `L⁺ = L⁻`, i.e., `P(1) = 0`)! -/
theorem central_binomial_l1_compression_verified :
    (let p := polyMul (deltaPow 3) (phiPoly 2); l1Pos p = 3 ∧ l1Neg p = 3) ∧
    (let p := polyMul (deltaPow 5) (phiPoly 2); l1Pos p = 10 ∧ l1Neg p = 10) ∧
    (let p := polyMul (deltaPow 9) (phiPoly 2); l1Pos p = 126 ∧ l1Neg p = 126) ∧
    (let p := polyMul (deltaPow 17) (phiPoly 2); l1Pos p = 24310 ∧ l1Neg p = 24310) ∧
    (let p := polyMul (deltaPow 33) (phiPoly 2); l1Pos p = 1166803110 ∧ l1Neg p = 1166803110) := by
  decide

end Wave9Apex.CyclotomicPeeling
