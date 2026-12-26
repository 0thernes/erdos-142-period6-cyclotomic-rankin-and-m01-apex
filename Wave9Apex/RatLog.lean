/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-9 Apex Module 1: Zero-Mathlib Exact Rational & Outward-Rounded `10^18` Fixed-Point
`atanh` Logarithm Enclosures (`QRat`, `log2LoFP`, `log2HiFP`).

Every rounding direction is sound (floor on lower bounds, ceiling on upper bounds) using
exact arbitrary-precision `Nat` arithmetic with ZERO `Nat.gcd` blowup, ZERO floats,
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO Mathlib.
-/

namespace Wave9Apex

/-- Exact rational numbers stored as integer numerator and positive natural denominator. -/
structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den := by omega
  deriving Repr

namespace QRat

def ofInt (n : Int) : QRat := ⟨n, 1, by omega⟩
def ofNat (n : Nat) : QRat := ⟨Int.ofNat n, 1, by omega⟩
def frac (n : Int) (d : Nat) (h : 0 < d := by omega) : QRat := ⟨n, d, h⟩

def lt (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def le (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den)

def eqb (a b : QRat) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

infix:50 " <ᵣ " => lt
infix:50 " ≤ᵣ " => le
infix:50 " =ᵣ " => eqb

/-- Exact binary exponentiation `2^n` by structural recursion (`O(log n)` steps). -/
def pow2Go : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, n, base, acc =>
    if n == 0 then acc
    else
      let acc' := if n % 2 == 1 then acc * base else acc
      pow2Go fuel (n / 2) (base * base) acc'

def pow2Nat (n : Nat) : Nat := pow2Go 16 n 2 1

/-- Structural binary search for `⌊log₂ q⌋` for `1 ≤ q < 2^1024` (11 steps). -/
def log2FloorGo : Nat → Nat → Nat → Nat → Nat
  | 0, lo, _, _ => lo
  | fuel + 1, lo, hi, q =>
    if hi <= lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if pow2Nat mid <= q then log2FloorGo fuel mid hi q
      else log2FloorGo fuel lo mid q

/-- Exact ceiling division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Fixed-point scale `S = 10^18`. -/
def FP_SCALE : Nat := 1000000000000000000

/-- Sound lower bound on `FP_SCALE * ln(num / den)` for `1 ≤ num / den ≤ 2` via `K`-term `atanh`
    series (`v = (num - den) / (num + den) ∈ [0, 1/3]`), rounding EVERY step down. -/
def lnLoUnitFP (K : Nat) (num den : Nat) : Nat :=
  let vLo := ((num - den) * FP_SCALE) / (num + den)
  let v2Lo := (vLo * vLo) / FP_SCALE
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, _, _, acc => acc
    | j + 1, idx, vpow, acc =>
      let term := (2 * vpow) / (2 * idx + 1)
      let vpow' := (vpow * v2Lo) / FP_SCALE
      go j (idx + 1) vpow' (acc + term)
  go K 0 vLo 0

/-- Sound upper bound on `FP_SCALE * ln(num / den)` for `1 ≤ num / den ≤ 2` via `K`-term `atanh`
    series + geometric tail `2 * v^{2K+1} / ((2K+1) * (1 - v^2))`, rounding EVERY step up. -/
def lnHiUnitFP (K : Nat) (num den : Nat) : Nat :=
  let vHi := ceilDiv ((num - den) * FP_SCALE) (num + den)
  let v2Hi := ceilDiv (vHi * vHi) FP_SCALE
  let rec go : Nat → Nat → Nat → Nat → Nat
    | 0, idx, vpow, acc =>
      -- Remaining geometric tail bounded above by `2 * vpow / ((2*idx + 1) * (1 - v^2))`
      let oneMinusV2Lo := FP_SCALE - v2Hi
      let tail := ceilDiv (2 * vpow * FP_SCALE) ((2 * idx + 1) * oneMinusV2Lo)
      acc + tail
    | j + 1, idx, vpow, acc =>
      let term := ceilDiv (2 * vpow) (2 * idx + 1)
      let vpow' := ceilDiv (vpow * v2Hi) FP_SCALE
      go j (idx + 1) vpow' (acc + term)
  go K 0 vHi 0

/-- Sound fixed-point lower bound on `FP_SCALE * log₂(den / num)` for `0 < num ≤ den`. -/
def log2InvLoFP (K : Nat) (num den : Nat) : Nat :=
  let q := den / num
  let j := log2FloorGo 11 0 1024 q
  let p2 := pow2Nat j
  -- `den / num = 2^j * (den / (num * 2^j))`, with `1 ≤ den / (num * 2^j) < 2`.
  let lnYLo := lnLoUnitFP K den (num * p2)
  let ln2Hi := lnHiUnitFP K 2 1
  j * FP_SCALE + (lnYLo * FP_SCALE) / ln2Hi

/-- Sound fixed-point upper bound on `FP_SCALE * log₂(den / num)` for `0 < num ≤ den`. -/
def log2InvHiFP (K : Nat) (num den : Nat) : Nat :=
  let q := den / num
  let j := log2FloorGo 11 0 1024 q
  let p2 := pow2Nat j
  let lnYHi := lnHiUnitFP K den (num * p2)
  let ln2Lo := lnLoUnitFP K 2 1
  j * FP_SCALE + ceilDiv (lnYHi * FP_SCALE) ln2Lo

/-- Certified `ln(2)` enclosure at `K = 16` traps `0.693147180559945...` to 15+ decimal digits! -/
theorem ln2_fp_enclosure_tight :
    693147180559945000 < lnLoUnitFP 16 2 1 ∧
    lnHiUnitFP 16 2 1 < 693147180559946000 := by
  decide

/-- Certified `log₂(2) = 1` sanity check. -/
theorem log2_two_fp_exact :
    log2InvLoFP 16 1 2 = FP_SCALE ∧ log2InvHiFP 16 1 2 = FP_SCALE := by
  decide

end QRat
end Wave9Apex
