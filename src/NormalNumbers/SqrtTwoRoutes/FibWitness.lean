/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GapSieve

/-!
# Covering by the full fibbinary class and its `Good` witnesses

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
`AllPhasePell.Good m (F, y)` asks only that `F` be fibbinary (`F &&& (F >>> 1) = 0`); the even-bit
set `C_r` of `GapSieve.CoverAt` is a strict subclass (`2^(n/2)` numbers below `2^n` against
`Fib(n+2) ≈ 2^(0.694 n)`).

* `good_of_fract`: ANY fibbinary `F` with `frac(F/√2) > 1 - 2^-(m+3)` gives `Good m (F, yOf F)`
  (`CantorTent.good_of_tent_pos` without the even-bit hypothesis).
* `FibCoverAt n m`: the phases `F/√2` of fibbinary `F < 2^n` meet every interval of width
  `2^-(m+5)` (integer lifts).
* `fibCover_of_cover`: `CoverAt r m → FibCoverAt (2r) m` (the even-bit class is fibbinary).
* `good_of_fibCover`: `FibCoverAt n m` gives a fibbinary `F < 2^n` with `Good m (F, yOf F)`.

**POSITIVE (kernel), elementary.**  The arrow from a full-class covering rate to `Good` pairs at
binary length `n`.  Numerics (`experiments/allphase/fibbinary_cover.py`): `n ≈ 1.72 (m + 5)` for
`1/√2`, against `2.56 (m + 5)` for `C_r`, a gain that is entirely density.  Scope: `Good` only; the
rough-`y` count `RoughHeads.RoughCount` is even-bit specific and is NOT reached.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibWitness

open Finset

/-- Fibbinary as a predicate. -/
def Fib (F : ℕ) : Prop := F &&& (F >>> 1) = 0

/-- **A fibbinary `F` just below an integer multiple is `Good`.** -/
theorem good_of_fract (m F : ℕ) (hF : Fib F)
    (h : 1 - (1 / 2 : ℝ) ^ (m + 3) < Int.fract ((F : ℝ) / √2)) :
    AllPhasePell.Good m (F, CantorTent.yOf F) := by
  set η : ℝ := (1 / 2) ^ (m + 3) with hη
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x : ℝ := (F : ℝ) / √2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hy : (CantorTent.yOf F : ℝ) = x + (1 - Int.fract x) := by
    rw [CantorTent.yOf, Nat.cast_add, Nat.cast_one, natCast_floor_eq_intCast_floor hx0, Int.fract]
    ring
  have hxs : x * √2 = F := by rw [hx]; field_simp
  have hgap : (CantorTent.yOf F : ℝ) * √2 - F = √2 * (1 - Int.fract x) := by
    rw [hy, ← hxs]; ring
  have hpos : 0 < 1 - Int.fract x := by linarith [Int.fract_lt_one x]
  refine ⟨Nat.succ_pos _, hF, ?_, ?_⟩
  · have : 0 < (CantorTent.yOf F : ℝ) * √2 - F := by rw [hgap]; positivity
    simp only
    linarith
  · simp only
    rw [hgap]
    have h2m : (2 : ℝ) ^ m * η = 1 / 8 := by
      rw [hη, pow_add, ← mul_assoc, ← mul_pow]; norm_num
    have hlt : 1 - Int.fract x < η := by linarith
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    calc (2 : ℝ) ^ m * (√2 * (1 - Int.fract x)) < 2 ^ m * (√2 * η) := by gcongr
      _ = √2 * (2 ^ m * η) := by ring
      _ = √2 / 8 := by rw [h2m]; ring
      _ < 1 / 4 := by linarith

/-- The fibbinary phases below `2^n` meet every interval of width `2^-(m+5)` (integer lifts). -/
def FibCoverAt (n m : ℕ) : Prop :=
  ∀ x : ℝ, ∃ F : ℕ, F < 2 ^ n ∧ Fib F ∧ ∃ k : ℤ,
    x ≤ (F : ℝ) / √2 + k ∧ (F : ℝ) / √2 + k ≤ x + 1 / 2 ^ (m + 5)

/-- **The even-bit class is fibbinary**: `CoverAt r m → FibCoverAt (2r) m`. -/
theorem fibCover_of_cover {r m : ℕ} (h : GapSieve.CoverAt r m) : FibCoverAt (2 * r) m := by
  intro x
  obtain ⟨S, hS, k, h1, h2⟩ := h x
  refine ⟨PrimeAvgDecay.Fv S, ?_, ?_, k, h1, h2⟩
  · have hlt : PrimeAvgDecay.Fv S < 4 ^ r :=
      Nat.geomSum_lt (by norm_num) fun i hi => mem_range.mp (mem_powerset.mp hS hi)
    rw [pow_mul]; norm_num; exact hlt
  · exact CantorSubsetRotation.sum_four_no_pair S

/-- **`Good` witnesses from a fibbinary covering.** -/
theorem good_of_fibCover {n m : ℕ} (h : FibCoverAt n m) :
    ∃ F : ℕ, F < 2 ^ n ∧ Fib F ∧ AllPhasePell.Good m (F, CantorTent.yOf F) := by
  obtain ⟨F, hFn, hF, k, h1, h2⟩ := h (-(1 / 2 : ℝ) ^ (m + 4))
  refine ⟨F, hFn, hF, good_of_fract m F hF ?_⟩
  set v : ℝ := (F : ℝ) / √2 + k with hv
  have e4 : (1 / 2 : ℝ) ^ (m + 4) = 2 * (1 / 2 ^ (m + 5)) := by
    rw [one_div_pow, pow_succ 2 (m + 4)]; field_simp
  have e3 : (1 / 2 : ℝ) ^ (m + 3) = 2 * (1 / 2) ^ (m + 4) := by
    rw [pow_succ (1 / 2 : ℝ) (m + 3)]; ring
  have hq : (0 : ℝ) < 1 / 2 ^ (m + 5) := by positivity
  have hv0 : v < 0 := by linarith
  have hv1 : -1 ≤ v := by
    have : (1 / 2 : ℝ) ^ (m + 4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hfr : Int.fract ((F : ℝ) / √2) = v + 1 := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, -(k + 1), ?_⟩
    rw [hv]; push_cast; ring
  rw [hfr]
  linarith

end NormalNumbers.SqrtTwoRoutes.FibWitness
