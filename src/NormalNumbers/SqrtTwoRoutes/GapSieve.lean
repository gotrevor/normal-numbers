/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixShellSieve

/-!
# From a covering rate to rough `Good m` pairs at every precision

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`CoverAt r m`: the subset phases `F_S/√2`, `S ⊆ range r`, meet every interval of width `2^-(m+5)`
(integer lifts).  The numerics (`experiments/allphase/subset_cover_*.py`, `gap_dynamics.py`) put
the least such `r` near `m + 9`, i.e. a max-gap exponent `γ ≈ 0.82`; a single `γ > 1/2` with
`G_r ≤ C 2^(-γ r)` gives `r = (m + 5)/γ + O(1)`.

* `tent_of_cover`: `CoverAt r m` gives, for EVERY translate `z` and every `L ≥ r`, tent mass
  `2^L/2^(r+1)` at width `2^-(m+3)` (`TentGrid.from_bins` at `Q = 2^(m+5)`, then `propagate`).
* `rough_good_of_cover`: with `ShellSieve.shell_rough_good`, a rough `Good m` pair (numerator free
  of any set of odd primes `≤ 2^a`) on every shell `L ≥ max r (Lof (a t + 1) m s)`, once
  `2^(a t) 2^-s < 2^-(r+1)/(2 (2a)^4)`.
* `rough_good_of_rate`: if `CoverAt (ρ m) m` for every `m` (the named rate input), the conclusion
  holds at EVERY `m`.

**POSITIVE (kernel), conditional on the covering input.**  `CoverAt r m` is a finite statement for
each `m` (`TentGrid.uniform_six` is a certificate of the same kind at `m = 6`); a covering RATE in
`m` is open.  Existence only, at shells far above `2Rm + 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.GapSieve

open Finset

/-- The subset phases of `range r` meet every interval of width `2^-(m+5)` (integer lifts). -/
def CoverAt (r m : ℕ) : Prop :=
  ∀ x : ℝ, ∃ S ∈ (range r).powerset, ∃ n : ℤ,
    x ≤ (PrimeAvgDecay.Fv S : ℝ) / √2 + n ∧
      (PrimeAvgDecay.Fv S : ℝ) / √2 + n ≤ x + 1 / 2 ^ (m + 5)

/-- **Tent mass from a covering**, every translate, every longer shell. -/
theorem tent_of_cover {r m : ℕ} (h : CoverAt r m) (L : ℕ) (hL : r ≤ L) (z : ℝ) :
    (1 / 2 ^ (r + 1) : ℝ) * 2 ^ L ≤ TentGrid.mass L ((1 / 2 : ℝ) ^ (m + 3)) z := by
  have hQ : 4 ≤ 2 ^ (m + 5) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbins : ∀ b : ℤ, ∃ S ∈ (range r).powerset, ∃ n : ℤ,
      (b : ℝ) ≤ ((2 ^ (m + 5) : ℕ) : ℝ) * ((PrimeAvgDecay.Fv S : ℝ) / √2 + n) ∧
        ((2 ^ (m + 5) : ℕ) : ℝ) * ((PrimeAvgDecay.Fv S : ℝ) / √2 + n) ≤ (b : ℝ) + 1 := by
    intro b
    obtain ⟨S, hS, n, h1, h2⟩ := h ((b : ℝ) / 2 ^ (m + 5))
    have hpos : (0 : ℝ) < 2 ^ (m + 5) := by positivity
    refine ⟨S, hS, n, ?_, ?_⟩
    · push_cast
      rw [div_le_iff₀ hpos] at h1; linarith
    · push_cast
      have := mul_le_mul_of_nonneg_left h2 hpos.le
      have e : (2 : ℝ) ^ (m + 5) * ((b : ℝ) / 2 ^ (m + 5) + 1 / 2 ^ (m + 5)) = b + 1 := by
        field_simp
      linarith
  have hhalf := TentGrid.from_bins hQ hbins
  have hw : (4 : ℝ) / ((2 ^ (m + 5) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (m + 3) := by
    push_cast
    rw [pow_add, show (2 : ℝ) ^ 5 = 4 * 8 by norm_num, one_div_pow, pow_add]
    field_simp
    norm_num
  rw [hw] at hhalf
  refine TentGrid.propagate (r := r) (fun y => ?_) L hL z
  have := hhalf y
  rw [pow_succ]
  have h2 : (0 : ℝ) < 2 ^ r := by positivity
  calc (1 / (2 ^ r * 2) : ℝ) * 2 ^ r = 1 / 2 := by field_simp
    _ ≤ _ := this

/-- **Rough `Good m` pairs from a covering at precision `m`.** -/
theorem rough_good_of_cover (r m a b s L : ℕ) (hcov : CoverAt r m) (P : Finset ℕ) (ha : 0 < a)
    (hb : 2 * a ≤ 2 ^ b) (hp : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2)
    (hs : ∀ p ∈ P, p ≤ 2 ^ a) (hrL : r ≤ L)
    (hL : ShellDiscrepancy.Lof (a * (8 * b + 1) + 1) m s ≤ L)
    (hc : 2 ^ (a * (8 * b + 1)) * (1 / 2 : ℝ) ^ s <
      (1 / 2 ^ (r + 1)) / (2 * (2 * (a : ℝ)) ^ 4)) :
    ∃ S ∈ (range L).powerset,
      AllPhasePell.Good m (∑ i ∈ S, (4 : ℕ) ^ i, CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)) ∧
        ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) := by
  have hm := tent_of_cover hcov L hrL 0
  have hmass : (1 / 2 ^ (r + 1) : ℝ) * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) := by
    simpa [TentGrid.mass, PrimeAvgDecay.Fv] using hm
  exact ShellSieve.shell_rough_good m a b s L P ha hb hp hodd hs hL _ hmass hc

/-- **At every precision, from a covering rate `ρ`** (`CoverAt (ρ m) m` for all `m`, named
input). -/
theorem rough_good_of_rate (ρ : ℕ → ℕ) (hρ : ∀ m, CoverAt (ρ m) m) (m a b s L : ℕ)
    (P : Finset ℕ) (ha : 0 < a) (hb : 2 * a ≤ 2 ^ b) (hp : ∀ p ∈ P, p.Prime)
    (hodd : ∀ p ∈ P, p ≠ 2) (hs : ∀ p ∈ P, p ≤ 2 ^ a) (hrL : ρ m ≤ L)
    (hL : ShellDiscrepancy.Lof (a * (8 * b + 1) + 1) m s ≤ L)
    (hc : 2 ^ (a * (8 * b + 1)) * (1 / 2 : ℝ) ^ s <
      (1 / 2 ^ (ρ m + 1)) / (2 * (2 * (a : ℝ)) ^ 4)) :
    ∃ S ∈ (range L).powerset,
      AllPhasePell.Good m (∑ i ∈ S, (4 : ℕ) ^ i, CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)) ∧
        ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) :=
  rough_good_of_cover (ρ m) m a b s L (hρ m) P ha hb hp hodd hs hrL hL hc

end NormalNumbers.SqrtTwoRoutes.GapSieve
