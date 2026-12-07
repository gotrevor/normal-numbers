/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Where the second-moment method stops on the ruler

Lane E, lap 3.

`ExceptionCount.EquidistributionMark` asks for exception count `O(H^2.1)`.  The repo's
equidistribution machinery is second-moment: `CellSieve.cell_sieve` bounds the variance of cell
counts, and `CellVariance.prefixFree_count_le_of_variance` turns a variance `V` into a count
`F N / Q + √(F V)` for the `F` free cells among `Q = 2^n`.  For the `N ≈ H³` roots of height
`≤ H`, with `F ≈ φ^n` and the best possible variance `V ≈ N` (Poisson), the bound is
`H³ (φ/2)^n + √(φ^n H³)`.

* `secondMoment_cap`: for every depth `n`, that bound is at least `H^(3/(2 - log₂ φ))`, and
  `3/(2 - log₂ φ) ≈ 2.2975`.  So a variance bound alone, however good, does not reach `2.1`;
  `EquidistributionMark` would need control of individual cells (the heuristic limit of that is
  `3 log₂ φ ≈ 2.083`).  `cap_gt_two_point_two` records that the cap is above `2.2`.

This is a statement about a bound, not about exceptions: it says which tool cannot do the job.
-/

namespace NormalNumbers.BorelClass.SecondMomentCap

open Real

/-- The golden ratio as a power of two: `s = log₂ φ`. -/
noncomputable def s : ℝ := Real.logb 2 goldenRatio

theorem s_pos : 0 < s := by
  unfold s
  exact Real.logb_pos (by norm_num) Real.one_lt_goldenRatio

theorem s_lt_one : s < 1 := by
  unfold s
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) Real.goldenRatio_pos, Real.rpow_one]
  exact Real.goldenRatio_lt_two

/-- **The second-moment cap.**  For `H ≥ 1` and every depth `n`,
`H^(3/(2 - log₂ φ)) ≤ H³ (φ/2)^n + √(φ^n H³)`. -/
theorem secondMoment_cap (H : ℝ) (hH : 1 ≤ H) (n : ℕ) :
    H ^ ((3 : ℝ) / (2 - s)) ≤ H ^ 3 * (goldenRatio / 2) ^ n + Real.sqrt (goldenRatio ^ n * H ^ 3) := by
  have hH0 : 0 < H := lt_of_lt_of_le one_pos hH
  have hφ := Real.goldenRatio_pos
  have hs0 := s_pos
  have hs1 := s_lt_one
  set A := H ^ 3 * (goldenRatio / 2) ^ n with hA
  set B := Real.sqrt (goldenRatio ^ n * H ^ 3) with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := Real.sqrt_pos.2 (by positivity)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `log φ = s log 2`
  have hlogφ : Real.log goldenRatio = s * Real.log 2 := by
    unfold s; rw [Real.logb, div_mul_cancel₀ _ hl2.ne']
  have hlogA : Real.log A = 3 * Real.log H + n * (Real.log goldenRatio - Real.log 2) := by
    rw [hA, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div hφ.ne' (by norm_num)]
    push_cast; ring
  have hlogB : Real.log B = (3 * Real.log H + n * Real.log goldenRatio) / 2 := by
    rw [hB, Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  -- the weights `θ = s/(2-s)`, `1 - θ`
  set θ := s / (2 - s) with hθ
  have h2s : 0 < 2 - s := by linarith
  have h2s' : 2 - s ≠ 0 := h2s.ne'
  have hθ0 : 0 ≤ θ := div_nonneg hs0.le h2s.le
  have hθ1 : θ ≤ 1 := by rw [div_le_one h2s]; linarith
  have hcomb : θ * Real.log A + (1 - θ) * Real.log B = 3 / (2 - s) * Real.log H := by
    rw [hlogA, hlogB, hlogφ, hθ]
    field_simp
    ring
  -- `log (A + B) ≥ max ≥ θ log A + (1 - θ) log B`
  have hmax : θ * Real.log A + (1 - θ) * Real.log B ≤ Real.log (A + B) := by
    have h1 : Real.log A ≤ Real.log (A + B) := Real.log_le_log hApos (by linarith)
    have h2 : Real.log B ≤ Real.log (A + B) := Real.log_le_log hBpos (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hθ0, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - θ)]
  rw [Real.rpow_def_of_pos hH0, ← Real.exp_log (by positivity : 0 < A + B)]
  apply Real.exp_le_exp.2
  rw [mul_comm]
  linarith

/-- The cap is above `2.2`: `3/(2 - log₂ φ) > 11/5` because `log₂ φ > 7/11`, i.e. `φ^11 > 2^7`
(`φ^11 = 89 φ + 55 > 144`). -/
theorem cap_gt_two_point_two : (11 : ℝ) / 5 < 3 / (2 - s) := by
  have hs1 := s_lt_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hφ1 := Real.one_lt_goldenRatio
  have e : goldenRatio ^ 11 = 89 * goldenRatio + 55 := by
    have h2 := Real.goldenRatio_sq
    linear_combination (goldenRatio ^ 9 + goldenRatio ^ 8 + 2 * goldenRatio ^ 7 +
      3 * goldenRatio ^ 6 + 5 * goldenRatio ^ 5 + 8 * goldenRatio ^ 4 + 13 * goldenRatio ^ 3 +
      21 * goldenRatio ^ 2 + 34 * goldenRatio + 55) * h2
  have hφ11 : (2 : ℝ) ^ 7 < goldenRatio ^ 11 := by rw [e]; nlinarith
  have hlog : Real.log ((2 : ℝ) ^ 7) < Real.log (goldenRatio ^ 11) :=
    Real.log_lt_log (by norm_num) hφ11
  rw [Real.log_pow, Real.log_pow] at hlog
  have hs : (7 : ℝ) / 11 < s := by
    unfold s
    rw [Real.logb, lt_div_iff₀ hl2]
    push_cast at hlog
    linarith
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

end NormalNumbers.BorelClass.SecondMomentCap
