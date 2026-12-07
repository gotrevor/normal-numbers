/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Pell units at the principal continued-fraction start: the regulator drops out

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pell units at the principal CF
start").

For `D_m = 2·4^m`, the least norm-one unit of `ℤ[√D_m]` is `x_m + y_m√D_m = (3+2√2)^(2^(m−1))`.  The
pointed quantity at the start of the principal period is `r_m = x_m / y_m − a₀(m)`, and `11` begins
at shift `m` iff `r_m > 3/4` (`experiments/pell_order_start.py`, exact for `m ≤ 10`).  The map between
successive orders is the Newton step `(x, y) ↦ (2x² − 1, x y)` (`pell_step`).  The lemma
`strict_cut` makes "`11` at shift `m` ⇔ `r_m > 3/4`" exact at every level (`eleven_window_iff`).  The pointed quantity
transforms by doubling plus the regulator correction `1/(x y)` (`start_transfer`).  So the regulator
supplies precision, not a selection rule.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellStart

/-- The order map preserves the Pell equation: `x² − D y² = 1 ⇒ (2x² − 1)² − 4D (x y)² = 1`. -/
theorem pell_step (x y D : ℤ) (h : x ^ 2 - D * y ^ 2 = 1) :
    (2 * x ^ 2 - 1) ^ 2 - (4 * D) * (x * y) ^ 2 = 1 := by
  have : (2 * x ^ 2 - 1) ^ 2 - (4 * D) * (x * y) ^ 2 = 4 * x ^ 2 * (x ^ 2 - D * y ^ 2) - 4 * x ^ 2 + 1 := by
    ring
  rw [this, h]; ring

/-- **The pointed transfer**: with `r = x/y − a₀` and `r' = x'/y' − a₀'` for the next order,
`r' = 2r − (a₀' − 2a₀) − 1/(x y)`. -/
theorem start_transfer (x y a₀ a₀' : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (2 * x ^ 2 - 1) / (x * y) - a₀' = 2 * (x / y - a₀) - (a₀' - 2 * a₀) - 1 / (x * y) := by
  field_simp
  ring

/-- **Strict rational cut**.  A positive norm-one Pell approximant decides every
strict rational cut whose denominator is smaller than the unit; the numerator may be any integer. -/
theorem strict_cut (x y p q : ℤ) (z : ℝ) (hy : 0 < y) (hq : 0 < q)
    (hnorm : (x : ℝ) ^ 2 - ((y : ℝ) * z) ^ 2 = 1)
    (hunit : (q : ℝ) < x + y * z) :
    (p : ℝ) / q < z ↔ p * y < x * q := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hu : 0 < (x : ℝ) + y * z := lt_trans hq' hunit
  have hprod : ((x : ℝ) - y * z) * (x + y * z) = 1 := by nlinarith only [hnorm]
  have hpos : 0 < (x : ℝ) - y * z := pos_of_mul_pos_left (hprod.symm ▸ one_pos) hu.le
  have herr : ((x : ℝ) - y * z) * q < 1 :=
    (mul_lt_mul_of_pos_left hunit hpos).trans_eq hprod
  rw [div_lt_iff₀ hq']
  constructor
  · intro h
    have h₁ := mul_lt_mul_of_pos_left h hy'
    have h₂ := mul_pos hpos hq'
    have : (p : ℝ) * y < x * q := by linarith only [h₁, h₂]
    exact_mod_cast this
  · intro h
    have hg : 1 ≤ x * q - p * y := by omega
    have hg' : (1 : ℝ) ≤ (x : ℝ) * q - p * y := by exact_mod_cast hg
    by_contra! hbad
    have h₁ := mul_le_mul_of_nonneg_left hbad hy'.le
    linarith only [herr, hg', h₁]

/-- **The `11` window at every level.**  With a norm-one unit `x + y√D > 4` and any integer `a₀`,
`a₀ + 3/4 < √D` iff `x/y − a₀ > 3/4`.  For `a₀ = ⌊√D_m⌋` and the least unit of `ℤ[√D_m]` (which
exceeds `4` already at `m = 1`, and the later ones are its squares) this is
"`11` at shift `m` ⇔ `r_m > 3/4`" for every `m`, not only the tested `m ≤ 10`. -/
theorem eleven_window_iff (x y a₀ : ℤ) (D : ℝ) (hy : 0 < y)
    (hnorm : (x : ℝ) ^ 2 - ((y : ℝ) * Real.sqrt D) ^ 2 = 1)
    (hunit : (4 : ℝ) < x + y * Real.sqrt D) :
    (a₀ : ℝ) + 3 / 4 < Real.sqrt D ↔ (3 : ℝ) / 4 < (x : ℝ) / y - a₀ := by
  have h := strict_cut x y (4 * a₀ + 3) 4 (Real.sqrt D) hy (by norm_num) hnorm (by exact_mod_cast hunit)
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  have e1 : ((4 * a₀ + 3 : ℤ) : ℝ) / ((4 : ℤ) : ℝ) = a₀ + 3 / 4 := by push_cast; ring
  rw [e1] at h
  rw [h, lt_sub_iff_add_lt, lt_div_iff₀ hy']
  constructor
  · intro hh
    have : ((4 * a₀ + 3) * y : ℝ) < x * 4 := by exact_mod_cast hh
    nlinarith
  · intro hh
    have : ((4 * a₀ + 3) * y : ℝ) < x * 4 := by nlinarith
    exact_mod_cast this

end NormalNumbers.SqrtTwoRoutes.PellStart
