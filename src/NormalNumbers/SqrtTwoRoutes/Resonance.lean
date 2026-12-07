/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPell
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# The resonant frequencies of `AvgDecay` at `P = 1`: an exact renormalization

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  Numerically
(`experiments/allphase/survivors_probe.py`) the frequencies `h` with the largest coefficient
`|c_U(h)|` after the first `U` factors are exactly `h = px j` and `h = 2 py j`, the
continued-fraction denominators of `1/√2` and their doubles.  This file proves the exact identity behind that.

* `px_div_sqrt_two`: `px j / √2 = py j + (1 - √2)^j / √2`.
* `two_py_div_sqrt_two`: `2 py j / √2 = px j - (1 - √2)^j`.
* `factor_shift`: `e(4^i (n + δ)) = e(4^i δ)` for an integer `n`, so every factor
  `|1 + e(4^i h/√2)|` of the coefficient at `h = px j` (resp. `2 py j`) equals
  `|1 + e(4^i δ)|` with `δ = (1 - √2)^j/√2` (resp. `-(1 - √2)^j`): `coef_px`, `coef_two_py`.

**POSITIVE (kernel), elementary.**  An exact reduction of the resonant coefficients to the Riesz
product `Π_i |1 + e(4^i δ)|` at the explicit small numbers `δ`; it says nothing about how small that
product is.
-/

namespace NormalNumbers.SqrtTwoRoutes.Resonance

open Finset MultiPell EscapeBlocks

theorem px_div_sqrt_two (j : ℕ) : (px j : ℝ) / √2 = py j + (1 - √2) ^ j / √2 := by
  have h := conj j
  have hs : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linear_combination h

theorem two_py_div_sqrt_two (j : ℕ) : (2 * py j : ℝ) / √2 = px j - (1 - √2) ^ j := by
  have h := conj j
  have hs : √2 ≠ 0 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_iff hs]
  linear_combination (-√2) * h - (py j : ℝ) * h2

theorem ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  rw [show (2 * Real.pi * ((n : ℝ) : ℂ) * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem factor_shift (i : ℕ) (n : ℤ) (δ : ℝ) : ee (4 ^ i * (n + δ)) = ee (4 ^ i * δ) := by
  rw [mul_add, ee_add]
  have : (4 : ℝ) ^ i * n = ((4 ^ i * n : ℤ) : ℝ) := by push_cast; ring
  rw [this, ee_int, one_mul]

/-- The coefficient factors at `h = px j` depend only on `δ = (1 - √2)^j/√2`. -/
theorem coef_px (j : ℕ) (I : Finset ℕ) :
    ∏ i ∈ I, ‖1 + ee ((px j * 4 ^ i : ℕ) / (1 * √2))‖ =
      ∏ i ∈ I, ‖1 + ee (4 ^ i * ((1 - √2) ^ j / √2))‖ := by
  refine prod_congr rfl fun i _ => ?_
  have e : ((px j * 4 ^ i : ℕ) : ℝ) / (1 * √2) = 4 ^ i * ((py j : ℤ) + (1 - √2) ^ j / √2) := by
    push_cast
    rw [one_mul, ← px_div_sqrt_two]; ring
  rw [e, factor_shift]

/-- The coefficient factors at `h = 2 py j` depend only on `δ = -(1 - √2)^j`. -/
theorem coef_two_py (j : ℕ) (I : Finset ℕ) :
    ∏ i ∈ I, ‖1 + ee ((2 * py j * 4 ^ i : ℕ) / (1 * √2))‖ =
      ∏ i ∈ I, ‖1 + ee (4 ^ i * (-(1 - √2) ^ j))‖ := by
  refine prod_congr rfl fun i _ => ?_
  have e : ((2 * py j * 4 ^ i : ℕ) : ℝ) / (1 * √2) = 4 ^ i * ((px j : ℤ) + -(1 - √2) ^ j) := by
    push_cast
    rw [one_mul, show (px j : ℝ) + -(1 - √2) ^ j = 2 * py j / √2 by rw [two_py_div_sqrt_two]; ring]
    ring
  rw [e, factor_shift]

end NormalNumbers.SqrtTwoRoutes.Resonance
