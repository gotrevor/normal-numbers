/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Screen

/-!
# The Padé error for ln 2 as an integral, and the `(2/11)^n` envelope

With `g y = 3 - y - 2/y` and `h y = y - 2/y` on `[1,2]`, put
`E k = ∫₁² g(y)^k dy / y`.  Then `y g' = -h`, `y h' = 3 - g` and `h² = g² - 6g + 1`,
so the logarithmic derivative of `g^(k+1) h` is
`-(k+2) g^(k+2) + 3(2k+3) g^(k+1) - (k+1) g^k`.  Both boundary values vanish
(`g 1 = g 2 = 0`), which gives the `padePair` recurrence for `E`, with
`E 0 = ln 2` and `E 1 = 3 ln 2 - 2`.  Hence `E k = A_k ln 2 - B_k`.
Since `0 < g ≤ 2/11` on `(1,2)` (`44(11y² - 31y + 22) = (22y - 31)² + 7`),
`0 < E k ≤ (2/11)^k ln 2`.  This discharges `PadeErrorEnvelope`, whose `5^-n`
weight it strictly beats.

Weight: a
classical analytic input for the ln 2 Padé screen, not a digit statement.
-/

namespace NormalNumbers.LnTwoRoutes.PadeError

open Real intervalIntegral

/-- The Padé weight `3 - y - 2/y`. -/
noncomputable def g (y : ℝ) : ℝ := 3 - y - 2 * y⁻¹

/-- The companion `y - 2/y`. -/
noncomputable def h (y : ℝ) : ℝ := y - 2 * y⁻¹

/-- The error integral `∫₁² g(y)^k dy / y`. -/
noncomputable def E (k : ℕ) : ℝ := ∫ y in (1 : ℝ)..2, g y ^ k / y

lemma pos_of_mem {y : ℝ} (hy : y ∈ Set.uIcc (1 : ℝ) 2) : 0 < y := by
  rw [Set.uIcc_of_le (by norm_num)] at hy
  linarith [hy.1]

lemma g_eq {y : ℝ} (hy : y ≠ 0) : g y = (y - 1) * (2 - y) / y := by
  unfold g; field_simp; ring

lemma g_nonneg {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : 0 ≤ g y := by
  rw [g_eq (by linarith)]
  apply div_nonneg _ (by linarith)
  exact mul_nonneg (by linarith) (by linarith)

lemma g_pos {y : ℝ} (h1 : 1 < y) (h2 : y < 2) : 0 < g y := by
  rw [g_eq (by linarith)]
  apply div_pos _ (by linarith)
  exact mul_pos (by linarith) (by linarith)

lemma g_le {y : ℝ} (h1 : 1 ≤ y) : g y ≤ 2 / 11 := by
  have hy : 0 < y := by linarith
  rw [g_eq hy.ne', div_le_iff₀ hy]
  nlinarith [sq_nonneg (22 * y - 31)]

lemma contOn (j : ℕ) : ContinuousOn (fun y => g y ^ j / y) (Set.uIcc (1 : ℝ) 2) := by
  have hne : ∀ y ∈ Set.uIcc (1 : ℝ) 2, y ≠ 0 := fun y hy => (pos_of_mem hy).ne'
  unfold g
  refine ContinuousOn.div (f := fun y : ℝ => (3 - y - 2 * y⁻¹) ^ j) (g := fun y : ℝ => y) ?_
    continuousOn_id hne
  refine ContinuousOn.pow (f := fun y : ℝ => 3 - y - 2 * y⁻¹) ?_ j
  refine ContinuousOn.sub (f := fun y : ℝ => 3 - y) (g := fun y : ℝ => 2 * y⁻¹) (by fun_prop) ?_
  exact continuousOn_const.mul (continuousOn_inv₀.mono fun y hy => hne y hy)

lemma integrable (j : ℕ) : IntervalIntegrable (fun y => g y ^ j / y) MeasureTheory.volume 1 2 :=
  (contOn j).intervalIntegrable

lemma hasDerivAt_g {y : ℝ} (hy : y ≠ 0) : HasDerivAt g (-1 + 2 * (y ^ 2)⁻¹) y := by
  have := ((hasDerivAt_const y (3 : ℝ)).sub (hasDerivAt_id y)).sub
    ((hasDerivAt_inv hy).const_mul 2)
  have e : (-1 + 2 * (y ^ 2)⁻¹ : ℝ) = 0 - 1 - 2 * -(y ^ 2)⁻¹ := by ring
  rw [e]; exact this

lemma hasDerivAt_h {y : ℝ} (hy : y ≠ 0) : HasDerivAt h (1 + 2 * (y ^ 2)⁻¹) y := by
  have := (hasDerivAt_id y).sub ((hasDerivAt_inv hy).const_mul 2)
  have e : (1 + 2 * (y ^ 2)⁻¹ : ℝ) = 1 - 2 * -(y ^ 2)⁻¹ := by ring
  rw [e]; exact this

/-- The exact derivative behind the recurrence. -/
lemma hasDerivAt_phi (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun y => g y ^ (k + 1) * h y)
      ((-(k + 2 : ℝ)) * (g y ^ (k + 2) / y) + 3 * (2 * k + 3) * (g y ^ (k + 1) / y) -
        (k + 1) * (g y ^ k / y)) y := by
  have := ((hasDerivAt_g hy).pow (k + 1)).mul (hasDerivAt_h hy)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  have r1 : (-1 + 2 * (y ^ 2)⁻¹ : ℝ) = -(h y) / y := by unfold h; field_simp; ring
  have r2 : (1 + 2 * (y ^ 2)⁻¹ : ℝ) = (3 - g y) / y := by unfold g; field_simp; ring
  have r3 : h y ^ 2 = g y ^ 2 - 6 * g y + 1 := by unfold g h; field_simp; ring
  rw [r1, r2]
  push_cast
  linear_combination (-((k : ℝ) + 1) * g y ^ k / y) * r3

lemma g_one : g 1 = 0 := by norm_num [g]
lemma g_two : g 2 = 0 := by norm_num [g]

/-- The `padePair` recurrence for the error integrals. -/
theorem E_rec (k : ℕ) :
    (k + 2 : ℝ) * E (k + 2) = 3 * (2 * k + 3) * E (k + 1) - (k + 1) * E k := by
  have hftc := integral_eq_sub_of_hasDerivAt
    (fun y hy => hasDerivAt_phi k (pos_of_mem hy).ne')
    ((((integrable (k + 2)).const_mul _).add ((integrable (k + 1)).const_mul _)).sub
      ((integrable k).const_mul _))
  simp only [g_one, g_two, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self] at hftc
  rw [integral_sub (((integrable (k + 2)).const_mul _).add ((integrable (k + 1)).const_mul _))
    ((integrable k).const_mul _), integral_add ((integrable (k + 2)).const_mul _)
    ((integrable (k + 1)).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul] at hftc
  unfold E
  linarith

theorem E_zero : E 0 = Real.log 2 := by
  unfold E
  simp only [pow_zero, one_div]
  rw [integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem E_one : E 1 = 3 * Real.log 2 - 2 := by
  have hd : ∀ y ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun y => 3 * Real.log y - y + 2 * y⁻¹) (g y ^ 1 / y) y := by
    intro y hy
    have hy0 := (pos_of_mem hy).ne'
    have := (((Real.hasDerivAt_log hy0).const_mul 3).sub (hasDerivAt_id y)).add
      ((hasDerivAt_inv hy0).const_mul 2)
    have key : g y ^ 1 / y = 3 * y⁻¹ - 1 + 2 * -(y ^ 2)⁻¹ := by
      unfold g; field_simp; ring
    rw [key]; exact this
  unfold E
  rw [integral_eq_sub_of_hasDerivAt hd (integrable 1)]
  norm_num

/-- The error integral is the Padé form: `E k = A_k ln 2 - B_k`. -/
theorem E_eq (k : ℕ) :
    E k = ((padePair k).1 : ℝ) * Real.log 2 - ((padePair k).2 : ℝ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [padePair, E_zero]
    | 1, _ => simp [padePair, E_one]
    | m + 2, ih =>
      have h0 := ih m (by omega)
      have h1 := ih (m + 1) (by omega)
      have hr := E_rec m
      have hm : (m + 2 : ℝ) ≠ 0 := by positivity
      have hE : E (m + 2) = (3 * (2 * m + 3) * E (m + 1) - (m + 1) * E m) / (m + 2) := by
        rw [eq_div_iff hm]; linarith
      rw [hE, h0, h1]
      simp only [padePair]
      push_cast
      field_simp
      ring

theorem E_pos (k : ℕ) : 0 < E k := by
  apply intervalIntegral_pos_of_pos_on (integrable k) _ (by norm_num)
  intro y hy
  exact div_pos (pow_pos (g_pos hy.1 hy.2) k) (by linarith [hy.1])

/-- The sharp envelope `E k ≤ (2/11)^k ln 2`. -/
theorem E_le (k : ℕ) : E k ≤ (2 / 11 : ℝ) ^ k * Real.log 2 := by
  have hc : IntervalIntegrable (fun y : ℝ => (2 / 11 : ℝ) ^ k / y) MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id fun y hy => (pos_of_mem hy).ne'
  have hm := integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) (integrable k) hc
    (fun y hy => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (g_nonneg hy.1 hy.2) (g_le hy.1) k) (by linarith [hy.1]))
  have hI : ∫ y in (1 : ℝ)..2, (2 / 11 : ℝ) ^ k / y = (2 / 11 : ℝ) ^ k * Real.log 2 := by
    simp only [div_eq_mul_inv]
    rw [integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  unfold E; linarith

/-- The sharp pointwise bound: `max g = 3 - 2√2`, attained at `y = √2` (AM-GM). -/
lemma g_le_sharp {y : ℝ} (h1 : 1 ≤ y) : g y ≤ 3 - 2 * Real.sqrt 2 := by
  have hy : 0 < y := by linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [g_eq hy.ne', div_le_iff₀ hy]
  nlinarith [sq_nonneg (y - Real.sqrt 2)]

/-- The sharp-rate envelope `E k ≤ (3 - 2√2)^k ln 2`; the rate is the true one,
since `E k (3 - 2√2)^-k` decays only polynomially (numerics: 0.11 at `k = 30`). -/
theorem E_le_sharp (k : ℕ) : E k ≤ (3 - 2 * Real.sqrt 2) ^ k * Real.log 2 := by
  have hc : IntervalIntegrable (fun y : ℝ => (3 - 2 * Real.sqrt 2) ^ k / y)
      MeasureTheory.volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.div continuousOn_id fun y hy => (pos_of_mem hy).ne'
  have hm := integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) (integrable k) hc
    (fun y hy => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (g_nonneg hy.1 hy.2) (g_le_sharp hy.1) k) (by linarith [hy.1]))
  have hI : ∫ y in (1 : ℝ)..2, (3 - 2 * Real.sqrt 2) ^ k / y =
      (3 - 2 * Real.sqrt 2) ^ k * Real.log 2 := by
    simp only [div_eq_mul_inv]
    rw [integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  unfold E; linarith

/-- The Padé form `A_k ln 2 - B_k` lies in `(0, (2/11)^k]`. -/
theorem padeForm_bounds (k : ℕ) :
    0 < ((padePair k).1 : ℝ) * Real.log 2 - ((padePair k).2 : ℝ) ∧
      ((padePair k).1 : ℝ) * Real.log 2 - ((padePair k).2 : ℝ) ≤ (2 / 11 : ℝ) ^ k := by
  rw [← E_eq]
  refine ⟨E_pos k, (E_le k).trans ?_⟩
  have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have : 0 < (2 / 11 : ℝ) ^ k := by positivity
  nlinarith

/-- The screen's classical input, now proved. -/
theorem padeErrorEnvelope : PadeErrorEnvelope := by
  intro n
  obtain ⟨hp, hle⟩ := padeForm_bounds n
  refine ⟨hp, hle.trans ?_⟩
  rw [one_div, ← inv_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

end NormalNumbers.LnTwoRoutes.PadeError
