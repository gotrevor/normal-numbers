/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MetricFibCover

/-!
# Weighted gap threshold and two-valued occupancy

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The gap threshold of `MetricFibCover.gap_forces` works for ANY finite family of points with
nonnegative weights, the total mass replacing `M`.  So a variance failure under one
weighting cannot exclude coverage: another weighting (or a subfamily) of the same phases may pass.
* `wgap_forces`: points `x i`, weights `a i ≥ 0`, mass `A`, weighted count
  `wcnt t = Σ a i · win w (x i - t)`.  If no positive-weight point lies in an open arc of length
  `2w` (`0 < w ≤ 1`), then `∫₀¹ (wcnt - A w)² ≥ w (A w)²`.
* `wcover_of_lt`: if `∫₀¹ (wcnt - A w)² < w (A w)²`, every closed arc of length `2w` contains a
  positive-weight point.
* `two_value`: if `∫₀¹ Y = 0` and `Y` takes only the values `α, β`, then `∫₀¹ Y² = -α β`;
  `two_value_le`: for the values `-f, 1 - f` this is `f (1 - f) ≤ 1/4`.  This is the occupancy
  bound for a family whose sliding counts take two consecutive values.

**POSITIVE (kernel), general.**  Scope: interfaces; the exact grid example at
`θ_s = 1/(4^s - 1)` (full uniform family fails the threshold while a column subfamily passes) is
the motivating separation, not yet formalized here.
-/

namespace NormalNumbers.SqrtTwoRoutes.WeightedGap
open MeasureTheory Filter Finset MetricFibCover

variable {ι : Type*}

/-- Weighted sliding window count. -/
noncomputable def wcnt (F : Finset ι) (a x : ι → ℝ) (w t : ℝ) : ℝ :=
  ∑ i ∈ F, a i * win w (x i - t)

theorem wcnt_per (F : Finset ι) (a x : ι → ℝ) (w : ℝ) : Function.Periodic (wcnt F a x w) 1 := by
  intro t; unfold wcnt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show x i - (t + 1) = x i - t + ((-1 : ℤ) : ℝ) by push_cast; ring, win_add_intCast]

theorem wcnt_meas (F : Finset ι) (a x : ι → ℝ) (w : ℝ) : Measurable (wcnt F a x w) := by
  unfold wcnt
  exact Finset.measurable_sum _ (fun i _ =>
    measurable_const.mul ((win_meas w).comp (measurable_const.sub measurable_id)))

theorem wcnt_abs (F : Finset ι) (a x : ι → ℝ) (w t : ℝ) :
    |wcnt F a x w t| ≤ ∑ i ∈ F, |a i| := by
  unfold wcnt
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul, abs_of_nonneg (win_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (win_le_one _ _)

theorem wdev_ii (F : Finset ι) (a x : ι → ℝ) (w c p q : ℝ) :
    IntervalIntegrable (fun t => (wcnt F a x w t - c)^2) volume p q := by
  refine ii_of_bdd (((wcnt_meas F a x w).sub measurable_const).pow_const 2)
    (C := (∑ i ∈ F, |a i| + |c|)^2) (fun t => ?_) p q
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 := wcnt_abs F a x w t
  have h2 : |wcnt F a x w t - c| ≤ ∑ i ∈ F, |a i| + |c| :=
    (abs_sub _ _).trans (add_le_add h1 le_rfl)
  calc (wcnt F a x w t - c)^2 = |wcnt F a x w t - c|^2 := (sq_abs _).symm
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- **Weighted gap threshold.** -/
theorem wgap_forces (F : Finset ι) (a x : ι → ℝ) {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1)
    (ha : ∀ i ∈ F, 0 ≤ a i) (u : ℝ)
    (hgap : ∀ i ∈ F, 0 < a i → ∀ k : ℤ, ¬ (u < x i + k ∧ x i + k < u + 2 * w)) :
    w * ((∑ i ∈ F, a i) * w)^2 ≤ ∫ t in (0:ℝ)..1, (wcnt F a x w t - (∑ i ∈ F, a i) * w)^2 := by
  set A := ∑ i ∈ F, a i
  have hper : Function.Periodic (fun t => (wcnt F a x w t - A * w)^2) 1 := by
    intro t; simp only [wcnt_per F a x w t]
  have hp := hper.intervalIntegral_add_eq u 0
  rw [zero_add] at hp
  rw [← hp]
  have hzero : ∀ t ∈ Set.Ioc u (u + w), wcnt F a x w t = 0 := by
    intro t ht
    unfold wcnt
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rcases (ha i hi).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · unfold win
      rw [if_neg, mul_zero]
      intro hf
      apply hgap i hi h (-⌊x i - t⌋)
      have hfr := Int.fract_nonneg (x i - t)
      have hdef : Int.fract (x i - t) = x i - t - ⌊x i - t⌋ := rfl
      push_cast
      constructor <;> linarith [ht.1, ht.2]
  calc w * (A * w)^2 = ∫ t in u..u + w, (A * w)^2 := by
        rw [intervalIntegral.integral_const]; simp
    _ = ∫ t in u..u + w, (wcnt F a x w t - A * w)^2 := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall (fun t ht => ?_)
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [hzero t ht]; ring
    _ ≤ ∫ t in u..u + 1, (wcnt F a x w t - A * w)^2 :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (Eventually.of_forall (fun t => sq_nonneg _)) (wdev_ii F a x w _ u (u + 1))

/-- **Weighted certificate**: a small weighted variance puts a positive-weight point in every
closed arc of length `2w`. -/
theorem wcover_of_lt (F : Finset ι) (a x : ι → ℝ) {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1)
    (ha : ∀ i ∈ F, 0 ≤ a i)
    (hV : (∫ t in (0:ℝ)..1, (wcnt F a x w t - (∑ i ∈ F, a i) * w)^2) <
      w * ((∑ i ∈ F, a i) * w)^2) (z : ℝ) :
    ∃ i ∈ F, 0 < a i ∧ ∃ k : ℤ, z ≤ x i + k ∧ x i + k ≤ z + 2 * w := by
  by_contra hno
  refine absurd (wgap_forces F a x h0 h1 ha z (fun i hi hai k hk => hno ⟨i, hi, hai, k,
    hk.1.le, hk.2.le⟩)) (not_le.2 hV)

/-- **Two-valued variance**: mean zero and two values force `∫ Y² = -α β`. -/
theorem two_value {Y : ℝ → ℝ} (hY : IntervalIntegrable Y volume 0 1)
    (hmean : (∫ t in (0:ℝ)..1, Y t) = 0) {α β : ℝ} (hv : ∀ t, (Y t - α) * (Y t - β) = 0) :
    (∫ t in (0:ℝ)..1, (Y t)^2) = -(α * β) := by
  have e : (fun t => (Y t)^2) = fun t => (α + β) * Y t - α * β := by
    funext t; have := hv t; linear_combination this
  rw [e, intervalIntegral.integral_sub (hY.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hmean, intervalIntegral.integral_const]
  simp

theorem two_value_le {Y : ℝ → ℝ} (hY : IntervalIntegrable Y volume 0 1)
    (hmean : (∫ t in (0:ℝ)..1, Y t) = 0) {f : ℝ} (hv : ∀ t, (Y t + f) * (Y t - (1 - f)) = 0) :
    (∫ t in (0:ℝ)..1, (Y t)^2) ≤ 1/4 := by
  rw [two_value hY hmean (α := -f) (β := 1 - f) (fun t => by
    have := hv t; rw [sub_neg_eq_add]; exact this)]
  nlinarith [sq_nonneg (f - 1/2)]

end NormalNumbers.SqrtTwoRoutes.WeightedGap
