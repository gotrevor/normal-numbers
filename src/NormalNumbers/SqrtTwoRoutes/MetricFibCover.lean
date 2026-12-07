/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BaseMean
import NormalNumbers.SqrtTwoRoutes.FibWitness

/-!
# Almost every base has linear-length fibbinary covers

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Labels
`Fv S = Σ_(j ∈ S) 4^j`, `S ⊆ range r`, `M = 2^r` phases `Fv S θ`.
* `overlap`: for window indicators `win w z = [fract z < w]`, `w ≤ 1/2`,
  `∫₀¹ win w (x - t) win w (y - t) dt = triangle w (x - y)` (exact interval computation).
* `var_eq`: `∫₀¹ (cnt θ r w t - M w)² dt = V θ r w`, the triangular pair statistic of
  `BaseMean.variance_mean`, whose base average is `M w (1 - w)` (`V_mean`).
* `gap_forces`: if no phase lies in an open arc of length `2w`, then `V ≥ w (M w)²` (every window
  starting in a length-`w` arc is empty).  No independence of phases and no fourth moment.
* `markov`: `|{θ ∈ (0,1] : V ≥ w (M w)²}| ≤ (1 - w)/(M w²)`.
* `ae_linear_cover`: with `w = 2^-(m+6)`, `r = 3 (m + 6)` the bound is `≤ 2^-m`, summable, so by
  Borel-Cantelli, for a.e. `θ ∈ (0,1]` and all large `m`, every closed arc of length `2^-(m+5)`
  meets some `Fv S θ`, `S ⊆ range (3 (m + 6))`.  `ae_linear_fib_cover`: the same with no-11
  labels `F < 2^(6 (m + 6))`, i.e. LINEAR bit length in `m`.

**POSITIVE (kernel), unconditional, metric.**  Scope: almost every base, NOT `1/√2`; it
separates the typical-base coverage question from the fixed-base input (for `1/√2` the
`FibSST`/`FibDensitySST` hypotheses stay OPEN).  It neither uses nor implies any statement at a
specific algebraic base.
-/

namespace NormalNumbers.SqrtTwoRoutes.MetricFibCover
open MeasureTheory Filter Finset Set BaseMean

/-- The window indicator: `z mod 1 ∈ [0, w)`. -/
noncomputable def win (w z : ℝ) : ℝ := if Int.fract z < w then 1 else 0

theorem win_per (w : ℝ) : Function.Periodic (win w) 1 := by
  intro z; simp [win, Int.fract_add_one]

theorem win_add_intCast (w z : ℝ) (k : ℤ) : win w (z + k) = win w z := by
  simp [win, Int.fract_add_intCast]

theorem win_meas (w : ℝ) : Measurable (win w) :=
  Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

theorem win_nonneg (w z : ℝ) : 0 ≤ win w z := by unfold win; split_ifs <;> norm_num

theorem win_le_one (w z : ℝ) : win w z ≤ 1 := by unfold win; split_ifs <;> norm_num

theorem win_mul_self (w z : ℝ) : win w z * win w z = win w z := by
  unfold win; split_ifs <;> norm_num

/-- Bounded measurable functions are interval integrable. -/
theorem ii_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (by simp) hf.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

theorem ii_win2 (w d a b : ℝ) :
    IntervalIntegrable (fun s => win w s * win w (s + d)) volume a b := by
  refine ii_of_bdd ((win_meas w).mul ((win_meas w).comp (measurable_add_const d))) (C := 1)
    (fun x => ?_) a b
  show |win w x * win w (x + d)| ≤ 1
  rw [abs_of_nonneg (mul_nonneg (win_nonneg _ _) (win_nonneg _ _))]
  exact mul_le_one₀ (win_le_one _ _) (win_nonneg _ _) (win_le_one _ _)

/-- Pointwise window product for `0 ≤ d ≤ 1/2`, on `(0, 1)`. -/
theorem pt_pos {w d s : ℝ} (hh : w ≤ 1/2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1/2) (s0 : 0 < s) (s1 : s < 1) :
    win w s * win w (s + d) = (Set.Ico 0 (w - d)).indicator 1 s := by
  have fs : Int.fract s = s := Int.fract_eq_self.2 ⟨s0.le, s1⟩
  simp only [Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
  unfold win; rw [fs]
  rcases lt_or_ge (s + d) 1 with h1 | h1
  · rw [Int.fract_eq_self.2 ⟨by linarith, h1⟩]
    by_cases ha : s < w - d
    · rw [if_pos (show s < w by linarith), if_pos (show s + d < w by linarith),
        if_pos (show 0 ≤ s ∧ s < w - d from ⟨s0.le, ha⟩)]; norm_num
    · rw [if_neg (show ¬ (0 ≤ s ∧ s < w - d) from fun h => ha h.2)]
      by_cases hb : s < w
      · rw [if_pos hb, if_neg (show ¬ s + d < w from not_lt.2 (by linarith))]; norm_num
      · rw [if_neg hb]; norm_num
  · rw [if_neg (show ¬ s < w from not_lt.2 (by linarith)),
      if_neg (show ¬ (0 ≤ s ∧ s < w - d) from fun h => by linarith [h.2])]; norm_num

/-- Pointwise window product for `-1/2 ≤ d < 0`, on `(0, 1)`. -/
theorem pt_neg {w d s : ℝ} (hh : w ≤ 1/2) (hd0 : d < 0) (hd1 : -(1/2) ≤ d) (s0 : 0 < s)
    (s1 : s < 1) : win w s * win w (s + d) = (Set.Ico (-d) w).indicator 1 s := by
  have fs : Int.fract s = s := Int.fract_eq_self.2 ⟨s0.le, s1⟩
  simp only [Set.indicator_apply, Set.mem_Ico, Pi.one_apply]
  unfold win; rw [fs]
  rcases le_or_gt 0 (s + d) with h1 | h1
  · rw [Int.fract_eq_self.2 ⟨h1, by linarith⟩]
    by_cases hb : s < w
    · rw [if_pos hb, if_pos (show s + d < w by linarith),
        if_pos (show -d ≤ s ∧ s < w from ⟨by linarith, hb⟩)]; norm_num
    · rw [if_neg hb, if_neg (show ¬ (-d ≤ s ∧ s < w) from fun h => hb h.2)]; norm_num
  · have : Int.fract (s + d) = s + d + 1 := by
      rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [this, if_neg (show ¬ (-d ≤ s ∧ s < w) from fun h => by linarith [h.1])]
    by_cases hb : s < w
    · rw [if_pos hb, if_neg (show ¬ s + d + 1 < w from not_lt.2 (by linarith))]; norm_num
    · rw [if_neg hb]; norm_num

theorem int_indicator {w d a b : ℝ} (hval : ∀ s ∈ Ioo (0:ℝ) 1,
    (fun s => win w s * win w (s + d)) s = (Set.Ico a b).indicator 1 s) :
    (∫ s in (0:ℝ)..1, win w s * win w (s + d)) = volume.real (Set.Ico a b ∩ Ioo 0 1) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hval, integral_indicator_one measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico]

/-- Overlap of two windows at displacement `d`, `|d| ≤ 1/2`. -/
theorem core {w : ℝ} (hh : w ≤ 1/2) {d : ℝ} (hd : |d| ≤ 1/2) :
    (∫ s in (0:ℝ)..1, win w s * win w (s + d)) = max (w - |d|) 0 := by
  have hd' := abs_le.mp hd
  rcases le_or_gt 0 d with hd0 | hd0
  · rw [int_indicator (fun s hs => pt_pos hh hd0 hd'.2 hs.1 hs.2)]
    have hs : Set.Ico 0 (w - d) ∩ Ioo 0 1 = Ioo 0 (w - d) := by
      ext s; simp only [mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]; constructor
      · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1, by linarith⟩
    rw [hs, Real.volume_real_Ioo, abs_of_nonneg hd0, sub_zero]
  · rw [int_indicator (fun s hs => pt_neg hh hd0 hd'.1 hs.1 hs.2)]
    have hs : Set.Ico (-d) w ∩ Ioo 0 1 = Set.Ico (-d) w := by
      ext s; simp only [mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]; constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩
    rw [hs, Real.volume_real_Ico, abs_of_neg hd0]

theorem triangle_neg (w a : ℝ) : triangle w (-a) = triangle w a := by
  unfold triangle
  rw [show ((-a : ℝ) : UnitAddCircle) = -((a : ℝ) : UnitAddCircle) from rfl, norm_neg]

theorem triangle_eq (w d : ℝ) : triangle w d = max (w - |d - round d|) 0 := by
  unfold triangle
  rw [AddCircle.norm_eq]; simp

/-- **Pair overlap**: the `t`-average of two window indicators is the triangle kernel. -/
theorem overlap {w : ℝ} (hh : w ≤ 1/2) (x y : ℝ) :
    (∫ t in (0:ℝ)..1, win w (x - t) * win w (y - t)) = triangle w (x - y) := by
  set d := y - x with hd
  set f : ℝ → ℝ := fun s => win w s * win w (s + d) with hf
  have hper : Function.Periodic f 1 := by
    intro s; simp only [hf]; rw [show s + 1 + d = s + d + 1 by ring, win_per, win_per]
  have e : (fun t => win w (x - t) * win w (y - t)) = fun t => f (x - t) := by
    funext t; simp only [hf]; congr 2; ring
  rw [e, intervalIntegral.integral_comp_sub_left (fun s => f s) x, sub_zero]
  have hs := hper.intervalIntegral_add_eq (x - 1) 0
  rw [show x - 1 + 1 = x by ring, zero_add] at hs
  rw [hs]
  have hd0 : f = fun s => win w s * win w (s + (d - round d)) := by
    funext s; simp only [hf]
    rw [show s + d = s + (d - round d) + ((round d : ℤ) : ℝ) by ring, win_add_intCast]
  rw [hd0, core hh (abs_sub_round d), ← triangle_eq, ← triangle_neg, hd, neg_sub]

theorem ii_a (w x a b : ℝ) : IntervalIntegrable (fun t => win w (x - t)) volume a b :=
  ii_of_bdd ((win_meas w).comp (measurable_const.sub measurable_id)) (C := 1)
    (fun t => by
      show |win w (x - t)| ≤ 1
      rw [abs_of_nonneg (win_nonneg _ _)]; exact win_le_one _ _) a b

theorem ii_ab (w x y a b : ℝ) :
    IntervalIntegrable (fun t => win w (x - t) * win w (y - t)) volume a b :=
  ii_of_bdd (((win_meas w).comp (measurable_const.sub measurable_id)).mul
    ((win_meas w).comp (measurable_const.sub measurable_id))) (C := 1)
    (fun t => by
      show |win w (x - t) * win w (y - t)| ≤ 1
      rw [abs_of_nonneg (mul_nonneg (win_nonneg _ _) (win_nonneg _ _))]
      exact mul_le_one₀ (win_le_one _ _) (win_nonneg _ _) (win_le_one _ _)) a b

theorem win_int {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (x : ℝ) :
    (∫ t in (0:ℝ)..1, win w (x - t)) = w := by
  have := overlap hh x x
  simp only [win_mul_self, sub_self] at this
  rw [this]; simp [triangle, max_eq_left h0]

theorem pair_int {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (x y : ℝ) :
    (∫ t in (0:ℝ)..1, (win w (x - t) * win w (y - t) - w * win w (x - t) - w * win w (y - t)
      + w^2)) = triangle w (x - y) - w^2 := by
  rw [intervalIntegral.integral_add (((ii_ab w x y 0 1).sub ((ii_a w x 0 1).const_mul w)).sub
      ((ii_a w y 0 1).const_mul w)) intervalIntegrable_const,
    intervalIntegral.integral_sub ((ii_ab w x y 0 1).sub ((ii_a w x 0 1).const_mul w))
      ((ii_a w y 0 1).const_mul w),
    intervalIntegral.integral_sub (ii_ab w x y 0 1) ((ii_a w x 0 1).const_mul w),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, overlap hh,
    win_int h0 hh, win_int h0 hh, intervalIntegral.integral_const]
  simp; ring

/-- Window count of the `2^r` even-position labels `Fv S`, `S ⊆ range r`. -/
noncomputable def cnt (θ : ℝ) (r : ℕ) (w t : ℝ) : ℝ :=
  ∑ S ∈ (range r).powerset, win w ((PrimeAvgDecay.Fv S : ℝ) * θ - t)

/-- The triangular pair statistic of `BaseMean.variance_mean`. -/
noncomputable def V (θ : ℝ) (r : ℕ) (w : ℝ) : ℝ :=
  ∑ S ∈ (range r).powerset, ∑ T ∈ (range r).powerset,
    (triangle w (((PrimeAvgDecay.Fv S : ℝ) - PrimeAvgDecay.Fv T) * θ) - w^2)

theorem sq_expand {ι : Type*} (X : Finset ι) (a : ι → ℝ) (w : ℝ) :
    (∑ i ∈ X, a i - X.card * w)^2 =
      ∑ i ∈ X, ∑ j ∈ X, (a i * a j - w * a i - w * a j + w^2) := by
  have h1 : ∑ i ∈ X, ∑ j ∈ X, a i * a j = (∑ i ∈ X, a i)^2 := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∑ i ∈ X, ∑ j ∈ X, w * a i = X.card * w * ∑ i ∈ X, a i := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h3 : ∑ i ∈ X, ∑ j ∈ X, w * a j = X.card * w * ∑ i ∈ X, a i := by
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have h4 : ∑ i ∈ X, ∑ j ∈ X, w^2 = (X.card : ℝ)^2 * w^2 := by
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]; ring

/-- The summand of the expanded squared deviation. -/
noncomputable def term (θ w : ℝ) (S T : Finset ℕ) (t : ℝ) : ℝ :=
  win w ((PrimeAvgDecay.Fv S : ℝ) * θ - t) * win w ((PrimeAvgDecay.Fv T : ℝ) * θ - t)
    - w * win w ((PrimeAvgDecay.Fv S : ℝ) * θ - t)
    - w * win w ((PrimeAvgDecay.Fv T : ℝ) * θ - t) + w^2

theorem term_ii (θ w : ℝ) (S T : Finset ℕ) (a b : ℝ) :
    IntervalIntegrable (term θ w S T) volume a b :=
  (((ii_ab w _ _ a b).sub ((ii_a w _ a b).const_mul w)).sub
    ((ii_a w _ a b).const_mul w)).add intervalIntegrable_const

theorem dev_sq_eq (θ : ℝ) (r : ℕ) (w t : ℝ) :
    (cnt θ r w t - 2^r * w)^2 =
      ∑ S ∈ (range r).powerset, ∑ T ∈ (range r).powerset, term θ w S T t := by
  have hc : (((range r).powerset.card : ℕ) : ℝ) = 2^r := by
    rw [Finset.card_powerset, Finset.card_range]; push_cast; ring
  unfold cnt term; rw [← hc]; exact sq_expand _ _ w

theorem inner_ii (θ w : ℝ) (r : ℕ) (S : Finset ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => ∑ T ∈ (range r).powerset, term θ w S T t) volume a b := by
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (range r).powerset
    (fun T _ => term_ii θ w S T a b)
  simpa [Finset.sum_fn] using this

theorem dev_ii (θ : ℝ) (r : ℕ) (w a b : ℝ) :
    IntervalIntegrable (fun t => (cnt θ r w t - 2^r * w)^2) volume a b := by
  simp_rw [dev_sq_eq]
  have := IntervalIntegrable.sum (μ := volume) (a := a) (b := b) (range r).powerset
    (fun S _ => inner_ii θ w r S a b)
  simpa [Finset.sum_fn] using this

/-- **Variance identity**: the `t`-integrated squared window deviation is the pair statistic. -/
theorem var_eq {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (θ : ℝ) (r : ℕ) :
    (∫ t in (0:ℝ)..1, (cnt θ r w t - 2^r * w)^2) = V θ r w := by
  simp_rw [dev_sq_eq]
  rw [intervalIntegral.integral_finsetSum (fun S _ => inner_ii θ w r S 0 1)]
  unfold V
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun T _ => term_ii θ w S T 0 1)]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  unfold term
  rw [pair_int h0 hh, sub_mul]

theorem V_nonneg {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (θ : ℝ) (r : ℕ) : 0 ≤ V θ r w := by
  rw [← var_eq h0 hh]
  exact intervalIntegral.integral_nonneg zero_le_one (fun t _ => sq_nonneg _)

theorem cnt_per (θ : ℝ) (r : ℕ) (w : ℝ) : Function.Periodic (cnt θ r w) 1 := by
  intro t; unfold cnt
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [show (PrimeAvgDecay.Fv S : ℝ) * θ - (t + 1) =
    (PrimeAvgDecay.Fv S : ℝ) * θ - t + ((-1 : ℤ) : ℝ) by push_cast; ring, win_add_intCast]

/-- **A gap forces a large pair statistic**: if no label phase lies in the open arc
`(u, u + 2w)`, every window starting in `(u, u + w]` is empty. -/
theorem gap_forces {w : ℝ} (h0 : 0 < w) (hh : w ≤ 1/2) (θ : ℝ) (r : ℕ) (u : ℝ)
    (hgap : ∀ S ∈ (range r).powerset, ∀ k : ℤ,
      ¬ (u < (PrimeAvgDecay.Fv S : ℝ) * θ + k ∧ (PrimeAvgDecay.Fv S : ℝ) * θ + k < u + 2 * w)) :
    w * (2^r * w)^2 ≤ V θ r w := by
  rw [← var_eq h0.le hh]
  have hper : Function.Periodic (fun t => (cnt θ r w t - 2^r * w)^2) 1 := by
    intro t; simp only [cnt_per θ r w t]
  have h1 := hper.intervalIntegral_add_eq u 0
  rw [zero_add] at h1
  rw [← h1]
  have hzero : ∀ t ∈ Set.Ioc u (u + w), cnt θ r w t = 0 := by
    intro t ht
    unfold cnt
    refine Finset.sum_eq_zero (fun S hS => ?_)
    unfold win
    rw [if_neg]
    intro hf
    apply hgap S hS (-⌊(PrimeAvgDecay.Fv S : ℝ) * θ - t⌋)
    have hfr := Int.fract_nonneg ((PrimeAvgDecay.Fv S : ℝ) * θ - t)
    have hdef : Int.fract ((PrimeAvgDecay.Fv S : ℝ) * θ - t) =
        (PrimeAvgDecay.Fv S : ℝ) * θ - t - ⌊(PrimeAvgDecay.Fv S : ℝ) * θ - t⌋ := rfl
    push_cast
    constructor <;> linarith [ht.1, ht.2]
  calc w * (2^r * w)^2 = ∫ t in u..u + w, (2^r * w)^2 := by
        rw [intervalIntegral.integral_const]; simp
    _ = ∫ t in u..u + w, (cnt θ r w t - 2^r * w)^2 := by
        apply intervalIntegral.integral_congr_ae
        refine Eventually.of_forall (fun t ht => ?_)
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [hzero t ht]; ring
    _ ≤ ∫ t in u..u + 1, (cnt θ r w t - 2^r * w)^2 :=
        intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
          (Eventually.of_forall (fun t => sq_nonneg _)) (dev_ii θ r w u (u + 1))

theorem V_cont (r : ℕ) (w : ℝ) : Continuous (fun θ => V θ r w) := by
  unfold V
  exact continuous_finsetSum _ (fun S _ => continuous_finsetSum _ (fun T _ =>
    ((triangle_cont w).comp (continuous_const.mul continuous_id)).sub continuous_const))

theorem V_mean {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (r : ℕ) :
    (∫ θ in (0:ℝ)..1, V θ r w) = 2^r * w * (1 - w) := by
  have := variance_mean r h0 hh
  simpa [V] using this

/-- **Markov at the first moment**: the base measure of a large pair statistic. -/
theorem markov {w : ℝ} (h0 : 0 < w) (hh : w ≤ 1/2) (r : ℕ) :
    volume.real ({θ | w * (2^r * w)^2 ≤ V θ r w} ∩ Ioc 0 1) ≤ (1 - w) / (2^r * w^2) := by
  set ε := w * (2^r * w)^2 with hε
  have hεpos : 0 < ε := by positivity
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Ioc (0:ℝ) 1))
    (f := fun θ => V θ r w) (Eventually.of_forall (fun θ => V_nonneg h0.le hh θ r))
    ((V_cont r w).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ε
  rw [← intervalIntegral.integral_of_le zero_le_one, V_mean h0.le hh,
    measureReal_restrict_apply (measurableSet_le continuous_const.measurable
      (V_cont r w).measurable)] at hm
  rw [le_div_iff₀ (by positivity)]
  have : volume.real ({θ | ε ≤ V θ r w} ∩ Ioc 0 1) * ε ≤ 2^r * w * (1 - w) := by linarith
  have e : ε = (2^r * w^2) * (2^r * w) := by rw [hε]; ring
  rw [e, ← mul_assoc] at this
  have hp : (0:ℝ) < 2^r * w := by positivity
  nlinarith [this]

/-- The exceptional bases at scale `m`: `w = 2^-(m+6)`, `r = 3 (m + 6)`. -/
def bad (m : ℕ) : Set ℝ :=
  {θ | (1 / 2^(m+6) : ℝ) * (2^(3*(m+6)) * (1 / 2^(m+6)))^2 ≤ V θ (3*(m+6)) (1 / 2^(m+6))}

theorem w_pos (m : ℕ) : (0:ℝ) < 1 / 2^(m+6) := by positivity

theorem w_le (m : ℕ) : (1 / 2^(m+6) : ℝ) ≤ 1/2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (2:ℝ)^1 ≤ 2^(m+6) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem bad_le (m : ℕ) :
    volume.real (bad m ∩ Ioc 0 1) ≤ (1/2 : ℝ)^m := by
  have hm := markov (w_pos m) (w_le m) (3*(m+6))
  refine hm.trans ?_
  have e : (2:ℝ)^(3*(m+6)) * (1 / 2^(m+6))^2 = 2^(m+6) := by
    rw [show 3*(m+6) = (m+6) + (m+6) + (m+6) by ring, pow_add, pow_add]; field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : (0:ℝ) ≤ 1 / 2^(m+6) := (w_pos m).le
  have h2 : (1/2 : ℝ)^m * 2^(m+6) = 64 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  linarith

theorem bad_sum : (∑' m, (volume.restrict (Ioc (0:ℝ) 1)) (bad m)) ≠ ⊤ := by
  have hle : ∀ m, (volume.restrict (Ioc (0:ℝ) 1)) (bad m) ≤ ENNReal.ofReal ((1/2 : ℝ)^m) := by
    intro m
    have hmeas : MeasurableSet (bad m) :=
      measurableSet_le continuous_const.measurable (V_cont _ _).measurable
    rw [Measure.restrict_apply hmeas]
    rw [← ofReal_measureReal (measure_ne_top_of_subset inter_subset_right
      (by simp : volume (Ioc (0:ℝ) 1) ≠ ⊤))]
    exact ENNReal.ofReal_le_ofReal (bad_le m)
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geometric_two]
  exact ENNReal.ofReal_ne_top

/-- **Almost every base has linear-length even-position covers.**  For Lebesgue-a.e.
`θ ∈ (0, 1]`, for all large `m`, every closed arc of length `2^-(m+5)` meets a phase `Fv S θ`
with `S ⊆ range (3 (m + 6))`. -/
theorem ae_linear_cover :
    ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ᶠ m in atTop, ∀ x : ℝ,
      ∃ S ∈ (range (3*(m+6))).powerset, ∃ k : ℤ,
        x ≤ (PrimeAvgDecay.Fv S : ℝ) * θ + k ∧
          (PrimeAvgDecay.Fv S : ℝ) * θ + k ≤ x + 1/2^(m+5) := by
  filter_upwards [ae_eventually_notMem bad_sum] with θ hθ
  filter_upwards [hθ] with m hm x
  by_contra hno
  apply hm
  refine gap_forces (w_pos m) (w_le m) θ _ x (fun S hS k hk => hno ⟨S, hS, k, hk.1.le, ?_⟩)
  have : 2 * (1 / 2^(m+6) : ℝ) = 1 / 2^(m+5) := by
    rw [pow_succ]; field_simp
  linarith [hk.2]

/-- The same with fibbinary (no-11) labels below `2^(6 (m + 6))`. -/
theorem ae_linear_fib_cover :
    ∀ᵐ θ ∂(volume.restrict (Ioc (0:ℝ) 1)), ∀ᶠ m in atTop, ∀ x : ℝ,
      ∃ F : ℕ, F < 2^(6*(m+6)) ∧ FibWitness.Fib F ∧ ∃ k : ℤ,
        x ≤ (F : ℝ) * θ + k ∧ (F : ℝ) * θ + k ≤ x + 1/2^(m+5) := by
  filter_upwards [ae_linear_cover] with θ hθ
  filter_upwards [hθ] with m hm x
  obtain ⟨S, hS, k, h1, h2⟩ := hm x
  refine ⟨PrimeAvgDecay.Fv S, ?_, PrimeAvgDecay.fib_Fv S, k, h1, h2⟩
  have hlo := RoughHeads.Fv_low_lt S (3*(m+6))
    (fun j hj => Finset.mem_range.mp (Finset.mem_powerset.mp hS hj))
  have : (4:ℕ)^(3*(m+6)) = 2^(6*(m+6)) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  omega

end NormalNumbers.SqrtTwoRoutes.MetricFibCover
