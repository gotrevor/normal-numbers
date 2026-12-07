/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CPrimeQuantET

/-!
# Erdős–Turán for a probability measure

The Fejér sandwich of `CPrimeQuantET.lean` (`ind_le_fejG_up`, `fejG_lo_le_ind`) is pointwise, and
the window `fejG` is a trigonometric polynomial (`fejG_expand`).  Integrating against a probability
measure instead of averaging along a sequence gives, for measurable `f` with values in `[0,1)`,

  `|μ{f ∈ [a,c)} − (c − a)| ≤ 2δ + 1/(4δ²(H+1)) + 2 Σ_{k ≤ H} ‖∫ e(k f) dμ‖/(πk)`

(`meas_err`).  Lane G, lap 22 (input of the fixed-time rate for the Collatz mirror).
-/

open Complex Real MeasureTheory intervalIntegral Finset Filter

namespace NormalNumbers.PrimeModel.Quant

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The Weyl mean `∫ e(m f) dμ`. -/
noncomputable def measWeyl (μ : Measure Ω) (f : Ω → ℝ) (m : ℤ) : ℂ :=
  ∫ ω, Complex.exp (2 * π * I * (m : ℝ) * f ω) ∂μ

/-- The window is a trigonometric polynomial. -/
lemma fejG_expand (H : ℕ) (α β x : ℝ) :
    ((fejG H α β x : ℝ) : ℂ) = (1 / ((H : ℂ) + 1)) * ∑ j ∈ range (H + 1),
      ∑ l ∈ range (H + 1), (if ((j : ℤ) - l) = 0 then ((β - α : ℝ) : ℂ)
        else Complex.exp (2 * π * I * ((((j : ℤ) - l : ℤ)) : ℝ) * x) * winCoef α β ((j : ℤ) - l)) := by
  rw [fejG, ← intervalIntegral.integral_ofReal]
  simp_rw [fejK_expand]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (continuous_finsetSum _ (fun l _ => by fun_prop)).intervalIntegrable _ _)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun l _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  exact Finset.sum_congr rfl fun l _ => integral_window_term _ α β x

lemma integrable_expPhase (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (m : ℤ) :
    Integrable (fun ω => Complex.exp (2 * π * I * (m : ℝ) * f ω)) μ := by
  refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
  · exact (by fun_prop : Continuous fun y : ℝ => Complex.exp (2 * π * I * (m : ℝ) * y)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  · rw [show 2 * (π : ℂ) * I * ((m : ℝ) : ℂ) * (f ω : ℂ) = ((2 * π * m * f ω : ℝ) : ℂ) * I by
      push_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]

lemma norm_measWeyl_neg (μ : Measure Ω) (f : Ω → ℝ) (m : ℤ) :
    ‖measWeyl μ f (-m)‖ = ‖measWeyl μ f m‖ := by
  have : measWeyl μ f (-m) = (starRingEnd ℂ) (measWeyl μ f m) := by
    rw [measWeyl, measWeyl, ← integral_conj]
    congr 1
    funext ω
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat]
  rw [this, Complex.norm_conj]

/-- The integrand of the expansion, one `(j, l)` term. -/
lemma integrable_term (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (H : ℕ) (α β : ℝ) (j l : ℕ) :
    Integrable (fun ω => if ((j : ℤ) - l) = 0 then ((β - α : ℝ) : ℂ)
        else Complex.exp (2 * π * I * ((((j : ℤ) - l : ℤ)) : ℝ) * f ω) * winCoef α β ((j : ℤ) - l))
      μ := by
  split_ifs
  · exact integrable_const _
  · exact (integrable_expPhase μ hf _).mul_const _

lemma integrable_fejG_complex (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (H : ℕ) (α β : ℝ) :
    Integrable (fun ω => ((fejG H α β (f ω) : ℝ) : ℂ)) μ := by
  simp_rw [fejG_expand]
  refine Integrable.const_mul ?_ _
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    integrable_term μ hf H α β j l

lemma integrable_fejG (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (H : ℕ) (α β : ℝ) :
    Integrable (fun ω => fejG H α β (f ω)) μ := by
  have := (integrable_fejG_complex μ hf H α β).re
  simpa using this

/-- **The mean of the window under `μ`.** -/
lemma integral_fejG_eq (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (H : ℕ) (α β : ℝ) :
    (((∫ ω, fejG H α β (f ω) ∂μ) : ℝ) : ℂ)
      = ((β - α : ℝ) : ℂ) + (1 / ((H : ℂ) + 1)) * ∑ j ∈ range (H + 1),
          ∑ l ∈ (range (H + 1)).erase j,
            winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l) := by
  rw [← integral_complex_ofReal]
  simp_rw [fejG_expand]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ =>
    integrable_term μ hf H α β j l]
  have hj : ∀ j ∈ range (H + 1), ∫ ω, ∑ l ∈ range (H + 1),
      (if ((j : ℤ) - l) = 0 then ((β - α : ℝ) : ℂ)
        else Complex.exp (2 * π * I * ((((j : ℤ) - l : ℤ)) : ℝ) * f ω) * winCoef α β ((j : ℤ) - l))
        ∂μ
      = ((β - α : ℝ) : ℂ) + ∑ l ∈ (range (H + 1)).erase j,
          winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l) := by
    intro j hj
    rw [MeasureTheory.integral_finsetSum _ fun l _ => integrable_term μ hf H α β j l,
      ← Finset.add_sum_erase _ _ hj]
    simp only [sub_self, if_true, MeasureTheory.integral_const, probReal_univ, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : ((j : ℤ) - l) ≠ 0 := by
      have := Finset.ne_of_mem_erase hl; omega
    simp only [hlj, if_false]
    rw [MeasureTheory.integral_mul_const, measWeyl, mul_comm]
  rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hH : ((H : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero H
  push_cast
  field_simp

/-- **The window error under `μ`.** -/
lemma meas_window_err (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (H : ℕ) (α β : ℝ) :
    |(∫ ω, fejG H α β (f ω) ∂μ) - (β - α)|
      ≤ 2 * ∑ k ∈ Icc 1 H, ‖measWeyl μ f (k : ℤ)‖ / (π * k) := by
  set φ : ℕ → ℝ := fun k => ‖measWeyl μ f (k : ℤ)‖ / (π * k) with hφ
  have hφ0 : ∀ k, 0 ≤ φ k := fun k => by simp only [hφ]; positivity
  have hid := integral_fejG_eq μ hf H α β
  have hcomp : (((∫ ω, fejG H α β (f ω) ∂μ) - (β - α) : ℝ) : ℂ)
      = (1 / ((H : ℂ) + 1)) * ∑ j ∈ range (H + 1), ∑ l ∈ (range (H + 1)).erase j,
          winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l) := by
    push_cast at hid ⊢; rw [hid]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcomp, norm_mul]
  have hH : ‖(1 / ((H : ℂ) + 1))‖ = 1 / ((H : ℝ) + 1) := by
    rw [norm_div, norm_one]; congr 1
    exact_mod_cast Complex.norm_natCast (H + 1)
  rw [hH]
  have hterm : ∀ j ∈ range (H + 1), ∀ l ∈ (range (H + 1)).erase j,
      ‖winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l)‖
        ≤ φ ((j : ℤ) - l).natAbs := by
    intro j _ l hl
    have hne : ((j : ℤ) - l) ≠ 0 := by have := Finset.ne_of_mem_erase hl; omega
    rw [norm_mul]
    have hw := norm_winCoef_le α β hne
    have hF : ‖measWeyl μ f ((j : ℤ) - l)‖ = ‖measWeyl μ f (((j : ℤ) - l).natAbs : ℤ)‖ := by
      rcases Int.natAbs_eq ((j : ℤ) - l) with h | h
      · rw [← h]
      · conv_lhs => rw [h]
        rw [norm_measWeyl_neg]
    have habs : |(((j : ℤ) - l : ℤ) : ℝ)| = ((((j : ℤ) - l).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs] at hw
    simp only [hφ]
    rw [hF, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  have hsum : ‖∑ j ∈ range (H + 1), ∑ l ∈ (range (H + 1)).erase j,
      winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l)‖
      ≤ ((H : ℝ) + 1) * (2 * ∑ k ∈ Icc 1 H, φ k) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ range (H + 1), ‖∑ l ∈ (range (H + 1)).erase j,
        winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l)‖ ≤ 2 * ∑ k ∈ Icc 1 H, φ k := by
      intro j hj
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (hterm j hj)).trans ?_)
      exact sum_erase_gap_le H j (by have := Finset.mem_range.mp hj; omega) φ hφ0
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hpos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  calc 1 / ((H : ℝ) + 1) * ‖∑ j ∈ range (H + 1), ∑ l ∈ (range (H + 1)).erase j,
        winCoef α β ((j : ℤ) - l) * measWeyl μ f ((j : ℤ) - l)‖
      ≤ 1 / ((H : ℝ) + 1) * (((H : ℝ) + 1) * (2 * ∑ k ∈ Icc 1 H, φ k)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * ∑ k ∈ Icc 1 H, φ k := by field_simp

/-- **Erdős–Turán for a probability measure.**  For measurable `f` with values in `[0,1)` and
`0 < δ ≤ 1/2`, `|μ{f ∈ [a,c)} − (c − a)| ≤ 2δ + 1/(4δ²(H+1)) + 2 Σ_{k≤H} ‖∫e(kf)dμ‖/(πk)`. -/
theorem meas_err (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf01 : ∀ ω, 0 ≤ f ω ∧ f ω < 1) (H : ℕ) {a c δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    |(μ {ω | f ω ∈ Set.Ico a c}).toReal - (c - a)|
      ≤ 2 * δ + 1 / (4 * δ ^ 2 * (H + 1))
        + 2 * ∑ k ∈ Icc 1 H, ‖measWeyl μ f (k : ℤ)‖ / (π * k) := by
  set η := 1 / (4 * δ ^ 2 * (H + 1)) with hη
  set E := 2 * ∑ k ∈ Icc 1 H, ‖measWeyl μ f (k : ℤ)‖ / (π * k) with hE
  have hη0 : 0 ≤ η := by positivity
  have hE0 : 0 ≤ E := by
    have := meas_window_err μ hf H 0 0; exact (abs_nonneg _).trans this
  set g : Ω → ℝ := fun ω => if f ω ∈ Set.Ico a c then (1 : ℝ) else 0 with hg
  have hS : MeasurableSet {ω | f ω ∈ Set.Ico a c} := hf measurableSet_Ico
  have hind : (μ {ω | f ω ∈ Set.Ico a c}).toReal = ∫ ω, g ω ∂μ := by
    have h1 : g = Set.indicator {ω | f ω ∈ Set.Ico a c} 1 := by
      funext ω
      simp only [hg, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    rw [h1, integral_indicator_one hS, measureReal_def]
  have hgint : Integrable g μ := by
    have h1 : g = Set.indicator {ω | f ω ∈ Set.Ico a c} 1 := by
      funext ω
      simp only [hg, Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply]
    rw [h1]
    exact (integrable_const (1 : ℝ)).indicator hS
  rw [hind]
  -- upper
  have hup : ∫ ω, g ω ∂μ ≤ (c - a) + 2 * δ + E + η := by
    have h1 : ∫ ω, g ω ∂μ ≤ ∫ ω, (fejG H (a - δ) (c + δ) (f ω) + η) ∂μ :=
      integral_mono hgint ((integrable_fejG μ hf H _ _).add (integrable_const _))
        fun ω => ind_le_fejG_up H hδ hδ2 hac (f ω)
    rw [integral_add (integrable_fejG μ hf H _ _) (integrable_const _), MeasureTheory.integral_const,
      probReal_univ, one_smul] at h1
    have h2 := (abs_le.mp (meas_window_err μ hf H (a - δ) (c + δ))).2
    linarith
  -- lower
  have hlo : (c - a) - 2 * δ - E - η ≤ ∫ ω, g ω ∂μ := by
    rcases lt_or_ge (c - a) (2 * δ) with hsmall | hbig
    · have : 0 ≤ ∫ ω, g ω ∂μ := integral_nonneg fun ω => by
        simp only [hg]; split_ifs <;> norm_num
      linarith
    have h1 : ∫ ω, fejG H (a + δ) (c - δ) (f ω) ∂μ ≤ ∫ ω, (g ω + η) ∂μ :=
      integral_mono (integrable_fejG μ hf H _ _) (hgint.add (integrable_const _))
        fun ω => fejG_lo_le_ind H hδ ha hc hbig (hf01 ω).1 (hf01 ω).2
    rw [integral_add hgint (integrable_const _), MeasureTheory.integral_const, probReal_univ, one_smul] at h1
    have h2 := (abs_le.mp (meas_window_err μ hf H (a + δ) (c - δ))).1
    linarith
  rw [abs_le]; constructor <;> linarith

end NormalNumbers.PrimeModel.Quant
