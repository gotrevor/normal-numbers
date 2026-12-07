/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.WeylCriterion

/-!
# Weyl's criterion for a family of probability laws

This is the measure-valued counterpart of `NormalNumbers.cgood_all`.  If all nonzero
Fourier coefficients of the laws of `z t` tend to zero, then the mass of every arc
`[u, v)` tends to its Lebesgue length.  The proof uses the same trigonometric density
and the same continuous upper and lower trapezoids as `WeylCriterion.lean`.
-/

open MeasureTheory Filter Topology Complex intervalIntegral

namespace NormalNumbers.CollatzMirror.MeasureWeyl

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Integral of a continuous circle function against the law of `z t`. -/
noncomputable def cMean (μ : Measure α) (z : ℕ → α → ℝ)
    (f : C(AddCircle (1 : ℝ), ℂ)) (t : ℕ) : ℂ :=
  ∫ x, f ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂μ

/-- The continuous circle functions whose integrals against the laws of `z t`
converge to Haar integral. -/
def CGood (μ : Measure α) (z : ℕ → α → ℝ) (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  Tendsto (cMean μ z f) atTop (𝓝 (NormalNumbers.cInt f))

private lemma comp_integrable_complex [IsFiniteMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t)) (f : C(AddCircle (1 : ℝ), ℂ)) (t : ℕ) :
    Integrable (fun x => f ((z t x : ℝ) : AddCircle (1 : ℝ))) μ := by
  apply (integrable_const ‖f‖).mono'
  · have hzt : AEStronglyMeasurable (z t) μ := (hz t).aestronglyMeasurable
    exact (f.continuous.comp (AddCircle.continuous_mk' 1)).comp_aestronglyMeasurable hzt
  · exact ae_of_all _ fun x => f.norm_coe_le_norm _

private lemma comp_integrable_real [IsFiniteMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t)) (f : C(AddCircle (1 : ℝ), ℝ)) (t : ℕ) :
    Integrable (fun x => f ((z t x : ℝ) : AddCircle (1 : ℝ))) μ := by
  apply (integrable_const ‖f‖).mono'
  · have hzt : AEStronglyMeasurable (z t) μ := (hz t).aestronglyMeasurable
    exact (f.continuous.comp (AddCircle.continuous_mk' 1)).comp_aestronglyMeasurable hzt
  · exact ae_of_all _ fun x => f.norm_coe_le_norm _

private lemma cMean_add [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t)) (f g : C(AddCircle (1 : ℝ), ℂ)) (t : ℕ) :
    cMean μ z (f + g) t = cMean μ z f t + cMean μ z g t := by
  simp only [cMean, ContinuousMap.add_apply]
  exact integral_add (comp_integrable_complex z hz f t) (comp_integrable_complex z hz g t)

private lemma cMean_smul [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (a : ℂ) (f : C(AddCircle (1 : ℝ), ℂ)) (t : ℕ) :
    cMean μ z (a • f) t = a * cMean μ z f t := by
  simp [cMean, MeasureTheory.integral_const_mul]

private lemma norm_cMean_le [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (f : C(AddCircle (1 : ℝ), ℂ)) (t : ℕ) : ‖cMean μ z f t‖ ≤ ‖f‖ := by
  rw [cMean]
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun x => f ((z t x : ℝ) : AddCircle (1 : ℝ)))
    (ae_of_all _ fun x => f.norm_coe_le_norm _)

private lemma cgood_fourier [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hW : ∀ h : ℤ, h ≠ 0 →
      Tendsto (cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0)) (h : ℤ) :
    CGood μ z (fourier h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [CGood, NormalNumbers.cInt_fourier_zero]
    have hzero : cMean μ z (fourier (T := (1 : ℝ)) 0) = fun _ => (1 : ℂ) := by
      funext t
      simp [cMean, fourier_zero]
    rw [hzero]
    exact tendsto_const_nhds
  · rw [CGood, NormalNumbers.cInt_fourier_ne h hh]
    exact hW h hh

private lemma cgood_span [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t))
    (hW : ∀ h : ℤ, h ≠ 0 →
      Tendsto (cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0))
    {f : C(AddCircle (1 : ℝ), ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) : CGood μ z f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact cgood_fourier z hW h
  | zero =>
      have hzero : cMean μ z (0 : C(AddCircle (1 : ℝ), ℂ)) = fun _ => (0 : ℂ) := by
        funext t
        simp [cMean]
      rw [CGood, hzero]
      simpa [NormalNumbers.cInt] using
        (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℕ)))
  | add f g _ _ hf hg =>
      have hadd : cMean μ z (f + g) = fun t => cMean μ z f t + cMean μ z g t :=
        funext fun t => cMean_add z hz f g t
      rw [CGood, hadd, NormalNumbers.cInt_add]
      exact hf.add hg
  | smul a f _ hf =>
      have hsmul : cMean μ z (a • f) = fun t => a * cMean μ z f t :=
        funext fun t => cMean_smul z a f t
      rw [CGood, hsmul, NormalNumbers.cInt_smul]
      exact hf.const_mul a

/-- Vanishing nonzero Fourier coefficients imply convergence against every continuous
circle function. -/
lemma cgood_all [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t))
    (hW : ∀ h : ℤ, h ≠ 0 →
      Tendsto (cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) : CGood μ z f := by
  rw [CGood, Metric.tendsto_atTop]
  intro ε hε
  have hdense :
      f ∈ closure (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) : Set _) := by
    have htop := span_fourier_closure_eq_top (T := (1 : ℝ))
    have hmem : f ∈
        (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
      rw [htop]
      trivial
    rw [← Submodule.topologicalClosure_coe]
    exact hmem
  obtain ⟨P, hPmem, hP⟩ := Metric.mem_closure_iff.mp hdense (ε / 3) (by linarith)
  have hPgood := cgood_span z hz hW hPmem
  rw [CGood, Metric.tendsto_atTop] at hPgood
  obtain ⟨N, hN⟩ := hPgood (ε / 3) (by linarith)
  refine ⟨N, fun t ht => ?_⟩
  have hnorm : ‖f - P‖ < ε / 3 := by rwa [← dist_eq_norm]
  have h1 : ‖cMean μ z f t - cMean μ z P t‖ < ε / 3 := by
    have heq : cMean μ z f t - cMean μ z P t = cMean μ z (f - P) t := by
      simp only [cMean, ContinuousMap.sub_apply]
      rw [integral_sub (comp_integrable_complex z hz f t) (comp_integrable_complex z hz P t)]
    rw [heq]
    exact lt_of_le_of_lt (norm_cMean_le z (f - P) t) hnorm
  have h2 : ‖NormalNumbers.cInt P - NormalNumbers.cInt f‖ < ε / 3 := by
    have heq : NormalNumbers.cInt P - NormalNumbers.cInt f = NormalNumbers.cInt (P - f) := by
      simp only [NormalNumbers.cInt, ContinuousMap.sub_apply]
      rw [intervalIntegral.integral_sub (NormalNumbers.intervalIntegrable_comp_coe P 0 1)
        (NormalNumbers.intervalIntegrable_comp_coe f 0 1)]
    rw [heq]
    refine lt_of_le_of_lt (NormalNumbers.norm_cInt_le (P - f)) ?_
    rwa [show P - f = -(f - P) by ring, norm_neg]
  have h3 : dist (cMean μ z P t) (NormalNumbers.cInt P) < ε / 3 := hN t ht
  rw [dist_eq_norm] at h3 ⊢
  calc
    ‖cMean μ z f t - NormalNumbers.cInt f‖ =
        ‖(cMean μ z f t - cMean μ z P t) +
          (cMean μ z P t - NormalNumbers.cInt P) +
          (NormalNumbers.cInt P - NormalNumbers.cInt f)‖ := by
            congr 1
            ring
    _ ≤ ‖cMean μ z f t - cMean μ z P t‖ +
        ‖cMean μ z P t - NormalNumbers.cInt P‖ +
        ‖NormalNumbers.cInt P - NormalNumbers.cInt f‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

/-- The real-valued continuous-test form of the measure-valued Weyl criterion. -/
lemma cgood_real [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t))
    (hW : ∀ h : ℤ, h ≠ 0 →
      Tendsto (cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0))
    (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun t : ℕ => ∫ x, g ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂μ) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
  set f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun y => ((g y : ℝ) : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ with hf
  have hmean : ∀ t : ℕ, (cMean μ z f t).re =
      ∫ x, g ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂μ := by
    intro t
    rw [cMean]
    simpa [hf, RCLike.re_eq_complex_re] using
      (integral_re (comp_integrable_complex z hz f t)).symm
  have hint : (NormalNumbers.cInt f).re =
      ∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)) := by
    have h := intervalIntegral_re (μ := volume) (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => f ((x : ℝ) : AddCircle (1 : ℝ)))
      (NormalNumbers.intervalIntegrable_comp_coe f 0 1)
    rw [NormalNumbers.cInt,
      show ((∫ x in (0 : ℝ)..1, f ((x : ℝ) : AddCircle (1 : ℝ))).re) =
        RCLike.re (∫ x in (0 : ℝ)..1, f ((x : ℝ) : AddCircle (1 : ℝ))) from rfl,
      ← h]
    simp [hf]
  have h := (Complex.continuous_re.tendsto (NormalNumbers.cInt f)).comp (cgood_all z hz hW f)
  simp only [Function.comp_def, hmean, hint] at h
  exact h

/-- A measure-valued Weyl criterion for half-open arcs of the unit circle. -/
theorem tendsto_measure_Ico [IsProbabilityMeasure μ] (z : ℕ → α → ℝ)
    (hz : ∀ t, Measurable (z t))
    (hW : ∀ h : ℤ, h ≠ 0 →
      Tendsto (cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun t : ℕ => (μ {x | Int.fract (z t x) ∈ Set.Ico u v}).toReal)
      atTop (𝓝 (v - u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 8 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have huvle : u ≤ v := huv.le
  have hupT := cgood_real z hz hW (NormalNumbers.trapUp u v δ)
  have hloT := cgood_real z hz hW (NormalNumbers.trapLo u v δ)
  rw [Metric.tendsto_atTop] at hupT hloT
  obtain ⟨N1, hN1⟩ := hupT (ε / 4) (by linarith)
  obtain ⟨N2, hN2⟩ := hloT (ε / 4) (by linarith)
  refine ⟨max N1 N2, fun t ht => ?_⟩
  let s : Set α := {x | Int.fract (z t x) ∈ Set.Ico u v}
  have hs : MeasurableSet s := measurableSet_Ico.preimage ((hz t).fract)
  have hind : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hupInt : Integrable
      (fun x => NormalNumbers.trapUp u v δ ((z t x : ℝ) : AddCircle (1 : ℝ))) μ :=
    comp_integrable_real z hz (NormalNumbers.trapUp u v δ) t
  have hloInt : Integrable
      (fun x => NormalNumbers.trapLo u v δ ((z t x : ℝ) : AddCircle (1 : ℝ))) μ :=
    comp_integrable_real z hz (NormalNumbers.trapLo u v δ) t
  have hsqueezeUp : (∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ) ≤
      ∫ x, NormalNumbers.trapUp u v δ ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂μ := by
    apply integral_mono hind hupInt
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      change (1 : ℝ) ≤ NormalNumbers.trapUp u v δ ((z t x : ℝ) : AddCircle (1 : ℝ))
      rw [← AddCircle.coe_fract (z t x)]
      exact NormalNumbers.trapUp_ge_indicator u v δ (Int.fract (z t x)) hδ hx
    · rw [Set.indicator_of_notMem hx]
      change (0 : ℝ) ≤ NormalNumbers.trapUp u v δ ((z t x : ℝ) : AddCircle (1 : ℝ))
      exact NormalNumbers.trapUp_nonneg u v δ hδ _
  have hsqueezeLo : (∫ x,
      NormalNumbers.trapLo u v δ ((z t x : ℝ) : AddCircle (1 : ℝ)) ∂μ) ≤
      ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := by
    apply integral_mono hloInt hind
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      change NormalNumbers.trapLo u v δ ((z t x : ℝ) : AddCircle (1 : ℝ)) ≤ (1 : ℝ)
      exact NormalNumbers.trapLo_le_one u v δ _
    · rw [Set.indicator_of_notMem hx]
      change NormalNumbers.trapLo u v δ ((z t x : ℝ) : AddCircle (1 : ℝ)) ≤ (0 : ℝ)
      rw [← AddCircle.coe_fract (z t x)]
      exact le_of_eq (NormalNumbers.trapLo_eq_zero_outside u v δ (Int.fract (z t x))
        hu huvle hv (Int.fract_nonneg _) (Int.fract_lt_one _) hx hδ)
  have hmass : (μ s).toReal = ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := by
    rw [integral_indicator_const (1 : ℝ) hs]
    simp [Measure.real, measureReal_def]
  have hd1 := hN1 t (le_trans (le_max_left _ _) ht)
  have hd2 := hN2 t (le_trans (le_max_right _ _) ht)
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  have hIup := NormalNumbers.integral_trapUp_le u v δ hu huvle hv hδ
  have hIlo := NormalNumbers.le_integral_trapLo u v δ hu huvle hv hδ
  change dist (μ s).toReal (v - u) < ε
  rw [Real.dist_eq, abs_lt, hmass]
  constructor <;> linarith [hd2.1, hd1.2]

end NormalNumbers.CollatzMirror.MeasureWeyl
