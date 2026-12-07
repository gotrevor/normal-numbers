/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.WeylCriterion

/-!
# Weyl's criterion for a family of finite samples along a filter

Lane G, lap 16.  The finite-sample counterpart of `CollatzMirror.MeasureWeyl`: for each index
`p` of a filter `l` there is a finite sample `s p` and a map `z p` into `ℝ`.  If every nonzero
Fourier mean of the sample tends to `0` along `l`, the share of the sample in every arc `[u, v)`
tends to `v - u`.  Same trigonometric density and trapezoid sandwich as `WeylCriterion.lean`.
Used with `l = atTop.curry atTop` (depth `n`, then the integer range `2^K`).
-/

open Filter Topology Complex Finset

namespace NormalNumbers.CollatzMirror.FiniteWeyl

variable {ι β : Type*} {l : Filter ι} (s : ι → Finset β) (z : ι → β → ℝ)

/-- Mean of a circle function over the sample `s p`. -/
noncomputable def fMean (f : C(AddCircle (1 : ℝ), ℂ)) (p : ι) : ℂ :=
  (∑ x ∈ s p, f ((z p x : ℝ) : AddCircle (1 : ℝ))) / (s p).card

theorem fMean_add (f g : C(AddCircle (1 : ℝ), ℂ)) (p : ι) :
    fMean s z (f + g) p = fMean s z f p + fMean s z g p := by
  simp only [fMean, ContinuousMap.add_apply, sum_add_distrib, add_div]

theorem fMean_sub (f g : C(AddCircle (1 : ℝ), ℂ)) (p : ι) :
    fMean s z (f - g) p = fMean s z f p - fMean s z g p := by
  simp only [fMean, ContinuousMap.sub_apply, sum_sub_distrib, sub_div]

theorem fMean_smul (a : ℂ) (f : C(AddCircle (1 : ℝ), ℂ)) (p : ι) :
    fMean s z (a • f) p = a * fMean s z f p := by
  simp only [fMean, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]

theorem norm_fMean_le (f : C(AddCircle (1 : ℝ), ℂ)) (p : ι) : ‖fMean s z f p‖ ≤ ‖f‖ := by
  rw [fMean, norm_div]
  rcases Nat.eq_zero_or_pos (s p).card with h | h
  · rw [h]; simp
  · rw [Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast h)]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ x ∈ s p, ‖f ((z p x : ℝ) : AddCircle (1 : ℝ))‖ ≤ ∑ _x ∈ s p, ‖f‖ :=
          sum_le_sum (fun x _ => f.norm_coe_le_norm _)
      _ = ‖f‖ * (s p).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- The functions whose sample means converge to the Haar integral. -/
def FGood (l : Filter ι) (f : C(AddCircle (1 : ℝ), ℂ)) : Prop :=
  Tendsto (fMean s z f) l (𝓝 (NormalNumbers.cInt f))

variable {s z}

theorem fgood_span (hs : ∀ᶠ p in l, (s p).Nonempty)
    (hW : ∀ h : ℤ, h ≠ 0 → Tendsto (fMean s z (fourier (T := (1 : ℝ)) h)) l (𝓝 0))
    {f : C(AddCircle (1 : ℝ), ℂ)}
    (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) : FGood s z l f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rcases eq_or_ne h 0 with rfl | hh
    · rw [FGood, NormalNumbers.cInt_fourier_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs] with p hp
      simp only [fMean, fourier_zero, sum_const, nsmul_eq_mul, mul_one]
      have : ((s p).card : ℂ) ≠ 0 := by exact_mod_cast hp.card_pos.ne'
      field_simp
    · rw [FGood, NormalNumbers.cInt_fourier_ne h hh]
      exact hW h hh
  | zero =>
    have hzero : fMean s z (0 : C(AddCircle (1 : ℝ), ℂ)) = fun _ => (0 : ℂ) := by
      funext p; simp [fMean]
    rw [FGood, hzero]
    simpa [NormalNumbers.cInt] using (tendsto_const_nhds (x := (0 : ℂ)) (f := l))
  | add f g _ _ hf hg =>
    have hadd : fMean s z (f + g) = fun p => fMean s z f p + fMean s z g p :=
      funext fun p => fMean_add s z f g p
    rw [FGood, hadd, NormalNumbers.cInt_add]
    exact hf.add hg
  | smul a f _ hf =>
    have hsmul : fMean s z (a • f) = fun p => a * fMean s z f p :=
      funext fun p => fMean_smul s z a f p
    rw [FGood, hsmul, NormalNumbers.cInt_smul]
    exact hf.const_mul a

theorem fgood_all (hs : ∀ᶠ p in l, (s p).Nonempty)
    (hW : ∀ h : ℤ, h ≠ 0 → Tendsto (fMean s z (fourier (T := (1 : ℝ)) h)) l (𝓝 0))
    (f : C(AddCircle (1 : ℝ), ℂ)) : FGood s z l f := by
  rw [FGood, Metric.tendsto_nhds]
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
  have hPgood := fgood_span hs hW hPmem
  rw [FGood, Metric.tendsto_nhds] at hPgood
  filter_upwards [hPgood (ε / 3) (by linarith)] with p hp
  have hnorm : ‖f - P‖ < ε / 3 := by rwa [← dist_eq_norm]
  have h1 : ‖fMean s z f p - fMean s z P p‖ < ε / 3 := by
    rw [← fMean_sub]
    exact lt_of_le_of_lt (norm_fMean_le s z (f - P) p) hnorm
  have h2 : ‖NormalNumbers.cInt P - NormalNumbers.cInt f‖ < ε / 3 := by
    have heq : NormalNumbers.cInt P - NormalNumbers.cInt f = NormalNumbers.cInt (P - f) := by
      simp only [NormalNumbers.cInt, ContinuousMap.sub_apply]
      rw [intervalIntegral.integral_sub (NormalNumbers.intervalIntegrable_comp_coe P 0 1)
        (NormalNumbers.intervalIntegrable_comp_coe f 0 1)]
    rw [heq]
    refine lt_of_le_of_lt (NormalNumbers.norm_cInt_le (P - f)) ?_
    rwa [show P - f = -(f - P) by ring, norm_neg]
  rw [dist_eq_norm] at hp ⊢
  calc
    ‖fMean s z f p - NormalNumbers.cInt f‖ =
        ‖(fMean s z f p - fMean s z P p) + (fMean s z P p - NormalNumbers.cInt P) +
          (NormalNumbers.cInt P - NormalNumbers.cInt f)‖ := by congr 1; ring
    _ ≤ ‖fMean s z f p - fMean s z P p‖ + ‖fMean s z P p - NormalNumbers.cInt P‖ +
        ‖NormalNumbers.cInt P - NormalNumbers.cInt f‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ < ε := by linarith

/-- Real continuous tests. -/
theorem fgood_real (hs : ∀ᶠ p in l, (s p).Nonempty)
    (hW : ∀ h : ℤ, h ≠ 0 → Tendsto (fMean s z (fourier (T := (1 : ℝ)) h)) l (𝓝 0))
    (g : C(AddCircle (1 : ℝ), ℝ)) :
    Tendsto (fun p => (∑ x ∈ s p, g ((z p x : ℝ) : AddCircle (1 : ℝ))) / (s p).card) l
      (𝓝 (∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)))) := by
  set f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun y => ((g y : ℝ) : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ with hf
  have hmean : ∀ p, (fMean s z f p).re =
      (∑ x ∈ s p, g ((z p x : ℝ) : AddCircle (1 : ℝ))) / (s p).card := by
    intro p
    rw [fMean, show ((s p).card : ℂ) = (((s p).card : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.re_sum]
    simp [hf]
  have hint : (NormalNumbers.cInt f).re =
      ∫ x in (0 : ℝ)..1, g ((x : ℝ) : AddCircle (1 : ℝ)) := by
    have h := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
      (f := fun x : ℝ => f ((x : ℝ) : AddCircle (1 : ℝ)))
      (NormalNumbers.intervalIntegrable_comp_coe f 0 1)
    rw [NormalNumbers.cInt,
      show ((∫ x in (0 : ℝ)..1, f ((x : ℝ) : AddCircle (1 : ℝ))).re) =
        RCLike.re (∫ x in (0 : ℝ)..1, f ((x : ℝ) : AddCircle (1 : ℝ))) from rfl, ← h]
    simp [hf]
  have h := (Complex.continuous_re.tendsto (NormalNumbers.cInt f)).comp (fgood_all hs hW f)
  simp only [Function.comp_def, hmean, hint] at h
  exact h

/-- **Weyl's criterion for finite samples along a filter**: arcs get their length. -/
theorem tendsto_share_Ico (hs : ∀ᶠ p in l, (s p).Nonempty)
    (hW : ∀ h : ℤ, h ≠ 0 → Tendsto (fMean s z (fourier (T := (1 : ℝ)) h)) l (𝓝 0))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun p => (((s p).filter fun x => Int.fract (z p x) ∈ Set.Ico u v).card : ℝ) /
      (s p).card) l (𝓝 (v - u)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / 8 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have huvle : u ≤ v := huv.le
  have hupT := fgood_real hs hW (NormalNumbers.trapUp u v δ)
  have hloT := fgood_real hs hW (NormalNumbers.trapLo u v δ)
  rw [Metric.tendsto_nhds] at hupT hloT
  have hIup := NormalNumbers.integral_trapUp_le u v δ hu huvle hv hδ
  have hIlo := NormalNumbers.le_integral_trapLo u v δ hu huvle hv hδ
  filter_upwards [hupT (ε / 4) (by linarith), hloT (ε / 4) (by linarith), hs]
    with p hd1 hd2 hp
  have hcpos : (0 : ℝ) < (s p).card := by exact_mod_cast hp.card_pos
  have hcount : (((s p).filter fun x => Int.fract (z p x) ∈ Set.Ico u v).card : ℝ) =
      ∑ x ∈ s p, if Int.fract (z p x) ∈ Set.Ico u v then (1 : ℝ) else 0 := by
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hup : (∑ x ∈ s p, if Int.fract (z p x) ∈ Set.Ico u v then (1 : ℝ) else 0) ≤
      ∑ x ∈ s p, NormalNumbers.trapUp u v δ ((z p x : ℝ) : AddCircle (1 : ℝ)) := by
    refine sum_le_sum (fun x _ => ?_)
    split_ifs with hx
    · rw [← AddCircle.coe_fract (z p x)]
      exact NormalNumbers.trapUp_ge_indicator u v δ (Int.fract (z p x)) hδ hx
    · exact NormalNumbers.trapUp_nonneg u v δ hδ _
  have hlo : ∑ x ∈ s p, NormalNumbers.trapLo u v δ ((z p x : ℝ) : AddCircle (1 : ℝ)) ≤
      ∑ x ∈ s p, if Int.fract (z p x) ∈ Set.Ico u v then (1 : ℝ) else 0 := by
    refine sum_le_sum (fun x _ => ?_)
    split_ifs with hx
    · exact NormalNumbers.trapLo_le_one u v δ _
    · rw [← AddCircle.coe_fract (z p x)]
      exact le_of_eq (NormalNumbers.trapLo_eq_zero_outside u v δ (Int.fract (z p x))
        hu huvle hv (Int.fract_nonneg _) (Int.fract_lt_one _) hx hδ)
  have hup' := div_le_div_of_nonneg_right hup hcpos.le
  have hlo' := div_le_div_of_nonneg_right hlo hcpos.le
  rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
  rw [hcount]
  constructor <;> linarith [hd2.1, hd1.2]

end NormalNumbers.CollatzMirror.FiniteWeyl
