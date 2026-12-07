/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwist
import NormalNumbers.CollatzMirror.MeasureWeyl
import NormalNumbers.UniformFinsetPMF
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Weyl's criterion for triangular arrays

`WeylCriterionArrays` is carried as a named hypothesis in `ConjecturePoolTwist.lean`.
This file proves it from the repo's measure-valued Weyl criterion
`NormalNumbers.CollatzMirror.MeasureWeyl.tendsto_measure_Ico`.

The rows of the array are put on one probability space: the product over `N` of the uniform
law on the row `S N` (a point mass where the row is empty).  The `N`-th coordinate then has
the uniform row law, integrals against it are row averages, and the interval masses are the
row frequencies.
-/

namespace NormalNumbers.ConjecturePoolDigits.Twist

open Filter MeasureTheory Topology
open NormalNumbers.CollatzMirror.MeasureWeyl

namespace WeylArrays

/-- The law of row `N`: uniform on `S N`, or a point mass if the row is empty. -/
noncomputable def rowPMF (S : ℕ → Finset (ℕ × ℕ)) (N : ℕ) : PMF (ℕ × ℕ) :=
  if h : (S N).Nonempty then uniformFinsetPMF (S N) h else PMF.pure (0, 0)

/-- All rows on one probability space: the product of the row laws. -/
noncomputable def arrayMeasure (S : ℕ → Finset (ℕ × ℕ)) : Measure (ℕ → ℕ × ℕ) :=
  Measure.infinitePi fun N => (rowPMF S N).toMeasure

instance (S : ℕ → Finset (ℕ × ℕ)) : IsProbabilityMeasure (arrayMeasure S) := by
  unfold arrayMeasure; infer_instance

lemma map_eval_arrayMeasure (S : ℕ → Finset (ℕ × ℕ)) {N : ℕ} (hN : (S N).Nonempty) :
    (arrayMeasure S).map (fun ω => ω N) = (uniformFinsetPMF (S N) hN).toMeasure := by
  rw [arrayMeasure, Measure.infinitePi_map_eval, rowPMF, dif_pos hN]

/-- Integrals of a bounded function of coordinate `N` are row averages. -/
lemma integral_row (S : ℕ → Finset (ℕ × ℕ)) {N : ℕ} (hN : (S N).Nonempty)
    (g : ℕ × ℕ → ℂ) (C : ℝ) (hg : ∀ p, ‖g p‖ ≤ C) :
    ∫ ω, g (ω N) ∂(arrayMeasure S) = (∑ p ∈ S N, g p) / (S N).card := by
  rw [← integral_map (measurable_pi_apply N).aemeasurable
    (Measurable.of_discrete).aestronglyMeasurable, map_eval_arrayMeasure S hN]
  rw [PMF.integral_eq_tsum _ _
    (Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable C (ae_of_all _ hg))]
  rw [tsum_eq_sum (s := S N) (fun a ha => by simp [uniformFinsetPMF_apply, ha])]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [uniformFinsetPMF_apply_of_mem (hs := hN) hp, Complex.real_smul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  push_cast
  ring

/-- Masses of events of coordinate `N` are row frequencies. -/
lemma measure_row (S : ℕ → Finset (ℕ × ℕ)) {N : ℕ} (hN : (S N).Nonempty)
    (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((arrayMeasure S) {ω | P (ω N)}).toReal = (((S N).filter P).card : ℝ) / (S N).card := by
  have : {ω : ℕ → ℕ × ℕ | P (ω N)} = (fun ω => ω N) ⁻¹' {p | P p} := rfl
  rw [this, ← Measure.map_apply (measurable_pi_apply N) (MeasurableSet.of_discrete),
    map_eval_arrayMeasure S hN,
    toMeasure_uniformFinsetPMF_apply hN {p | P p} MeasurableSet.of_discrete,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 3
  simp only [Set.mem_ofPred_eq]

end WeylArrays

open WeylArrays in
/-- **Weyl's criterion for triangular arrays**, proved. -/
theorem weylCriterionArrays : WeylCriterionArrays := by
  classical
  intro S x hx hne hW l u hl hlu hu1
  set μ := arrayMeasure S
  set z : ℕ → (ℕ → ℕ × ℕ) → ℝ := fun N ω => ((x N (ω N) : ℚ) : ℝ) with hzdef
  have hz : ∀ N, Measurable (z N) := fun N =>
    (Measurable.of_discrete (f := fun p : ℕ × ℕ => ((x N p : ℚ) : ℝ))).comp
      (measurable_pi_apply N)
  have hW' : ∀ h : ℤ, h ≠ 0 →
      Tendsto (NormalNumbers.CollatzMirror.MeasureWeyl.cMean μ z (fourier (T := (1 : ℝ)) h)) atTop (𝓝 0) := by
    intro h hh
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hW h hh).congr' ?_
    filter_upwards [hne] with N hN
    rw [NormalNumbers.CollatzMirror.MeasureWeyl.cMean, integral_row S hN (fun p => fourier (T := (1 : ℝ)) h
      (((x N p : ℚ) : ℝ) : AddCircle (1 : ℝ))) ‖fourier (T := (1 : ℝ)) h‖
      (fun p => ContinuousMap.norm_coe_le_norm _ _)]
    rw [norm_div, Complex.norm_natCast]
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [fourier_coe_apply, eh]
    congr 1
    push_cast
    ring
  have hT := tendsto_measure_Ico z hz hW' (l : ℝ) (u : ℝ) (by exact_mod_cast hl)
    (by exact_mod_cast hlu) (by exact_mod_cast hu1)
  rw [Rat.isEmbedding_coe_real.tendsto_nhds_iff]
  push_cast
  refine hT.congr' ?_
  filter_upwards [hne] with N hN
  have hfilt : ((S N).filter fun p => Int.fract ((x N p : ℚ) : ℝ) ∈ Set.Ico (l : ℝ) (u : ℝ)) =
      (S N).filter fun p => x N p ∈ Set.Ico l u := by
    refine Finset.filter_congr fun p hp => ?_
    rw [Int.fract_eq_self.mpr ⟨by exact_mod_cast (hx N p hp).1, by exact_mod_cast (hx N p hp).2⟩]
    simp only [Set.mem_Ico, Rat.cast_le, Rat.cast_lt]
  have hm := measure_row S hN
    (fun p : ℕ × ℕ => Int.fract ((x N p : ℚ) : ℝ) ∈ Set.Ico (l : ℝ) (u : ℝ))
  rw [hfilt] at hm
  simp only [Function.comp_apply]
  push_cast
  convert hm using 1

end NormalNumbers.ConjecturePoolDigits.Twist
