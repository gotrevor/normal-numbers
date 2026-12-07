/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The uniform PMF on a nonempty finset (v4.36 port shim)

Mathlib (2026-10-04) removed the PMF-valued `PMF.uniformOfFinset`; the name's lemmas are now
deprecated aliases of statements about the Measure-valued `MeasureTheory.Measure.uniformOfFinset`.
This module restores the old object as `NormalNumbers.uniformFinsetPMF`, with the same point
masses `(s.card)⁻¹` on `s` and `0` off it, and the three lemmas the conjecture-pool files use.
Definition and proofs are copied from mathlib v4.33.1 (`Mathlib/Probability/Distributions/
Uniform.lean`); nothing here is new mathematics.  Companion of `UniformPMF.lean`.
-/

open scoped ENNReal
open Finset

namespace NormalNumbers

variable {α : Type*}

/-- The uniform PMF on a nonempty finset: mass `(s.card)⁻¹` at each point of `s`
(the pre-2026-10-04 `PMF.uniformOfFinset`). -/
noncomputable def uniformFinsetPMF (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, if_false]

variable {s : Finset α} (hs : s.Nonempty) {a : α}

open scoped Classical in
@[simp]
theorem uniformFinsetPMF_apply (a : α) :
    uniformFinsetPMF s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem uniformFinsetPMF_apply_of_mem (ha : a ∈ s) :
    uniformFinsetPMF s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

open scoped Classical in
theorem toOuterMeasure_uniformFinsetPMF_apply (t : Set α) :
    (uniformFinsetPMF s hs).toOuterMeasure t = #{x ∈ s | x ∈ t} / #s :=
  calc
    (uniformFinsetPMF s hs).toOuterMeasure t =
        ∑' x, if x ∈ t then uniformFinsetPMF s hs x else 0 := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun x => by simp [Set.indicator_apply]
    _ = ∑' x, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_congr fun x => by simp_rw [uniformFinsetPMF_apply, ← ite_and, and_comm]
    _ = ∑ x ∈ s with x ∈ t, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_eq_sum fun _ hx => if_neg fun h => hx (Finset.mem_filter.2 h)
    _ = ∑ x ∈ s with x ∈ t, (#s : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∈ s ∧ x ∈ t := by simpa using hx
        simp only [this, and_self_iff, if_true]
    _ = #{x ∈ s | x ∈ t} / #s := by
        simp only [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
theorem toMeasure_uniformFinsetPMF_apply [MeasurableSpace α] (t : Set α) (ht : MeasurableSet t) :
    (uniformFinsetPMF s hs).toMeasure t = #{x ∈ s | x ∈ t} / #s :=
  (PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ht).trans
    (toOuterMeasure_uniformFinsetPMF_apply hs t)

end NormalNumbers
