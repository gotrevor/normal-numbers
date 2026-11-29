/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The uniform PMF on a finite type (v4.36 port shim)

Mathlib (2026-10-04) removed the PMF-valued `PMF.uniformOfFintype`; the name is now a deprecated
alias of the Measure-valued `MeasureTheory.Measure.uniformOfFinset`.  This module restores the old
object as `NormalNumbers.uniformPMF`, with the same point masses `(Fintype.card α)⁻¹`, so the
files that used `(PMF.uniformOfFintype α).toMeasure` keep their meaning.

Statements adapted from Mathlib (Apache-2.0), v4.33.1: `PMF.uniformOfFintype` in
`Mathlib/Probability/Distributions/Uniform.lean`.
-/

open scoped ENNReal

namespace NormalNumbers

/-- The uniform PMF on a nonempty finite type: mass `(Fintype.card α)⁻¹` at every point
(the pre-2026-10-04 `PMF.uniformOfFintype`). -/
noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

@[simp]
theorem uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  rfl

end NormalNumbers
