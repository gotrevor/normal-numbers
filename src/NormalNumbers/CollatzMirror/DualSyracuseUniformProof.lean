/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.AxisDecayPow
import NormalNumbers.CollatzMirror.FourierSubset

/-!
# `DualSyracuseUniform` holds: the conjecture-pool node 3.2 is a theorem

Lane G, lap 44 (review).  `ConjecturePoolCollatzFourier.DualSyracuseUniform ν` (pool paper 3.2:
a summable bound on the twisted axis values `‖Ψ_c(x)‖ = ‖pathG ν c x 0‖`, uniform over unit
twists `3 ∤ c`) and its measure-free form `SubsetPhaseUniform` were recorded as open nodes in
lap 9.  Lap 22 proved the coefficient mass bound `Σ_k ‖pathC c x 0 k‖ ≤ C_A/(x+1)^A` uniformly in
`3 ∤ c` (`exists_sum_norm_pathC_le_pow`, from the dual Proposition 7.8 induction of lap 17).
At `A = 2` that is a summable majorant, so both nodes are theorems.

So `AxisSummable` and `DualSyracuseUniform` hold unconditionally, by reflecting Tao §7: the
reflection was run in laps 15–17 (`FourierDualWalk*`, the dual walk with multiplier `2`), and `AxisSummable ν` is
`axisSummable` (lap 14).  A twisted drift constant `K_c ≠ 0` is
`driftDistributionNonzero` (lap 26).
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Finset

/-- **`SubsetPhaseUniform` holds.**  The measure-free coefficient mass of the twisted `2^x` axis
has the summable majorant `C/(x+1)^2`, uniformly over unit twists. -/
@[blueprint (title := "Collatz mirror: the twisted 2^x-axis coefficient mass has a summable majorant uniform over unit twists")]
theorem subsetPhaseUniform : SubsetPhaseUniform := by
  obtain ⟨C, _, h⟩ := NormalNumbers.CollatzMirror.exists_sum_norm_pathC_le_pow 2
  refine ⟨fun x : ℕ => C / ((x : ℝ) + 1) ^ 2, ?_, fun x c hc => h c hc x⟩
  have hs : Summable fun x : ℕ => 1 / ((x : ℝ) + 1) ^ 2 := by
    have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)
    simpa [Function.comp_def] using this
  exact (hs.mul_left C).congr fun x => by rw [mul_one_div]

/-- **`DualSyracuseUniform ν` holds for every two-map measure** (pool paper 3.2, recorded open in
lap 9).  Uniformly over unit twists `3 ∤ c`, `‖Ψ_c(x)‖ ≤ B x` with `Σ_x B x < ∞`. -/
@[blueprint (title := "Collatz mirror: the dual Syracuse twisted axis values have a summable bound uniform over unit twists")]
theorem dualSyracuseUniform {ν : Measure ℝ} (hν : NormalNumbers.CollatzMirror.IsTwoMapMeasure ν) :
    DualSyracuseUniform ν :=
  dualSyracuseUniform_of_subsetPhaseUniform hν subsetPhaseUniform

/-- `SubsetPhaseSummable c` holds for every unit twist `c`. -/
theorem subsetPhaseSummable {c : ℕ} (hc : ¬ 3 ∣ c) : SubsetPhaseSummable c := by
  obtain ⟨B, hB, hle⟩ := subsetPhaseUniform
  exact Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun x => hle x c hc) hB

end NormalNumbers.ConjecturePoolCollatzFourier
