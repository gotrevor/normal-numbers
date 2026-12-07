/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# A sharper lower bound for `dim_H {x : x, x² both 11-free}`: a recorded node, not scheduled

Lane E, lap 12.

`TopHausdorff.dimH_jointSet_ge` gives `1/15`.  The tree behind it (`TopGrowCert`) asks for two
children per look-ahead box; weighting the boxes (a Frostman, i.e. sub-eigenvector, condition
`v(a) ≤ max_s λ^(-s) Σ_h min_{a' ∈ child range} v(a')`) gives more.  `JointSetDimFifth` records the
outcome of that probe as a node.
-/

namespace NormalNumbers.BorelClass.TopDimension

open scoped NNReal ENNReal

/-- **Open node (believed, not scheduled): `dim_H S ≥ 1/5`.**

Mechanism: the lap-10 model (`TopGrowCert.OkChild`) at one precision `p`, one block length per
box, all good blocks of that length as children (disjoint `x`-cells), and box weights `v ≥ 0`
with `v(a) ≤ λ^(-s) Σ_h min_{a' in the child's range} v(a')`; a nested-interval decode (the
weighted form of `TopHausdorff.decode_holder`) then gives `dim_H ≥ log₂ λ`.

Evidence (`experiments/ruler_zero/probe12_frostman.js`, floating point, value iteration and
bisection on `λ`): the largest `λ` with a nonzero sub-solution is `1.0864, 1.1189, 1.1414, 1.1597`
at `p = 12, 14, 16, 18` (block lengths up to `p - 3`), i.e. `dim_H S ≥ 0.120, 0.162, 0.191, 0.214`.
Control: the resonant multiplier `w = 1/2` gives `λ = 1` (no certificate) at `p = 14, 16`.  The
increments shrink (`0.042, 0.029, 0.023`), so the method's ceiling is near `0.28`, below the
sum-minus-one value `2 log₂ φ - 1 ≈ 0.388` (`JointSetExpectedRate`): it sharpens `1/15` and
cannot test that heuristic.  Believed for `1/5` (the `p = 18` table, checked exactly, would
do it; about `4.7·10⁶` child ranges).  Not scheduled (lane E, lap 12). -/
def JointSetDimFifth : Prop := ((1 / 5 : ℝ≥0) : ℝ≥0∞) ≤ dimH JointSet

end NormalNumbers.BorelClass.TopDimension
