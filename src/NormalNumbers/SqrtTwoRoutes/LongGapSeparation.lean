/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Self and cross bad shifts are separated

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

In the SST bad set `E_L(Z_n) - E_L(Z_n)`, a cross difference (starts in two distinct long gaps,
in cyclic order) is at distance at least `L` in both directions (`cross_separation`), while a self
difference has norm below `G - L` (`self_separation`).  So for `L ≥ G/2` the self and cross parts
are disjoint, and every shift with `G - L ≤ ‖c‖ < L` succeeds automatically.

**POSITIVE (kernel), exact, lifted inequalities.**  It explains why |B_n| is the sum of the self and
cross measures in fib_badset_anatomy.  OPEN: the cross part for `1/√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.LongGapSeparation

/-- The endpoints a ≤ b ≤ c ≤ d ≤ a+1 lift two different gaps in positive circular order.
A length-L interval starting at x or y fits inside its respective gap. -/
theorem cross_separation {a b c d x y L : ℝ}
    (hbc : b ≤ c) (hda : d ≤ a+1)
    (hx : a ≤ x) (hxb : x+L ≤ b) (hy : c ≤ y) (hyd : y+L ≤ d) :
    L ≤ y-x ∧ L ≤ 1-(y-x) := by
  constructor <;> linarith

/-- Two starts from the interior of one gap of length at most G are closer than G-L. -/
theorem self_separation {a b x y G L : ℝ}
    (hg : b-a ≤ G) (hx : a < x) (hxb : x+L < b)
    (hy : a < y) (hyb : y+L < b) : |y-x| < G-L := by
  rw [abs_lt]
  constructor <;> linarith

end NormalNumbers.SqrtTwoRoutes.LongGapSeparation
