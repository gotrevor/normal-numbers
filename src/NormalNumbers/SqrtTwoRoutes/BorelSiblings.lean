/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.MasterConjectures
import NormalNumbers.DisjunctiveCorollaries

/-!
# Under Borel's conjecture, every sibling is transcendental (edges E4 to E6)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

A sibling (`IsolatedSquareSibling`, `IntermittentSibling F`) is an irrational `x` whose binary
digits eventually avoid `11`.  Such an `x` is not disjunctive, so not normal, so under
`BorelConjecture` it is not algebraic (`transcendental_of_eventually_no11`).

This excludes, conditionally, every construction that places a sibling on finitely many
rational lines `s x + z = R` meeting the parabola `x² + z = α`.  An example is the
rational perfect fibres of the frozen half-linked machine (`rational_perfect_fibre`): each line
meets the parabola in a root of `X² − s X + (R − α)` (`fibre_point_not_eventually_no11`).
Abundance of perfect fibres cannot produce a sibling unless Borel fails.  A sibling has to come
from outputs that adapt across blocks and make `x` transcendental.  Conditional on an open
conjecture: this records a barrier for a route, and is not evidence about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.BorelSiblings

open NormalNumbers NormalNumbers.MasterConjectures Polynomial

/-- **Under Borel, an irrational with eventually no `11` in binary is transcendental.** -/
theorem transcendental_of_eventually_no11 (hB : BorelConjecture) {x : ℝ} (hx : Irrational x)
    {M : ℕ} (h : ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n) : Transcendental ℚ x := by
  intro halg
  have hN := hB x hx halg 2 le_rfl
  obtain ⟨n, hn, hocc⟩ :=
    (hN.isDisjunctive le_rfl).exists_occursAt_ge le_rfl [1, 1] (by simp) M
  exact h n hn hocc

/-- A point of a rational line `s x + z = R` on the parabola `x² + z = α` is algebraic. -/
theorem isAlgebraic_of_line_parabola {s R α : ℚ} {x z : ℝ}
    (hline : (s : ℝ) * x + z = R) (hpar : x ^ 2 + z = α) : IsAlgebraic ℚ x := by
  refine ⟨X ^ 2 - C s * X + C (R - α), ?_, ?_⟩
  · intro h
    have := congrArg (fun P : ℚ[X] => P.coeff 2) h
    simp at this
  · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    linarith

/-- **Fixed rational fibres cannot carry a sibling, under Borel**: an irrational point of a
rational line on the parabola has `11` arbitrarily late in binary. -/
theorem fibre_point_not_eventually_no11 (hB : BorelConjecture) {s R α : ℚ} {x z : ℝ}
    (hx : Irrational x) (hline : (s : ℝ) * x + z = R) (hpar : x ^ 2 + z = α) (M : ℕ) :
    ∃ n, M ≤ n ∧ OccursAt 2 x [1, 1] n := by
  by_contra hne
  push Not at hne
  exact transcendental_of_eventually_no11 hB hx hne (isAlgebraic_of_line_parabola hline hpar)

end NormalNumbers.SqrtTwoRoutes.BorelSiblings
