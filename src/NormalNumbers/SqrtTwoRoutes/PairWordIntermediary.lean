/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidRatio

/-!
# A pair word that forces `11` in one stream cannot be rigid

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

The five-bit target: if `01011` occurs in `x` it contains `11`; if it occurs in `3x` then,
in the same window, `x` contains `11` (`three_01011_forces_11`, from the column relation
`RigidRatio.col_three`).  So "`01011` recurs in `x` or in `3x`" would give `11` infinitely often in
`x` alone.

`avoid11_window_avoids_pair_01011` is the reason this cannot be a rigid (zero-entropy) pair
problem: every window on which `x` avoids `11` is a window on which BOTH `x` and `3x` avoid
`01011`.  So the set of `x` for which the pair target fails contains every eventually `11`-free
`x`, and the joint avoidance language has entropy at least `log₂ φ`.  The same holds for any word
that contains `11` and whose occurrence in `3x` forces `11` in `x`.  Numerics
(`experiments/pair_word_entropy.py`, carry transducer): the joint `01011`-free entropy is
0.881 bits/digit, against 0 for the word `11` (the pair theorem's rigidity, control) and 0.694 for
`x` alone `11`-free.  Weight: a screen.  The five-bit intermediary sits in the positive-entropy
regime where Liouville, Ridout and Subspace arguments do not bite; its difficulty is the
single-stream question itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairWordIntermediary
open NormalNumbers NormalNumbers.SqrtTwoRoutes
open MultiImageRigidity TriplePin RigidRatio

/-- `w` reads `0 1 0 1 1` at positions `i, …, i+4`. -/
def Has01011 (w : ℝ) (i : ℕ) : Prop :=
  dg w i = 0 ∧ dg w (i+1) = 1 ∧ dg w (i+2) = 0 ∧ dg w (i+3) = 1 ∧ dg w (i+4) = 1

/-- `w` has `1 1` at positions `k, k+1`. -/
def Has11 (w : ℝ) (k : ℕ) : Prop := dg w k = 1 ∧ dg w (k+1) = 1

/-- **Same-window forcing.**  If `3x` reads `01011` at `i, …, i+4`, then `x` has `11` at some
`k ∈ [i, i+4]`. -/
theorem three_01011_forces_11 (x : ℝ) (i : ℕ) (h : Has01011 (3*x) i) :
    ∃ k, i ≤ k ∧ k ≤ i+4 ∧ Has11 x k := by
  by_contra hno
  push Not at hno
  unfold Has11 at hno
  unfold Has01011 at h
  obtain ⟨y0, y1, y2, y3, y4⟩ := h
  have e0 := col_three x i
  have e1 := col_three x (i+1)
  have e2 := col_three x (i+2)
  have e3 := col_three x (i+3)
  have e4 := col_three x (i+4)
  have b0 := c3_bounds x i
  have b1 := c3_bounds x (i+1)
  have b2 := c3_bounds x (i+2)
  have b3 := c3_bounds x (i+3)
  have b4 := c3_bounds x (i+4)
  have b5 := c3_bounds x (i+5)
  have d0 := dg_le x i
  have d1 := dg_le x (i+1)
  have d2 := dg_le x (i+2)
  have d3 := dg_le x (i+3)
  have d4 := dg_le x (i+4)
  have d5 := dg_le x (i+5)
  have n0 := hno i le_rfl (by omega)
  have n1 := hno (i+1) (by omega) (by omega)
  have n2 := hno (i+2) (by omega) (by omega)
  have n3 := hno (i+3) (by omega) (by omega)
  have n4 := hno (i+4) (by omega) le_rfl
  simp only [show i+1+1 = i+2 by omega, show i+2+1 = i+3 by omega, show i+3+1 = i+4 by omega,
    show i+4+1 = i+5 by omega] at e0 e1 e2 e3 e4 n0 n1 n2 n3 n4
  rw [y0] at e0; rw [y1] at e1; rw [y2] at e2; rw [y3] at e3; rw [y4] at e4
  omega

/-- `01011` itself contains `11` (at offset 3). -/
theorem has01011_has11 (w : ℝ) (i : ℕ) (h : Has01011 w i) : Has11 w (i+3) := by
  obtain ⟨_, _, _, h3, h4⟩ := h
  exact ⟨h3, by simpa [show i+3+1 = i+4 by omega] using h4⟩

/-- **The screen.**  A window on which `x` avoids `11` is a window on which both `x` and `3x`
avoid `01011`. -/
theorem avoid11_window_avoids_pair_01011 (x : ℝ) (N M : ℕ)
    (h : ∀ k, N ≤ k → k ≤ M + 4 → ¬ Has11 x k) :
    ∀ i, N ≤ i → i ≤ M → ¬ Has01011 x i ∧ ¬ Has01011 (3*x) i := by
  intro i hi hm
  refine ⟨fun hx => h (i+3) (by omega) (by omega) (has01011_has11 x i hx), fun h3 => ?_⟩
  obtain ⟨k, hk1, hk2, hk⟩ := three_01011_forces_11 x i h3
  exact h k (by omega) (by omega) hk

/-- Hence: the pair target "`01011` in `x` or `3x` arbitrarily late" fails for every `x` that
is eventually `11`-free. -/
theorem eventually_avoid11_fails_target (x : ℝ) (N : ℕ) (h : ∀ k, N ≤ k → ¬ Has11 x k) :
    ∀ i, N ≤ i → ¬ (Has01011 x i ∨ Has01011 (3*x) i) := by
  intro i hi hor
  have := avoid11_window_avoids_pair_01011 x N i (fun k hk _ => h k hk) i hi le_rfl
  rcases hor with h1 | h1
  · exact this.1 h1
  · exact this.2 h1

end NormalNumbers.SqrtTwoRoutes.PairWordIntermediary
