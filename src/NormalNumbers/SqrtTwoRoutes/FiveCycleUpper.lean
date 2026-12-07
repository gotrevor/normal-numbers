/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleSegments
import NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineLower

/-!
# A first height upper bound for the menu `{43, 55, 67}`

Read `FiveCycleSegments.lean` and `FiveCycleBaselineLower.lean`.  Census:
`experiments/menu_upper/scc_menu.py`.

* `HitM x i`: `11` starts at `i` in `m x` for some `m ∈ {43, 55, 67}` (the predicate of
  `FiveCycleBaselineLower.obstruction`).
* `legal_of_miss`: no hit at `j` is `FiveCycleSegments.Legal3 x j`.
* `window_of_sep`: `Sep x C 1` with `1 ≤ 2^L C` gives a hit in every `[N, 32N + 31L + 4377)`,
  through `FiveCycleSegments.window_segments` and `FewCycleWindow.bound` (`e = 1`, five blocks).
* **`height_window`**: a quadratic irrational `x` of height `H` has a hit in every
  `[N, 32N + 31 log₂ H + 4470)`.
* **`uniform`**: `HeightMenu.Uniform HitM 32 31 4625` (height of `3x`).
* **`coefficient`**: with `FiveCycleBaselineLower.obstruction`, the least height coefficient of the
  menu lies in `[5, 31]`.

**Weight.**  The first upper bound for this menu: independent blocks, each costing a Liouville
step, so slope `2^5` and coefficient `2^5 − 1`.  Joint norms on nested blocks (as in
`FiveThirdsJoint` and `FourStageSeven`) should lower both; the pattern `2r − 1` of those menus
would predict `9`.  No statement about `√2` at its fixed height.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleUpper
open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight FiveCycleSegments

/-- `11` starts at `i` in `m x` for a menu member `m`. -/
def HitM (x : ℝ) (i : ℕ) : Prop :=
  ∃ m : ℕ, FiveCycleBaselineWords.member m ∧ OccursAt 2 ((m : ℝ) * x) [1, 1] i

theorem legal_of_miss {x : ℝ} {j : ℕ} (h : ¬HitM x j) : Legal3 x j := by
  have one (m : ℕ) (hm : FiveCycleBaselineWords.member m) :
      dg ((m : ℕ) * x) j * dg ((m : ℕ) * x) (j + 1) = 0 := by
    have g : ¬(dg ((m : ℝ) * x) j = 1 ∧ dg ((m : ℝ) * x) (j + 1) = 1) := fun H =>
      h ⟨m, hm, (occursAt_pair_iff _ _ _ _).2 H⟩
    simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g
  exact ⟨one 43 (Or.inl rfl), one 55 (Or.inr (Or.inl rfl)), one 67 (Or.inr (Or.inr rfl))⟩

/-- **A `{43, 55, 67}` window from a separation constant.** -/
theorem window_of_sep {x C : ℝ} {L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2:ℝ)^L * C)
    (sep : Sep x C 1) (N : ℕ) : ∃ i, N ≤ i ∧ i < 32*N + 31*L + 4377 ∧ HitM x i := by
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 32*N + 31*L + 4377 → Legal3 x j := fun j h1 h2 =>
    legal_of_miss (hn j h1 h2)
  have hb := bound hC hL sep (window_segments x N (32*N + 31*L + 4377) legal)
  simp only [overhead] at hb
  norm_num at hb
  omega

/-- **The `{43, 55, 67}` height window**: `[N, 32N + 31 log₂ H + 4470)`. -/
theorem height_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 32*N + 31 * Nat.log 2 H + 4470 ∧ HitM x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have sep := quad_sep1 hx ha0 root hH ha hb hc
  have hL := log_cover (H := H) 0 (H' := H) (by simp) (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep (by positivity) hL sep N
  exact ⟨i, h1, by omega, h3⟩

/-- **Uniform form** (height of `3x`, as in `HeightMenu.Uniform`). -/
theorem uniform : HeightMenu.Uniform HitM 32 31 4625 := by
  intro x a b c H hy ha0 root hH1 ha hb hc N
  have hx : Irrational x := by
    rcases hy.mul_cases with h | h
    · exact absurd h (by simp)
    · exact h
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have root' : ((9 * a : ℤ) : ℝ) * x ^ 2 + ((3 * b : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linear_combination root
  have h9 : (9 : ℝ) * H ≤ 2 ^ 4 * H := by nlinarith
  have sep := quad_sep1 (H := 9 * H) hx (by simpa using ha0) root' (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) (by linarith)
  have hL := log_cover (H := H) 4 (H' := 9 * H) h9 (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep (by positivity) hL sep N
  refine ⟨i, h1, ?_, h3⟩
  have : (i : ℝ) < ((32 * N + 31 * (Nat.log 2 H + 4 + 3) + 4377 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this
  linarith

/-- **The `{43, 55, 67}` height coefficient lies in `[5, 31]`.** -/
theorem coefficient :
    HeightMenu.Uniform HitM 32 31 4625 ∧ ∀ α β γ : ℝ, HeightMenu.Uniform HitM α β γ → 5 ≤ β := by
  refine ⟨uniform, fun α β γ h => ?_⟩
  by_contra! hb
  exact FiveCycleBaselineLower.obstruction hb h

end NormalNumbers.SqrtTwoRoutes.FiveCycleUpper
