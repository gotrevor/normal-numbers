/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# No globally fixed finite offset set repairs shrinking gaps

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The pair-cover condition repairs a resonant pair at level `n` by an integer offset `s`
with `0 < {s θ} ≤ L_n = λ G_n`.
* `min_phase_pos`: for irrational `θ` and a finite set `S` of integers there is `δ > 0` below
  every positive phase `{s θ}`, `s ∈ S` (the phase of `s = 0` is `0`).
* `eventually_useless`: if `L_n → 0`, then eventually NO offset in `S` is admissible at level
  `n`.  Since `G_n → 0` along the nested fibbinary supports, one fixed finite step alphabet cannot
  repair pairs at all large levels.

**NEGATIVE (kernel).**  Scope: this excludes only a globally fixed finite set of integer offsets.
Level-dependent finite families (the 84 greedy opposite-child offsets at `n = 22` are one)
and finite-state digit rules, whose outputs are unbounded, stay OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.FixedOffsetObstruction
open Filter

/-- An offset `s` is admissible at radius `L` when its forward phase lies in `(0, L]`. -/
def Admissible (θ : ℝ) (L : ℝ) (s : ℤ) : Prop := 0 < Int.fract (s * θ) ∧ Int.fract (s * θ) ≤ L

theorem min_phase_pos {θ : ℝ} (hθ : Irrational θ) (S : Finset ℤ) :
    ∃ δ > 0, ∀ s ∈ S, s ≠ 0 → δ ≤ Int.fract (s * θ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases ha : a = 0
    · refine ⟨δ, hδ, fun s hs hs0 => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact absurd ha hs0
      · exact h s hs hs0
    · have hirr : Irrational (a * θ) := hθ.intCast_mul ha
      have hpos : 0 < Int.fract (a * θ) := Int.fract_pos.2 (hirr.ne_int _)
      refine ⟨min δ (Int.fract (a * θ)), lt_min hδ hpos, fun s hs hs0 => ?_⟩
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h s hs hs0)

theorem eventually_useless {θ : ℝ} (hθ : Irrational θ) (S : Finset ℤ) {L : ℕ → ℝ}
    (hL : Tendsto L atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ s ∈ S, ¬ Admissible θ (L n) s := by
  obtain ⟨δ, hδ, h⟩ := min_phase_pos hθ S
  filter_upwards [hL.eventually (gt_mem_nhds hδ)] with n hn s hs ⟨hpos, hle⟩
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hpos
  exact absurd (hle.trans_lt hn) (not_lt.2 (h s hs hs0))

/-- The pair-cover radius `λ G_n` tends to `0` when `G_n` does. -/
theorem eventually_useless_scaled {θ : ℝ} (hθ : Irrational θ) (S : Finset ℤ) (lam : ℝ)
    {G : ℕ → ℝ} (hG : Tendsto G atTop (nhds 0)) :
    ∀ᶠ n in atTop, ∀ s ∈ S, ¬ Admissible θ (lam * G n) s := by
  have := hG.const_mul lam
  rw [mul_zero] at this
  exact eventually_useless hθ S this

end NormalNumbers.SqrtTwoRoutes.FixedOffsetObstruction
