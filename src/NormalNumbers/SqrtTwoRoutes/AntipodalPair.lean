/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Antipodal pair: a parity-free sufficient condition for both Q halves

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The Q block is `Qbase + v`, and the half `v` vs `v + 1/2` is a binary digit of `θ`.
`both_halves`: let `u` be the displacement of one repair candidate and `u + 1/2 + e` that of a
second (targeting another anchor, width `B`).  If the DOUBLED displacement `2u = j + 2z` with
`0 < z ≤ A` and `0 < z + e ≤ B`, then under either half one candidate lands forward within its
width.  With `s = (q' - q) - (y - x)` a Pell solution `p^2 - 2 s^2 = ±1`, `p` odd, one has
`s θ = p/2 + e` with `|e| = 1/(2|s √2 + p|)`, and `2u` is known without the digit.

**POSITIVE (kernel), geometry only.**  Scope: an ex ante certificate on the pairs it covers;
numerics cover 8 of 11 both-clear `1/√2` rows, no rate claim.  OPEN: constructing `q, q'`
from `s` and the anchors.
-/

namespace NormalNumbers.SqrtTwoRoutes.AntipodalPair

/-- A displacement lies strictly forward of an anchor, within its allowed distance. -/
def Forward (u width : ℝ) : Prop := ∃ k : ℤ, 0 < u-k ∧ u-k ≤ width

/-- Two possible correcting points can target different anchors and use different widths.
Their displacements differ by a half-turn plus e. Knowing the doubled phase suffices. -/
theorem both_halves {u z e A B : ℝ} {j : ℤ} (h : 2*u = j+2*z)
    (hA : 0 < z ∧ z ≤ A) (hB : 0 < z+e ∧ z+e ≤ B) :
    (Forward u A ∨ Forward (u+1/2+e) B) ∧
    (Forward (u+1/2) A ∨ Forward (u+1/2+e+1/2) B) := by
  let k := j / 2
  have par : j = 2*k ∨ j = 2*k+1 := by dsimp [k]; omega
  rcases par with hj|hj
  · rw [hj] at h
    push_cast at h
    exact ⟨Or.inl ⟨k, by linarith [hA.1], by linarith [hA.2]⟩,
      Or.inr ⟨k+1, by push_cast; linarith [hB.1], by push_cast; linarith [hB.2]⟩⟩
  · rw [hj] at h
    push_cast at h
    exact ⟨Or.inr ⟨k+1, by push_cast; linarith [hB.1], by push_cast; linarith [hB.2]⟩,
      Or.inl ⟨k+1, by push_cast; linarith [hA.1], by push_cast; linarith [hA.2]⟩⟩

end NormalNumbers.SqrtTwoRoutes.AntipodalPair
