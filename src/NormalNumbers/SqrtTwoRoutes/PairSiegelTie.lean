/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The Siegel tie at window coefficient 2, and why more failure points do not move it

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

A pair certificate at real slope `s` and window coefficient `κ` (the window `[N, κN + C)`,
`κ = 2 + 1/d`) is a form `Σ v X^a Y^c W^e` with real weights `(s, 2, 1)` and adic weights
`(r, 2)` in `(u, Y)`, where on the lower boundary `r = (s + κ - 2)/κ`.  The leading lattice counts
are `#cols ~ S²/(2s)` and `#keys ~ S²/(4r)`, so Siegel's lemma produces forms exactly when
`2r > s`.  `siegel_tie_iff`: for `0 < s < 2` that is `κ > 2`, **for every slope**: the window
coefficient 2 is a leading-order tie, and `PairWeightBarrier.barrier` is its exact
sharpening at `κ = 2`.

For `n` failed windows (independent integer points, real and adic weights scaled per point by
`λₖ`), both regions are weighted simplices in `2n` variables and the `λₖ` cancel: the volume ratio
is `∏ₖ 2 rₖ / sₖ` (paper count).  `multi_point_tie`: if every `κₖ ≤ 2` the product is at most 1.
So adding failure points (a gap principle by product auxiliary forms) cannot beat the floor at
leading order; that needs a non-product input (a zero estimate of Roth type, or linear forms in
logarithms).

Weight: the elementary inequalities behind a screening argument; the volume counts are paper.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairSiegelTie

/-- The lower-boundary adic slope at real slope `s` and window coefficient `κ`. -/
noncomputable def rb (κ s : ℝ) : ℝ := (s + κ - 2) / κ

/-- **The Siegel tie**: for `s < 2` and `κ > 0`, the count condition `s < 2 r` holds iff
`κ > 2` (it is `(2 - s)(κ - 2) > 0`). -/
theorem siegel_tie_iff {κ s : ℝ} (hκ : 0 < κ) (hs2 : s < 2) :
    s < 2 * rb κ s ↔ 2 < κ := by
  unfold rb
  rw [show 2 * ((s + κ - 2) / κ) = (2 * (s + κ - 2)) / κ by ring, lt_div_iff₀ hκ]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- At or below coefficient 2 the ratio `2 r / s` is at most 1, at every slope. -/
theorem ratio_le_one {κ s : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hs0 : 0 < s) (hs2 : s < 2) :
    2 * rb κ s / s ≤ 1 := by
  rw [div_le_one hs0]
  unfold rb
  rw [show 2 * ((s + κ - 2) / κ) = (2 * (s + κ - 2)) / κ by ring, div_le_iff₀ hκ]
  nlinarith

/-- **Many failure points do not help**: the product of the per-point count ratios is at most 1
when every window coefficient is at most 2. -/
theorem multi_point_tie {ι : Type*} (P : Finset ι) (κ s : ι → ℝ)
    (h : ∀ k ∈ P, 0 < κ k ∧ κ k ≤ 2 ∧ 0 < s k ∧ s k < 2)
    (hr : ∀ k ∈ P, 0 ≤ rb (κ k) (s k)) :
    ∏ k ∈ P, (2 * rb (κ k) (s k) / s k) ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro k hk
    exact div_nonneg (mul_nonneg (by norm_num) (hr k hk)) (h k hk).2.2.1.le
  · intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := h k hk
    exact ratio_le_one h1 h2 h3 h4

end NormalNumbers.SqrtTwoRoutes.PairSiegelTie
