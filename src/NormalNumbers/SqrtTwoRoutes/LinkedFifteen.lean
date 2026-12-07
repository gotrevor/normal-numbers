/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.SiblingLink
import NormalNumbers.SqrtTwoRoutes.SiblingCover
import NormalNumbers.SqrtTwoRoutes.LinkedCover.Checked

/-!
# A sibling with the `√2 − 1` link on one digit class mod 15 (edge E5 control)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

The E4 seed (`n0 = 24`, `u = 10832165`, `v = 9783457`) with 15-bit blocks, error allowance
`6/1000`, and the extra move test `a % 2 = (b / 2) % 2` (the second-last `z` bit of each block
equals the last `x` bit).  `Cover15` is the finite certificate in real-interval form, proved by `cover15` from
the kernel tables (`LinkedCover/`; each table module peaks near 6.6 GB, so build them
sequentially on a clean tree).
`intermittentSibling_of_cover15` turns it into an irrational `x` with eventually isolated ones,
`x²` with eventually isolated zeros, and `LinkedAt x i` for every `i ≡ 7 (mod 15)`: a positive
density (`1/15`) of the `√2 − 1` digit link.  `experiments/sibling_branch_check.py` (with
`R=15 ETA_MILLI=6 LINK=1`) re-verifies the cover independently: at least two distinct `x`-words
in every state, in the double-margin form.
-/

namespace NormalNumbers.SqrtTwoRoutes.SiblingBranch

open NormalNumbers.SqrtTwoRoutes.SiblingCover

/-- A 15-bit no-`11` word compatible with the preceding bit. -/
def allowed15 (i a : ℕ) : Prop := a < 32768 ∧ a &&& (a / 2) = 0 ∧ (i = 0 ∨ a < 16384)

/-- The finite certificate for the 1/15 link, in real-interval form. -/
def Cover15 : Prop :=
  ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → ∀ R : ℝ, 1 / 25 ≤ R → R ≤ realHi i j →
    ∃ a b c d : ℕ, a ≠ c ∧
      (allowed15 i a ∧ allowed15 j b ∧ a % 2 = (b / 2) % 2 ∧
        realSlope * a + b + 1 / 25 + 6 / 1000 ≤ 32768 * R ∧
        32768 * R ≤ realSlope * a + b + realHi (a % 2) (b % 2) - 6 / 1000) ∧
      (allowed15 i c ∧ allowed15 j d ∧ c % 2 = (d / 2) % 2 ∧
        realSlope * c + d + 1 / 25 + 6 / 1000 ≤ 32768 * R ∧
        32768 * R ≤ realSlope * c + d + realHi (c % 2) (d % 2) - 6 / 1000)

/-- The E4 seed with 15-bit blocks. -/
noncomputable def e15 : Params where
  n0 := 24
  r := 15
  u := 10832165
  v := 9783457
  η := 6 / 1000
  L := 1 / 25
  U := realHi

theorem e15_good : e15.Good where
  hr := by norm_num [e15]
  hη := by norm_num [e15]
  hu := by norm_num [e15]
  hv := by norm_num [e15]
  seed := by
    simp only [e15, Params.Inv, Rval, realHi, realSlope]
    norm_num

theorem e15_twoWayL (hc : Cover15) : e15.TwoWayL [(13, 14)] := by
  intro i j hi hj R hR
  obtain ⟨a, b, c, d, hac, ⟨ha, hb, hab, h1, h2⟩, ⟨hc', hd, hcd, h3, h4⟩⟩ :=
    hc i j hi hj R hR.1 hR.2
  have hadm : ∀ k w, allowed15 k w → e15.Adm k w := by
    intro k w ⟨w1, w2, w3⟩
    exact ⟨by norm_num [e15]; omega, w2, by norm_num [e15]; omega⟩
  have hlink : ∀ a b : ℕ, a % 2 = (b / 2) % 2 → e15.LinkOK [(13, 14)] a b := by
    intro a b h tt htt
    simp only [List.mem_singleton] at htt
    subst htt
    simp only [e15, bit]
    norm_num
    omega
  have hs : e15.slope = realSlope := by norm_num [Params.slope, e15, realSlope]
  refine ⟨a, b, c, d, hac, ⟨⟨hadm _ _ ha, hadm _ _ hb, ?_, ?_⟩, hlink a b hab⟩,
    ⟨⟨hadm _ _ hc', hadm _ _ hd, ?_, ?_⟩, hlink c d hcd⟩⟩ <;>
    (rw [hs]; simp only [e15]; norm_num; linarith)

/-- **A sibling carrying a positive density of the `√2 − 1` link**, given the 1/15 cover. -/
theorem intermittentSibling_of_cover15 (hc : Cover15) :
    IntermittentLink.IntermittentSibling (fun i => i % 15 ≠ 7) := by
  have := e15.intermittentSibling_of_twoWayL (t := 13) e15_good (by norm_num [e15])
    (e15_twoWayL hc)
  simpa [e15] using this

/-- The kernel-checked 15-bit linked cover (`LinkedCover.real_cover`, exact segment
tables split over `LinkedCover/State*.lean`) is `Cover15`. -/
theorem cover15 : Cover15 := LinkedCover.real_cover

/-- **A sibling with the `√2 − 1` digit link on one class mod 15**: an irrational `x`, eventually
`11`-free, `x²` eventually `00`-free, and digit `i` of `x²` equal to `1 −` digit `i + 1` of `x`
for every large `i ≡ 7 (mod 15)`. -/
theorem intermittentSibling_one_in_fifteen :
    IntermittentLink.IntermittentSibling (fun i => i % 15 ≠ 7) :=
  intermittentSibling_of_cover15 cover15

end NormalNumbers.SqrtTwoRoutes.SiblingBranch
