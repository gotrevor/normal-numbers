/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.SiblingLink
import NormalNumbers.SqrtTwoRoutes.EighthCover.Checked

/-!
# A sibling with the `√2 − 1` link on one digit class mod 8 (edge E5)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

The 16-bit certificate: seed `n0 = 31`, `u = 822083585`, `v = 1832779775`, error
allowance `1/4096`, invariant `[40/2048, U i j]` with `U = (2244, 1220, 817, 817)/2048`, and two
link tests per block, `(6, 7)` and `(14, 15)` (`EighthCover.linked`).  The finite leg is
`EighthCover.real_cover` (174570 two-witness segments split over `EighthCover/State*.lean`) and
the actual-seed bridge is `e8_good`, `e8_twoWayL`; the seed is **not** `11`-free,
so this uses the eventual stitch (`Params.no11E`, `sibling_of_twoWayL`).

`intermittentSibling_one_in_eight`: an irrational `x`, eventually `11`-free, with `x²`
eventually `00`-free, and `LinkedAt x i` for every large `i ≡ 5 (mod 8)`.  It doubles the
link density of `intermittentSibling_one_in_fifteen` (1/15 → 1/8).  Like E4, it is a barrier
result about the method, and says nothing about `√2` itself.
-/

namespace NormalNumbers.SqrtTwoRoutes.SiblingBranch

open NormalNumbers.SqrtTwoRoutes.EighthCover

/-- The 16-bit seed and invariant. -/
noncomputable def e8 : Params where
  n0 := 31
  r := 16
  u := 822083585
  v := 1832779775
  η := 1 / 4096
  L := 40 / 2048
  U := realHi

theorem e8_good : e8.Good where
  hr := by norm_num [e8]
  hη := by norm_num [e8]
  hu := by norm_num [e8]
  hv := by norm_num [e8]
  seed := by norm_num [e8, Params.Inv, Rval, realHi, upper]

/-- The seed contains `11`, so the strict stitch (`sibling_of_twoWay`) does not apply. -/
theorem e8_seed_not_noAdj : ¬ NoAdj e8.u := by
  simp only [e8, NoAdj]; decide

private theorem fits {i j a b : ℕ} {R : ℝ}
    (ha : allowed i a) (hb : allowed j b) (hl : linked a b)
    (h1 : realSlope * a + b + 40 / 2048 + 1 / 2048 ≤ 65536 * R)
    (h2 : 65536 * R ≤ realSlope * a + b + realHi (a % 2) (b % 2) - 1 / 2048) :
    e8.Fits i j a b R ∧ e8.LinkOK [(6, 7), (14, 15)] a b := by
  have hs : e8.slope = realSlope + 1 / 1073741824 := by
    norm_num [e8, Params.slope, realSlope]
  have hmax : (a : ℝ) < 65536 := by exact_mod_cast ha.1
  refine ⟨⟨ha, hb, ?_, ?_⟩, ?_⟩
  · rw [hs]; norm_num [e8, realSlope] at h1 ⊢
    linarith only [h1, hmax]
  · rw [hs]; norm_num [e8, realSlope] at h2 ⊢
    have hnon : (0 : ℝ) ≤ a := by positivity
    linarith only [h2, hnon]
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simpa [bit, e8] using hl.2.symm
    · rcases List.mem_singleton.mp ht with rfl
      simpa [bit, e8] using hl.1.symm

/-- The actual-seed bridge: the kernel-checked cover is a linked two-way certificate. -/
theorem e8_twoWayL : e8.TwoWayL [(6, 7), (14, 15)] := by
  intro i j hi hj R hR
  obtain ⟨a, b, c, d, hd, ⟨ha, hb, hab, h1, h2⟩, ⟨hc, he, hcd, h3, h4⟩⟩ :=
    real_cover i j hi hj R hR.1 hR.2
  exact ⟨a, b, c, d, hd, fits ha hb hab h1 h2, fits hc he hcd h3 h4⟩

/-- **A sibling with the `√2 − 1` digit link on one class mod 8**: an irrational `x`, eventually
`11`-free, `x²` eventually `00`-free, and digit `i` of `x²` equal to `1 −` digit `i + 1` of `x`
for every large `i ≡ 5 (mod 8)`. -/
theorem intermittentSibling_one_in_eight :
    IntermittentLink.IntermittentSibling (fun i => i % 8 ≠ 5) := by
  have := e8.intermittentSibling_of_twoWayL_list (ts := [6, 14]) e8_good
    (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> norm_num [e8])
    e8_twoWayL
  refine IntermittentLink.intermittentSibling_mono (fun i h => ?_) this
  have h1 := h 6 (by simp)
  have h2 := h 14 (by simp)
  simp only [e8] at h1 h2
  omega

end NormalNumbers.SqrtTwoRoutes.SiblingBranch
