/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SharpPair

/-!
# A kernel-checked base for the pair window `[N, 2N + 2)` below `N = 1938430`

Read `SharpPair.lean` (the chain method and the digit certificate) and `../../../MAZE.md`.

`SharpPair.all_sharp_iff`: the optimal pair constants `2d` for every `d` are equivalent to one
window, every `[N, 2N + 2)` holds `11` in `√2 − 1` or `3(√2 − 1)`.  SharpPair's 20-hit chain is
built for `p/d = 23/11` and breaks at `p = 2, c = 2` (`116 ≥ 2 · 55 + 2`).

* `witnesses`: 33 pair hits (19 from SharpPair, 14 new, `experiments/.../chain_two.py`), each the
  largest hit in its interval `[s, 2s + 2)`.
* **`base`**: every `N < 1938430` has a pair hit in `[N, 2N + 2)`.

**Weight.**  A finite certificate only: no statement about any `N ≥ 1938430`.  It is the
machine-checked base for density corollaries of the pair exception set.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairChainTwo
open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin SharpPair

/-! Private copy of `SharpPair`'s digit certificate (private there; `SharpFifteen` keeps the
same copy).  `SharpPair` itself stays unchanged, since the eighteen-menu window imports it. -/

private def newton (a : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => newton a k ((x+a/x)/2)

private def cert (i c : ℕ) : Prop :=
  let s := c*2^(i+2)
  let a := 2*s^2
  let q := newton a 24 (2*s)
  q^2 ≤ a ∧ a < (q+1)^2 ∧ q%4=3

private instance (i c : ℕ) : Decidable (cert i c) := by unfold cert; infer_instance

private theorem hit_of_cert (i c : ℕ) (h : cert i c) :
    OccursAt 2 ((c:ℝ)*(Real.sqrt 2-1)) [1,1] i := by
  obtain ⟨lo,hi,res⟩ := h
  rw [pair_floor, floor_from_squares i c _ lo hi]
  have hmul : (c:ℤ)*2^(i+2) = 4*((c:ℤ)*2^i) := by rw [pow_add]; ring
  rw [hmul]
  omega

private def checkGroup (ws : List (ℕ × ℕ)) : Bool := ws.all fun w =>
  decide ((w.2=1 ∨ w.2=3) ∧ cert w.1 w.2)

/-- Pair hits `(start, stream)`, stream `1` = `√2 − 1`, `3` = `3(√2 − 1)`. -/
def witnesses : List (ℕ × ℕ) :=
  [(1,1),(5,3),(12,3),(26,3),(54,3),(104,3),(116,1),(234,3),(245,3),(492,3),(513,3),(1029,3),
   (1075,1),(2152,1),(2250,3),(4503,3),(4705,3),(9411,1),(9840,1),(19683,1),(20577,1),(41155,1),
   (43027,1),(86056,3),(89968,1),(179939,3),(188118,3),(376238,1),(393340,1),(786680,1),
   (822441,3),(1644885,3),(1938429,1)]

set_option maxRecDepth 4096 in
theorem checked : checkGroup witnesses = true := by decide +kernel

theorem chained : chain 1938430 2 1 2 0 witnesses = true := by decide

/-- **Every `N < 1938430` has a pair hit in `[N, 2N + 2)`.** -/
theorem base (N : ℕ) (hN : N < 1938430) : ∃ i, N ≤ i ∧ i < 2*N+2 ∧ pairHit i := by
  have g := checked
  simp only [checkGroup, List.all_eq_true, decide_eq_true_eq] at g
  have valid (w : ℕ × ℕ) (hw : w ∈ witnesses) : pairHit w.1 := by
    obtain ⟨tag,hh⟩ := g w hw
    have hit := hit_of_cert w.1 w.2 hh
    rcases tag with h|h
    · left; simpa [h] using hit
    · right; simpa [h] using hit
  obtain ⟨i, h1, h2, h3⟩ := chain_sound (ws := witnesses) (cut := 1938430) (p := 2) (d := 1)
    (c := 2) (start := 0) chained valid (Nat.zero_le _) hN
  exact ⟨i, h1, by simpa using h2, h3⟩

end NormalNumbers.SqrtTwoRoutes.PairChainTwo
