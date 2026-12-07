/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.Disjunctive
import NormalNumbers.SqrtTwoRoutes.ConvolutionCarry
import NormalNumbers.SqrtTwoRoutes.SiblingBranch

/-!
# Intermittent link between the digits of `x²` and `x` (edge E5)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E5).

For `T = √2 − 1`, `T² = 1 − 2T`, so digit `i` of `T²` is `1 − ` digit `i + 1` of `T`
(`LinkedAt`).  E4 (`SiblingBranch.isolatedSquareSibling`) dropped this link entirely.  E5 asks
how much of it can be imposed before the sibling disappears: `IntermittentSibling F` demands the
link at every position outside a free set `F`, eventually.

* `intermittentSibling_mono` (kernel): freeing more positions weakens the statement.
* `intermittentSibling_univ` (kernel): with every position free it is exactly
  `IsolatedSquareSibling`, hence true (`intermittentSibling_univ_holds`).
* Open: `IntermittentSibling (fun i => i % 2 = 0)`, the half link.  Finite evidence: the prefix
  tree grows at about `1.037` per bit, matching the entropy prediction `2^(h−1)` with `h = 1.0527`
  the entropy of the linked pair shift (`experiments/linked_pair_entropy.py`).  With two thirds
  of the positions linked the tree decays (`h = 0.8978`), and one residue class at `M0 = 10`
  dies at depth 91 (`experiments/intermittent_sibling.py`).  Heuristic only.
-/

namespace NormalNumbers.SqrtTwoRoutes.IntermittentLink

open NormalNumbers

/-- The `√2 − 1` digit link at position `i`: digit `i` of `x²` is `1 −` digit `i + 1` of `x`. -/
def LinkedAt (x : ℝ) (i : ℕ) : Prop :=
  digitOf 2 (Int.fract (x ^ 2)) i = 1 - digitOf 2 (Int.fract x) (i + 1)

/-- **Open node (E5).**  An irrational `x` with eventually isolated ones, `x²` with eventually
isolated zeros, and the `√2 − 1` link at every position outside the free set `F`, eventually. -/
def IntermittentSibling (F : ℕ → Prop) : Prop :=
  ∃ x : ℝ, Irrational x ∧ (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n) ∧
    (∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 (x ^ 2) [0, 0] n) ∧
    ∃ M, ∀ i, M ≤ i → ¬ F i → LinkedAt x i

/-- Freeing more positions weakens the statement. -/
theorem intermittentSibling_mono {F G : ℕ → Prop} (hFG : ∀ i, F i → G i)
    (h : IntermittentSibling F) : IntermittentSibling G := by
  obtain ⟨x, hx, h1, h2, M, hM⟩ := h
  exact ⟨x, hx, h1, h2, M, fun i hi hG => hM i hi (fun hF => hG (hFG i hF))⟩

/-- With every position free, the intermittent sibling is the E4 sibling. -/
theorem intermittentSibling_univ :
    IntermittentSibling (fun _ => True) ↔ ConvCarry.IsolatedSquareSibling := by
  constructor
  · rintro ⟨x, hx, h1, h2, -⟩
    exact ⟨x, hx, h1, h2⟩
  · rintro ⟨x, hx, h1, h2⟩
    exact ⟨x, hx, h1, h2, 0, fun _ _ h => absurd trivial h⟩

theorem intermittentSibling_univ_holds : IntermittentSibling (fun _ => True) :=
  intermittentSibling_univ.2 SiblingBranch.isolatedSquareSibling

/-- The half link, the open E5 target: free positions are the even digit indices. -/
def HalfLinkSibling : Prop := IntermittentSibling (fun i => i % 2 = 0)

end NormalNumbers.SqrtTwoRoutes.IntermittentLink
