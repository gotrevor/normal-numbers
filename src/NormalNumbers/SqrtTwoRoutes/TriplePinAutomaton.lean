/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The finite automaton behind E7 pinning

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E7).

For `u = x² − 2x`, `v₂ = u + 2x = x²` and `v₃ = u + 8x = x² + 6x`, binary column addition reads
`uₖ + xₖ₊₁ + c₂(k+1) = v₂,ₖ + 2·c₂(k)` and `uₖ + xₖ₊₃ + c₃(k+1) = v₃,ₖ + 2·c₃(k)` with carries in
`{0, 1}`.  A state at digit index `j` records the two carries entering column `j − 1`, the digits
`uⱼ, v₂,ⱼ, v₃,ⱼ`, and the window `xⱼ xⱼ₊₁ xⱼ₊₂`.  A step `j → j − 1` reads the next shallower
digit of `x` and is legal when `x` avoids `11`, `u` and `v₂` avoid `00`, and `v₃` avoids `11`.

* `fwd i`: the states reachable in `i` steps from any legal state.
* `layer n ⊆ fwd 5`: states at depth `n` above a *disagreement*, a step with `uₖ ≠ 1 − xₖ₊₂`
  followed by one more legal step.
* `layer_stable` (`decide`): `layer 4 = layer 3`, and every state of `layer 3` has window
  `000`, `010` or `101` (`layer_three_windows`).

So a disagreement forces a `0`-run or a `10`-run on everything deeper than `k + 3`.  The real
number bridge is `TriplePinCert`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TriplePin

/-- Automaton state at digit index `j`. -/
structure St where
  c2 : ℕ
  c3 : ℕ
  pu : ℕ
  pv2 : ℕ
  pv3 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
deriving DecidableEq, Repr

/-- Step choices `(x₀, u, n₂, n₃, v₂, v₃)`: new `x` digit, new `u` digit, outgoing carries, new
`v` digits. -/
def cands : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].flatMap fun c =>
    [0, 1].flatMap fun d => [0, 1].flatMap fun e => [0, 1].map fun f => (a, b, c, d, e, f)

/-- Legality of a step. -/
def ok (s : St) (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (x0, u, n2, n3, v2, v3) := q
  x0 * s.x1 == 0 && u + s.pu != 0 && u + s.x1 + s.c2 == v2 + 2 * n2 && v2 + s.pv2 != 0 &&
    u + s.x3 + s.c3 == v3 + 2 * n3 && v3 * s.pv3 == 0

/-- The state after a step. -/
def nxt (s : St) (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : St :=
  let (x0, u, n2, n3, v2, v3) := q
  ⟨n2, n3, u, v2, v3, x0, s.x1, s.x2⟩

/-- Legal successors. -/
def succs (s : St) : List St := ((cands.filter (ok s)).map (nxt s))

/-- A step whose new `u` digit disagrees with the link value `1 − xₖ₊₂`. -/
def diffSuccs (s : St) : List St :=
  ((cands.filter fun q => ok s q && q.2.1 != 1 - s.x2).map (nxt s))

/-- All states with `0/1` entries whose `x` window avoids `11`. -/
def allSt : List St :=
  ([0, 1].flatMap fun a => [0, 1].flatMap fun b => [0, 1].flatMap fun c =>
    [0, 1].flatMap fun d => [0, 1].flatMap fun e => [0, 1].flatMap fun f =>
      [0, 1].flatMap fun g => [0, 1].map fun h => (⟨a, b, c, d, e, f, g, h⟩ : St)).filter
    fun s => s.x1 * s.x2 == 0 && s.x2 * s.x3 == 0

/-- Forward-reachable states. -/
def fwd : ℕ → List St
  | 0 => allSt
  | i + 1 => ((fwd i).flatMap succs).dedup

/-- The forward-stable set used below. -/
def F5 : List St := fwd 5

/-- Depth layers above a disagreement (that is followed by one more legal step). -/
def layer : ℕ → List St
  | 0 => []
  | 1 => F5.filter fun s => (diffSuccs s).any fun t => !(succs t).isEmpty
  | n + 2 => F5.filter fun s => (succs s).any fun t => t ∈ layer (n + 1)

theorem layer_stable : layer 4 = layer 3 := by decide +kernel

theorem layer_three_windows :
    ∀ s ∈ layer 3, (s.x1 = 0 ∧ s.x2 = 0 ∧ s.x3 = 0) ∨ (s.x1 = 0 ∧ s.x2 = 1 ∧ s.x3 = 0) ∨
      (s.x1 = 1 ∧ s.x2 = 0 ∧ s.x3 = 1) := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.TriplePin
