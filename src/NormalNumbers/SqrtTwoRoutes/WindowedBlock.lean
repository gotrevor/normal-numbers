/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PadeControl

/-!
# Windowed product blocks (statements; opened 2026-11-24)

**Superseded for the theorem** by the 64-profile version: `WindowedBlockApprox.lean`
(`CoversTwoBits`, `TwoPieceExtraction`), `WindowedBlockCert.lean`, `WindowedBlockPath.lean`,
`WindowedBlockReal.lean` (`sqrtTwo_covers_four_unconditional`).  `PeriodicOn` here is the shared
interface; the `{00, 11}`-only `Prop`s below are kept as the original framing.

Read `../../../MAZE.md` (rows "x, 3x, 5x as the first member of a family" and "Diophantine input
to a carry-automaton certificate") and `PairWindow.lean`.

The refuted block-family rows concern *infinitely-often* statements, where the escape set is either
rational or a positive-entropy Cantor set.  This file concerns *windows*.  For a universal block,
the joint carry automaton of the members has zero entropy, so an escaping window is a chain of at
most `K` periodic pieces of `x`.  Each piece `[a, b)` gives a rational approximation of
exponent `b / a`, so a dyadic or Liouville exponent `κ` bounds the window by `κ^K N + C`.  The pair
`(x, 3x)` with word `11` is the case `K = 2` (`PairWindow.window_structure`).

Finite evidence (`experiments/windowed_block_automaton.py 1,3,5 00,11`): all 8 assignments
(each member misses `00` or misses `11`) give zero-entropy automata (120 states), with chain
length `K ≤ 2` and cycle periods in `{1, 2, 3}`.  The controls behave: `{1,3}`/`11` has zero
entropy with `K = 2` and periods `{1, 2}`, as in `window_structure`; `{1}`/`11` has growth
`log₂ φ`.  This is an automaton computation in Python, not yet a kernel certificate.

* `BlockWindowStructure c`: the open structural statement for `{1, 3, 5}` × `{00, 11}`.
  It is finite and certifiable by a decision procedure over the automaton, but not yet proved.
* `BlockWindowTarget x κ`: the window conclusion.  The planned bridge is
  `BlockWindowStructure → periodic-piece exponent κ → BlockWindowTarget x κ`.  The input is
  Liouville (`κ = 2`) for quadratic `x`, Bauer–Bennett (`κ = 1.465`) for `x = √2 / 21`
  (`21 = lcm(1, 3, 7)` turns each periodic piece into a dyadic approximation of `√2`), or
  `BennettBugeaudPadeTwo` for `√(4^k + 1) / 21`.

Weight, if the bridge lands: extends the positional (window) theorems from the word `11` to
the word set `{00, 11}` with three members.  It does not touch single-stream questions.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers

/-- `x` has period `p` on `[a, b)` (binary digits of the fractional part). -/
def PeriodicOn (x : ℝ) (p a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i + p < b → digitOf 2 (Int.fract x) (i + p) = digitOf 2 (Int.fract x) i

/-- `y` has no occurrence of `w` starting in `[N, N + L)`. -/
def AvoidsOn (y : ℝ) (w : List ℕ) (N L : ℕ) : Prop :=
  ∀ i, N ≤ i → i < N + L → ¬ OccursAt 2 y w i

/-- Escape on a window: each of `x, 3x, 5x` misses `00` or misses `11` there. -/
def BlockEscape (x : ℝ) (N L : ℕ) : Prop :=
  ∀ m ∈ ({1, 3, 5} : Finset ℕ),
    AvoidsOn ((m : ℝ) * x) [0, 0] N L ∨ AvoidsOn ((m : ℝ) * x) [1, 1] N L

/-- **Open structural statement** (finite; evidence `experiments/windowed_block_automaton.py`).
An escaping window is, up to transients of length `c` at its ends and at one switch point,
two periodic pieces of `x` with periods at most `3`. -/
def BlockWindowStructure (c : ℕ) : Prop :=
  ∀ (x : ℝ) (N L : ℕ), BlockEscape x N L → ∃ i₀ p₁ p₂ : ℕ, N ≤ i₀ ∧ i₀ ≤ N + L ∧
    1 ≤ p₁ ∧ p₁ ≤ 3 ∧ 1 ≤ p₂ ∧ p₂ ≤ 3 ∧
    PeriodicOn x p₁ (N + c) i₀ ∧ PeriodicOn x p₂ (i₀ + c) (N + L - c)

/-- **Target.**  `x, 3x` or `5x` has both `00` and `11` in every window `[N, N + L)` with
`B · 2^(κ²(N+1)) ≤ 2^(N+L)`. -/
def BlockWindowTarget (x κ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ N L : ℕ, B * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ (N + L) →
    ¬ BlockEscape x N L

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
