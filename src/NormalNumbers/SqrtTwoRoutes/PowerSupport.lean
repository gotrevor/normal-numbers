/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive

/-!
# Nonlinear support among powers: open statements

Read `../../../MAZE.md`.  Statements and probe, 2026-11-27, for the question whether the
roots of one polynomial can support each other (a root that omits a word forcing the word in
another root).

The linear version is closed: rational multiples and translates share one disjunctivity status
(`PairDisjunctive.mul_iff`), and a rational sum of three reals does not force `11` in any of them
(`TraceElevenFree.trace_family_not_countable`).  This file freezes the nonlinear version for the
family `x, x ^ 2, …, x ^ K`.  Nothing here is proved.

* **`FivePowersForceEleven`** (open): all but countably many reals have `11` at arbitrarily late
  positions in one of `x, …, x ^ 5`.
* **`PowersForceEveryWord K`** (open, expected false for every `K`): the same for every binary
  word with one fixed `K`.

**Evidence (finite, `experiments/nonlinear_powers/powers_avoid_probe.py`).**  Counting depth-`30`
cells of `[1/2, 1)` whose first `K` powers all avoid `11` anywhere: `832040` (`K = 1`, the
Fibonacci control), `17799`, `107`, `18`, `3`; growth per bit `1.618, 1.36, 1.11, 1.03, 1.00`
against the independence heuristic `2 (φ/2)^K`.  For `111` at depth `26` five powers still grow
at `1.37` per bit.  A word of length `L` costs each power about `2^-L` bits, so a fixed `K` stops
forcing long words in this count.  The probe counts avoidance everywhere on one interval; the
statements below concern late positions on all of `ℝ`, a different quantifier.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowerSupport

open NormalNumbers

/-- The word occurs at arbitrarily late positions of the binary expansion. -/
def WordIO (x : ℝ) (w : List ℕ) : Prop := ∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x w n

/-- The reals none of whose first `K` powers has the word at arbitrarily late positions. -/
def Unsupported (K : ℕ) (w : List ℕ) : Set ℝ :=
  {x | ∀ k ∈ Finset.Icc 1 K, ¬ WordIO (x ^ k) w}

/-- **Open.**  Five powers support the word `11` off a countable set. -/
def FivePowersForceEleven : Prop := (Unsupported 5 [1, 1]).Countable

/-- **Open, expected false for every `K`.**  A fixed number of powers supports every word. -/
def PowersForceEveryWord (K : ℕ) : Prop :=
  ∀ w : List ℕ, (∀ d ∈ w, d < 2) → (Unsupported K w).Countable

end NormalNumbers.SqrtTwoRoutes.PowerSupport
