/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The same dichotomy for `qx + 1`: where Borel's conjecture sits next to Collatz

One scheme, five rows.  A ring of integers, an expanding full-branch digit map at a *driving*
place, and a *size* measured at another place.  The typical drift of the size decides the regime.

| system | driver | size | typical drift | negative-drift clause | positive-drift clause |
|---|---|---|---|---|---|
| `3x + 1` on `ℕ` | parity (2-adic) | real | `½ log (3/4) < 0` | every orbit eventually periodic (`ThreeXNoDivergence`) | |
| `5x + 1` on `ℕ` | parity (2-adic) | real | `½ log (5/4) > 0` | | a divergent orbit has odd-step frequency `½` (`FiveXDivergentGeneric`) |
| system A on `ℤ[√2]` | first embedding | second embedding | `-0.110` | `Basic.FiniteExpansionsA` | |
| `x ↦ (3/2) x mod 1` on `ℤ[1/2]` | real | 2-adic (the denominator) | `log 2 > 0` | | `(3/2)ⁿ mod 1` is generic for the map's invariant density (the Mahler / Vijayaraghavan question) |
| base 2 on `ℤ[√2]` | first embedding | second embedding | `log 2 > 0` | | `√2` is simply normal in base 2 (`Family.BorelRegime` at `[2, 2]`) |

So Borel's conjecture for `√2` is to base 2 what "divergent `5x + 1` orbits have random parity" is
to `5x + 1`, and the Collatz conjecture (without the uniqueness of the cycle) is to `3x + 1` what
finite expansions are to system A.  The provable hinge in every row is the drift lemma
(`Abstract.drift_of_tendsto`): a non-repeating orbit cannot have negative running drift.

**The positive-drift clause is false in characteristic `p`.**  Run the same scheme over `𝔽₂[X]`
with base `X`: a quadratic irrational power series has a non-repeating orbit whose size at the
conjugate place grows deterministically (positive drift), yet its digits are automatic and avoid
`11` forever (`BorelClass/CharTwoSibling.lean`: `pd_equation`, `pd_irrational`, `pd_no_adjacent`).
The drift lemma itself is characteristic-free.  So the two clauses are not symmetric: the
negative-drift side is lattice discreteness plus a hard recurrence question, while the
positive-drift side needs something that exists only with carries.  (Recalled, to verify before
use: Matthews and Leigh's `𝔽₂[x]` analogue of `3x + 1` has a divergent trajectory with visibly
non-random digits, which is the same phenomenon on the Collatz side of the table.)

**Weight.**  A table of analogies made into statements.  It proves nothing in any row, and it
gives no route from one row to another.
-/

namespace NormalNumbers.ConjugateDrift.Parallels

open Filter Topology Function

/-- The accelerated `qx + 1` map on `ℕ` (for odd `q`). -/
def qx1 (q n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (q * n + 1) / 2

/-- **Open node (negative drift, `q = 3`).**  No `3x + 1` orbit is injective, i.e. every orbit is
eventually periodic.  This is the Collatz conjecture without the uniqueness of the cycle.
Believed true (the standard belief); no proof mechanism. -/
def ThreeXNoDivergence : Prop := ∀ n₀ : ℕ, ¬ Injective (fun k => (qx1 3)^[k] n₀)

/-- **Open node (positive drift, `q = 5`).**  A non-repeating `5x + 1` orbit has odd-step
frequency `1/2`.  The exact analogue of simple normality of `√2` in base 2.
Believed true (the standard heuristic; e.g. the orbit of `7` is believed divergent with random
parities); no proof mechanism, and no `5x + 1` orbit is even proved to diverge. -/
def FiveXDivergentGeneric : Prop :=
  ∀ n₀ : ℕ, Injective (fun k => (qx1 5)^[k] n₀) →
    Tendsto
      (fun n : ℕ => (((Finset.range n).filter (fun k => (qx1 5)^[k] n₀ % 2 = 1)).card : ℝ) / n)
      atTop (𝓝 (1 / 2))

end NormalNumbers.ConjugateDrift.Parallels
