/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzBorel

/-!
# One family: the 2-adic Borel conjecture is `q = 1`, Collatz is `q = 3`

The maps `x ↦ x / 2 ∣ (q x + d) / 2` on `ℤ₂` (`q`, `d` odd) are all conjugate to the full shift.
The dichotomy "an algebraic point repeats or has a normal itinerary" can be asked of each.

| `q` | real multipliers | rational points | the dichotomy says |
|---|---|---|---|
| `1` (`d = -1`: the binary shift, `o k = 2 o (k+1) + b k`) | `1/2, 1/2` | always repeat (`not_injective_of_unit`) | binary digits of an algebraic irrational 2-adic integer are normal (`TwoAdicBorel`) |
| `-1` | `1/2, 1/2` in size | always repeat (`not_injective_of_unit`) | a signed-binary Borel statement |
| `3` | `1/2, 3/2`, mean drift `< 0` | never normal (`CollatzBorel.not_normal_of_int_orbit`); repeat iff Collatz without divergence | Collatz-Borel |
| `≥ 5` | mean drift `> 0` | believed to diverge with normal parity for most starts | divergent rational orbits are normal too |

So the rational case of the dichotomy is a theorem for the units `q = ±1` (every step contracts:
the Pisot regime), an open problem for `q = 3` (contraction only on average), and expected to
change character for `q ≥ 5`; the irrational case is open for every `q`, and for `q = 1` it is
Borel's conjecture in its 2-adic form.

**Weight.**  Definitions and two easy theorems.  The content is the placement: Borel's conjecture
(2-adic form) and the Collatz conjecture (no-divergence half) are the `q = 1` and `q = 3` members
of one one-parameter family of statements, and they differ in which half is known.
-/

namespace NormalNumbers.ConjugateDrift.CollatzFamily

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel

/-- The dichotomy for the `qx + d` map: the orbit of an algebraic 2-adic integer repeats or its
itinerary is normal. -/
def AlgebraicDichotomyAt (q d : ℤ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b → IsAlgebraic ℤ (o 0) →
    ¬ Injective o ∨ IsNormalSequence 2 (bits b)

/-- Consistency with `CollatzBorel.AlgebraicDichotomy`.  Proof: casts only. -/
theorem algebraicDichotomy_iff (q : ℕ) : AlgebraicDichotomy q ↔ AlgebraicDichotomyAt q 1 := by
  simp only [AlgebraicDichotomy, AlgebraicDichotomyAt]
  push_cast
  rfl

/-- For `q = 1`, `d = -1` the orbit relation is the binary digit recursion.
English proof: unfold; `2 * o (k + 1) = o k - 1` or `= o k`. -/
theorem isOrbit_binary_iff {R : Type*} [CommRing R] (o : ℕ → R) (b : ℕ → Bool) :
    IsOrbit (1 : R) (-1) o b ↔ ∀ k, o k = 2 * o (k + 1) + (if b k then 1 else 0) := by
  refine forall_congr' fun k => ?_
  cases b k <;> simp only [if_true, if_false, Bool.false_eq_true] <;>
    constructor <;> intro h <;> linear_combination -h

/-- **Open node: Borel's conjecture, 2-adic form**, as the `q = 1` member of the family.  The
binary digits of an algebraic 2-adic integer are eventually periodic (the orbit repeats) or
normal.  Conjectural (the standard belief, by analogy with the real case); no mechanism. -/
def TwoAdicBorel : Prop := AlgebraicDichotomyAt 1 (-1)

/-- **The Pisot regime: units.**  For `q = ±1` every integer orbit repeats.

English proof: `|o (k + 1)| ≤ (|o k| + |d|) / 2`, so by induction
`|o k| ≤ max |o 0| |d|`; an injective map from `ℕ` into a finite interval of `ℤ` is impossible
(`Set.Finite` of `Set.Icc`, `Set.infinite_range_of_injective`). -/
theorem not_injective_of_unit (q d : ℤ) (hq : q = 1 ∨ q = -1) (o : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit q d o b) : ¬ Injective o := by
  intro hinj
  set M := max |o 0| |d|
  have hd : |d| ≤ M := le_max_right _ _
  have hb : ∀ k, |o k| ≤ M := by
    intro k
    induction k with
    | zero => exact le_max_left _ _
    | succ k ih =>
      have h := horb k
      have hq' : |q * o k| = |o k| := by
        rcases hq with rfl | rfl <;> simp
      have : |2 * o (k + 1)| ≤ 2 * M := by
        rw [h]; split_ifs
        · calc |q * o k + d| ≤ |q * o k| + |d| := abs_add_le _ _
            _ ≤ 2 * M := by rw [hq']; linarith
        · have := abs_nonneg d; linarith
      rw [abs_mul] at this; norm_num at this; linarith
  have hfin : (Set.range o).Finite :=
    (Set.finite_Icc (-M) M).subset (by
      rintro _ ⟨k, rfl⟩; exact abs_le.mp (hb k))
  exact Set.infinite_range_of_injective hinj hfin

/-- So integers satisfy the dichotomy unconditionally when `q = ±1`.
English proof: push the orbit into `ℤ_[2]`; the repeat is preserved. -/
theorem dichotomy_unit_int (q d : ℤ) (hq : q = 1 ∨ q = -1) (o : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit q d o b) : ¬ Injective (fun k => (o k : ℤ_[2])) := by
  intro hinj
  exact not_injective_of_unit q d hq o b horb
    (Injective.of_comp (f := fun z : ℤ => (z : ℤ_[2])) hinj)

end NormalNumbers.ConjugateDrift.CollatzFamily
