/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzUnits

/-!
# The crux splits: `AlgebraicDichotomy 3` is periodicity for rationals plus normality for irrationals

`CollatzBorel.AlgebraicDichotomy 3` says the `3x + 1` orbit of an algebraic 2-adic integer repeats
or has a normal itinerary.  `CollatzBorel.lean` proves two edges out of it and says in prose that
its rational case is the periodicity conjecture.  Here the statement is cut along rationality,
with both halves as named nodes and the cut as a theorem.

* `IsRat x` : `x` is a rational 2-adic integer (`D x = C` for integers `D ≠ 0`, `C`).
* `not_normal_of_rational_orbit` : **unconditional**.  The `3x + d` itinerary (`d` odd) of a
  rational 2-adic integer is never normal.  (`CollatzBorel.not_normal_of_int_orbit` on the integer
  orbit `D o k` of `3x + D d`; `exists_int_orbit` supplies that orbit.)
* `PeriodicityConjecture` : every rational 2-adic integer has a repeating `3x + 1` orbit
  (Lagarias's periodicity conjecture: the parity sequence of a rational with odd denominator is
  eventually periodic).
* `IrrationalCollatzBorel` : the itinerary of an irrational algebraic 2-adic integer is normal.
* `algebraicDichotomy_three_iff` :
  `AlgebraicDichotomy 3 ↔ PeriodicityConjecture ∧ IrrationalCollatzBorel`.
* `threeXd_noDivergence_of_periodicity` : the periodicity conjecture gives "no divergent integer
  orbit" for every `3x + d`, `d` odd; with `d = 1` this is Collatz without divergence.

Compare the units (`CollatzUnits.lean`): there the rational half is a theorem
(`not_injective_of_rational_unit`) and the irrational half is the 2-adic Borel statement.  At
`q = 3` both halves are open, and they do not interact: the rational half is a statement about
integer dynamics, the irrational half about algebraic irrationals only.

**Weight.**  A decomposition and one unconditional theorem that was previously prose
(`CollatzBorel`'s module docstring: "covering every rational with odd denominator").  Neither
half moves.

**Attribution.**  The periodicity conjecture is Lagarias, *The 3x + 1 problem and its
generalizations* (Amer. Math. Monthly 92, 1985), in the form `Q_∞(ℚ ∩ ℤ₂) = ℚ ∩ ℤ₂` for the
conjugacy map; see also Bernstein-Lagarias, *The 3x + 1 conjugacy map* (Canad. J. Math. 48, 1996).
Recalled, not re-read this lap; the Lean statement is the orbit form, which is equivalent to
eventual periodicity of the parity sequence because the itinerary determines the point
(`CollatzFiniteState.itinerary_injective`).
-/

namespace NormalNumbers.ConjugateDrift.CollatzRational

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzFamily
  NormalNumbers.ConjugateDrift.CollatzUnits

/-- `x` is a rational 2-adic integer. -/
def IsRat (x : ℤ_[2]) : Prop := ∃ D C : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * x = C

/-- An integer that is twice a 2-adic integer is twice an integer. -/
theorem exists_int_half (a : ℤ) (z : ℤ_[2]) (hz : (2 : ℤ_[2]) * z = a) :
    ∃ a' : ℤ, a = 2 * a' ∧ z = a' := by
  have hlt : ‖(a : ℤ_[2])‖ < 1 := by
    rw [← hz, PadicInt.norm_lt_one_iff_dvd]
    exact ⟨z, by norm_num⟩
  rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
  obtain ⟨a', ha'⟩ := hlt
  refine ⟨a', by exact_mod_cast ha', ?_⟩
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  apply mul_left_cancel₀ h2
  rw [hz, ha']; push_cast; ring

theorem exists_odd_aux (x : ℤ_[2]) : ∀ n : ℕ, ∀ D C : ℤ, D.natAbs = n → D ≠ 0 →
    (D : ℤ_[2]) * x = C → ∃ D' C' : ℤ, Odd D' ∧ (D' : ℤ_[2]) * x = C' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D C hn hD hDC
    rcases Int.even_or_odd D with ⟨D1, hD1⟩ | hodd
    · have hD1ne : D1 ≠ 0 := by
        rintro rfl
        exact hD (by simpa using hD1)
      obtain ⟨C1, -, hz⟩ := exists_int_half C ((D1 : ℤ_[2]) * x) (by
        rw [← hDC, hD1]; push_cast; ring)
      exact ih D1.natAbs (by omega) D1 C1 rfl hD1ne hz
    · exact ⟨D, C, hodd, hDC⟩

/-- A rational 2-adic integer has an odd denominator. -/
theorem IsRat.exists_odd {x : ℤ_[2]} (h : IsRat x) :
    ∃ D C : ℤ, Odd D ∧ (D : ℤ_[2]) * x = C := by
  obtain ⟨D, C, hD, hDC⟩ := h
  exact exists_odd_aux x _ D C rfl hD hDC

theorem isAlgebraic_of_isRat {x : ℤ_[2]} (h : IsRat x) : IsAlgebraic ℤ x := by
  obtain ⟨D, C, hD, hDC⟩ := h
  refine ⟨Polynomial.C D * Polynomial.X - Polynomial.C C, fun h0 => ?_, ?_⟩
  · have := congrArg (fun p => AddMonoidAlgebra.coeff p 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_C, one_ne_zero, if_false, mul_one, sub_zero, Polynomial.coeff_zero] at this
    exact hD this
  · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    simpa [sub_eq_zero] using hDC

/-- **Clearing the denominator.**  If `D * o 0 = C` then `D * o k` is an integer orbit of
`q x + D d` with the same itinerary. -/
theorem exists_int_orbit (q d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b) (D C : ℤ) (h0 : (D : ℤ_[2]) * o 0 = C) :
    ∃ a : ℕ → ℤ, a 0 = C ∧ (∀ k, (D : ℤ_[2]) * o k = a k) ∧ IsOrbit q (D * d) a b := by
  have hint : ∀ k, ∃ a : ℤ, (D : ℤ_[2]) * o k = a := by
    intro k
    induction k with
    | zero => exact ⟨C, h0⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      have hk := horb k
      cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hk
      · obtain ⟨a', -, hz⟩ := exists_int_half a ((D : ℤ_[2]) * o (k + 1)) (by
          rw [← ha]; linear_combination (D : ℤ_[2]) * hk)
        exact ⟨a', hz⟩
      · obtain ⟨a', -, hz⟩ := exists_int_half (q * a + D * d) ((D : ℤ_[2]) * o (k + 1)) (by
          push_cast; rw [← ha]; linear_combination (D : ℤ_[2]) * hk)
        exact ⟨a', hz⟩
  choose a ha using hint
  refine ⟨a, by exact_mod_cast (ha 0).symm.trans h0, ha, fun k => ?_⟩
  have hk := horb k
  have key : ((2 * a (k + 1) : ℤ) : ℤ_[2]) =
      ((if b k then q * a k + D * d else a k : ℤ) : ℤ_[2]) := by
    cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hk ⊢ <;>
      push_cast <;> rw [← ha (k + 1), ← ha k] <;> linear_combination (D : ℤ_[2]) * hk
  exact_mod_cast key

/-- **No rational is `3x + d`-normal (2-adic form).**  Unconditional. -/
theorem not_normal_of_rational_orbit (d : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) (d : ℤ_[2]) o b) (hrat : IsRat (o 0)) :
    ¬ IsNormalSequence 2 (bits b) := by
  obtain ⟨D, C, hD, hDC⟩ := hrat.exists_odd
  obtain ⟨a, -, -, ha⟩ := exists_int_orbit 3 d o b (by simpa using horb) D C hDC
  exact not_normal_of_int_orbit (D * d) (hD.mul hd) a b ha

/-- **Open node: the periodicity conjecture** (Lagarias).  Every rational 2-adic integer has a
repeating `3x + 1` orbit.  Conjectural (it contains Collatz without divergence and the
finiteness-free part of the cycle structure for every `3x + d`).  No mechanism. -/
def PeriodicityConjecture : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsRat (o 0) → ¬ Injective o

/-- **Open node: the irrational half.**  The `3x + 1` itinerary of an irrational algebraic 2-adic
integer is normal.  Conjectural (numerics in `CollatzBorel.lean`).  No mechanism. -/
def IrrationalCollatzBorel : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ IsRat (o 0) → IsNormalSequence 2 (bits b)

/-- **The crux splits along rationality.** -/
theorem algebraicDichotomy_three_iff :
    AlgebraicDichotomy 3 ↔ PeriodicityConjecture ∧ IrrationalCollatzBorel := by
  constructor
  · intro h
    refine ⟨fun o b horb hrat => ?_, fun o b horb halg hirr => ?_⟩
    · rcases h o b (by simpa using horb) (isAlgebraic_of_isRat hrat) with h1 | h1
      · exact h1
      · exact absurd h1 (not_normal_of_rational_orbit 1 odd_one o b (by simpa using horb) hrat)
    · rcases h o b (by simpa using horb) halg with h1 | h1
      · exact absurd (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b
          (by simpa using horb) h1) hirr
      · exact h1
  · rintro ⟨hP, hI⟩ o b horb halg
    have horb' : IsOrbit (3 : ℤ_[2]) 1 o b := by simpa using horb
    by_cases hrat : IsRat (o 0)
    · exact Or.inl (hP o b horb' hrat)
    · exact Or.inr (hI o b horb' halg hrat)

theorem periodicity_of_dichotomy (h : AlgebraicDichotomy 3) : PeriodicityConjecture :=
  (algebraicDichotomy_three_iff.mp h).1

/-- **Edge: periodicity gives no divergence for every `3x + d`.**  Under the periodicity
conjecture every integer orbit of `3x + d` (`d` odd) repeats; `d = 1` is Collatz without
divergence. -/
theorem threeXd_noDivergence_of_periodicity (hP : PeriodicityConjecture) (d : ℤ) (hd : Odd d)
    (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) d a b) : ¬ Injective a := by
  obtain ⟨u, hu⟩ := (isUnit_intCast_of_odd hd).exists_right_inv
  have hud : u * (d : ℤ_[2]) = 1 := by rw [mul_comm]; exact hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hcast : IsOrbit (3 : ℤ_[2]) (d : ℤ_[2]) (fun k => (a k : ℤ_[2])) b := by
    intro k
    have h := congrArg (Int.cast : ℤ → ℤ_[2]) (horb k)
    cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at h ⊢ <;>
      push_cast at h ⊢ <;> exact h
  have hsm := isOrbit_smul u _ _ _ b hcast
  rw [hud] at hsm
  have hrat : IsRat (u * (a 0 : ℤ_[2])) := by
    refine ⟨d, a 0, ?_, ?_⟩
    · rintro rfl
      simp at hd
    · rw [← mul_assoc, hu, one_mul]
  intro hinj
  refine hP _ b hsm hrat fun i j hij => ?_
  exact hinj (Int.cast_injective (mul_left_cancel₀ hu0 hij))

/-- The dichotomy at `q = 3` gives no divergence for every `3x + d`, `d` odd. -/
theorem threeXd_noDivergence_of_dichotomy (h : AlgebraicDichotomy 3) (d : ℤ) (hd : Odd d)
    (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) d a b) : ¬ Injective a :=
  threeXd_noDivergence_of_periodicity (periodicity_of_dichotomy h) d hd a b horb

/-- A 2-adic square root of `17` is irrational. -/
theorem not_isRat_of_sq_eq_seventeen {x : ℤ_[2]} (h17 : x ^ 2 = 17) : ¬ IsRat x := by
  rintro ⟨D, c, hD, hc⟩
  have hsq : ((17 * D ^ 2 : ℤ) : ℤ_[2]) = ((c ^ 2 : ℤ) : ℤ_[2]) := by
    push_cast; rw [← hc, ← h17]; ring
  have hZ : 17 * D ^ 2 = c ^ 2 := Int.cast_injective hsq
  have hirr : Irrational (Real.sqrt 17) := by
    have := Nat.Prime.irrational_sqrt (p := 17) (by norm_num)
    simpa using this
  set r : ℚ := c / D
  have hr : ((r : ℝ)) ^ 2 = 17 := by
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    have hZ' : (17 : ℝ) * D ^ 2 = c ^ 2 := by exact_mod_cast hZ
    simp only [r]; push_cast
    field_simp
    linarith
  apply hirr
  refine ⟨|r|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hr]

/-- **Edge: the first irrational instance needs only the irrational half.**  Sharpens
`CollatzBorel.sqrt17_of_dichotomy`, whose hypothesis also contains the periodicity conjecture. -/
theorem sqrt17_of_irrationalCase (h : IrrationalCollatzBorel) : SqrtSeventeenCollatzNormal := by
  intro o b horb h17
  have halg : IsAlgebraic ℤ (o 0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 17, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, h17]; simp
  exact h o b horb halg (not_isRat_of_sq_eq_seventeen h17)

end NormalNumbers.ConjugateDrift.CollatzRational
