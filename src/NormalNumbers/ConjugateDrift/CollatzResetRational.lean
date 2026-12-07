/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetPrefix
import NormalNumbers.ConjugateDrift.CollatzContracting

/-!
# Rational signed resets at multiplier three

Every two inverse-reset steps contract at the real place: the factor three occurs
only at a rise, and consecutive rises are impossible. Clearing the fixed odd
rational denominator therefore gives a bounded integer orbit with one bit of
memory. This proves eventual periodicity, and rules out rational reset values
for every injective original orbit, including the square-root-of-17 orbit.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetRational

open Function Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzRational
open NormalNumbers.ConjugateDrift.CollatzFiniteState
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetRealization

/-- The integer recurrence after clearing the reset value's fixed denominator. -/
def IntStep (D x : ℤ) (previous : Bool) (y : ℤ) (next : Bool) : Prop :=
  2 * y = if previous then (if next then x else x + D)
    else (if next then 3 * x - D else x)

/-- Two consecutive rises are impossible, giving a uniform two-step invariant. -/
theorem intStep_two_bound (D x y z B : ℤ) (p r s : Bool)
    (hxy : IntStep D x p y r) (hyz : IntStep D y r z s)
    (hx : |x| ≤ B) (hD : 2 * |D| ≤ B) : |z| ≤ B := by
  have hx' := abs_le.mp hx
  have hD' := abs_le.mp (le_refl |D|)
  have hD0 := abs_nonneg D
  apply abs_le.mpr
  cases p <;> cases r <;> cases s <;> simp_all only [IntStep, Bool.false_eq_true, if_false, if_true] <;>
    omega

/-- The full integer reset orbit is bounded, with no hypothesis on the itinerary. -/
theorem int_reset_bounded (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool)
    (h : ∀ n, IntStep D (a n) (b n) (a (n + 1)) (b (n + 1))) :
    ∃ B : ℤ, ∀ n, |a n| ≤ B := by
  let B := max |a 0| (max |a 1| (2 * |D|))
  have hD : 2 * |D| ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact le_max_left _ _
    rcases n with _ | n
    · exact (le_max_left _ _).trans (le_max_right _ _)
    exact intStep_two_bound D (a n) (a (n + 1)) (a (n + 2)) B
      (b n) (b (n + 1)) (b (n + 2)) (h n) (h (n + 1)) (ih n (by omega)) hD

/-- Oddness of the denominator makes the next bit and state unique. -/
theorem intStep_unique (D x y z : ℤ) (hD : Odd D) (p r s : Bool)
    (hy : IntStep D x p y r) (hz : IntStep D x p z s) : y = z ∧ r = s := by
  obtain ⟨k, hk⟩ := hD
  cases p <;> cases r <;> cases s <;>
    simp_all [IntStep] <;> omega

@[blueprint (title := "Every rational inverse reset at multiplier three has an eventually periodic itinerary")]
theorem int_reset_eventually_periodic (D : ℤ) (hD : Odd D)
    (a : ℕ → ℤ) (b : ℕ → Bool)
    (h : ∀ n, IntStep D (a n) (b n) (a (n + 1)) (b (n + 1))) :
    ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  obtain ⟨B, hB⟩ := int_reset_bounded D a b h
  have hfin : (Set.Icc (-B) B ×ˢ (Set.univ : Set Bool)).Finite :=
    (Set.finite_Icc _ _).prod Set.finite_univ
  have hni : ¬ Injective (fun n => (a n, b n)) := by
    intro hi
    apply Set.infinite_range_of_injective hi
    apply hfin.subset
    rintro _ ⟨n, rfl⟩
    exact ⟨abs_le.mp (hB n), Set.mem_univ _⟩
  obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hni
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm (Ne.symm hne) (by omega)
  have heq : ∀ n, a (i + n) = a (j + n) ∧ b (i + n) = b (j + n) := by
    intro n
    induction n with
    | zero => simpa using Prod.mk.inj hij
    | succ n ih =>
      have hj := h (j + n)
      rw [← ih.1, ← ih.2] at hj
      exact intStep_unique D (a (i + n)) _ _ hD _ _ _ (h (i + n)) hj
  refine ⟨i, j - i, by omega, fun k hk => ?_⟩
  have he := (heq (k - i)).2
  simpa only [Nat.add_sub_of_le hk, show j + (k - i) = k + (j - i) by omega] using he.symm

/-- Clearing the denominator preserves integrality at every inverse-reset step. -/
theorem exists_int_reset (y : ℤ_[2]) (z : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (h : IsResetOrbit 3 y z b) (D C : ℤ) (h0 : (D : ℤ_[2]) * y = C) :
    ∃ a : ℕ → ℤ, (∀ n, (D : ℤ_[2]) * z n = a n) ∧
      ∀ n, IntStep D (a n) (b n) (a (n + 1)) (b (n + 1)) := by
  have hi : ∀ n, ∃ a : ℤ, (D : ℤ_[2]) * z n = a := by
    intro n
    induction n with
    | zero =>
      have hs := h.1
      obtain ⟨a, _, ha⟩ := exists_int_half (C - if b 0 then D else 0)
        ((D : ℤ_[2]) * z 0) (by
          cases hb : b 0 <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at hs ⊢ <;>
            push_cast <;> linear_combination (D : ℤ_[2]) * hs + h0)
      exact ⟨a, ha⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      have hs := h.2 n
      let c : ℤ := if b n then (if b (n + 1) then a else a + D)
        else (if b (n + 1) then 3 * a - D else a)
      obtain ⟨a', _, ha'⟩ := exists_int_half c ((D : ℤ_[2]) * z (n + 1)) (by
        dsimp [c]
        cases hp : b n <;> cases hn : b (n + 1) <;>
          simp only [hp, hn, if_true, Bool.false_eq_true, if_false] at hs ⊢ <;>
          push_cast <;> rw [← ha] <;> linear_combination (D : ℤ_[2]) * hs)
      exact ⟨a', ha'⟩
  choose a ha using hi
  refine ⟨a, ha, fun n => ?_⟩
  have hs := h.2 n
  have he : ((2 * a (n + 1) : ℤ) : ℤ_[2]) =
      ((if b n then (if b (n + 1) then a n else a n + D)
        else (if b (n + 1) then 3 * a n - D else a n) : ℤ) : ℤ_[2]) := by
    cases hp : b n <;> cases hn : b (n + 1) <;>
      simp only [hp, hn, if_true, Bool.false_eq_true, if_false] at hs ⊢ <;>
      push_cast <;> rw [← ha (n + 1), ← ha n] <;> linear_combination (D : ℤ_[2]) * hs
  exact_mod_cast he

/-- The inverse-reset expansion of a rational 2-adic integer is eventually periodic. -/
theorem reset_eventually_periodic_of_isRat (y : ℤ_[2]) (b : ℕ → Bool)
    (hy : HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]))
    (hr : IsRat y) : ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  obtain ⟨z, c, hc⟩ := exists_resetOrbit 3 (by decide) y
  have he : c = b := reset_expansion_unique 3 (by decide) c b _
    (resetOrbit_hasSum 3 (by decide) y z c hc) hy
  subst c
  obtain ⟨D, C, hD, hDC⟩ := hr.exists_odd
  obtain ⟨a, _, ha⟩ := exists_int_reset y z b hc D C hDC
  exact int_reset_eventually_periodic D hD a b ha

/-- Rational values of the actual signed series, with no default `tsum` convention. -/
@[blueprint (title := "A rational signed reset at q=3 forces eventual periodicity of the original bits")]
theorem reset_eventually_periodic_of_rat (b : ℕ → Bool) (r : ℚ)
    (hr : HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2])) :
    ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  have hn : ‖(r : ℚ_[2])‖ ≤ 1 := by
    have he := norm_dyadic_tail_le (fun e => (resetCoeffQ 3 b e : ℚ_[2]))
      (fun e => by rcases resetCoeffQ_zero_or_unit 3 (by decide) b e with h | h <;> simp [h])
      (r : ℚ_[2]) hr 0
    simpa using he
  let y : ℤ_[2] := ⟨r, hn⟩
  apply reset_eventually_periodic_of_isRat y b hr
  refine ⟨r.den, r.num, by exact_mod_cast r.den_ne_zero, ?_⟩
  apply PadicInt.ext
  change (r.den : ℚ_[2]) * (r : ℚ_[2]) = (r.num : ℚ_[2])
  rw [Rat.cast_def]
  field_simp

/-- An eventually periodic itinerary repeats its original orbit, at any odd multiplier. -/
theorem not_injective_of_periodic (q : ℕ) (hq : Odd q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (ho : IsOrbit (q : ℤ_[2]) 1 o b)
    (hp : ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : ¬ Injective o := by
  obtain ⟨m, p, hp, hper⟩ := hp
  have htail : IsOrbit (q : ℤ_[2]) 1 (fun k => o (m + p + k)) (fun k => b (m + k)) := by
    intro k
    have hk := ho (m + p + k)
    rw [show m + p + k = (m + k) + p by omega, hper (m + k) (by omega)] at hk
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hk
  have he : o m = o (m + p) := itinerary_injective (q : ℤ) 1
    (by exact_mod_cast hq) (isOrbit_tail ho m) htail
  intro hi
  have := hi he
  omega

/-- This applies directly to the orbit-restricted algebraicity premise: its value
cannot be rational on the injective branch. No algebraicity conjecture is used. -/
@[blueprint (title := "The signed reset of every injective 3x+1 orbit is irrational")]
theorem not_rat_reset_of_injective (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (ho : IsOrbit (3 : ℤ_[2]) 1 o b) (hi : Injective o) :
    ∀ r : ℚ, ¬ HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2]) := by
  intro r hr
  exact not_injective_of_periodic 3 (by decide) o b ho
    (reset_eventually_periodic_of_rat b r hr) hi

/-- The actual reset belonging to either square-root-of-17 orbit is irrational.
This does not assert algebraicity or transcendence of that reset. -/
@[blueprint (title := "The signed reset of the square-root-of-17 Collatz itinerary is irrational")]
theorem sqrt_seventeen_reset_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (ho : IsOrbit (3 : ℤ_[2]) 1 o b) (hs : (o 0) ^ 2 = 17) :
    ∀ r : ℚ, ¬ HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2]) := by
  apply not_rat_reset_of_injective o b ho
  by_contra hi
  exact not_isRat_of_sq_eq_seventeen hs
    (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b ho hi)

/-- Any algebraic reset in the exact q=3 application has genuinely nonlinear
minimal polynomial. Thus the already-proved linear carry theorem cannot supply
that application, even when reset algebraicity is assumed. -/
@[blueprint (title := "An algebraic reset of an injective 3x+1 orbit has degree at least two")]
theorem two_le_reset_minpoly_natDegree (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (ho : IsOrbit (3 : ℤ_[2]) 1 o b) (hi : Injective o) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) y)
    (ha : IsAlgebraic ℚ y) : 2 ≤ (minpoly ℚ y).natDegree := by
  apply (minpoly.two_le_natDegree_iff ha.isIntegral).mpr
  rintro ⟨r, hr⟩
  apply not_rat_reset_of_injective o b ho hi r
  simpa only [← hr, eq_ratCast] using hy

/-- A proposed rational strengthening of the open pointwise algebraicity premise.
It is refuted at q=3 below; it is not a restatement of that algebraicity premise. -/
def InjectiveResetRationality : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b →
    Injective o → IsAlgebraic ℤ (o 0) →
      ∃ r : ℚ, HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2])

/-- An actual algebraic original orbit, not an arbitrary prescribed reset root,
refutes rational preservation. -/
@[blueprint (title := "Rational reset preservation fails on algebraic injective original orbits")]
theorem not_injectiveResetRationality : ¬ InjectiveResetRationality := by
  intro h
  obtain ⟨s, hs⟩ := exists_sqrt_seventeen
  obtain ⟨o, b, h0, ho⟩ := exists_orbit 3 1 (by decide) (by decide) s
  have hs0 : (o 0) ^ 2 = 17 := by rw [h0]; exact hs
  have hi : Injective o := by
    by_contra hn
    exact not_isRat_of_sq_eq_seventeen hs0
      (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b ho hn)
  have ha : IsAlgebraic ℤ (o 0) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 17,
      Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    simpa using sub_eq_zero.mpr hs0
  obtain ⟨r, hr⟩ := h o b ho hi ha
  exact sqrt_seventeen_reset_irrational o b ho hs0 r hr

/-- A sharp parameter control: the same two-step invariant fails at q=5,
on an integer-compatible path with bits 010. -/
theorem two_step_bound_five_fails :
    (2 : ℤ) * 7 = 5 * 3 - 1 ∧ 2 * 4 = 7 + 1 ∧
      2 * |(1 : ℤ)| ≤ 3 ∧ |(3 : ℤ)| ≤ 3 ∧ ¬ |(4 : ℤ)| ≤ 3 := by
  norm_num

end NormalNumbers.ConjugateDrift.CollatzResetRational
