/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AlgebraicSupport
import NormalNumbers.SqrtTwoRoutes.PairDisjunctive

/-!
# Rational affine maps preserve and reflect disjunctivity

This file discharges the
named hypothesis `AlgebraicSupport.RatAffineInvariant`, which makes `ratfunc_status`
unconditional: at a real quadratic irrational, every irrational value of a rational function has
the disjunctivity status of the input.

Statements: 2026-11-28.  The repo already has the positive integer multiplier
(`PairDisjunctive.mul_iff`) and the base-power equivalence (`isDisjunctive_pow_iff`).
-/

namespace NormalNumbers.SqrtTwoRoutes.RatAffine

open NormalNumbers Polynomial

/-- An integer translate has the same orbit. -/
theorem add_int_iff (b : ℕ) (z : ℤ) (x : ℝ) :
    IsDisjunctive b (x + z) ↔ IsDisjunctive b x := by
  rw [← isDisjunctive_fract b (x + z), Int.fract_add_intCast, isDisjunctive_fract]

private theorem neg_of (b : ℕ) (x : ℝ) (h : IsDisjunctive b x) : IsDisjunctive b (-x) := by
  rw [isDisjunctive_iff_denseRange_circleOrbit] at h ⊢
  have onto : Function.Surjective (fun z : DisjunctiveCircle => -z) :=
    fun z => ⟨-z, neg_neg z⟩
  have H := onto.denseRange.comp h continuous_neg
  have e : (fun z : DisjunctiveCircle => -z) ∘ circleOrbit b x = circleOrbit b (-x) := by
    funext n
    simp only [Function.comp_apply, circleOrbit, circleFlow_apply, AddCircle.coe_neg, smul_neg]
  rwa [e] at H

/-- Adding a rational preserves and reflects disjunctivity. -/
theorem add_rat_iff (b : ℕ) (hb : 2 ≤ b) (r : ℚ) (x : ℝ) :
    IsDisjunctive b (x + r) ↔ IsDisjunctive b x := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have key : (r.den : ℝ) * (x + r) = r.den * x + (r.num : ℤ) := by
    rw [mul_add]; congr 1
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num r
  rw [← PairDisjunctive.mul_iff b r.den hb r.pos, key, add_int_iff,
    PairDisjunctive.mul_iff b r.den hb r.pos]

/-- Negation preserves and reflects disjunctivity. -/
theorem neg_iff (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    IsDisjunctive b (-x) ↔ IsDisjunctive b x :=
  ⟨fun h => by simpa using neg_of b (-x) h, neg_of b x⟩

/-- A nonzero rational multiple and a rational translate: same disjunctivity status. -/
theorem rat_mul_add_iff (b : ℕ) (hb : 2 ≤ b) (q r : ℚ) (hq : q ≠ 0) (x : ℝ) :
    IsDisjunctive b ((q : ℝ) * x + r) ↔ IsDisjunctive b x := by
  rw [add_rat_iff b hb, ← PairDisjunctive.mul_iff b q.den hb q.pos]
  have key : (q.den : ℝ) * ((q : ℝ) * x) = ((q.num : ℤ) : ℝ) * x := by
    rw [← mul_assoc]; congr 1
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  rw [key]
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hm : 0 < q.num.natAbs := Int.natAbs_pos.mpr hn
  rcases Int.natAbs_eq q.num with h | h
  · rw [h, Int.cast_natCast]
    exact PairDisjunctive.mul_iff b _ hb hm x
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul, neg_iff b hb]
    exact PairDisjunctive.mul_iff b _ hb hm x

/-- **The named hypothesis holds.** -/
theorem ratAffineInvariant : AlgebraicSupport.RatAffineInvariant :=
  fun q r x hq => rat_mul_add_iff 2 le_rfl q r hq x

/-- **Rational functions buy nothing on quadratic inputs, unconditionally.** -/
theorem ratfunc_status {a b c : ℚ} {x : ℝ} (ha : a ≠ 0)
    (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hirr : Irrational x) (P Q : ℚ[X])
    (hQ : aeval x Q ≠ 0) (hy : Irrational (aeval x P / aeval x Q)) :
    IsDisjunctive 2 (aeval x P / aeval x Q) ↔ IsDisjunctive 2 x :=
  AlgebraicSupport.ratfunc_status ratAffineInvariant ha hx hirr P Q hQ hy

end NormalNumbers.SqrtTwoRoutes.RatAffine
