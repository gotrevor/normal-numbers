/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Supporting maps: two obstructions

Read `../../../MAZE.md` and `PowerSupport.lean`.  The question: can the roots of
one integer polynomial support each other, a root that omits a word forcing it in another?  Both
obstructions below answer it.

## Quadratic inputs (proved, conditional on one named hypothesis)

If `x` is a real quadratic irrational, every value `P(x) / Q(x)` of a rational function is
`p + q x` with `p, q` rational (`ratfunc_mem`).  Under `RatAffineInvariant`, every irrational such
value is disjunctive exactly when `x` is (`ratfunc_status`).  So a rational-function family
`x, T₁(x), …, Tₘ(x)` that jointly contains every word would already make `x` disjunctive: on
quadratic inputs, rational supporting maps restate the single-number target.

`RatAffineInvariant` is a hypothesis `Prop`, not proved here.  The repo proves the positive
integer case (`PairDisjunctive.mul_iff`).

## A whole algebraic extension with bounded zero runs (proved in Lean)

`AlgebraicClosureBoundedRuns`: uncountably many transcendental `t` such that every transcendental
real algebraic over `ℚ(t)` has bounded runs of zeros.  Proved in the kernel as
`AlgClosureRuns.algebraicClosureBoundedRuns` (2026-11-28; that file also proves a quantitative
implicit function theorem by hand).  The original paper sketch: enumerate
restrictions of algebraic function branches with `m ≤ |f'| ≤ 2m`, extended affinely; at stage `s`
keep, inside a cell of length `2^(-6s)`, two subcells of length `2^(-6(s+1))` on which
`{2^n f(t)} ∈ [1/4, 3/4]` for `n = 6s + b`, `2 ≤ 2^b m < 4`; then one of digits `n + 1, n + 2` is
a one.  Serving branch `i` at the stages with `1 + ν₂(s) = i` gives gaps `6 · 2^i`.  The implicit
function theorem at a transcendental point puts every such `y` on a listed branch.

**Weight.**  The second statement rules out support derived from identities among algebraic
function branches that also hold at transcendental parameters.  That transfer is a paper
inference from the theorem, not a Lean statement.  Neither statement limits an
argument that uses specialization at an algebraic point, or (for the first) a multivalued
operation leaving `ℚ(x)`, such as `√x`.
-/

namespace NormalNumbers.SqrtTwoRoutes.AlgebraicSupport

open NormalNumbers Polynomial

/-- **Hypothesis.**  Rational affine maps preserve and reflect binary disjunctivity. -/
def RatAffineInvariant : Prop :=
  ∀ (q r : ℚ) (x : ℝ), q ≠ 0 → (IsDisjunctive 2 ((q : ℝ) * x + r) ↔ IsDisjunctive 2 x)

/-- The reals `p + q x` with rational `p, q`. -/
def Aff (x : ℝ) : Set ℝ := {y | ∃ p q : ℚ, y = p + q * x}

variable {a b c : ℚ} {x : ℝ}

theorem rat_mem (r : ℚ) : (r : ℝ) ∈ Aff x := ⟨r, 0, by simp⟩

theorem self_mem : x ∈ Aff x := ⟨0, 1, by simp⟩

theorem add_mem {y z : ℝ} (hy : y ∈ Aff x) (hz : z ∈ Aff x) : y + z ∈ Aff x := by
  obtain ⟨p, q, rfl⟩ := hy
  obtain ⟨p', q', rfl⟩ := hz
  exact ⟨p + p', q + q', by push_cast; ring⟩

theorem mul_mem (ha : a ≠ 0) (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) {y z : ℝ}
    (hy : y ∈ Aff x) (hz : z ∈ Aff x) : y * z ∈ Aff x := by
  obtain ⟨p, q, rfl⟩ := hy
  obtain ⟨p', q', rfl⟩ := hz
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  refine ⟨p * p' - q * q' * c / a, p * q' + p' * q - q * q' * b / a, ?_⟩
  push_cast
  field_simp
  linear_combination ((q : ℝ) * q') * hx

theorem pow_mem (ha : a ≠ 0) (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (n : ℕ) :
    x ^ n ∈ Aff x := by
  induction n with
  | zero => simpa using rat_mem (x := x) 1
  | succ n ih => rw [pow_succ]; exact mul_mem ha hx ih self_mem

theorem aeval_mem (ha : a ≠ 0) (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (P : ℚ[X]) :
    aeval x P ∈ Aff x := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n r =>
    rw [aeval_monomial]
    exact mul_mem ha hx (by simpa using rat_mem (x := x) r) (pow_mem ha hx n)

theorem inv_mem (ha : a ≠ 0) (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hirr : Irrational x)
    {y : ℝ} (hy : y ∈ Aff x) (hy0 : y ≠ 0) : y⁻¹ ∈ Aff x := by
  obtain ⟨p, q, rfl⟩ := hy
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  set N : ℚ := p ^ 2 - p * q * b / a + q ^ 2 * c / a with hN
  have hprod : ((p : ℝ) + q * x) * ((p - q * b / a : ℚ) - q * x) = N := by
    rw [hN]; push_cast; field_simp
    linear_combination (-(q : ℝ) ^ 2) * hx
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h0
    rw [h0] at hprod
    rcases mul_eq_zero.mp hprod with h | h
    · exact hy0 h
    · by_cases hq : q = 0
      · subst hq
        apply hy0
        simp only [Rat.cast_zero, zero_mul, add_zero, sub_zero, zero_div] at h ⊢
        exact h
      · have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
        apply hirr
        refine ⟨(p - q * b / a) / q, ?_⟩
        push_cast at h ⊢
        field_simp
        field_simp at h
        linarith
  refine ⟨(p - q * b / a) / N, -q / N, ?_⟩
  have : ((p : ℝ) + q * x) * ((((p - q * b / a) / N : ℚ) : ℝ) + ((-q / N : ℚ) : ℝ) * x) = 1 := by
    have h2 : ((((p - q * b / a) / N : ℚ) : ℝ) + ((-q / N : ℚ) : ℝ) * x) =
        ((p - q * b / a : ℚ) - q * x) / N := by
      push_cast; field_simp; ring
    rw [h2, ← mul_div_assoc, hprod, div_self hN0]
  exact inv_eq_of_mul_eq_one_right this

/-- Every value of a rational function at a quadratic irrational is `p + q x`. -/
theorem ratfunc_mem (ha : a ≠ 0) (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hirr : Irrational x)
    (P Q : ℚ[X]) (hQ : aeval x Q ≠ 0) : aeval x P / aeval x Q ∈ Aff x := by
  rw [div_eq_mul_inv]
  exact mul_mem ha hx (aeval_mem ha hx P) (inv_mem ha hx hirr (aeval_mem ha hx Q) hQ)

/-- **Rational functions buy nothing on quadratic inputs.**  Under rational affine invariance,
an irrational value of a rational function at a quadratic irrational `x` is disjunctive exactly
when `x` is. -/
theorem ratfunc_status (h : RatAffineInvariant) (ha : a ≠ 0)
    (hx : (a : ℝ) * x ^ 2 + b * x + c = 0) (hirr : Irrational x) (P Q : ℚ[X])
    (hQ : aeval x Q ≠ 0) (hy : Irrational (aeval x P / aeval x Q)) :
    IsDisjunctive 2 (aeval x P / aeval x Q) ↔ IsDisjunctive 2 x := by
  obtain ⟨p, q, hpq⟩ := ratfunc_mem ha hx hirr P Q hQ
  have hq : q ≠ 0 := by
    rintro rfl
    apply hy
    exact ⟨p, by rw [hpq]; simp⟩
  rw [hpq, add_comm]
  exact h q p x hq

/-- Runs of zeros in the binary expansion are bounded. -/
def BoundedZeroRuns (y : ℝ) : Prop :=
  ∃ L : ℕ, ∀ n, ¬ OccursAt 2 y (List.replicate L 0) n

/-- The transcendental parameters all of whose transcendental algebraic dependents have
bounded zero runs. -/
def RunBoundedParameters : Set ℝ :=
  {t | Transcendental ℚ t ∧ ∀ y : ℝ, IsAlgebraic (IntermediateField.adjoin ℚ ({t} : Set ℝ)) y →
    Transcendental ℚ y → BoundedZeroRuns y}

/-- **Proved** as `AlgClosureRuns.algebraicClosureBoundedRuns`.  Uncountably many such
parameters. -/
def AlgebraicClosureBoundedRuns : Prop := ¬ RunBoundedParameters.Countable

end NormalNumbers.SqrtTwoRoutes.AlgebraicSupport
