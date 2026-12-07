/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzFiniteFilter
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.NumberTheory.Padics.PadicVal.Basic
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Resetting the transition carrier at run boundaries

Multiplying the transition coefficient by `q^ones / q^runs` removes the
denominator cost of long odd runs.  The resulting carrier passes the literal
`01`-count denominator test.  However, for every odd `q ≥ 3`, no fixed nonzero
bivariate rational polynomial relates its evaluation to the original Bernstein
value, even on single initial runs followed by zeros.  After affine coordinate
changes, these pairs are `((2/q)^L, 2^L)`, whose monomials are independent
exponentials.  The controls `q=1` and `q=4` satisfy explicit polynomial relations.

The obstruction is to a uniform polynomial relation, not to pointwise
algebraicity preservation.  The latter, restricted to injective algebraic
orbits, remains the open question `InjectiveResetAlgebraicity`.  Because this
reset is signed, that question alone does not feed the positivity-based carry
count; `CollatzRiseCarrier` records the corrected positive acceptance node.
-/

namespace NormalNumbers.ConjugateDrift.CollatzRunReset

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzFiniteFilter

/-- The integer signed change, including the initial bit as a change from zero. -/
def jump (b : ℕ → Bool) : ℕ → ℤ
  | 0 => if b 0 then 1 else 0
  | n + 1 => (if b (n + 1) then 1 else 0) - (if b n then 1 else 0)

/-- Reset the exponent to the number of `01` transitions, rather than all odd steps. -/
noncomputable def resetCoeffQ (q : ℕ) (b : ℕ → Bool) (e : ℕ) : ℚ :=
  (jump b e : ℚ) * ((q : ℚ) ^ zeroOneCount b e)⁻¹

/-- This reset is the prefix-dependent rescaling of the canonical transition coefficient. -/
theorem resetCoeffQ_eq_rescale (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (e : ℕ) :
    resetCoeffQ q b e = transitionCoeffQ q b e *
      (q : ℚ) ^ ones b 0 e * ((q : ℚ) ^ zeroOneCount b e)⁻¹ := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  cases e with
  | zero => simp [resetCoeffQ, jump, transitionCoeffQ_zero q hq, ones_self]
  | succ n =>
    cases h₀ : b n <;> cases h₁ : b (n + 1)
    · simp [resetCoeffQ, jump, h₀, h₁, transitionCoeffQ_zero_zero q b n h₀ h₁]
    · rw [transitionCoeffQ_zero_one q hq b n h₀ h₁, ones_zero_succ, h₀]
      simp [resetCoeffQ, jump, h₀, h₁, hq0]
    · rw [transitionCoeffQ_one_zero q b n h₀ h₁, ones_zero_succ, h₀]
      simp [resetCoeffQ, jump, h₀, h₁, hq0]
    · simp [resetCoeffQ, jump, h₀, h₁, transitionCoeffQ_one_one q hq b n h₀ h₁]

/-- The reset passes the denominator acceptance test, with exactly the word count as budget. -/
@[blueprint (title := "A prefix-dependent run reset clears denominators by the 01 count")]
theorem resetCoeffQ_denominator (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (e : ℕ) :
    resetCoeffQ q b e * (q : ℚ) ^ zeroOneCount b e = (jump b e : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  simp [resetCoeffQ, mul_assoc, hq0]

/-- The reset retains precisely the bit-change support. -/
theorem resetCoeffQ_succ_ne_zero_iff (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    resetCoeffQ q b (n + 1) ≠ 0 ↔ b n ≠ b (n + 1) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  cases h₀ : b n <;> cases h₁ : b (n + 1) <;> simp [resetCoeffQ, jump, h₀, h₁, hq0]

/-- The reset carrier through coefficient `R-1`. -/
noncomputable def resetCarrierQ (q : ℕ) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  ∑ e ∈ range R, C (resetCoeffQ q b e) * X ^ e

theorem jump_initialOnes (L e : ℕ) :
    jump (initialOnes L) e = (if e = 0 then 1 else 0) - (if e = L then 1 else 0) := by
  cases e with
  | zero => by_cases h : L = 0 <;> simp [jump, initialOnes, h, eq_comm, Nat.pos_iff_ne_zero]
  | succ n =>
    simp only [jump, initialOnes, decide_eq_true_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, if_false, zero_sub]
    split_ifs <;> omega

/-- A single initial run leaves the integral boundary polynomial `1-X^L`. -/
theorem resetCarrierQ_initialOnes (q L : ℕ) :
    resetCarrierQ q (initialOnes L) (L + 1) = 1 - X ^ L := by
  simp only [resetCarrierQ, resetCoeffQ, zeroOneCount_initialOnes_all, pow_zero,
    inv_one, mul_one, jump_initialOnes, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, map_sub, sub_mul, sum_sub_distrib]
  simp [ite_mul, sum_ite_eq', sum_ite_eq]

/-- Exact evaluation of the reset on the single-run family. -/
theorem resetCarrierQ_initialOnes_eval_two (q L : ℕ) :
    (resetCarrierQ q (initialOnes L) (L + 1)).eval 2 = 1 - (2 : ℚ) ^ L := by
  rw [resetCarrierQ_initialOnes]
  simp

/-- Before resetting, the same boundary retains `q^(-L)`. -/
theorem transitionCarrierQ_initialOnes (q : ℕ) (hq : 1 ≤ q) (L : ℕ) :
    transitionCarrierQ q (initialOnes L) L = 1 - C ((q : ℚ) ^ L)⁻¹ * X ^ L := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  cases L with
  | zero => simp [transitionCarrierQ, bernQ]
  | succ L =>
    ext e
    simp only [transitionCarrierQ, sub_mul, coeff_sub, coeff_C_mul]
    cases e with
    | zero =>
      rw [coeff_X_mul_zero, coeff_bernQ_lt q _ 0 (L + 1) (by omega)]
      simp [initialOnes, ones_self, hq0]
    | succ n =>
      rw [coeff_X_mul]
      by_cases hn : n < L
      · rw [coeff_bernQ_lt q _ (n + 1) (L + 1) (by omega),
          coeff_bernQ_lt q _ n (L + 1) (by omega)]
        simp [initialOnes, show n + 1 < L + 1 by omega, show n < L + 1 by omega,
          ones_initialOnes_of_le (by omega : n + 1 ≤ L + 1),
          ones_initialOnes_of_le (by omega : n ≤ L + 1),
          show n + 1 ≠ L + 1 by omega, show L + 1 ≠ n + 1 by omega,
          pow_succ, hq0, coeff_one, show n ≠ L by omega]
      · by_cases he : n = L
        · subst n
          rw [coeff_bernQ_ge q _ (L + 1) (L + 1) le_rfl,
            coeff_bernQ_lt q _ L (L + 1) (by omega)]
          simp [initialOnes, ones_initialOnes_of_le (by omega : L ≤ L + 1), coeff_one]
        · rw [coeff_bernQ_ge q _ (L + 1) (n + 1) (by omega),
            coeff_bernQ_ge q _ (L + 1) n (by omega)]
          simp [show L + 1 ≠ n + 1 by omega, coeff_one, he]

/-- An affine coordinate on the original Bernstein value is `(2/q)^L`. -/
theorem bernQ_initialOnes_normalized (q : ℕ) (hq : 1 ≤ q) (L : ℕ) :
    1 - (q - 2 : ℚ) * (bernQ q (initialOnes L) L).eval 2 = (2 / q : ℚ) ^ L := by
  have h := congrArg (Polynomial.eval (2 : ℚ)) (transitionCarrierQ_initialOnes q hq L)
  rw [transitionCarrierQ_eval_two] at h
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X] at h
  rw [h, div_pow]
  ring

/-- The exponential base of the monomial with outer degree `j` and inner degree `i`. -/
noncomputable def monomialWeight (q : ℕ) (ij : Σ _ : ℕ, ℕ) : ℚ :=
  2 ^ (ij.1 + ij.2) / (q : ℚ) ^ ij.2

/-- The 2-adic valuation recovers total degree; the q-power then recovers inner degree. -/
theorem monomialWeight_injective (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) :
    Function.Injective (monomialWeight q) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqval : padicValRat 2 (q : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ho.not_two_dvd_nat]
    rfl
  intro a b h
  have hv := congrArg (padicValRat 2) h
  simp only [monomialWeight, padicValRat.div (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0))
    (pow_ne_zero _ hq0), padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by norm_num),
    hqval, mul_one, mul_zero, sub_zero] at hv
  have hs : a.1 + a.2 = b.1 + b.2 := by exact_mod_cast hv
  have hp : (q : ℚ) ^ a.2 = (q : ℚ) ^ b.2 := by
    simp only [monomialWeight, hs] at h
    have hh := (div_eq_div_iff (pow_ne_zero _ hq0) (pow_ne_zero _ hq0)).mp h
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℚ) ≠ 0)) hh.symm
  have he : a.2 = b.2 := (pow_right_inj₀ (by positivity : (0 : ℚ) < q)
    (by exact_mod_cast (by omega : q ≠ 1))).mp hp
  have hf : a.1 = b.1 := by omega
  cases a
  cases b
  simp_all

/-- Evaluate an ordinary bivariate rational polynomial (inner variable first). -/
noncomputable def evalPair (P : ℚ[X][X]) (x y : ℚ) : ℚ :=
  P.eval₂ (Polynomial.evalRingHom x) y

/-- Distinct exponential monomials are independent (Dedekind independence of characters). -/
theorem eq_zero_of_evalPair_powers (q : ℕ) (hq : 2 ≤ q) (ho : Odd q)
    (P : ℚ[X][X]) (h : ∀ L : ℕ, evalPair P ((2 / q : ℚ) ^ L) (2 ^ L) = 0) : P = 0 := by
  let f : (Σ _ : ℕ, ℕ) → (Multiplicative ℕ →* ℚ) := fun ij => powersHom ℚ (monomialWeight q ij)
  have hf : Function.Injective f := (powersHom ℚ).injective.comp (monomialWeight_injective q hq ho)
  have hi := (linearIndependent_monoidHom (Multiplicative ℕ) ℚ).comp f hf
  let s := P.support.sigma (fun j => (P.coeff j).support)
  let c : (Σ _ : ℕ, ℕ) → ℚ := fun ij => (P.coeff ij.1).coeff ij.2
  have hz : ∑ ij ∈ s, c ij • (f ij : Multiplicative ℕ → ℚ) = 0 := by
    ext L
    have hh := h L.toAdd
    simp only [evalPair, eval₂_eq_sum, coe_evalRingHom, eval_eq_sum, Polynomial.sum_def,
      Finset.sum_mul, Finset.sum_sigma'] at hh
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      f, powersHom_apply, monomialWeight, c, s, div_pow, pow_add, mul_pow, ← pow_mul,
      mul_div_assoc, div_mul_eq_mul_div, mul_assoc, mul_left_comm, mul_comm,
      Nat.mul_comm] using hh
  have hc := linearIndependent_iff'.mp hi s c hz
  ext j i
  by_cases hj : j ∈ P.support
  · by_cases hij : i ∈ (P.coeff j).support
    · simpa [c] using hc ⟨j,i⟩ (by simp [s, hj, hij])
    · simpa using (Polynomial.notMem_support_iff.mp hij)
  · simp [Polynomial.notMem_support_iff.mp hj]
/-- Invertible affine changes of the two coordinates preserve the obstruction. -/
theorem eq_zero_of_evalPair_affine_powers (q : ℕ) (hq : 2 ≤ q) (ho : Odd q)
    (a b : ℚ) (ha : a ≠ 0) (P : ℚ[X][X])
    (h : ∀ L : ℕ, evalPair P (a * (2 / q : ℚ) ^ L + b) (1 - 2 ^ L) = 0) : P = 0 := by
  letI : Invertible a := invertibleOfNonzero ha
  let φ := Polynomial.algEquivCMulXAddC a b
  have hev (x y : ℚ) : evalPair (P.map φ.toRingHom) x y = evalPair P (a*x+b) y := by
    unfold evalPair
    rw [eval₂_map]
    congr 1
    apply RingHom.ext
    intro p
    change (φ p).eval x = p.eval (a*x+b)
    simp [φ, algEquivCMulXAddC_apply, ← comp_eq_aeval, eval_comp]
  have hQ : (P.map φ.toRingHom).comp (1-X) = 0 := by
    apply eq_zero_of_evalPair_powers q hq ho
    intro L
    simp only [evalPair, eval₂_comp, eval₂_sub, eval₂_one, eval₂_X]
    change evalPair (P.map φ.toRingHom) ((2/q:ℚ)^L) (1-2^L) = 0
    rw [hev]
    exact h L
  have hm := congrArg (fun Q : ℚ[X][X] => Q.comp (1-X)) hQ
  simp only [comp_assoc, sub_comp, one_comp, X_comp, sub_sub_cancel, comp_X, zero_comp] at hm
  exact (Polynomial.map_injective φ.toRingHom φ.injective) (by simpa using hm)

/-- Even the single-run family admits no fixed nonzero polynomial relation between
the original Bernstein value and the reset value, for every odd `q ≥ 3`. -/
@[blueprint (title := "The original and run-reset carrier values on single runs satisfy no uniform polynomial relation")]
theorem eq_zero_of_initialOnes_relation (q : ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (P : ℚ[X][X])
    (h : ∀ L : ℕ, evalPair P ((bernQ q (initialOnes L) L).eval 2)
      ((resetCarrierQ q (initialOnes L) (L + 1)).eval 2) = 0) : P = 0 := by
  have hd : (q - 2 : ℚ) ≠ 0 := by exact_mod_cast (show (q : ℤ) - 2 ≠ 0 by omega)
  apply eq_zero_of_evalPair_affine_powers q (by omega) ho
    (-(q - 2 : ℚ)⁻¹) ((q - 2 : ℚ)⁻¹) (neg_ne_zero.mpr (inv_ne_zero hd)) P
  intro L
  have hb := bernQ_initialOnes_normalized q (by omega) L
  have he : -(q - 2 : ℚ)⁻¹ * (2 / q : ℚ) ^ L + (q - 2 : ℚ)⁻¹ =
      (bernQ q (initialOnes L) L).eval 2 := by
    field_simp
    nlinarith [hb]
  rw [he, ← resetCarrierQ_initialOnes_eval_two q L]
  exact h L

/-- A fixed algebraic correspondence, tested on all finitely supported itineraries.
This is a sufficient type of evaluation identity, not pointwise algebraicity preservation. -/
def UniformResetPolynomialRelation (q : ℕ) : Prop :=
  ∃ P : ℚ[X][X], P ≠ 0 ∧ ∀ (b : ℕ → Bool) (R : ℕ),
    (∀ n, R ≤ n → b n = false) →
    evalPair P ((bernQ q b R).eval 2) ((resetCarrierQ q b (R + 1)).eval 2) = 0

/-- Resetting the denominator does not give any fixed polynomial evaluation relation.
The obstruction already occurs on terminating itineraries. -/
@[blueprint (title := "The count-controlled run reset has no uniform algebraic correspondence with the Bernstein seed")]
theorem not_uniformResetPolynomialRelation (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) :
    ¬ UniformResetPolynomialRelation q := by
  rintro ⟨P, hP, h⟩
  apply hP
  apply eq_zero_of_initialOnes_relation q hq ho P
  intro L
  exact h (initialOnes L) L (by intro n hn; simp [initialOnes, Nat.not_lt.mpr hn])

/-- Known-answer control: at `q=1` the normalized coordinates agree. -/
theorem normalized_relation_control_one :
    (C (X : ℚ[X]) - X : ℚ[X][X]) ≠ 0 ∧
    ∀ L : ℕ, evalPair (C (X : ℚ[X]) - X) ((2 / 1 : ℚ) ^ L) (2 ^ L) = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun P : ℚ[X][X] => P.coeff 1) h
    simp [coeff_one] at hc
  · intro L
    simp [evalPair]

/-- Known-answer control: at `q=4` the normalized coordinates have product one.
Thus oddness in the independence theorem is substantive. -/
theorem normalized_relation_control_four :
    (C (X : ℚ[X]) * X - 1 : ℚ[X][X]) ≠ 0 ∧
    ∀ L : ℕ, evalPair (C (X : ℚ[X]) * X - 1) ((2 / 4 : ℚ) ^ L) (2 ^ L) = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun P : ℚ[X][X] => P.coeff 1) h
    simp [coeff_one] at hc
  · intro L
    simp only [evalPair, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one,
      coe_evalRingHom, eval_X, ← mul_pow]
    norm_num

/-- Each individual finite reset value is rational, despite the absence of a fixed relation.
The polynomial may depend on the itinerary; this quantifier distinction is essential. -/
theorem exists_pointwise_reset_polynomial (q : ℕ) (b : ℕ → Bool) (R : ℕ) :
    ∃ P : ℚ[X], P ≠ 0 ∧ P.eval ((resetCarrierQ q b R).eval 2) = 0 := by
  refine ⟨X - C ((resetCarrierQ q b R).eval 2), X_sub_C_ne_zero _, ?_⟩
  simp

/-- Open, orbit-restricted pointwise question (no mechanism known).
The fixed-relation obstruction does not decide this statement.  `HasSum` requires a genuine
2-adic value, avoiding a nonsummable-series default.  Its signed coefficients do not supply
the positivity hypothesis of the carry count, so no frequency conclusion is asserted. -/
def InjectiveResetAlgebraicity (q : ℕ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), CollatzBorel.IsOrbit (q : ℤ_[2]) 1 o b →
    Function.Injective o → IsAlgebraic ℤ (o 0) →
    ∃ y : ℚ_[2], HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y ∧ IsAlgebraic ℚ y

end NormalNumbers.ConjugateDrift.CollatzRunReset
