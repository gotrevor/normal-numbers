/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetCount

/-!
# Uniform archimedean bounds for signed reset carries

The signed reset has bounded total variation. Polynomial composition preserves a uniform
coefficient-mass bound, so its stable carries satisfy the archimedean input of the carry count.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetBounds

open Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier
open NormalNumbers.ConjugateDrift.CollatzResetCancellation
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetCount

/-- Exact variation identity, including the unspent geometric tail. -/
theorem reset_variation_identity (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool) (N : ℕ) :
    (∑ e ∈ range (N + 1), |resetCoeffQ q b e|) +
      ((if b N then 1 else 0) + 2 / ((q : ℚ) - 1)) *
        ((q : ℚ) ^ zeroOneCount b N)⁻¹ =
      2 * (if b 0 then 1 else 0) + 2 / ((q : ℚ) - 1) := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (q : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  induction N with
  | zero => cases hb : b 0 <;> simp [resetCoeffQ, jump, zeroOneCount, hb] <;> ring
  | succ N ih =>
      rw [sum_range_succ, resetCoeffQ, jump, zeroOneCount_succ]
      cases h₀ : b N <;> cases h₁ : b (N + 1) <;>
        simp [h₀, h₁, rise, abs_mul, abs_inv, abs_pow, abs_of_pos hq0, pow_succ] at ih ⊢
      all_goals field_simp at ih ⊢
      all_goals nlinarith

/-- The total variation is bounded independently of prefix length and number of runs. -/
@[blueprint (title := "Signed reset coefficients have uniformly bounded total variation")]
theorem reset_variation_le_four (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool) (N : ℕ) :
    ∑ e ∈ range N, |resetCoeffQ q b e| ≤ 4 := by
  cases N with
  | zero => simp
  | succ N =>
      have h := reset_variation_identity q hq b N
      have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
      have hden : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have htail : (0 : ℚ) ≤ ((if b N then 1 else 0) + 2 / ((q : ℚ) - 1)) *
          ((q : ℚ) ^ zeroOneCount b N)⁻¹ := by positivity
      have htwo : (2 : ℚ) / (q - 1) ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
      split_ifs at h htail <;> linarith

/-- Coefficientwise absolute-value majorant; evaluated at one, this is coefficient mass. -/
noncomputable def absPoly (f : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ f.support, monomial i |f.coeff i|

theorem coeff_absPoly (f : ℚ[X]) (n : ℕ) : (absPoly f).coeff n = |f.coeff n| := by
  classical
  simp only [absPoly, finsetSum_coeff, coeff_monomial]
  -- v4.36 port: `coeff_monomial` now produces `Finsupp.single`; pick out the `n` term by hand
  rw [Finset.sum_eq_single n (fun x _ hx => by rw [Finsupp.single_apply, if_neg hx])
    (fun hn => by rw [Finsupp.single_apply, if_pos rfl, notMem_support_iff.mp hn, abs_zero]),
    Finsupp.single_apply, if_pos rfl]

theorem abs_coeff_pow_le (f : ℚ[X]) (j n : ℕ) :
    |(f ^ j).coeff n| ≤ (absPoly f ^ j).coeff n := by
  induction j generalizing n with
  | zero => simp only [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ j ih =>
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul, coeff_absPoly]
      exact mul_le_mul_of_nonneg_right (ih a.1) (abs_nonneg _)

/-- A nonnegative majorant for polynomial composition. -/
noncomputable def compMajorant (P f : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ P.support, C |P.coeff j| * absPoly f ^ j

theorem compMajorant_nonneg (P f : ℚ[X]) (n : ℕ) :
    0 ≤ (compMajorant P f).coeff n := by
  rw [compMajorant, finsetSum_coeff]
  exact sum_nonneg fun j _ => by
    rw [coeff_C_mul]
    exact mul_nonneg (abs_nonneg _) (coeff_pow_nonneg (fun i => by
      rw [coeff_absPoly]; exact abs_nonneg _) j n)

theorem abs_coeff_comp_le (P f : ℚ[X]) (n : ℕ) :
    |(P.comp f).coeff n| ≤ (compMajorant P f).coeff n := by
  rw [comp_eq_sum_left, Polynomial.sum_def, finsetSum_coeff,
    compMajorant, finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coeff_pow_le f j n) (abs_nonneg _)

/-- Every truncated coefficient mass is controlled by the full nonnegative majorant. -/
theorem sum_abs_coeff_comp_le (P f : ℚ[X]) (N : ℕ) :
    ∑ e ∈ range N, |(P.comp f).coeff e| ≤ (compMajorant P f).eval 1 := by
  refine (sum_le_sum fun e _ => abs_coeff_comp_le P f e).trans ?_
  rw [eval_eq_sum_range' (n := N + ((compMajorant P f).natDegree + 1)) (by omega)]
  simp only [one_pow, mul_one]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    (fun e _ _ => compMajorant_nonneg P f e)

theorem eval_absPoly_resetCarrierQ (q : ℕ) (b : ℕ → Bool) (N : ℕ) :
    (absPoly (resetCarrierQ q b N)).eval 1 =
      ∑ e ∈ range N, |resetCoeffQ q b e| := by
  rw [eval_eq_sum_range' (n := N + ((absPoly (resetCarrierQ q b N)).natDegree + 1))
    (by omega)]
  simp only [one_pow, mul_one, coeff_absPoly]
  rw [sum_range_add]
  have hz : ∑ e ∈ range ((absPoly (resetCarrierQ q b N)).natDegree + 1),
      |(resetCarrierQ q b N).coeff (N + e)| = 0 := by
    apply sum_eq_zero
    intro e _
    rw [coeff_resetCarrierQ_ge q b N (N + e) (by omega), abs_zero]
  rw [hz, add_zero]
  exact sum_congr rfl fun e he => by rw [coeff_resetCarrierQ_lt q b e N (mem_range.mp he)]

/-- A rational constant depending only on the annihilator, not on the itinerary. -/
noncomputable def resetCarryBound (P : ℚ[X]) : ℚ :=
  ∑ j ∈ P.support, |P.coeff j| * 4 ^ j

theorem resetCarryBound_nonneg (P : ℚ[X]) : 0 ≤ resetCarryBound P :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)

theorem reset_polynomial_mass_le (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool)
    (P : ℚ[X]) (N : ℕ) :
    ∑ e ∈ range N, |resetPolynomialCoeff q b P e| ≤ resetCarryBound P := by
  have he : (∑ e ∈ range N, |resetPolynomialCoeff q b P e|) =
      ∑ e ∈ range N, |(P.comp (resetCarrierQ q b N)).coeff e| :=
    sum_congr rfl fun e he => by rw [resetPolynomialCoeff_eq q b P e N (mem_range.mp he)]
  rw [he]
  refine (sum_abs_coeff_comp_le P (resetCarrierQ q b N) N).trans ?_
  rw [compMajorant, eval_finsetSum]
  unfold resetCarryBound
  refine sum_le_sum fun j _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_absPoly_resetCarrierQ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun e _ => abs_nonneg _) (reset_variation_le_four q hq b N) j) (abs_nonneg _)

/-- The uniform archimedean estimate required by the signed carry-count theorem. -/
@[blueprint (title := "Signed polynomial reset carries satisfy a uniform archimedean bound")]
theorem reset_carry_bound (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool)
    (P : ℚ[X]) (R : ℕ) :
    |carrySum (resetPolynomialCoeff q b P) 0 R| ≤ resetCarryBound P * 2 ^ R := by
  simp only [carrySum, sub_zero]
  calc
    |∑ e ∈ range R, resetPolynomialCoeff q b P e * 2 ^ e|
        ≤ ∑ e ∈ range R, |resetPolynomialCoeff q b P e * 2 ^ e| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ range R, |resetPolynomialCoeff q b P e| * 2 ^ R := by
          apply sum_le_sum
          intro e he
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 ^ e)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (mem_range.mp he).le) (abs_nonneg _)
    _ = (∑ e ∈ range R, |resetPolynomialCoeff q b P e|) * 2 ^ R := (sum_mul ..).symm
    _ ≤ resetCarryBound P * 2 ^ R :=
          mul_le_mul_of_nonneg_right (reset_polynomial_mass_le q hq b P R) (by positivity)

@[blueprint (title := "Fixed denominator scaling preserves the signed reset carry bound")]
theorem scaled_reset_carry_bound (d q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool)
    (P : ℚ[X]) (R : ℕ) :
    |carrySum (scaledResetPolynomialCoeff d q b P) 0 R| ≤
      ((d : ℚ) * resetCarryBound P) * 2 ^ R := by
  rw [carrySum_scaledResetPolynomialCoeff, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), mul_assoc]
  exact mul_le_mul_of_nonneg_left (reset_carry_bound q hq b P R) (Nat.cast_nonneg d)

/-- Known-false control: the geometric variation bound cannot be extended to q=1. -/
theorem variation_control_one :
    4 < ∑ e ∈ range 6, |resetCoeffQ 1 alternating01 e| := by
  norm_num [resetCoeffQ, jump, alternating01, sum_range_succ]

end NormalNumbers.ConjugateDrift.CollatzResetBounds
