/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetCancellationFinite

/-!
# Stable carry sequence for the alternating reset cancellation

`CollatzResetCancellation` proves the finite polynomial identity behind the
alternating `0101...` control.  This file closes the interface point exposed by
review: all finite polynomials agree coefficientwise below their cutoff, so the
zeros are zeros of one fixed carry sequence, not merely of a family indexed by
the cutoff.  The odd coefficients have an explicit negative formula and hence
the fixed signed sequence has infinite support.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetCancellation

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzRunReset

theorem coeff_resetCarrierQ_lt (q : ℕ) (b : ℕ → Bool) (n R : ℕ) (hn : n < R) :
    (resetCarrierQ q b R).coeff n = resetCoeffQ q b n := by
  rw [resetCarrierQ, finsetSum_coeff]
  simp [coeff_C_mul, hn]

theorem X_pow_dvd_resetCarrierQ_sub (q : ℕ) (b : ℕ → Bool) {R R' : ℕ}
    (hR : R ≤ R') :
    (X : ℚ[X]) ^ R ∣ resetCarrierQ q b R' - resetCarrierQ q b R := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  rw [coeff_sub, coeff_resetCarrierQ_lt q b n R' (hn.trans_le hR),
    coeff_resetCarrierQ_lt q b n R hn, sub_self]

theorem X_pow_dvd_alternatingResetPoly_sub {k k' : ℕ} (hkk' : k ≤ k') :
    (X : ℚ[X]) ^ (2 * k + 1) ∣ alternatingResetPoly k' - alternatingResetPoly k := by
  exact X_pow_dvd_resetCarrierQ_sub 3 alternating01 (by omega)

theorem X_pow_dvd_quadraticCarryPoly_index_sub {k k' : ℕ} (hkk' : k ≤ k') :
    (X : ℚ[X]) ^ (2 * k + 1) ∣ quadraticCarryPoly k' - quadraticCarryPoly k := by
  have hA := X_pow_dvd_alternatingResetPoly_sub hkk'
  have hsq : (X : ℚ[X]) ^ (2 * k + 1) ∣
      alternatingResetPoly k' ^ 2 - alternatingResetPoly k ^ 2 :=
    hA.trans (sub_dvd_pow_sub_pow _ _ 2)
  have hlin : (X : ℚ[X]) ^ (2 * k + 1) ∣
      C 3 * (alternatingResetPoly k' - alternatingResetPoly k) :=
    dvd_mul_of_dvd_right hA (C 3)
  have hcore := dvd_sub hsq hlin
  convert hcore using 1 <;> simp only [quadraticCarryPoly] <;> ring

/-- Every sufficiently long finite quadratic carrier computes the fixed coefficient. -/
theorem quadraticCarryCoeff_eq (k e : ℕ) (he : e < 2 * k + 1) :
    quadraticCarryCoeff e = (quadraticCarryPoly k).coeff e := by
  unfold quadraticCarryCoeff
  by_cases h : k ≤ e + 1
  · have hz := (X_pow_dvd_iff.mp (X_pow_dvd_quadraticCarryPoly_index_sub h)) e he
    simpa only [coeff_sub, sub_eq_zero] using hz
  · have hk : e + 1 ≤ k := by omega
    have hz := (X_pow_dvd_iff.mp (X_pow_dvd_quadraticCarryPoly_index_sub hk)) e (by omega)
    have heq : (quadraticCarryPoly k).coeff e =
        (quadraticCarryPoly (e + 1)).coeff e := by
      exact sub_eq_zero.mp (by simpa only [coeff_sub] using hz)
    exact heq.symm

theorem coeff_cancellationQuotient_succ_top (k : ℕ) :
    (cancellationQuotient (k + 1)).coeff (2 * k) =
      -(((2 * k + 3 : ℕ) : ℚ) / 3) * (1 / 3 : ℚ) ^ k := by
  rw [cancellationQuotient_succ, coeff_sub, coeff_C_mul]
  have hprev : (cancellationQuotient k).coeff (2 * k) = 0 := by
    cases k with
    | zero => simp [cancellationQuotient]
    | succ k =>
      apply coeff_eq_zero_of_natDegree_lt
      have hdeg := natDegree_cancellationQuotient_succ k
      omega
  have hunit : (resetUnit ^ k).coeff (2 * k) = (1 / 3 : ℚ) ^ k := by
    rw [resetUnit_pow, coeff_C_mul]
    simp
  rw [hprev, hunit]
  ring

theorem quadraticCarryCoeff_odd (k : ℕ) :
    quadraticCarryCoeff (2 * k + 1) =
      -(((2 * k + 3 : ℕ) : ℚ) / 3) * (1 / 3 : ℚ) ^ k := by
  rw [quadraticCarryCoeff_eq (k + 1) (2 * k + 1) (by omega)]
  have hz := (X_pow_dvd_iff.mp (X_pow_dvd_quadraticCarryPoly_sub (k + 1)))
    (2 * k + 1) (by omega)
  have hfactor : (quadraticCarryPoly (k + 1)).coeff (2 * k + 1) =
      ((X - C 2) * cancellationQuotient (k + 1)).coeff (2 * k + 1) := by
    simpa only [coeff_sub, sub_eq_zero] using hz
  rw [hfactor, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
  have hhigh : (cancellationQuotient (k + 1)).coeff (2 * k + 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have hdeg := natDegree_cancellationQuotient_succ k
    omega
  rw [hhigh, coeff_cancellationQuotient_succ_top]
  ring

theorem quadraticCarryCoeff_odd_neg (k : ℕ) :
    quadraticCarryCoeff (2 * k + 1) < 0 := by
  rw [quadraticCarryCoeff_odd]
  have hpos : (0 : ℚ) <
      (((2 * k + 3 : ℕ) : ℚ) / 3) * (1 / 3 : ℚ) ^ k := by positivity
  nlinarith

/-- The fixed signed carry sequence has infinite support; its repeated zeros are genuine
cancellation, not eventual coefficient vanishing. -/
theorem quadraticCarryCoeff_infinite_support (M : ℕ) :
    ∃ e, M ≤ e ∧ quadraticCarryCoeff e ≠ 0 := by
  exact ⟨2 * M + 1, by omega, ne_of_lt (quadraticCarryCoeff_odd_neg M)⟩

/-- The fixed carry sequence cut off immediately before degree `2k`. -/
noncomputable def stableQuadraticCarryPartialSum (k : ℕ) : ℚ :=
  ∑ e ∈ range (2 * k), quadraticCarryCoeff e * 2 ^ e

theorem stableQuadraticCarryPartialSum_eq (k : ℕ) :
    stableQuadraticCarryPartialSum k = quadraticCarryPartialSum k := by
  unfold stableQuadraticCarryPartialSum quadraticCarryPartialSum
  apply sum_congr rfl
  intro e he
  have he' : e < 2 * k + 1 := by
    have := mem_range.mp he
    omega
  rw [quadraticCarryCoeff_eq k e he']

theorem stableQuadraticCarryPartialSum_zero (k : ℕ) :
    stableQuadraticCarryPartialSum (k + 1) = 0 := by
  rw [stableQuadraticCarryPartialSum_eq]
  exact quadraticCarryPartialSum_zero k

/-- The zero set of the actual fixed `carrySum` is unbounded although its coefficient
sequence has infinite support. -/
@[blueprint (title := "A fixed infinite signed carry sequence has unbounded zero cutoffs")]
theorem quadraticCarrySum_zero_cutoffs_unbounded (M : ℕ) :
    ∃ R, M ≤ R ∧ carrySum quadraticCarryCoeff 0 R = 0 := by
  refine ⟨2 * (M + 1), by omega, ?_⟩
  simpa [carrySum, stableQuadraticCarryPartialSum] using
    stableQuadraticCarryPartialSum_zero M

end NormalNumbers.ConjugateDrift.CollatzResetCancellation
