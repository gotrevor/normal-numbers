/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetLinear

/-!
# Long quadratic zero blocks

The initial run of L ones has reset polynomial `1-X^L`.  Its square, truncated
before degree `2L`, is `1-2X^L`.  The irreducible polynomial
`T^2-(1-2^(L+1))` therefore has zero carry at every cutoff from `L+1` to `2L`.
A Hensel root realizes all but the last cutoff on an actual infinite reset.
The annihilator varies with L: this does not refute eventual nonvanishing for
one fixed polynomial.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetZeroBlocks

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzFiniteFilter

/-- The quadratic used for a block of exact zero carries. -/
noncomputable def blockPolynomial (L : ℕ) : ℚ[X] := X ^ 2 - C (1 - 2 ^ (L + 1))

theorem blockPolynomial_monic (L : ℕ) : (blockPolynomial L).Monic :=
  monic_X_pow_sub_C _ (by omega)

@[simp] theorem blockPolynomial_natDegree (L : ℕ) : (blockPolynomial L).natDegree = 2 := by
  -- v4.36 port: name the coefficient ring (the `Nontrivial` instance no longer unifies through the def)
  exact natDegree_X_pow_sub_C (R := ℚ) (1 - 2 ^ (L + 1))

theorem blockPolynomial_irreducible (L : ℕ) : Irreducible (blockPolynomial L) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp
  · intro r hr
    have h : r ^ 2 = 1 - (2 : ℚ) ^ (L + 1) := by
      exact sub_eq_zero.mp (by simpa [IsRoot, blockPolynomial] using hr)
    have hp : (1 : ℚ) < 2 ^ (L + 1) := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith [sq_nonneg r]

/-- Negative control: the rational finite prefix is not the root used below. -/
theorem initialOnes_not_block_root (L : ℕ) :
    (blockPolynomial L).eval (1 - (2 : ℚ) ^ L) ≠ 0 :=
  (blockPolynomial_irreducible L).not_isRoot_of_natDegree_ne_one (by simp)

theorem resetCoeffQ_initialOnes (q L e : ℕ) :
    resetCoeffQ q (initialOnes L) e =
      (if e = 0 then 1 else 0) - (if e = L then 1 else 0) := by
  simp [resetCoeffQ, jump_initialOnes, zeroOneCount_initialOnes_all]

theorem resetCarrierQ_initialOnes_of_lt (q L R : ℕ) (hLR : L < R) :
    resetCarrierQ q (initialOnes L) R = 1 - X ^ L := by
  simp only [resetCarrierQ, resetCoeffQ_initialOnes, map_sub, sub_mul, sum_sub_distrib]
  simp [ite_mul, sum_ite_eq', sum_ite_eq, hLR, show 0 < R by omega]

/-- The exact finite cancellation interval. The zero-extended prefix is rational
and is not a root of the quadratic; the realization module supplies the true root. -/
theorem initialOnes_block_carry_zero (q L R : ℕ) (hL : 0 < L)
    (hR : L < R) (hR' : R ≤ 2 * L) :
    carrySum (resetPolynomialCoeff q (initialOnes L) (blockPolynomial L)) 0 R = 0 := by
  have hpoly : (blockPolynomial L).comp (1 - X ^ L) =
      C ((2 : ℚ) ^ (L + 1)) - C 2 * X ^ L + X ^ (2 * L) := by
    unfold blockPolynomial
    rw [sub_comp, pow_comp, X_comp, C_comp]
    rw [map_sub, map_one, pow_mul]
    norm_num only [C_ofNat]
    ring
  have hc (e : ℕ) (he : e ∈ range R) :
      resetPolynomialCoeff q (initialOnes L) (blockPolynomial L) e =
        (if e = 0 then (2 : ℚ) ^ (L + 1) else 0) -
          (if e = L then 2 else 0) := by
    rw [resetPolynomialCoeff_eq q _ _ e R (mem_range.mp he),
      resetCarrierQ_initialOnes_of_lt q L R hR, hpoly]
    have hn : e ≠ 2 * L := by have := mem_range.mp he; omega
    simp only [coeff_add, coeff_sub, coeff_C, coeff_C_mul_X_pow, coeff_X_pow]
    simp [hn, eq_comm]
  simp only [carrySum, sub_zero]
  rw [sum_congr rfl (fun e he => congrArg (fun a : ℚ => a * 2 ^ e) (hc e he))]
  simp [sub_mul, sum_sub_distrib, ite_mul, sum_ite_eq', sum_ite_eq, hR,
    show 0 < R by omega, pow_succ]
  ring

/-- Once the whole composed prefix fits below the cutoff, irreducibility excludes
cancellation: the carry is simply the polynomial evaluated at a rational number. -/
theorem carry_ne_zero_of_degree_lt (q : ℕ) (b : ℕ → Bool) (P : ℚ[X])
    (hirr : Irreducible P) (hdeg : P.natDegree ≠ 1) (R : ℕ)
    (hR : (P.comp (resetCarrierQ q b R)).natDegree < R) :
    carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0 := by
  have heq : carrySum (resetPolynomialCoeff q b P) 0 R =
      P.eval ((resetCarrierQ q b R).eval 2) := by
    rw [← eval_comp, eval_eq_sum_range' hR]
    simp only [carrySum, sub_zero]
    exact sum_congr rfl (fun e he => by
      rw [resetPolynomialCoeff_eq q b P e R (mem_range.mp he)])
  rw [heq]
  exact hirr.not_isRoot_of_natDegree_ne_one hdeg

/-- Any zero cutoff must lie within degree times the last reset-support position. -/
@[blueprint (title := "Irreducible reset cancellation is confined by the prefix degree")]
theorem zero_carry_le_degree_mul (q : ℕ) (b : ℕ → Bool) (P : ℚ[X])
    (hirr : Irreducible P) (hdeg : P.natDegree ≠ 1) (R : ℕ)
    (hz : carrySum (resetPolynomialCoeff q b P) 0 R = 0) :
    R ≤ P.natDegree * (resetCarrierQ q b R).natDegree := by
  by_contra h
  exact carry_ne_zero_of_degree_lt q b P hirr hdeg R
    (natDegree_comp_le.trans_lt (by omega)) hz

/-- Hensel realizes the cancelling prefix at exactly the required precision. -/
@[blueprint (title := "Long quadratic cancellation prefixes lift to actual 2-adic roots")]
theorem exists_block_root (L : ℕ) (hL : 2 ≤ L) :
    ∃ y : ℤ_[2], y ^ 2 = 1 - 2 ^ (L + 1) ∧
      ‖y - (1 - 2 ^ L)‖ = ((2 : ℝ)⁻¹) ^ (2 * L - 1) := by
  let a : ℤ_[2] := 1 - 2 ^ L
  have ha : ‖a‖ = 1 := by
    have he : Even ((2 : ℤ) ^ L) := (even_two.pow_of_ne_zero (by omega))
    have ho : Odd ((1 : ℤ) - 2 ^ L) := Odd.sub_even (by decide) he
    simpa [a] using CollatzStammer.norm_int_eq_one_of_odd ho
  have hder : ‖2 * a‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, ha, mul_one]
    simpa using (PadicInt.norm_p (p := 2))
  let F : (ℤ_[2])[X] := X ^ 2 - C (1 - 2 ^ (L + 1))
  have hev : aeval a F = (2 : ℤ_[2]) ^ (2 * L) := by
    simp only [F, map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    dsimp [a]
    rw [show 2 * L = L * 2 by omega, pow_mul, pow_succ]
    ring
  have hd : aeval a F.derivative = 2 * a := by
    dsimp [F]
    rw [derivative_sub, derivative_C]
    norm_num
  have hn : ‖aeval a F‖ = ((2 : ℝ)⁻¹) ^ (2 * L) := by
    rw [hev, norm_pow, show ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ by simpa using (PadicInt.norm_p (p := 2))]
  obtain ⟨y, hy, hnear, _⟩ := hensels_lemma (p := 2) (F := F) (a := a) (by
    rw [hn, hd, hder]
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hy' : y ^ 2 = 1 - 2 ^ (L + 1) := by exact sub_eq_zero.mp (by simpa [F] using hy)
  rw [hd, hder] at hnear
  have hother : ‖y + a‖ = (2 : ℝ)⁻¹ := by
    have h := PadicInt.norm_add_eq_max_of_ne
      (ne_of_lt (show ‖y - a‖ < ‖2 * a‖ by rwa [hder]))
    rw [hder, max_eq_right hnear.le] at h
    convert h using 1 <;> congr 1 <;> ring
  have hprod : (y - a) * (y + a) = -(2 : ℤ_[2]) ^ (2 * L) := by
    have hev' : a ^ 2 - (1 - 2 ^ (L + 1)) = (2 : ℤ_[2]) ^ (2 * L) := by simpa [F] using hev
    linear_combination hy' - hev'
  have hh := congrArg norm hprod
  rw [norm_mul, hother, norm_neg, norm_pow, show ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ by simpa using (PadicInt.norm_p (p := 2))] at hh
  have hp : ((2 : ℝ)⁻¹) ^ (2 * L) = ((2 : ℝ)⁻¹) ^ (2 * L - 1) * (2 : ℝ)⁻¹ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hp] at hh
  exact ⟨y, hy', (mul_right_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) hh)⟩

end NormalNumbers.ConjugateDrift.CollatzResetZeroBlocks
