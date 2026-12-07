/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetCancellationQuotient

/-!
# Finite carry cancellation and the 2-adic limit

This file turns the reset and quotient identities from
`CollatzResetCancellation` into the finite `(X - 2)` factorization, exact zero
partial sums, and the 2-adic limiting value.  It is separate from the recurrence
core so each kernel elaboration stays below the build memory ceiling.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetCancellation

open Polynomial Finset Filter Topology

theorem resetUnit_pow (k : ℕ) :
    resetUnit ^ k = C ((1 / 3 : ℚ) ^ k) * X ^ (2 * k) := by
  rw [resetUnit, mul_pow, ← C_pow, ← pow_mul]

theorem X_pow_dvd_resetCarrier_error (k : ℕ) :
    X ^ (2 * k) ∣ resetDenom * alternatingResetPoly k - X * (1 - X) := by
  rw [resetDenom_mul_alternatingResetPoly]
  refine ⟨-(X * (1 - X) * C ((1 / 3 : ℚ) ^ k)), ?_⟩
  ring

theorem X_pow_dvd_cancellationQuotient_error (k : ℕ) :
    X ^ (2 * k) ∣ resetDenom ^ 2 * cancellationQuotient k - (X ^ 2 - C 9) := by
  rw [resetDenom_sq_mul_cancellationQuotient, resetUnit_pow, resetUnit_pow]
  have hx : (X : ℚ[X]) ^ (2 * (k + 1)) = X ^ (2 * k) * X ^ 2 := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
  rw [hx]
  refine ⟨C (3 * ((2 * k + 3 : ℕ) : ℚ)) * C ((1 / 3 : ℚ) ^ k) -
    C (3 * ((2 * k + 1 : ℕ) : ℚ)) * C ((1 / 3 : ℚ) ^ (k + 1)) * X ^ 2, ?_⟩
  ring

theorem isCoprime_X_resetDenom : IsCoprime (X : ℚ[X]) resetDenom := by
  refine ⟨C (1 / 3 : ℚ) * X, C (1 / 3 : ℚ), ?_⟩
  rw [resetDenom]
  have hc : (C (1 / 3 : ℚ) : ℚ[X]) * C 3 = 1 := by
    rw [← C_mul]
    norm_num
  rw [mul_sub, hc]
  ring

theorem reset_quadratic_factor :
    (X * (1 - X)) ^ 2 - C 3 * resetDenom * (X * (1 - X)) + C 2 * resetDenom ^ 2 =
      (X - C 2) * (X ^ 2 - C 9) := by
  have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := C_eq_natCast 2
  have hC3 : (C (3 : ℚ) : ℚ[X]) = 3 := C_eq_natCast 3
  have hC9 : (C (9 : ℚ) : ℚ[X]) = 9 := C_eq_natCast 9
  rw [resetDenom, hC2, hC3, hC9]
  ring

/-- Below degree `2k`, the quadratic carry polynomial is exactly an `(X-2)` multiple.
This is the finite algebraic form of the periodic cancellation. -/
theorem X_pow_dvd_quadraticCarryPoly_sub (k : ℕ) :
    X ^ (2 * k) ∣ quadraticCarryPoly k - (X - C 2) * cancellationQuotient k := by
  let A := alternatingResetPoly k
  let D := resetDenom
  let H := cancellationQuotient k
  let N : ℚ[X] := X * (1 - X)
  have hA : X ^ (2 * k) ∣ D * A - N := by
    simpa only [A, D, N] using X_pow_dvd_resetCarrier_error k
  have hH : X ^ (2 * k) ∣ D ^ 2 * H - (X ^ 2 - C 9) := by
    simpa only [D, H] using X_pow_dvd_cancellationQuotient_error k
  have hsq : X ^ (2 * k) ∣ (D * A) ^ 2 - N ^ 2 := by
    have hm := dvd_mul_of_dvd_left hA (D * A + N)
    convert hm using 1 <;> ring
  have hlin : X ^ (2 * k) ∣ C 3 * D * (D * A - N) :=
    dvd_mul_of_dvd_right hA (C 3 * D)
  have hcore : X ^ (2 * k) ∣
      ((D * A) ^ 2 - N ^ 2) - C 3 * D * (D * A - N) := dvd_sub hsq hlin
  have hpoly : X ^ (2 * k) ∣
      D ^ 2 * quadraticCarryPoly k - (X - C 2) * (X ^ 2 - C 9) := by
    convert hcore using 1
    simp only [quadraticCarryPoly, A, D, N]
    rw [← reset_quadratic_factor]
    ring
  have hquot : X ^ (2 * k) ∣
      (X - C 2) * (D ^ 2 * H - (X ^ 2 - C 9)) :=
    dvd_mul_of_dvd_right hH (X - C 2)
  have hproduct : X ^ (2 * k) ∣
      D ^ 2 * (quadraticCarryPoly k - (X - C 2) * H) := by
    have := dvd_sub hpoly hquot
    convert this using 1 <;> ring
  have hcop : IsCoprime (X ^ (2 * k) : ℚ[X]) (D ^ 2) :=
    isCoprime_X_resetDenom.pow
  apply hcop.dvd_of_dvd_mul_right
  simpa [mul_comm] using hproduct

theorem natDegree_resetUnit_le : resetUnit.natDegree ≤ 2 := by
  unfold resetUnit
  exact natDegree_mul_le.trans (by simp)

theorem natDegree_cancellationQuotient_succ (k : ℕ) :
    (cancellationQuotient (k + 1)).natDegree ≤ 2 * k := by
  induction k with
  | zero => simp [cancellationQuotient]
  | succ k ih =>
    rw [cancellationQuotient_succ]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact ih.trans (by omega)
    · calc
        (C (((2 * (k + 1) + 3 : ℕ) : ℚ) / 3) * resetUnit ^ (k + 1)).natDegree
            ≤ (resetUnit ^ (k + 1)).natDegree := natDegree_C_mul_le _ _
        _ ≤ (k + 1) * resetUnit.natDegree := natDegree_pow_le
        _ ≤ (k + 1) * 2 := Nat.mul_le_mul_left _ natDegree_resetUnit_le
        _ = 2 * (k + 1) := by omega

/-- The carry sum cut off immediately before degree `2k`. -/
noncomputable def quadraticCarryPartialSum (k : ℕ) : ℚ :=
  ∑ e ∈ range (2 * k), (quadraticCarryPoly k).coeff e * 2 ^ e

/-- Every positive even cutoff is an exact zero of the quadratic carry sum. -/
@[blueprint (title := "A reducible annihilator of the alternating reset has unbounded zero carries")]
theorem quadraticCarryPartialSum_zero (k : ℕ) : quadraticCarryPartialSum (k + 1) = 0 := by
  let Q := (X - C 2) * cancellationQuotient (k + 1)
  have hdeg : Q.natDegree < 2 * (k + 1) := by
    have hx : (X - C (2 : ℚ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    calc
      Q.natDegree ≤ (X - C (2 : ℚ)).natDegree +
          (cancellationQuotient (k + 1)).natDegree := natDegree_mul_le
      _ ≤ 1 + 2 * k := add_le_add hx (natDegree_cancellationQuotient_succ k)
      _ < 2 * (k + 1) := by omega
  have hcoeff (e : ℕ) (he : e < 2 * (k + 1)) :
      (quadraticCarryPoly (k + 1)).coeff e = Q.coeff e := by
    have hz := (X_pow_dvd_iff.mp (X_pow_dvd_quadraticCarryPoly_sub (k + 1))) e he
    simp only [coeff_sub, Q] at hz
    linarith
  unfold quadraticCarryPartialSum
  calc
    ∑ e ∈ range (2 * (k + 1)), (quadraticCarryPoly (k + 1)).coeff e * 2 ^ e =
        ∑ e ∈ range (2 * (k + 1)), Q.coeff e * 2 ^ e := by
          apply sum_congr rfl
          intro e he
          rw [hcoeff e (by simpa using he)]
    _ = Q.eval 2 := (eval_eq_sum_range' hdeg 2).symm
    _ = 0 := by simp [Q]

/-- The zero cutoffs above are unbounded, despite a reset transition at every step. -/
theorem quadraticCarry_zero_cutoffs_unbounded (M : ℕ) :
    ∃ k, M ≤ 2 * k ∧ quadraticCarryPartialSum k = 0 := by
  refine ⟨M + 1, by omega, quadraticCarryPartialSum_zero M⟩

/-- Exact rational evaluations of the finite alternating reset carriers. -/
theorem alternatingResetPoly_eval_two (k : ℕ) :
    (alternatingResetPoly k).eval 2 = 2 * (1 - (4 / 3 : ℚ) ^ k) := by
  have h := congrArg (Polynomial.eval (2 : ℚ))
    (resetDenom_mul_alternatingResetPoly k)
  simp only [eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_one] at h
  have hp : (1 / 3 : ℚ) ^ k * 2 ^ (2 * k) = (4 / 3 : ℚ) ^ k := by
    rw [show (2 : ℚ) ^ (2 * k) = 4 ^ k by
      rw [pow_mul]; norm_num, ← mul_pow]
    norm_num
  norm_num [resetDenom] at h
  rw [hp] at h
  linarith

/-- The reducible polynomial used above really annihilates the limiting value `2`. -/
theorem quadratic_annihilates_two : (2 : ℚ) ^ 2 - 3 * 2 + 2 = 0 := by norm_num

theorem norm_four_thirds_padic : ‖(4 / 3 : ℚ_[2])‖ < 1 := by
  rw [norm_div]
  have h4 : ‖(4 : ℚ_[2])‖ < 1 :=
    (Padic.norm_natCast_lt_one_iff (p := 2) (n := 4)).2 (by norm_num)
  have h3 : ‖(3 : ℚ_[2])‖ = 1 :=
    (Padic.norm_natCast_eq_one_iff (p := 2) (n := 3)).2 (by norm_num)
  rw [h3, div_one]
  exact h4

/-- Complete-pair partial sums of the reset series converge 2-adically to `2`. -/
theorem alternatingResetPoly_eval_tendsto_two :
    Tendsto (fun k => (((alternatingResetPoly k).eval (2 : ℚ) : ℚ) : ℚ_[2]))
      atTop (𝓝 2) := by
  have hp : Tendsto (fun k : ℕ => (4 / 3 : ℚ_[2]) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_four_thirds_padic
  have h2 : Tendsto (fun _ : ℕ => (2 : ℚ_[2])) atTop (𝓝 2) := tendsto_const_nhds
  have h1 : Tendsto (fun _ : ℕ => (1 : ℚ_[2])) atTop (𝓝 1) := tendsto_const_nhds
  have ht : Tendsto (fun k : ℕ => (2 : ℚ_[2]) * (1 - (4 / 3) ^ k)) atTop (𝓝 2) := by
    simpa using h2.mul (h1.sub hp)
  have hf : (fun k => (((alternatingResetPoly k).eval (2 : ℚ) : ℚ) : ℚ_[2])) =
      fun k : ℕ => (2 : ℚ_[2]) * (1 - (4 / 3) ^ k) := by
    funext k
    rw [alternatingResetPoly_eval_two]
    push_cast
    rfl
  rw [hf]
  exact ht

end NormalNumbers.ConjugateDrift.CollatzResetCancellation
