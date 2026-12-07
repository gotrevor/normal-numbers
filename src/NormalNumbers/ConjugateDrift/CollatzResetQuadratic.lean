/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetPrefix

/-!
# A genuine quadratic reset with a zero carry

The finite cancelling prefix `1110110` extends to the signed reset of a true
square root of 17. This supplies the actual sum and infinite-support hypotheses
missing from the finite certificate. It refutes zero-freeness, not eventual
nonvanishing: `NonlinearResetCarryZeros` remains open.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetRealization

open Finset Filter Topology Polynomial
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzCarry

theorem reset_infinite_support_of_irrational (q : ℕ) (hq : Odd q)
    (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hirr : ∀ r : ℚ, y ≠ (r : ℚ_[2])) :
    ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0 := by
  classical
  intro M
  by_contra h
  push_neg at h
  have he := (dyadic_prefix_eq_iff _ (resetCoeffQ_zero_or_unit q hq b) y hy M).mpr
    (fun e he => by simp [h e he])
  apply hirr (∑ e ∈ range M, resetCoeffQ q b e * 2 ^ e)
  simpa using he

theorem seventeenPrefix_hasSum :
    HasSum (fun e => (resetCoeffQ 3 seventeenPrefix e : ℚ_[2]) * 2 ^ e) (-23 : ℚ_[2]) := by
  have hs := (summable_reset 3 (by decide) seventeenPrefix).hasSum
  have ht : ∀ e, 7 ≤ e → resetCoeffQ 3 seventeenPrefix e = 0 := by
    intro e he
    cases e with
    | zero => omega
    | succ n =>
      have hn : ¬ (n < 3 ∨ n = 4 ∨ n = 5) := by omega
      have hn' : ¬ (n + 1 < 3 ∨ n + 1 = 4 ∨ n + 1 = 5) := by omega
      simp [resetCoeffQ, jump, seventeenPrefix, hn, hn']
      omega
  have he := (dyadic_prefix_eq_iff _ (resetCoeffQ_zero_or_unit 3 (by decide) seventeenPrefix)
    _ hs 7).mpr (fun e he => by simp [ht e he])
  have hp : (∑ e ∈ range 7, resetCoeffQ 3 seventeenPrefix e * (2 : ℚ) ^ e) = -23 := by
    simpa [resetCarrierQ, eval_finsetSum] using seventeenPrefix_eval_control.1
  have hp' : (∑ e ∈ range 7, (resetCoeffQ 3 seventeenPrefix e : ℚ_[2]) * 2 ^ e) = -23 := by
    exact_mod_cast hp
  rw [hp'] at he
  simpa only [he] using hs

theorem reset_polynomial_carry_congr (q : ℕ) (b c : ℕ → Bool) (P : ℚ[X]) (R : ℕ)
    (h : ∀ i, i < R → b i = c i) :
    carrySum (resetPolynomialCoeff q b P) 0 R =
      carrySum (resetPolynomialCoeff q c P) 0 R := by
  have hp : resetCarrierQ q b R = resetCarrierQ q c R := by
    unfold resetCarrierQ
    apply sum_congr rfl
    intro e he
    rw [resetCoeffQ_congr q b c e (fun i hi => h i (by have := mem_range.mp he; omega))]
  unfold carrySum
  congr 1
  apply sum_congr rfl
  intro e he
  rw [resetPolynomialCoeff_eq q b P e R (mem_range.mp he),
    resetPolynomialCoeff_eq q c P e R (mem_range.mp he), hp]

/-- All hypotheses of the nonlinear cancellation question hold, yet cutoff 7 is zero. -/
@[blueprint (title := "An infinite quadratic signed reset has an exact zero carry")]
theorem exists_seventeen_reset_zero_carry :
    ∃ (y : ℤ_[2]) (b : ℕ → Bool),
      y ^ 2 = 17 ∧
      HasSum (fun e => (resetCoeffQ 3 b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]) ∧
      (∀ M, ∃ e, M ≤ e ∧ resetCoeffQ 3 b e ≠ 0) ∧
      (∀ i, i < 7 → b i = seventeenPrefix i) ∧
      carrySum (resetPolynomialCoeff 3 b (X ^ 2 - C 17)) 0 7 = 0 := by
  obtain ⟨y, hy, hnear⟩ := exists_seventeen_root_near_prefix
  obtain ⟨b, hb⟩ := exists_reset_hasSum 3 (by decide) y
  have hclose : ‖(y : ℚ_[2]) - (-23)‖ ≤ ((2 : ℝ)⁻¹) ^ 7 := by
    have he : ‖(y : ℚ_[2]) - (-23)‖ = ((2 : ℝ)⁻¹) ^ 8 := by
      change ‖(y : ℚ_[2]) - (-23)‖ = ((2 : ℝ)⁻¹) ^ 8 at hnear
      exact hnear
    rw [he]
    norm_num
  have hp := reset_prefix_eq_of_close 3 (by decide) b seventeenPrefix
    (y : ℚ_[2]) (-23) hb seventeenPrefix_hasSum 7 hclose
  have hirr : ∀ r : ℚ, (y : ℚ_[2]) ≠ (r : ℚ_[2]) := by
    intro r hr
    have hy' := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hy
    change (y : ℚ_[2]) ^ 2 = 17 at hy'
    rw [hr] at hy'
    have hr' : r ^ 2 = 17 := by exact_mod_cast hy'
    apply seventeen_irreducible.not_isRoot_of_natDegree_ne_one (by norm_num) (x := r)
    simpa [IsRoot, hr']
  refine ⟨y, b, hy, hb, reset_infinite_support_of_irrational 3 (by decide) b _ hb hirr, hp, ?_⟩
  rw [reset_polynomial_carry_congr 3 b seventeenPrefix _ 7 hp]
  exact seventeenPrefix_carry_zero

/-- The tempting zero-free strengthening of eventual nonvanishing. Refuted below. -/
def NonlinearResetCarryZeroFree : Prop :=
  ∀ (q : ℕ), 3 ≤ q → Odd q → ∀ (b : ℕ → Bool) (y : ℚ_[2]),
    HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y →
    (∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) →
    ∀ P : ℚ[X], P.Monic → Irreducible P → 2 ≤ P.natDegree → aeval y P = 0 →
      ∀ R, 0 < R → carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0

@[blueprint (title := "Irreducible annihilators do not make infinite reset carries zero-free")]
theorem not_nonlinearResetCarryZeroFree : ¬ NonlinearResetCarryZeroFree := by
  intro h
  obtain ⟨y, b, hy, hb, hinf, _, hz⟩ := exists_seventeen_reset_zero_carry
  have hy' := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hy
  change (y : ℚ_[2]) ^ 2 = 17 at hy'
  exact h 3 (by omega) (by decide) b (y : ℚ_[2]) hb hinf (X ^ 2 - C 17)
    (monic_X_pow_sub_C _ (by omega)) seventeen_irreducible (by norm_num)
    (by simp [hy']) 7 (by omega) hz

end NormalNumbers.ConjugateDrift.CollatzResetRealization
