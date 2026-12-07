/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzOriginalNorm

/-!
# The original quadratic norm is a polynomial of the canonical transition carrier

The run-center rational used implicitly by `CollatzOriginalNorm` is not a new
carrier.  It is exactly the low-degree partial sum of the canonical
`(q-X) B_q` transition carrier from `CollatzTransitionCarrier`.  It is constant
inside a run and changes by one transition coefficient at a run boundary.

At `q = 3`, the normalized original residual is therefore simply `T^2-d`
evaluated at that partial sum.  This identifies precisely what the quadratic
norm construction adds: an orbit-specific polynomial relation on the old signed
carrier, not a new denominator or support mechanism.
-/

namespace NormalNumbers.ConjugateDrift.CollatzOriginalCarrierBridge

open Finset
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzOriginalNorm

/-- The low-degree dyadic partial sum of the stable transition coefficients. -/
noncomputable def transitionPartialQ (q : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  carrySum (transitionCoeffQ q b) 0 (n + 1)

/-- The rational center selected by the bit at time `n`.  Its numerator is the
affine orbit numerator, shifted by `2^n` on a one-run. -/
noncomputable def runCenterQ (q : ℕ) (b : ℕ → Bool) (n : ℕ) : ℚ :=
  (((q : ℚ) - 2) * scQ q b n + if b n then 2 ^ n else 0) / q ^ ones b 0 n

/-- One step of the run center adds exactly the next canonical transition term. -/
theorem runCenterQ_succ (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    runCenterQ q b (n + 1) = runCenterQ q b n +
      transitionCoeffQ q b (n + 1) * 2 ^ (n + 1) := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  cases h₀ : b n <;> cases h₁ : b (n + 1)
  · rw [transitionCoeffQ_zero_zero q b n h₀ h₁]
    simp [runCenterQ, scQ, ones_zero_succ, h₀, h₁]
  · rw [transitionCoeffQ_zero_one q hq b n h₀ h₁]
    simp only [runCenterQ, scQ, h₀, h₁, Bool.false_eq_true, if_false, if_true,
      ones_zero_succ, add_zero, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  · rw [transitionCoeffQ_one_zero q b n h₀ h₁]
    simp only [runCenterQ, scQ, h₀, h₁, if_true, Bool.false_eq_true, if_false,
      ones_zero_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  · rw [transitionCoeffQ_one_one q hq b n h₀ h₁]
    simp only [runCenterQ, scQ, h₀, h₁, if_true, ones_zero_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zero_mul, add_zero]
    field_simp
    ring

/-- The selected rational center is exactly the canonical transition partial sum. -/
@[blueprint (title := "Run centers are the canonical transition-carrier partial sums")]
theorem transitionPartialQ_eq_runCenterQ (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) :
    ∀ n, transitionPartialQ q b n = runCenterQ q b n := by
  intro n
  induction n with
  | zero =>
      rw [transitionPartialQ, show 0 + 1 = 1 by omega, carrySum_succ]
      simp [carrySum, runCenterQ, scQ, ones_self, transitionCoeffQ_zero q hq]
  | succ n ih =>
      rw [transitionPartialQ, show n + 1 + 1 = (n + 1) + 1 by omega,
        carrySum_succ]
      change transitionPartialQ q b n + transitionCoeffQ q b (n + 1) * 2 ^ (n + 1) = _
      rw [ih, ← runCenterQ_succ q hq]

/-- Consequently the run center changes exactly at a bit transition. -/
theorem runCenterQ_succ_ne_iff (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    runCenterQ q b (n + 1) ≠ runCenterQ q b n ↔ b n ≠ b (n + 1) := by
  rw [runCenterQ_succ q hq]
  constructor
  · intro h hbits
    apply h
    have hc : transitionCoeffQ q b (n + 1) = 0 := by
      by_contra hc
      exact (transitionCoeffQ_succ_ne_zero_iff q hq b n).mp hc hbits
    rw [hc, zero_mul, add_zero]
  · intro hbits heq
    have hp : (2 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc : transitionCoeffQ q b (n + 1) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_right hp
      linarith
    apply hbits
    by_contra hne
    exact (transitionCoeffQ_succ_ne_zero_iff q hq b n).mpr hne hc

/-- The fixed-base numerator `sc` is the `q = 3` member of `scQ`. -/
theorem scQ_three_eq_sc (b : ℕ → Bool) : ∀ n, scQ 3 b n = sc b n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [scQ, sc]; rw [ih]

/-- At `q = 3`, the original run center is the canonical transition partial sum
written with the fixed-base numerator used by `CollatzOriginalNorm`. -/
theorem transitionPartial_three (b : ℕ → Bool) (n : ℕ) :
    transitionPartialQ 3 b n =
      ((sc b n : ℚ) + if b n then 2 ^ n else 0) / 3 ^ ones b 0 n := by
  rw [transitionPartialQ_eq_runCenterQ 3 (by omega) b n]
  simp only [runCenterQ, scQ_three_eq_sc, Nat.cast_ofNat]
  ring

/-- At every zero-run center after an odd step, the canonical partial sum still
has the full denominator `3^t`.  Passing from coefficients to run-center partial
sums therefore does not reset the old odd-depth denominator. -/
@[blueprint (title := "Canonical transition partial sums retain the full odd-depth denominator")]
theorem transitionPartial_three_den_of_false (b : ℕ → Bool) (n : ℕ)
    (hb : b n = false) (ht : 0 < ones b 0 n) :
    (transitionPartialQ 3 b n).den = 3 ^ ones b 0 n := by
  rw [transitionPartial_three]
  simp only [hb, Bool.false_eq_true, if_false, add_zero]
  apply den_div_three_pow
  have hsc : ¬(3 : ℤ) ∣ (sc b n : ℤ) := by
    exact_mod_cast
      (Nat.prime_three.coprime_iff_not_dvd.mp (sc_coprime_three b n ht).symm)
  exact hsc

/-- The initial-one control makes the denominator mismatch literal at a prefix
with no `01`: after `L > 0` ones and the first zero, the partial denominator is
exactly `3^L`. -/
theorem transitionPartial_initialOnes_den (L : ℕ) (hL : 0 < L) :
    (transitionPartialQ 3 (initialOnes L) L).den = 3 ^ L := by
  rw [transitionPartial_three_den_of_false (initialOnes L) L (by simp [initialOnes])
    (by rw [ones_initialOnes]; exact hL), ones_initialOnes]

/-- **Reflection identity.**  The normalized original quadratic residual is
`T^2-d` evaluated at the canonical transition-carrier partial sum. -/
@[blueprint (title := "Original quadratic residuals are polynomial evaluations of the canonical transition carrier")]
theorem normalized_normNumer_eq_transitionPartial (d : ℤ) (b : ℕ → Bool) (n : ℕ) :
    (normNumer d (b n).toNat b n : ℚ) / 3 ^ (2 * ones b 0 n) =
      (transitionPartialQ 3 b n) ^ 2 - d := by
  rw [transitionPartial_three]
  cases hb : b n <;> simp [normNumer, hb]
  all_goals field_simp <;> ring

/-- On an actual quadratic orbit, the integral norm carry is the same polynomial
partial carry after restoring its exact dyadic factor. -/
theorem normalized_normCarry_eq_transitionPartial (d : ℤ)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : CollatzBorel.IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    ((2 : ℚ) ^ (k + 3) * normCarry d (b (k + 2)).toNat b (k + 2)) /
        3 ^ (2 * ones b 0 (k + 2)) =
      (transitionPartialQ 3 b (k + 2)) ^ 2 - d := by
  rw [← normalized_normNumer_eq_transitionPartial]
  have he := Int.mul_ediv_cancel'
    (normNumer_dvd d (b (k + 2)).toNat o b horb hroot k)
  change 2 ^ (k + 3) * normCarry d (b (k + 2)).toNat b (k + 2) =
    normNumer d (b (k + 2)).toNat b (k + 2) at he
  have heQ : (2 : ℚ) ^ (k + 3) * normCarry d (b (k + 2)).toNat b (k + 2) =
      normNumer d (b (k + 2)).toNat b (k + 2) := by
    exact_mod_cast he
  rw [heQ]

end NormalNumbers.ConjugateDrift.CollatzOriginalCarrierBridge
