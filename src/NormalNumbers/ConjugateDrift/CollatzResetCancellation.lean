/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzRiseCarrier

/-!
# Exact cancellation in the signed run-reset carrier

The run reset clears exactly the denominator cost of `01` transitions, but its
coefficients have both signs.  This file records the sharp periodic control for
that sign problem.  On the alternating itinerary `0101...` at `q = 3`, the
reset series has the rational 2-adic value `2`.  The perfectly valid, but
reducible, annihilator

`(T - 1) (T - 2) = T^2 - 3T + 2`

has a carry series whose partial sums vanish at every even cutoff.  Thus the
positivity step in `carry_count_q` cannot be replaced by a bounded-zero claim
for an arbitrary annihilating polynomial.  The minimal polynomial `T - 2`
does not exhibit this cancellation; isolating what irreducibility buys is the
remaining signed-carrier question.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetCancellation

open Polynomial Finset Filter Topology
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier

/-- The periodic itinerary `0101...`, starting with an even step. -/
def alternating01 : ℕ → Bool
  | 0 => false
  | n + 1 => !(alternating01 n)

theorem alternating01_pair (k : ℕ) :
    alternating01 (2 * k) = false ∧ alternating01 (2 * k + 1) = true := by
  induction k with
  | zero => simp [alternating01]
  | succ k ih =>
    constructor
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      simpa [alternating01] using ih.1
    · rw [show 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 by omega]
      simpa [alternating01] using ih.1

@[simp] theorem alternating01_even (k : ℕ) : alternating01 (2 * k) = false :=
  (alternating01_pair k).1

@[simp] theorem alternating01_odd (k : ℕ) : alternating01 (2 * k + 1) = true :=
  (alternating01_pair k).2

theorem zeroOneCount_alternating_even (k : ℕ) :
    zeroOneCount alternating01 (2 * k) = k := by
  induction k with
  | zero => simp [zeroOneCount]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      zeroOneCount_succ, zeroOneCount_succ, ih]
    simp [rise, alternating01_even, alternating01_odd]

theorem zeroOneCount_alternating_odd (k : ℕ) :
    zeroOneCount alternating01 (2 * k + 1) = k + 1 := by
  rw [zeroOneCount_succ, zeroOneCount_alternating_even]
  simp [rise, alternating01_even, alternating01_odd]

@[simp] theorem resetCoeffQ_alternating_zero : resetCoeffQ 3 alternating01 0 = 0 := by
  simp [resetCoeffQ, jump, alternating01]

theorem resetCoeffQ_alternating_odd (k : ℕ) :
    resetCoeffQ 3 alternating01 (2 * k + 1) = (1 / 3 : ℚ) ^ (k + 1) := by
  rw [resetCoeffQ]
  simp [jump, alternating01_even, alternating01_odd,
    zeroOneCount_alternating_odd, inv_pow]

theorem resetCoeffQ_alternating_even_succ (k : ℕ) :
    resetCoeffQ 3 alternating01 (2 * k + 2) = -(1 / 3 : ℚ) ^ (k + 1) := by
  rw [resetCoeffQ]
  have he : 2 * k + 2 = 2 * (k + 1) := by omega
  simp [jump, alternating01_even, alternating01_odd, he,
    zeroOneCount_alternating_even, inv_pow]

theorem resetCarrierQ_succ (q : ℕ) (b : ℕ → Bool) (R : ℕ) :
    resetCarrierQ q b (R + 1) =
      resetCarrierQ q b R + C (resetCoeffQ q b R) * X ^ R := by
  simp [resetCarrierQ, sum_range_succ]

/-- The reset polynomial through the first `k` complete alternating pairs. -/
noncomputable def alternatingResetPoly (k : ℕ) : ℚ[X] :=
  resetCarrierQ 3 alternating01 (2 * k + 1)

theorem alternatingResetPoly_zero : alternatingResetPoly 0 = 0 := by
  simp [alternatingResetPoly, resetCarrierQ]

set_option maxHeartbeats 200000 in
theorem alternatingResetPoly_succ (k : ℕ) :
    alternatingResetPoly (k + 1) = alternatingResetPoly k +
      C ((1 / 3 : ℚ) ^ (k + 1)) * (X ^ (2 * k + 1) - X ^ (2 * k + 2)) := by
  rw [alternatingResetPoly, alternatingResetPoly,
    show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
    resetCarrierQ_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega,
    resetCarrierQ_succ, resetCoeffQ_alternating_odd,
    resetCoeffQ_alternating_even_succ]
  rw [map_neg]
  simp only [neg_mul, mul_sub]
  abel

/-- The quadratic annihilator used in the periodic cancellation control. -/
noncomputable def quadraticCarryPoly (k : ℕ) : ℚ[X] :=
  alternatingResetPoly k ^ 2 - C 3 * alternatingResetPoly k + C 2

/-- Coefficients of the corresponding stable quadratic carry series. -/
noncomputable def quadraticCarryCoeff (e : ℕ) : ℚ :=
  (quadraticCarryPoly (e + 1)).coeff e

/-- The denominator of the rational generating function for the periodic reset. -/
noncomputable def resetDenom : ℚ[X] := C 3 - X ^ 2

set_option maxHeartbeats 200000 in
theorem resetDenom_mul_alternatingResetPoly (k : ℕ) :
    resetDenom * alternatingResetPoly k =
      X * (1 - X) * (1 - C ((1 / 3 : ℚ) ^ k) * X ^ (2 * k)) := by
  induction k with
  | zero => simp [resetDenom, alternatingResetPoly_zero]
  | succ k ih =>
    have hscalar : (3 : ℚ) * (1 / 3 : ℚ) ^ (k + 1) = (1 / 3 : ℚ) ^ k := by
      rw [pow_succ]
      ring
    have hdenom : resetDenom * C ((1 / 3 : ℚ) ^ (k + 1)) =
        C ((1 / 3 : ℚ) ^ k) - C ((1 / 3 : ℚ) ^ (k + 1)) * X ^ 2 := by
      rw [resetDenom, sub_mul, ← map_mul, hscalar,
        mul_comm (X ^ 2) (C ((1 / 3 : ℚ) ^ (k + 1)))]
    have hx1 : (X : ℚ[X]) ^ (2 * k + 1) = X ^ (2 * k) * X := by
      rw [show 2 * k + 1 = 2 * k + 1 by rfl, pow_add, pow_one]
    have hx2 : (X : ℚ[X]) ^ (2 * k + 2) = X ^ (2 * k) * X ^ 2 := by
      rw [show 2 * k + 2 = 2 * k + 2 by rfl, pow_add]
    have hxnext : (X : ℚ[X]) ^ (2 * (k + 1)) = X ^ (2 * k) * X ^ 2 := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    rw [alternatingResetPoly_succ, mul_add, ih,
      ← mul_assoc resetDenom (C ((1 / 3 : ℚ) ^ (k + 1)))
        (X ^ (2 * k + 1) - X ^ (2 * k + 2)),
      hdenom, hx1, hx2, hxnext]
    ring

/-- The normalized even variable in the rational generating function. -/
noncomputable def resetUnit : ℚ[X] := C (1 / 3 : ℚ) * X ^ 2

theorem three_mul_resetUnit : C (3 : ℚ) * resetUnit = X ^ 2 := by
  rw [resetUnit, ← mul_assoc, ← C_mul]
  norm_num

theorem resetDenom_eq_three_mul : resetDenom = C (3 : ℚ) * (1 - resetUnit) := by
  rw [resetDenom, mul_sub, mul_one, three_mul_resetUnit]

/-- The low-degree quotient after factoring the quadratic carry series by `X - 2`. -/
noncomputable def cancellationQuotient : ℕ → ℚ[X]
  | 0 => 0
  | k + 1 => cancellationQuotient k -
      C (((2 * k + 3 : ℕ) : ℚ) / 3) * resetUnit ^ k

theorem cancellationQuotient_succ (k : ℕ) :
    cancellationQuotient (k + 1) = cancellationQuotient k -
      C (((2 * k + 3 : ℕ) : ℚ) / 3) * resetUnit ^ k := by
  rw [cancellationQuotient]

end NormalNumbers.ConjugateDrift.CollatzResetCancellation
