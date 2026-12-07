/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetCancellation

/-!
# Denominator identity for the cancellation quotient

This file isolates the one large polynomial recurrence used by the finite
alternating-reset cancellation.  Keeping it separate bounds each Lean kernel
process without changing the mathematical interface.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetCancellation

open Polynomial

set_option maxHeartbeats 200000 in
theorem resetDenom_sq_mul_cancellationQuotient (k : ℕ) :
    resetDenom ^ 2 * cancellationQuotient k = X ^ 2 - C 9 +
      C (3 * ((2 * k + 3 : ℕ) : ℚ)) * resetUnit ^ k -
      C (3 * ((2 * k + 1 : ℕ) : ℚ)) * resetUnit ^ (k + 1) := by
  induction k with
  | zero =>
    simp [cancellationQuotient]
    rw [← three_mul_resetUnit]
    rw [show (C (9 : ℚ) : ℚ[X]) = C 3 * C 3 by rw [← C_mul]; norm_num]
    ring
  | succ k ih =>
    let B : ℚ[X] := C (3 * ((2 * k + 3 : ℕ) : ℚ))
    let E : ℚ[X] := C (3 * ((2 * k + 1 : ℕ) : ℚ))
    have hcoeff : C (3 : ℚ) ^ 2 * C (((2 * k + 3 : ℕ) : ℚ) / 3) = B := by
      rw [← C_pow, ← C_mul]
      congr 1
      push_cast
      ring
    have hnextB : C (3 * ((2 * (k + 1) + 3 : ℕ) : ℚ)) = 2 * B - E := by
      calc
        C (3 * ((2 * (k + 1) + 3 : ℕ) : ℚ)) =
            C ((2 : ℚ) * (3 * ((2 * k + 3 : ℕ) : ℚ)) -
              3 * ((2 * k + 1 : ℕ) : ℚ)) := by
                congr 1
                push_cast
                ring
        _ = 2 * B - E := by
          rw [C_sub, C_mul]
          simp only [B, E]
          have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := C_eq_natCast 2
          rw [hC2]
    have hnextE : C (3 * ((2 * (k + 1) + 1 : ℕ) : ℚ)) = B := by
      simp only [B]
      congr 1
    have hterm : resetDenom ^ 2 *
        (C (((2 * k + 3 : ℕ) : ℚ) / 3) * resetUnit ^ k) =
        B * (1 - resetUnit) ^ 2 * resetUnit ^ k := by
      rw [resetDenom_eq_three_mul, mul_pow]
      calc
        (C 3 ^ 2 * (1 - resetUnit) ^ 2) *
            (C (↑(2 * k + 3) / 3) * resetUnit ^ k) =
            (C 3 ^ 2 * C (↑(2 * k + 3) / 3)) *
              (1 - resetUnit) ^ 2 * resetUnit ^ k := by ring
        _ = B * (1 - resetUnit) ^ 2 * resetUnit ^ k := by rw [hcoeff]
    rw [cancellationQuotient_succ, mul_sub, ih]
    rw [hterm]
    change X ^ 2 - C 9 + B * resetUnit ^ k - E * resetUnit ^ (k + 1) -
        B * (1 - resetUnit) ^ 2 * resetUnit ^ k =
      X ^ 2 - C 9 + C (3 * ((2 * (k + 1) + 3 : ℕ) : ℚ)) *
          resetUnit ^ (k + 1) -
        C (3 * ((2 * (k + 1) + 1 : ℕ) : ℚ)) * resetUnit ^ (k + 1 + 1)
    rw [hnextB, hnextE, pow_succ (resetUnit) (k + 1), pow_succ resetUnit k]
    ring

end NormalNumbers.ConjugateDrift.CollatzResetCancellation
