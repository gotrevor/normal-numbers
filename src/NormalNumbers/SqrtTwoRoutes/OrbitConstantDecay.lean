/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# No uniform all-`q` approximation constant along the doubling orbit of `√2`

A narrow probe related to "use more of `√2` than bad approximability through its continued
fraction".  The all-`q` Diophantine constant of the orbit points `y_u = 2^u √2` decays:

* `pell_pow_two`: for every `u` there are `A, B ≥ 1` with `A^2 − 2 (2^u B)^2 = 1`.  The Pell
  doubling `(A, Q) ↦ (2A^2 − 1, 2AQ)` from `(3, 2)` adds one factor `2` to `Q` per step.
* `orbit_constant_decay`: `q |q y_u − P| < 2^(−u)/√2` for some `q ≥ 1`, `P`.  So
  `inf_q q ‖q · 2^u √2‖ ≤ 2^(−u)/√2 → 0`.  Equivalently, `2^u √2` has partial quotients of order
  `2^u`.

Hence no single positive all-`q` constant holds uniformly along the orbit.

**Scope.**  This concerns the all-`q` constant, not the asymptotic Lagrange value.  It does not
refute constant-dependent ceilings for a fixed `x`, bounds that vary with `u`, sparse good phases,
or uses of the pattern of these constants.  Orbit arguments may use `u`-dependent bounds.

**Weight.**  A narrow probe-refutation.  Nothing positive about `√2`'s digits.
-/

namespace NormalNumbers.SqrtTwoRoutes.OrbitConstantDecay

/-- **Pell solutions with `Q` divisible by `2^u`.** -/
theorem pell_pow_two (u : ℕ) : ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧
    (A : ℤ) ^ 2 - 2 * ((2 : ℤ) ^ u * B) ^ 2 = 1 := by
  induction u with
  | zero => exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
  | succ u ih =>
    obtain ⟨A, B, hA, hB, h⟩ := ih
    refine ⟨2 * A ^ 2 - 1, A * B, ?_, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    · have : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA
      omega
    · have h1 : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * A ^ 2)]
      linear_combination 4 * (A : ℤ) ^ 2 * h

/-- **The Diophantine constant of `2^u √2` is below `2^(−u)/√2`.** -/
theorem orbit_constant_decay (u : ℕ) : ∃ q : ℕ, 0 < q ∧ ∃ P : ℤ,
    (q : ℝ) * |(q : ℝ) * (2 ^ u * Real.sqrt 2) - P| < 1 / (2 ^ u * Real.sqrt 2) := by
  obtain ⟨A, B, hA, hB, h⟩ := pell_pow_two u
  refine ⟨B, by omega, A, ?_⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hr : ((A : ℝ)) ^ 2 - 2 * ((2 : ℝ) ^ u * B) ^ 2 = 1 := by exact_mod_cast h
  set Q : ℝ := (2 : ℝ) ^ u * B with hQ
  have hQ0 : 0 < Q := by positivity
  have hprod : ((A : ℝ) - Q * Real.sqrt 2) * ((A : ℝ) + Q * Real.sqrt 2) = 1 := by
    nlinarith [hs]
  have hsum : Q * Real.sqrt 2 < (A : ℝ) + Q * Real.sqrt 2 := by linarith
  have hpos : 0 < (A : ℝ) - Q * Real.sqrt 2 := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_pos hQ0 hs0]
  have hsmall : (A : ℝ) - Q * Real.sqrt 2 < 1 / (Q * Real.sqrt 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos hQ0 hs0]
  have e : (B : ℝ) * (2 ^ u * Real.sqrt 2) = Q * Real.sqrt 2 := by rw [hQ]; ring
  rw [Int.cast_natCast, e, abs_sub_comm, abs_of_pos hpos]
  calc (B : ℝ) * ((A : ℝ) - Q * Real.sqrt 2) < B * (1 / (Q * Real.sqrt 2)) :=
        mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = 1 / (2 ^ u * Real.sqrt 2) := by rw [hQ]; field_simp

end NormalNumbers.SqrtTwoRoutes.OrbitConstantDecay
