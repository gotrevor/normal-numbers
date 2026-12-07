/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The doubling Pell CRT representative is the previous shadow

Set `(1 + √2)^(2^u) = A_u + Q_u √2`, `Q_u = 2^u B_u` (the screen).  Then
`A_u = 2 A_(u-1)^2 - 1` is `+1` modulo `B_(u-1)` and `-1` modulo `A_(u-1)`, which places
`A_u / B_u ≈ 2^u √2` on an odd-modulus CRT grid.  `pell_double_int` and `pell_double_shadow`
show that this representative is an algebraic identity: for any `A² − d Q² = 1`,
`2A² − 1 = 1 + 2 d Q²`, hence `(2A² − 1)/(A B) = 1/(A B) + 2^(k+1) d Q / A` when `Q = 2^k B`.  With
`d = 2`, `k = u − 1` the CRT representative is `1/B_u` plus `2^(u+1) Q_(u-1)/A_(u-1)`, the previous
shadow doubled, so its real position is the original orbit again.  The identity holds for every
Pell seed (`experiments/pell_doubling_crt_check.py`: seeds `3, 5, 7, 9, 11`, and every CRT sign
pattern for `u ≤ 6`).

Scope.  A scoped negative: no arithmetic input beyond the Pell equation.
-/

namespace NormalNumbers.SqrtTwoRoutes.PellDoublingCRT

/-- The doubled Pell numerator, in integers: `2A² − 1 = 1 + 2dQ²`. -/
theorem pell_double_int {d A Q : ℤ} (hpell : A ^ 2 - d * Q ^ 2 = 1) :
    2 * A ^ 2 - 1 = 1 + 2 * d * Q ^ 2 := by
  linear_combination 2 * hpell

/-- **The CRT representative is the previous shadow**: with `Q = 2^k B`, the doubled Pell
numerator over `A B` is `1/(A B)` plus `2^(k+1) d Q / A`. -/
theorem pell_double_shadow {d A Q B : ℝ} {k : ℕ} (hA : A ≠ 0) (hB : B ≠ 0) (hQ : Q = 2 ^ k * B)
    (hpell : A ^ 2 - d * Q ^ 2 = 1) :
    (2 * A ^ 2 - 1) / (A * B) = 1 / (A * B) + 2 ^ (k + 1) * d * Q / A := by
  have h2 : 2 * A ^ 2 - 1 = 1 + 2 * d * Q ^ 2 := by linear_combination 2 * hpell
  rw [h2]
  field_simp
  rw [hQ]
  ring

end NormalNumbers.SqrtTwoRoutes.PellDoublingCRT
