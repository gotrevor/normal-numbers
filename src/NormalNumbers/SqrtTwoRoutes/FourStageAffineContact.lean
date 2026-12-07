/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# No affine-in-`X` quadratic contact with the normalized splice

* **`jet`**: for `y = X + dX² + eX³` with `d, e > 0` and `d² ≠ 2e`, a quadratic in `y` whose
  coefficients are affine in `X` and whose first six Taylor coefficients vanish is zero.  The
  determining factor is `(d² − 2e)(d⁴ − d²e + e²)`.
* `scale_gap`: at `T = tQ`, `U = uQ` (`d = 1/(4t)`, `e = 1/(768tu)`) this holds unless `t = 24u`.
* `dyadic_gap`: `2^i ≠ 24 · 2^j`.

**Weight.**  Rules out the affine-family ansatz for fixed dyadic prefactors; superseded in scope by
`FourStageComparableHeight.dyadic_box` for arbitrary integer coefficients.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageAffineContact

/-- Let y=X+dX²+eX³. These are the first six coefficients of
(a₀+a₁X)+(b₀+b₁X)y+(c₀+c₁X)y², starting at the constant term. -/
theorem jet {d e a₀ a₁ b₀ b₁ c₀ c₁ : ℚ} (dp : 0<d) (ep : 0<e) (gap : d^2≠2*e)
    (r0 : a₀=0) (r1 : a₁+b₀=0)
    (r2 : d*b₀+b₁+c₀=0) (r3 : e*b₀+d*b₁+2*d*c₀+c₁=0)
    (r4 : e*b₁+(d^2+2*e)*c₀+2*d*c₁=0) (r5 : 2*d*e*c₀+(d^2+2*e)*c₁=0) :
    a₀=0 ∧ a₁=0 ∧ b₀=0 ∧ b₁=0 ∧ c₀=0 ∧ c₁=0 := by
  have b : b₁= -d*b₀-c₀ := by linarith only [r2]
  have c : c₁=(d^2-e)*b₀-d*c₀ := by linear_combination r3-d*r2
  rw [b,c] at r4
  rw [c] at r5
  have h : ((d^2-2*e)*(d^4-d^2*e+e^2))*b₀=0 := by
    linear_combination d^3*r4+(e-d^2)*r5
  have pos : 0<d^4-d^2*e+e^2 := by nlinarith only [sq_nonneg (2*d^2-e),sq_pos_of_pos ep]
  have zero := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (sub_ne_zero.mpr gap) pos.ne')
  rw [zero] at r5
  have y : d^3*c₀=0 := by linear_combination -r5
  have z := (mul_eq_zero.mp y).resolve_left (pow_ne_zero _ dp.ne')
  exact ⟨r0,by linarith only [r1,zero],zero,by simp [b,zero,z],z,by simp [c,zero,z]⟩

/-- At T=t Q and U=u Q the normalized target has d=1/(4t), e=1/(768tu).
The only positive exceptional ratio would be t/u=24. -/
theorem scale_gap {t u : ℚ} (tp : 0<t) (up : 0<u) (h : t≠24*u) :
    (1/(4*t))^2≠2*(1/(768*t*u)) := by
  intro eq
  field_simp at eq
  apply h
  nlinarith only [eq,mul_self_pos.mpr tp.ne',sq_nonneg t]

theorem dyadic_gap (i j : ℕ) : (2:ℚ)^i≠24*2^j := by
  intro eq
  have nat : (2:ℕ)^i=24*2^j := by exact_mod_cast eq
  have div : 3∣(2:ℕ)^i := nat ▸ dvd_mul_of_dvd_left (by decide : 3∣24) _
  exact (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow div)

end NormalNumbers.SqrtTwoRoutes.FourStageAffineContact
