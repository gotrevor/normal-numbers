/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# A joint integer bound for two adjacent dyadic approximants

Read `PairWindowNorm.lean` and `PairHeight.lean`.  Applied in `PairHeightNorm.lean`.

For an integer quadratic form, `value a b c p q = a p² + b p q + c q²` and
`deriv a b p q = 2ap + bq`.

* `expand`: `value (3Rp + d) (3qR) = 3R(3R · value p q + d · deriv p q) + a d²`, the integer Taylor
  expansion between `p/q` and `(3Rp + d)/(3qR)`.
* `cancel_dvd`, `cancel_size`: if the bracket vanishes and `g ∣ q`, `g ∣ R`, then `g ∣ 2d · value`,
  so `g ≤ 6 |value|` when `0 < |d| ≤ 3`.
* **`joint_bound`**: suppose `q ∣ R` or `R ∣ q`, `|a| ≤ H`, `|d| ≤ 3`, both values are nonzero,
  `|L| R ≤ H q` and `E |U| ≤ H (qR)²`.  Then `E ≤ max (6 H² q³) (81 H³ q²)`.  The cases are
  `R ≤ 9H`, a vanishing bracket (cancellation), and a nonvanishing bracket (`|U| ≥ R`).

No reduced-denominator assumption is used.  **Weight.**  Pure integer arithmetic: the height-uniform
analogue of `PairWindowNorm`'s norm congruences.
-/

namespace NormalNumbers.SqrtTwoRoutes.JointHeightNorm

def value (a b c p q : ℤ) := a*p^2+b*p*q+c*q^2
def deriv (a b p q : ℤ) := 2*a*p+b*q

/-- Integer Taylor expansion between p/q and (3Rp+d)/(3qR). -/
theorem expand (a b c p q R d : ℤ) :
    value a b c (3*R*p+d) (3*q*R) =
    3*R*(3*R*value a b c p q + d*deriv a b p q)+a*d^2 := by
  unfold value deriv
  ring

/-- Exact cancellation in the linear part implies divisibility by every common
divisor of q and R, even when p/q has not been reduced. -/
theorem cancel_dvd {a b c p q R d g : ℤ} (gq : g∣q) (gR : g∣R)
    (zero : 3*R*value a b c p q + d*deriv a b p q=0) :
    g∣2*d*value a b c p q := by
  obtain ⟨u,hu⟩ := gq
  obtain ⟨v,hv⟩ := gR
  refine ⟨d*u*(b*p+2*c*q)-3*v*value a b c p q*p,?_⟩
  unfold value deriv at *
  linear_combination p*zero + d*(b*p+2*c*q)*hu - 3*(a*p^2+b*p*q+c*q^2)*p*hv

theorem cancel_size {a b c p q R d g : ℤ} (gq : g∣q) (gR : g∣R)
    (zero : 3*R*value a b c p q + d*deriv a b p q=0)
    (d0 : d≠0) (d3 : |d|≤3) (l0 : value a b c p q≠0) :
    g≤6* |value a b c p q| := by
  have div := cancel_dvd gq gR zero
  let Z := 2*d*value a b c p q
  have nz : Z≠0 := mul_ne_zero (mul_ne_zero (by decide) d0) l0
  have divAbs : g∣|Z| := by
    rcases le_total 0 Z with pos|neg
    · rw [abs_of_nonneg pos]; exact div
    · rw [abs_of_nonpos neg]; exact dvd_neg.mpr div
  have size := Int.le_of_dvd (abs_pos.mpr nz) divAbs
  dsimp [Z] at size
  rw [abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at size
  have := mul_le_mul_of_nonneg_right d3 (abs_nonneg (value a b c p q))
  linarith

/-- The end denominator is bounded by the larger of the two monomials.
H may absorb any absolute constants in the two approximation estimates. -/
theorem joint_bound {a b c p q R d H E : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E)
    (nest : q∣R ∨ R∣q) (aH : |a|≤H) (d3 : |d|≤3)
    (l0 : value a b c p q≠0) (u0 : value a b c (3*R*p+d) (3*q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (3*R*p+d) (3*q*R)|≤H*(q*R)^2) :
    E≤ max (6*H^2*q^3) (81*H^3*q^2) := by
  let L := value a b c p q
  let D := deriv a b p q
  let T := 3*R*L+d*D
  let U := value a b c (3*R*p+d) (3*q*R)
  change |L| *R≤H*q at left
  change E* |U|≤H*(q*R)^2 at right
  have id : U=3*R*T+a*d^2 := expand _ _ _ _ _ _ _
  have labs : 1≤|L| := Int.one_le_abs l0
  have uabs : 1≤|U| := Int.one_le_abs u0
  have coarse : E≤H*(q*R)^2 := by
    have := mul_le_mul_of_nonneg_left uabs ep.le
    linarith
  by_cases small : R≤9*H
  · apply le_trans _ (le_max_right _ _)
    have rs := mul_self_le_mul_self r0.le small
    have scale := mul_le_mul_of_nonneg_left rs (show 0≤H*q^2 by positivity)
    nlinarith only [coarse,scale]
  · apply le_trans _ (le_max_left _ _)
    by_cases tz : T=0
    · have dn : d≠0 := by
        intro hd
        have eq : 3*R*L=0 := by simpa [T,hd] using tz
        exact (mul_ne_zero (mul_ne_zero (by decide) r0.ne') l0) eq
      rcases nest with div|div
      · have s := cancel_size (g:=q) (dvd_refl q) div tz dn d3 l0
        change q≤6* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : q*R≤q*(6*H) := by linarith
        have := (mul_le_mul_iff_right₀ q0).mp bound
        omega
      · have s := cancel_size (g:=R) div (dvd_refl R) tz dn d3 l0
        change R≤6* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : R*R≤6*H*q := by linarith
        have scale := mul_le_mul_of_nonneg_left bound (show 0≤H*q^2 by positivity)
        nlinarith only [coarse,scale]
    · have t1 := Int.one_le_abs tz
      have rd : |a*d^2|≤9*H := by
        rw [abs_mul,abs_pow]
        have d9 : |d|^2 ≤ 9 := by nlinarith only [mul_self_le_mul_self (abs_nonneg d) d3]
        calc
          _ ≤ H*9 := mul_le_mul aH d9 (by positivity) h0.le
          _ = _ := by ring
      have diff : 3*R*T=U-(a*d^2) := by linarith
      have tri := abs_sub_le U 0 (a*d^2)
      simp only [sub_zero,zero_sub,abs_neg] at tri
      rw [←diff,abs_mul,abs_of_pos (show 0<3*R by positivity)] at tri
      have f := mul_le_mul_of_nonneg_left t1 (show 0≤3*R by positivity)
      have ru : R≤|U| := by linarith
      have er := mul_le_mul_of_nonneg_left ru ep.le
      have endpoint : E≤H*q^2*R := by
        apply (mul_le_mul_iff_left₀ r0).mp
        nlinarith only [er,right]
      have rbound : R≤H*q := by
        have := mul_le_mul_of_nonneg_right labs r0.le
        linarith
      have scale := mul_le_mul_of_nonneg_left rbound (show 0≤H*q^2 by positivity)
      nlinarith only [scale,endpoint,show (0:ℤ)≤H^2*q^3 by positivity]

end NormalNumbers.SqrtTwoRoutes.JointHeightNorm
