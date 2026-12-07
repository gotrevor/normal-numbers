/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm

/-!
# A joint integer bound for two nested dyadic approximants

Read `JointHeightNorm.lean`.  Applied in `FiveThirdsJoint.lean`.

The multiplier-`1` analogue of `JointHeightNorm`: the approximants are the true dyadic pair `p/q`
and `(Rp + d)/(qR)`, with connecting integer `|d| ≤ 84`.

* `expand_dyadic`: `value (Rp + d) (qR) = R(R · value p q + d · deriv p q) + a d²`.
* `cancel_dvd_dyadic`, `cancel_size_dyadic`: a vanishing bracket and `g ∣ q`, `g ∣ R` give
  `g ≤ 168 |value p q|`.
* **`two_blocks`**: `q ∣ R` or `R ∣ q`, `|a| ≤ H`, `|d| ≤ 84`, both values nonzero,
  `|L| R ≤ H q` and `E |U| ≤ H (qR)²` give `E ≤ max (168 H² q³) (199148544 H³ q²)`.
* `joint_bound1`: the same as `199148544 · max (H² q³) (H³ q²)`.
* **`three_blocks`**: adding `q ≤ H S²` (a first block at scale `S`) gives
  `E ≤ 199148544 H⁵ S⁶`.

**Weight.**  Pure integer arithmetic.  With the first block it turns three periodic blocks into
the exponent `6` on the start scale and `5` on the height.
-/

namespace NormalNumbers.SqrtTwoRoutes.PeriodicHeightNorm
open JointHeightNorm

/-- Integer Taylor expansion between two nested dyadic grids. -/
theorem expand_dyadic (a b c p q R d : ℤ) :
    value a b c (R*p+d) (q*R) =
    R*(R*value a b c p q + d*JointHeightNorm.deriv a b p q)+a*d^2 := by
  unfold value JointHeightNorm.deriv
  ring

/-- Exact cancellation in the linear part implies divisibility by every common
divisor of q and R, even when p/q has not been reduced. -/
theorem cancel_dvd_dyadic {a b c p q R d g : ℤ} (gq : g∣q) (gR : g∣R)
    (zero : R*value a b c p q + d*JointHeightNorm.deriv a b p q=0) :
    g∣2*d*value a b c p q := by
  obtain ⟨u,hu⟩ := gq
  obtain ⟨v,hv⟩ := gR
  refine ⟨d*u*(b*p+2*c*q)-v*value a b c p q*p,?_⟩
  unfold value JointHeightNorm.deriv at *
  linear_combination p*zero + d*(b*p+2*c*q)*hu - (a*p^2+b*p*q+c*q^2)*p*hv

theorem cancel_size_dyadic {a b c p q R d g : ℤ} (gq : g∣q) (gR : g∣R)
    (zero : R*value a b c p q + d*JointHeightNorm.deriv a b p q=0)
    (d0 : d≠0) (stepBound : |d|≤84) (l0 : value a b c p q≠0) :
    g≤168* |value a b c p q| := by
  have div := cancel_dvd_dyadic gq gR zero
  let Z := 2*d*value a b c p q
  have nz : Z≠0 := mul_ne_zero (mul_ne_zero (by decide) d0) l0
  have divAbs : g∣|Z| := by
    rcases le_total 0 Z with pos|neg
    · rw [abs_of_nonneg pos]; exact div
    · rw [abs_of_nonpos neg]; exact dvd_neg.mpr div
  have size := Int.le_of_dvd (abs_pos.mpr nz) divAbs
  dsimp [Z] at size
  rw [abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at size
  have := mul_le_mul_of_nonneg_right stepBound (abs_nonneg (value a b c p q))
  linarith

/-- The end denominator is bounded by the larger of the two monomials.
H may absorb any absolute constants in the two approximation estimates. -/
theorem two_blocks {a b c p q R d H E : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E)
    (nest : q∣R ∨ R∣q) (aH : |a|≤H) (stepBound : |d|≤84)
    (l0 : value a b c p q≠0) (u0 : value a b c (R*p+d) (q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (R*p+d) (q*R)|≤H*(q*R)^2) :
    E≤ max (168*H^2*q^3) (199148544*H^3*q^2) := by
  let L := value a b c p q
  let D := JointHeightNorm.deriv a b p q
  let T := R*L+d*D
  let U := value a b c (R*p+d) (q*R)
  change |L| *R≤H*q at left
  change E* |U|≤H*(q*R)^2 at right
  have id : U=R*T+a*d^2  := expand_dyadic _ _ _ _ _ _ _
  have labs : 1≤|L| := Int.one_le_abs l0
  have uabs : 1≤|U| := Int.one_le_abs u0
  have coarse : E≤H*(q*R)^2 := by
    have := mul_le_mul_of_nonneg_left uabs ep.le
    linarith
  by_cases small : R≤14112*H
  · apply le_trans _ (le_max_right _ _)
    have rs := mul_self_le_mul_self r0.le small
    have scale := mul_le_mul_of_nonneg_left rs (show 0≤H*q^2 by positivity)
    nlinarith only [coarse,scale]
  · apply le_trans _ (le_max_left _ _)
    by_cases tz : T=0
    · have dn : d≠0 := by
        intro hd
        have eq : R*L=0 := by simpa [T,hd] using tz
        exact (mul_ne_zero r0.ne' l0) eq
      rcases nest with div|div
      · have s := cancel_size_dyadic (g:=q) (dvd_refl q) div tz dn stepBound l0
        change q≤168* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : q*R≤q*(168*H) := by linarith
        have := (mul_le_mul_iff_right₀ q0).mp bound
        omega
      · have s := cancel_size_dyadic (g:=R) div (dvd_refl R) tz dn stepBound l0
        change R≤168* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : R*R≤168*H*q := by linarith
        have scale := mul_le_mul_of_nonneg_left bound (show 0≤H*q^2 by positivity)
        nlinarith only [coarse,scale]
    · have t1 := Int.one_le_abs tz
      have rd : |a*d^2|≤7056*H := by
        rw [abs_mul,abs_pow]
        have sqBound : |d|^2 ≤ 7056 := by
          nlinarith only [mul_self_le_mul_self (abs_nonneg d) stepBound]
        calc
          _ ≤ H*7056 := mul_le_mul aH sqBound (by positivity) h0.le
          _ = _ := by ring
      have diff : R*T=U-(a*d^2) := by linarith
      have tri := abs_sub_le U 0 (a*d^2)
      simp only [sub_zero,zero_sub,abs_neg] at tri
      rw [←diff,abs_mul,abs_of_pos r0] at tri
      have f := mul_le_mul_of_nonneg_left t1 r0.le
      have ru : R≤2* |U| := by linarith
      have er := mul_le_mul_of_nonneg_left ru ep.le
      have endpoint : E≤2*H*q^2*R := by
        apply (mul_le_mul_iff_left₀ r0).mp
        nlinarith only [er,right]
      have rbound : R≤H*q := by
        have := mul_le_mul_of_nonneg_right labs r0.le
        linarith
      have scale := mul_le_mul_of_nonneg_left rbound (show 0≤H*q^2 by positivity)
      nlinarith only [scale,endpoint,show (0:ℤ)≤H^2*q^3 by positivity]

/-- The two-scale bound in a single-constant form, for direct use at a cut. -/
theorem joint_bound1 {a b c p q R d H E : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E)
    (nest : q∣R ∨ R∣q) (aH : |a|≤H) (stepBound : |d|≤84)
    (l0 : value a b c p q≠0) (u0 : value a b c (R*p+d) (q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (R*p+d) (q*R)|≤H*(q*R)^2) :
    E ≤ 199148544 * max (H^2*q^3) (H^3*q^2) := by
  apply (two_blocks q0 r0 h0 ep nest aH stepBound l0 u0 left right).trans
  apply max_le
  · calc
      168*H^2*q^3 ≤ 199148544*(H^2*q^3) := by
        nlinarith only [show 0≤H^2*q^3 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by decide)
  · calc
      199148544*H^3*q^2 = 199148544*(H^3*q^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by decide)

/-- If the first block already bounds the denominator q of the second, the three
blocks together cost only five powers of the height and six of the start scale. -/
theorem three_blocks {a b c p q R d H E S : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E) (sp : 0<S)
    (first : q≤H*S^2) (nest : q∣R ∨ R∣q) (aH : |a|≤H) (stepBound : |d|≤84)
    (l0 : value a b c p q≠0) (u0 : value a b c (R*p+d) (q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (R*p+d) (q*R)|≤H*(q*R)^2) :
    E≤199148544*H^5*S^6 := by
  have h := two_blocks q0 r0 h0 ep nest aH stepBound l0 u0 left right
  apply h.trans
  apply max_le
  · have bound := pow_le_pow_left₀ q0.le first 3
    have k := mul_le_mul_of_nonneg_left bound (show 0≤168*H^2 by positivity)
    nlinarith only [k,show 0≤H^5*S^6 by positivity]
  · have bound := pow_le_pow_left₀ q0.le first 2
    have k := mul_le_mul_of_nonneg_left bound (show 0≤199148544*H^3 by positivity)
    have up : S^4≤S^6 := pow_le_pow_right₀ (show 1≤S by omega) (by decide)
    have u := mul_le_mul_of_nonneg_left up (show 0≤199148544*H^5 by positivity)
    nlinarith only [k,u]

end NormalNumbers.SqrtTwoRoutes.PeriodicHeightNorm
