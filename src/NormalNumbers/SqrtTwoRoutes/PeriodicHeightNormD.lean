/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicHeightNorm

/-!
# The joint bound for two nested dyadic approximants, for any connecting-integer bound

Read `PeriodicHeightNorm.lean` (the statement and proof at `|d| ≤ 84`).
The same proof with `|d| ≤ D` for any `D ≥ 1`, needed when the multiplier making the
blocks dyadic is larger than `21` (for `{43, 55, 67}` it is `122865`).

* `cancel_sizeD`: a vanishing bracket and `g ∣ q`, `g ∣ R` give `g ≤ 2D |value p q|`.
* **`two_blocksD`**: `E ≤ max (2D H² q³) ((2D²)² H³ q²)`.
* `two_blocksD_84`: at `D = 84` the constants are `168` and `199148544`.
* **`three_blocksD`**: with a first block `q ≤ H S²`, `E ≤ (2D²)² H⁵ S⁶`.

**Weight.**  Pure integer arithmetic; a generalization, not a new estimate.
-/

namespace NormalNumbers.SqrtTwoRoutes.PeriodicHeightNormD
open JointHeightNorm PeriodicHeightNorm

theorem cancel_sizeD {a b c p q R d g D : ℤ} (gq : g∣q) (gR : g∣R)
    (zero : R*value a b c p q + d*JointHeightNorm.deriv a b p q=0)
    (d0 : d≠0) (stepBound : |d|≤D) (l0 : value a b c p q≠0) :
    g≤2*D* |value a b c p q| := by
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

theorem two_blocksD {a b c p q R d H E D : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E) (D1 : 1≤D)
    (nest : q∣R ∨ R∣q) (aH : |a|≤H) (stepBound : |d|≤D)
    (l0 : value a b c p q≠0) (u0 : value a b c (R*p+d) (q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (R*p+d) (q*R)|≤H*(q*R)^2) :
    E≤ max (2*D*H^2*q^3) ((2*D^2)^2*H^3*q^2) := by
  let L := value a b c p q
  let Dv := JointHeightNorm.deriv a b p q
  let T := R*L+d*Dv
  let U := value a b c (R*p+d) (q*R)
  change |L| *R≤H*q at left
  change E* |U|≤H*(q*R)^2 at right
  have id : U=R*T+a*d^2  := expand_dyadic _ _ _ _ _ _ _
  have labs : 1≤|L| := Int.one_le_abs l0
  have uabs : 1≤|U| := Int.one_le_abs u0
  have coarse : E≤H*(q*R)^2 := by
    have := mul_le_mul_of_nonneg_left uabs ep.le
    linarith
  have Dp : 0 < D := by omega
  by_cases small : R≤2*D^2*H
  · apply le_trans _ (le_max_right _ _)
    have rs := mul_self_le_mul_self r0.le small
    have scale := mul_le_mul_of_nonneg_left rs (show 0≤H*q^2 by positivity)
    nlinarith only [coarse,scale]
  · apply le_trans _ (le_max_left _ _)
    push Not at small
    by_cases tz : T=0
    · have dn : d≠0 := by
        intro hd
        have eq : R*L=0 := by simpa [T,hd] using tz
        exact (mul_ne_zero r0.ne' l0) eq
      rcases nest with div|div
      · have s := cancel_sizeD (g:=q) (dvd_refl q) div tz dn stepBound l0
        change q≤2*D* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : q*R≤q*(2*D*H) := by nlinarith
        have rb := (mul_le_mul_iff_right₀ q0).mp bound
        have : 2*D*H ≤ 2*D^2*H := by nlinarith
        omega
      · have s := cancel_sizeD (g:=R) div (dvd_refl R) tz dn stepBound l0
        change R≤2*D* |L| at s
        have f := mul_le_mul_of_nonneg_right s r0.le
        have bound : R*R≤2*D*H*q := by nlinarith
        have scale := mul_le_mul_of_nonneg_left bound (show 0≤H*q^2 by positivity)
        nlinarith only [coarse,scale,show (0:ℤ)≤D*H^2*q^3 by positivity]
    · have t1 := Int.one_le_abs tz
      have rd : |a*d^2|≤D^2*H := by
        rw [abs_mul,abs_pow]
        have sqBound : |d|^2 ≤ D^2 := pow_le_pow_left₀ (abs_nonneg d) stepBound 2
        calc
          _ ≤ H*D^2 := mul_le_mul aH sqBound (by positivity) h0.le
          _ = _ := by ring
      have diff : R*T=U-(a*d^2) := by linarith
      have tri := abs_sub_le U 0 (a*d^2)
      simp only [sub_zero,zero_sub,abs_neg] at tri
      rw [←diff,abs_mul,abs_of_pos r0] at tri
      have f := mul_le_mul_of_nonneg_left t1 r0.le
      have ru : R≤2* |U| := by nlinarith
      have er := mul_le_mul_of_nonneg_left ru ep.le
      have endpoint : E≤2*H*q^2*R := by
        apply (mul_le_mul_iff_left₀ r0).mp
        nlinarith only [er,right]
      have rbound : R≤H*q := by
        have := mul_le_mul_of_nonneg_right labs r0.le
        linarith
      have scale := mul_le_mul_of_nonneg_left rbound (show 0≤H*q^2 by positivity)
      nlinarith only [scale,endpoint,show (0:ℤ)≤H^2*q^3 by positivity,
        show (0:ℤ)≤(D-1)*H^2*q^3 by
          have : (0:ℤ) ≤ D-1 := by omega
          positivity]

/-- At `D = 84` the constants are those of `PeriodicHeightNorm.two_blocks`. -/
theorem two_blocksD_84 : (2*84 : ℤ) = 168 ∧ ((2*84^2)^2 : ℤ) = 199148544 := by norm_num

theorem three_blocksD {a b c p q R d H E S D : ℤ}
    (q0 : 0<q) (r0 : 0<R) (h0 : 0<H) (ep : 0<E) (sp : 0<S) (D1 : 1≤D)
    (first : q≤H*S^2) (nest : q∣R ∨ R∣q) (aH : |a|≤H) (stepBound : |d|≤D)
    (l0 : value a b c p q≠0) (u0 : value a b c (R*p+d) (q*R)≠0)
    (left : |value a b c p q| *R≤H*q)
    (right : E* |value a b c (R*p+d) (q*R)|≤H*(q*R)^2) :
    E≤(2*D^2)^2*H^5*S^6 := by
  have h := two_blocksD q0 r0 h0 ep D1 nest aH stepBound l0 u0 left right
  apply h.trans
  have DD : 2*D ≤ (2*D^2)^2 := by
    have d4 : D^1 ≤ D^4 := pow_le_pow_right₀ D1 (by norm_num)
    nlinarith only [d4, D1]
  apply max_le
  · have bound := pow_le_pow_left₀ q0.le first 3
    have k := mul_le_mul_of_nonneg_left bound (show 0≤2*D*H^2 by positivity)
    have k2 : 2*D*H^5*S^6 ≤ (2*D^2)^2*H^5*S^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right DD (by positivity)) (by positivity)
    nlinarith only [k,k2,show 0≤H^5*S^6 by positivity]
  · have bound := pow_le_pow_left₀ q0.le first 2
    have k := mul_le_mul_of_nonneg_left bound (show 0≤(2*D^2)^2*H^3 by positivity)
    have up : S^4≤S^6 := pow_le_pow_right₀ (show 1≤S by omega) (by decide)
    have u := mul_le_mul_of_nonneg_left up (show 0≤(2*D^2)^2*H^5 by positivity)
    nlinarith only [k,u]

end NormalNumbers.SqrtTwoRoutes.PeriodicHeightNormD
