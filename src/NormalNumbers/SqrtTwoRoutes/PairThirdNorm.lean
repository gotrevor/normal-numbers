/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Third norm congruence: the integer core of the `7N/3` pair window

`J = (K² + 36 j² D)/H` and `R = 2Q/H` satisfy `J − 18DK = 9H(2j²R² − 9D²)`
(`quotient_identity`).  The bracket never vanishes, since `√2` is irrational, so
`H ∣ K³ + 2j²J` (`third_divisibility`) and `V³ < 2^31 Q^7` (`end_scale_cube`).
-/

namespace NormalNumbers.SqrtTwoRoutes.PairThirdNorm

theorem quotient_identity (Q H A D j K J R : ℤ) (hH : 0<H)
    (hd : D=2*Q^2-A^2) (hk : K=9*H*D-6*A*j)
    (hJ : H*J=K^2+36*j^2*D) (hr : H*R=2*Q) :
    J-18*D*K=9*H*(2*j^2*R^2-9*D^2) := by
  apply mul_left_cancel₀ hH.ne'
  linear_combination hJ + (K - 9*H*D - 6*A*j)*hk + 36*j^2*hd - 18*j^2*(H*R+2*Q)*hr

private theorem norm_ne (j R D : ℤ) (hd : 0<D) : 2*j^2*R^2-9*D^2 ≠ 0 := by
  intro he
  have hne : j*R ≠ 0 := by
    intro hz
    have he' : 2*(j*R)^2=9*D^2 := by nlinarith only [he]
    rw [hz] at he'
    nlinarith [sq_pos_of_pos hd]
  have hi := irrational_sqrt_two.mul_intCast hne
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hr : (2:ℝ)*(j:ℝ)^2*(R:ℝ)^2-9*(D:ℝ)^2=0 := by exact_mod_cast he
  have hp : (Real.sqrt 2*(j*R:ℤ) - (3*D:ℤ))*(Real.sqrt 2*(j*R:ℤ) - (-3*D:ℤ)) = 0 := by
    push_cast
    nlinarith only [hr,congrArg (fun x : ℝ => x*(j:ℝ)^2*(R:ℝ)^2) hs]
  rcases mul_eq_zero.mp hp with h|h
  · exact hi.ne_int _ (sub_eq_zero.mp h)
  · exact hi.ne_int _ (sub_eq_zero.mp h)

theorem third_divisibility (H D j K J W : ℤ)
    (hJ : H*J=K^2+36*j^2*D) (hw : J-18*D*K=9*H*W) :
    H ∣ K^3+2*j^2*J := by
  refine ⟨J*K+18*j^2*W, ?_⟩
  linear_combination -K*hJ + 2*j^2*hw

theorem end_scale_cube (Q H A D j K J R V : ℤ)
    (hq : 0<Q) (hh : 0<H) (hd : 0<D) (hk : 0<K) (hj : 0<J) (hv : 0<V)
    (dEq : D=2*Q^2-A^2) (kEq : K=9*H*D-6*A*j)
    (jEq : H*J=K^2+36*j^2*D) (rEq : H*R=2*Q)
    (jSmall : j^2≤4) (dSmall : H*D<3*Q) (vSmall : K*V<45*Q^2*H) :
    V^3 < 2^31*Q^7 := by
  let W := 2*j^2*R^2-9*D^2
  have wne : W≠0 := norm_ne j R D hd
  have wEq : J-18*D*K=9*H*W := quotient_identity _ _ _ _ _ _ _ _ hh dEq kEq jEq rEq
  have hDiv := third_divisibility H D j K J W jEq wEq
  have hLe := Int.le_of_dvd (show 0<K^3+2*j^2*J by positivity) hDiv
  have h1 : H≤K^3+8*J := by nlinarith only [hLe,mul_le_mul_of_nonneg_right jSmall hj.le]
  have h2 : H*J≤K^2+144*D := by nlinarith only [jEq,mul_le_mul_of_nonneg_right jSmall hd.le]
  have h3 : H≤K^2+144*D := le_trans (by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤J by omega) hh.le]) h2
  have hq1 : (1:ℤ)≤Q := by omega
  have hk1 : (1:ℤ)≤K^3 := by have := pow_pos hk 3; omega
  have hmain : H^3≤13824*Q*K^3 := by
    by_cases hBig : H≤16*J
    · have hs : H^2≤16*K^2+2304*D := by nlinarith only [mul_le_mul_of_nonneg_left hBig hh.le,h2]
      by_cases small : H^2≤32*K^2
      · have hSix : H≤6*K := by
          by_contra! h
          nlinarith only [small, mul_pos (sub_pos.mpr h) (show 0<H+6*K by positivity),sq_pos_of_pos hk]
        have hc := pow_le_pow_left₀ hh.le hSix 3
        nlinarith only [hc, mul_le_mul_of_nonneg_right hq1 (pow_pos hk 3).le, hk1]
      · nlinarith only [mul_le_mul_of_nonneg_left (show H^2≤4608*D by omega) hh.le,dSmall,
          mul_le_mul_of_nonneg_left hk1 hq.le]
    · have hkc : H<2*K^3 := by omega
      have hdk : H≤18*D*K := by
        rcases lt_or_gt_of_ne wne with hw | hw
        · have := mul_le_mul_of_nonneg_left (show W≤-1 by omega) hh.le
          nlinarith only [wEq,this,hj,hh]
        · have := mul_le_mul_of_nonneg_left (show 1≤W by omega) hh.le
          nlinarith only [wEq,this, mul_pos hd hk,show J<H by omega]
      by_cases hSplit : K^2≤144*D
      · have hs : H^2<864*Q := by
          nlinarith only [mul_le_mul_of_nonneg_left (show H≤288*D by omega) hh.le,dSmall]
        have hc := mul_lt_mul_of_pos_right hs hh
        nlinarith only [hc, mul_lt_mul_of_pos_left hkc hq, mul_pos hq (pow_pos hk 3)]
      · have hs : H^2<54*Q*K := by
          nlinarith only [mul_le_mul_of_nonneg_left hdk hh.le, mul_lt_mul_of_pos_right dSmall hk]
        have hc := mul_lt_mul_of_pos_right hs hh
        have ht := mul_le_mul_of_nonneg_left (show H≤2*K^2 by omega) (show 0≤Q*K by positivity)
        nlinarith only [hc,ht,mul_pos hq (pow_pos hk 3)]
  have hc := pow_lt_pow_left₀ vSmall (mul_nonneg hk.le hv.le) (by decide : (3:ℕ)≠0)
  have hres := mul_le_mul_of_nonneg_left hmain (show (0:ℤ)≤45^3*Q^6 by positivity)
  apply lt_of_mul_lt_mul_left (a := K^3) <;> first | positivity |
    nlinarith only [hc,hres,mul_pos (pow_pos hq 7) (pow_pos hk 3)]

#print axioms end_scale_cube
end NormalNumbers.SqrtTwoRoutes.PairThirdNorm
