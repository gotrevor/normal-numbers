/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageHeightTransfer

/-!
# Coefficient `7` on the small-middle branch

Read `FourStageHeightTransfer.lean`.

* `projection`, `product_gap`: for huge `U`, `q = 4TS ∣ V = 192U` and `(4T + 1)K ≡ 2L mod q`;
  nonzero `K, L` give `3|KL| ≥ min(S, T)`.
* **`upper`**: `E ≤ 2048 H^7` on the `T ≤ 8H` branch under the adjacent norm hypotheses.

**Weight.**  Regime result: the `T ≤ 8H` half of `FourStageSeven.form_seven`; the other half is
`FourStageAsymmetric.upper`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageSmallMiddle
open JointHeightNorm FourStageUpper

/-- A quadratic form and its derivative obey a second congruence, modulo the
entire denominator q. The extra term V*L is the next Taylor increment. -/
theorem projection (a b c p q V : ℤ) :
    let L := value a b c p q
    let K := V*L+(2*a*p+b*q)
    p*K-2*L = p*V*L-q*(b*p+2*c*q) := by
  dsimp [value]; ring

private theorem abs_ge_dvd {d x : ℤ} (div : d∣x) (nz : x≠0) : d≤|x| := by
  apply Int.le_of_dvd (abs_pos.mpr nz)
  by_cases pos : 0≤x
  · rwa [abs_of_nonneg pos]
  · rw [abs_of_nonpos (by omega)]; exact dvd_neg.mpr div

/-- If the next scale is divisible by q, and p=4T+1, then the two nonzero Taylor
coefficients cannot both be small. The bound keeps the smaller of S and T. -/
theorem product_gap {S T L K : ℤ} (tp : 0<T) (ln : L≠0) (kn : K≠0)
    (div : 4*T*S ∣ (4*T+1)*K-2*L) : min S T ≤ 3*|K| * |L| := by
  obtain ⟨v,hv⟩ := div
  have l1 := Int.one_le_abs ln
  have k1 := Int.one_le_abs kn
  have bk := mul_le_mul_of_nonneg_left l1 (abs_nonneg K)
  have bl := mul_le_mul_of_nonneg_right k1 (abs_nonneg L)
  by_cases eq : K=2*L
  · have d : S∣K := ⟨v,by
      apply (mul_left_cancel₀ (by positivity : 4*T≠0))
      linear_combination hv-eq⟩
    have bs := abs_ge_dvd d kn
    linarith only [min_le_left S T,bs,bk,abs_nonneg K]
  · have d : 4*T∣K-2*L := ⟨S*v-K,by linear_combination hv⟩
    have bt := abs_ge_dvd d (sub_ne_zero.mpr eq)
    have tri := abs_sub K (2*L)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at tri
    nlinarith only [min_le_right S T,tp,bt,tri,bk,bl]

/-- Coefficient seven throughout T ≤ 8H. In the zero-increment case the gain
comes from T dividing 2a. In the nonzero case it comes from the product gap. -/
theorem upper {a b c H E S T U : ℤ} (s t u : ℕ)
    (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (hp : 1≤H) (ep : 0<E) (aH : |a|≤H) (sh : S≤H) (th : T≤8*H)
    (ln : value a b c (4*T+1) (4*T*S) ≠0)
    (fnz : value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠0)
    (middle : |value a b c (4*T+1) (4*T*S)| * U≤H*S*T)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤2048*H^7 := by
  have sp : 0<S := by rw [sd]; positivity
  have tp : 0<T := by rw [td]; positivity
  have up : 0<U := by rw [ud]; positivity
  have h0 : 0≤H := by omega
  let p := 4*T+1
  let q := 4*T*S
  let V := 192*U
  let L := value a b c p q
  let K := V*L+(2*a*p+b*q)
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  have qd : q=2^(2+t+s) := by dsimp [q]; rw [td,sd,pow_add,pow_add]; ring
  have proj : p*K-2*L=p*V*L-q*(b*p+2*c*q) := projection a b c p q V
  have fEq : F=a+V*K := by dsimp [F,K,L,V,p,q,value]; ring
  change |L| * U ≤ H*S*T at middle
  change E*|F| ≤ H*(S*T*U)^2 at last
  have f1 : 1≤|F| := Int.one_le_abs fnz
  have coarse : E≤H*(S*T*U)^2 := by linarith only [last,mul_le_mul_of_nonneg_left f1 ep.le]
  by_cases us : U≤H
  · calc
      E ≤ H*(S*T*U)^2 := coarse
      _ ≤ H*(H*(8*H)*H)^2 := by gcongr
      _ ≤ 2048*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  have tui : T∣V := by
    have d : T∣(2:ℤ)^(6+u) := by rw [td]; apply pow_dvd; rw [pow_add,←td,←ud]; norm_num; omega
    have e : (2:ℤ)^(6+u)*3=V := by dsimp [V]; rw [pow_add,←ud]; ring
    rw [←e]; exact dvd_mul_of_dvd_left d 3
  have projDiv {g : ℤ} (gq : g∣q) (gv : g∣V) : g ∣ p*K-2*L := by
    rw [proj]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right gv p) L)
      (dvd_mul_of_dvd_left gq _)
  have uv : U∣V := ⟨192,by dsimp [V]; ring⟩
  by_cases zero : K=0
  · have ea : F=a := by simp [fEq,zero]
    have an : a≠0 := ea ▸ fnz
    have two : T∣2*a := by
      obtain ⟨v,hv⟩ := tui
      refine ⟨-(v*L+8*a+4*b*S),?_⟩
      change V*L+(2*a*(4*T+1)+b*(4*T*S))=0 at zero
      linear_combination zero-L*hv
    have ta := abs_ge_dvd two (mul_ne_zero (by decide) an)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2),←ea] at ta
    have dd (g : ℤ) (gq : g∣q) (gv : g∣V) : g ≤ 2*|L| := by
      have d := projDiv gq gv
      rw [zero,mul_zero,zero_sub,dvd_neg] at d
      have z := abs_ge_dvd d (mul_ne_zero (by decide) ln)
      simpa using z
    have smallU : U≤q := by
      by_contra! big
      have qu : q∣U := by rw [qd,ud]; apply pow_dvd; rw [←qd,←ud]; omega
      have z := dd q (dvd_refl _) (qu.trans uv)
      dsimp [q] at z
      have hh : U≤H := by
        apply (mul_le_mul_iff_left₀ (mul_pos sp tp)).mp
        nlinarith only [middle,mul_le_mul_of_nonneg_right z up.le,
          mul_nonneg (mul_nonneg sp.le tp.le) up.le]
      omega
    have uq : U∣q := by rw [qd,ud]; apply pow_dvd; rwa [←qd,←ud]
    have bu := dd U uq uv
    have u2 : U^2≤2*H*S*T := by nlinarith only [middle,mul_le_mul_of_nonneg_right bu up.le]
    have cut : E≤4*H^2*S^3*T^2 := by
      apply (mul_le_mul_iff_left₀ tp).mp
      nlinarith only [mul_le_mul_of_nonneg_left ta ep.le,last,
        mul_le_mul_of_nonneg_left u2 (show 0≤H*S^2*T^2 by positivity)]
    calc
      E ≤ 4*H^2*S^3*T^2 := cut
      _ ≤ 4*H^2*H^3*(8*H)^2 := by gcongr
      _ ≤ 2048*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  have k1 := Int.one_le_abs zero
  have tri : |F-a| ≤ |F|+|a| := abs_sub _ _
  rw [show F-a=V*K by rw [fEq]; ring,abs_mul,abs_of_pos (show 0<V by dsimp [V]; positivity)] at tri
  dsimp [V] at tri
  have gain : U*|K| ≤ |F| := by
    nlinarith only [tri,aH,us,mul_le_mul_of_nonneg_left k1 up.le,up]
  have red : E*|K| ≤ H*S^2*T^2*U := by
    apply (mul_le_mul_iff_left₀ up).mp
    nlinarith only [last,mul_le_mul_of_nonneg_left gain ep.le]
  by_cases su : U≤q
  · have cut : E≤4*H*S^3*T^3 := by
      dsimp [q] at su
      nlinarith only [red,mul_le_mul_of_nonneg_left k1 ep.le,
        mul_le_mul_of_nonneg_left su (show 0≤H*S^2*T^2 by positivity)]
    calc
      E ≤ 4*H*S^3*T^3 := cut
      _ ≤ 4*H*H^3*(8*H)^3 := by gcongr
      _ = 2048*H^7 := by ring
  have qu : q∣U := by rw [qd,ud]; apply pow_dvd; rw [←qd,←ud]; omega
  have prod := product_gap tp ln zero (projDiv (dvd_refl q) (qu.trans uv))
  have joint : E*(min S T) ≤ 3*H^2*S^3*T^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left prod ep.le,
      mul_le_mul_of_nonneg_right red (abs_nonneg L),
      mul_le_mul_of_nonneg_left middle (show 0≤H*S^2*T^2 by positivity)]
  by_cases st : S≤T
  · rw [min_eq_left st] at joint
    have cheap : E≤3*H^2*S^2*T^3 := by
      apply (mul_le_mul_iff_left₀ sp).mp; nlinarith only [joint]
    calc
      E ≤ 3*H^2*S^2*T^3 := cheap
      _ ≤ 3*H^2*H^2*(8*H)^3 := by gcongr
      _ ≤ 2048*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  · rw [min_eq_right (by omega : T≤S)] at joint
    have cheap : E≤3*H^2*S^3*T^2 := by
      apply (mul_le_mul_iff_left₀ tp).mp; nlinarith only [joint]
    calc
      E ≤ 3*H^2*S^3*T^2 := cheap
      _ ≤ 3*H^2*H^3*(8*H)^2 := by gcongr
      _ ≤ 2048*H^7 := by nlinarith only [show 0≤H^7 by positivity]

end NormalNumbers.SqrtTwoRoutes.FourStageSmallMiddle
