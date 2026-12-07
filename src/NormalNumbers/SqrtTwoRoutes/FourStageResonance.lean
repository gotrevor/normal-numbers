/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageUpper

/-!
# Exponent `5` when the two later gaps are large

Read `FourStageUpper.lean`.

* `gap`: no dyadic ratio `T/U` lies in `(64, 128)`, so the cancelling coefficient `96` is separated.
* `lock`, `amplified`: divisibility pins the derivative numerator when `T, U` are both large.
* **`upper`**: exponent `5` when both later gap scales exceed eight times the inflated height.

**Weight.**  A regime result: coefficient `5` on the two-large-gap region only.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageResonance
open JointHeightNorm FourStageUpper

/-- There is no dyadic ratio T/U between 64 and 128. In particular the
coefficient 96 required for cancellation is separated from both endpoints. -/
theorem gap (t u : ℕ) (T U : ℤ) (ht : T=2^t) (hu : U=2^u) :
    96*U ≤ |2*(192*U)+2-4*T| := by
  have up : 1≤U := by rw [hu]; exact one_le_pow₀ (by decide)
  by_cases small : t≤6+u
  · have x := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) small
    rw [pow_add,←hu,←ht] at x
    norm_num at x
    exact le_trans (by omega) (le_abs_self _)
  · have x := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 7+u≤t by omega)
    rw [pow_add,←hu,←ht] at x
    norm_num at x
    exact le_trans (by omega) (neg_le_abs _)

/-- D is 4T times the value at 1/S plus the first derivative numerator.
The congruence is strengthened to exact equality when both later scales are large. -/
theorem lock {a b c H S T U : ℤ} (sp : 0<S) (hp : 1≤H)
    (largeT : 8*H≤T) (largeU : 8*H≤U) (st : S∣4*T) (aH : |a|≤H)
    (first : |value a b c 1 S| * T ≤ H*S)
    (middle : |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T) :
    4*T*value a b c 1 S + (2*a+b*S) = 2*value a b c 1 S := by
  let A := value a b c 1 S
  let D := 4*T*A+(2*a+b*S)
  let L := value a b c (4*T+1) (4*T*S)
  have tp : 0<T := by omega
  have h0 : 0<H := by omega
  have ld : L=4*T*D+a := by dsimp [L,D,A,value]; ring
  change |A| * T ≤ H*S at first
  change |L| * U ≤ H*S*T at middle
  have ab : 8*|A| ≤ S := by
    apply (mul_le_mul_iff_left₀ h0).mp
    nlinarith only [first,mul_le_mul_of_nonneg_left largeT (abs_nonneg A)]
  have lb : 8*|L| ≤ S*T := by
    apply (mul_le_mul_iff_left₀ h0).mp
    nlinarith only [middle,mul_le_mul_of_nonneg_left largeU (abs_nonneg L)]
  have tri : |L-a| ≤ |L|+|a| := abs_sub _ _
  rw [ld,add_sub_cancel_right,abs_mul,abs_of_pos (show 0<4*T by omega),←ld] at tri
  have db : 2*|D|≤S := by
    apply (mul_le_mul_iff_left₀ tp).mp
    nlinarith only [tri,lb,aH,largeT,tp,mul_le_mul_of_nonneg_right (show 1≤S by omega) tp.le]
  obtain ⟨v,hv⟩ := st
  have mult : D-2*A=S*(v*A-b-2*c*S) := by
    dsimp [D,A,value]; linear_combination (a*1^2+b*1*S+c*S^2)*hv
  have bound := abs_sub D (2*A)
  rw [abs_mul (2:ℤ) A,abs_of_pos (by decide : (0:ℤ)<2)] at bound
  have small : |D-2*A|<S := by omega
  have forced : v*A-b-2*c*S=0 := by
    by_contra hn
    rw [mult,abs_mul,abs_of_pos sp] at small
    have h := mul_le_mul_of_nonneg_left (Int.one_le_abs hn) sp.le
    linarith
  change D=2*A
  rw [forced,mul_zero] at mult
  omega

/-- For the locked derivative, the last homogeneous value is amplified by two
powers of the third scale. This is uniform over all relative positions of T and U. -/
theorem amplified {a b c S T U : ℤ} (t u : ℕ) (td : T=2^t) (ud : U=2^u)
    (aT : |a|≤T) (nonzero : value a b c 1 S ≠ 0)
    (eq : 4*T*value a b c 1 S + (2*a+b*S) = 2*value a b c 1 S) :
    T*U^2 ≤ |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| := by
  let A := value a b c 1 S
  let V := 192*U
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  let J := 2*V+2-4*T
  have up : 1≤U := by rw [ud]; exact one_le_pow₀ (by decide)
  have tp : 0<T := by rw [td]; positivity
  have vp : 0<V := by dsimp [V]; omega
  have gm : 96*U ≤ |J| := gap t u T U td ud
  have id : F = a + V*(a*(V+2)+4*T*A*J) := by
    dsimp [F,V,J,A,value] at *
    linear_combination 4*T*(192*U)*(192*U+1)*eq
  have normA : 1≤|A| := Int.one_le_abs nonzero
  let B := a*(V+2)+4*T*A*J
  have tri : |B-a*(V+2)| ≤ |B|+|a*(V+2)| := abs_sub _ _
  rw [show B-a*(V+2)=4*T*A*J by dsimp [B]; ring,abs_mul (4*T*A),
    abs_mul (4*T),abs_of_pos (show 0<4*T by omega),abs_mul a,
    abs_of_pos (show 0<V+2 by omega)] at tri
  have pq := mul_le_mul normA gm (by omega : 0≤96*U) (abs_nonneg A)
  have bs : T*U≤|B| := by
    dsimp [V] at tri
    nlinarith only [tri,mul_le_mul_of_nonneg_left pq (show 0≤4*T by omega),
      mul_le_mul_of_nonneg_right aT (show 0≤192*U+2 by omega),
      mul_le_mul_of_nonneg_left up tp.le,tp]
  have tr : |F-a| ≤ |F|+|a| := abs_sub _ _
  change F=a+V*B at id
  rw [id,show a+V*B-a=V*B by ring,abs_mul,abs_of_pos vp,←id] at tr
  change T*U^2≤|F|
  have uu : 1≤U^2 := one_le_pow₀ up
  have big := mul_le_mul_of_nonneg_left bs vp.le
  dsimp [V] at big tr
  nlinarith only [tr,big,aT,tp,mul_le_mul_of_nonneg_left uu tp.le]

/-- In the region with both late scales at least eight times the inflated
height, the coefficient drops from nine to five. -/
theorem upper {a b c H E S T U : ℤ} (s t u : ℕ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (hp : 1≤H) (ep : 0<E) (aH : |a|≤H) (sh : S≤H) (th : T≤H*S)
    (largeT : 8*H≤T) (largeU : 8*H≤U) (nz : value a b c 1 S≠0)
    (first : |value a b c 1 S| * T≤H*S)
    (middle : |value a b c (4*T+1) (4*T*S)| * U≤H*S*T)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤H^5 := by
  have sp : 0<S := by rw [sd]; positivity
  have tp : 0<T := by omega
  have up : 0<U := by omega
  have st : S∣4*T := by
    have dd : S∣T := by rw [sd,td]; apply pow_dvd; rw [←sd,←td]; omega
    exact dvd_mul_of_dvd_right dd 4
  have eq := lock sp hp largeT largeU st aH first middle
  have gain := amplified t u td ud (aH.trans (by omega)) nz eq
  have bd : E ≤ H*S^2*T := by
    apply (mul_le_mul_iff_left₀ (show 0<T*U^2 by positivity)).mp
    nlinarith only [last,mul_le_mul_of_nonneg_left gain ep.le]
  have t2 : T≤H^2 := th.trans (by nlinarith only [mul_le_mul_of_nonneg_left sh (by omega : 0≤H)])
  calc
    E≤H*S^2*T := bd
    _ ≤ H*H^2*H^2 := by gcongr
    _ = H^5 := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageResonance
