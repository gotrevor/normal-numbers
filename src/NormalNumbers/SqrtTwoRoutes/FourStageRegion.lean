/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadraticCoefficientRounding

/-!
# Two-sided proximity to the four-stage splice on an independent-scale region

Read `QuadraticCoefficientRounding.lean` and `ResultantIsolation.lean`.  A corollary of
`QuadraticCoefficientRounding.two_rounds`.

The target is the fixed BFS splice `y = (1 + 1/(4T) + 1/(768TU))/S` of
`FourStageCompatibility.splice_formula`, normalized by `124`.

* `strip`: for `2 ≤ S ≤ T`, a positive integer `D` with `V = D S²/(4T)` integral, `|a|, |b| ≤ K S`
  and `64 D K S < T`, no point `(1 + (1/4 + B/T)/T)/S` with `|B| ≤ 1/32` is a root of the integer
  quadratic.  The omitted strip straddles the two-term splice and has width `1/(16ST²)`.
* **`distance`**: hence, for `U ≥ T ≥ S ≥ 2` and `T > 64 D H` (leading and linear coefficients
  `≤ H`), every real root `z` has `|z − y| > 1/(64 S T²)`, independently of `U`.
* **`matching_root`** (positive control): for integer `T`, the irrational root of
  `V z² − D S z + D` lies within `1/(S T²)` of `y`, at height `≤ D S`.  So for `D S ≤ H < T/(64D)`
  the best error is determined to a factor `64`.

**Weight.**  Real-number proximity on a region of independent scales, sharp to a factor `64`.  At
the stress shape `S = L⁴`, `T = L⁶`, `U = L⁷` (even `L`, so `D = 1`; `H = S` admissible for
`L > 8`) the agreement exponent is exactly `4` up to additive constants, improving the earlier
`4.25` (`QuadraticCoefficientRounding.stress_distance`).  The matching root agrees with two terms
of the splice and misses the third by the predicted amount, so it is not a fourth Catalan-matched
cycle.  This is not an exact first hit and not a global `β`; the menu's upper coefficient is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageRegion
open QuadraticCoefficientRounding

/-- S and T are independent scales. D clears the denominator of S²/(4T).
The omitted strip straddles the two-term splice and has width 1/(16ST²). -/
theorem strip {S D V a b c : ℤ} {T K B : ℝ} (hs : (2:ℝ)≤S) (st : (S:ℝ)≤T)
    (hd : 1≤D) (hk : 0≤K) (large : 64*(D:ℝ)*K*S<T)
    (den : (D:ℝ)*((S:ℝ)^2/(4*T))=V) (bb : |B|≤1/32)
    (ha : |(a:ℝ)|≤K*S) (hb : |(b:ℝ)|≤K*S) (an : a≠0) :
    let z := (1+(1/4+B/T)/T)/(S:ℝ)
    (a:ℝ)*z^2+b*z+c≠0 := by
  intro z root
  let A := 1/4+B/T
  let w := 1+A/T
  let l := (S:ℝ)/T
  let v0 := (S:ℝ)^2/(4*T)
  let v := (S:ℝ)^2*A/(T*w^2)
  have sp : (0:ℝ)<S := by linarith
  have tp : 0<T := by linarith
  have dr : (1:ℝ)≤D := by exact_mod_cast hd
  have lp : 0<l := by dsimp [l]; positivity
  have l1 : l≤1 := (div_le_iff₀ tp).mpr (by linarith)
  have Bl := (abs_le.mp bb).1
  have Bu := (abs_le.mp bb).2
  have alo : 1/5≤A := by
    dsimp [A]; have h : -(1/32)≤B/T := (le_div_iff₀ tp).mpr (by linarith)
    linarith
  have ahi : A≤1/2 := by
    dsimp [A]; have h : B/T≤1/32 := (div_le_iff₀ tp).mpr (by linarith)
    linarith
  have ap : 0<A := by linarith
  have wlo : 1≤w := by dsimp [w]; linarith only [div_nonneg ap.le tp.le]
  have whi : w≤2 := by
    have h : A/T≤1 := (div_le_iff₀ tp).mpr (by linarith)
    dsimp [w]; linarith
  have wp : 0<w := by linarith
  have ze : z=w/S := rfl
  have zp : 0<z := by rw [ze]; positivity
  have zs : z*(S:ℝ)=w := by rw [ze]; field_simp
  have z1 : z≤1 := by rw [ze]; apply (div_le_iff₀ sp).mpr; linarith
  have vzid : v*z*w=l*A := by dsimp [v,l]; rw [ze]; field_simp
  have vlo : l/10≤v*z := by
    by_contra! bad
    have p := mul_lt_mul_of_pos_right bad wp
    nlinarith only [p,vzid,mul_le_mul_of_nonneg_left whi lp.le,
      mul_le_mul_of_nonneg_left alo lp.le]
  have vp : 0≤v*z := by linarith
  have vhi : v*z≤l := by
    nlinarith only [vzid,lp,mul_le_mul_of_nonneg_left wlo vp,
      mul_le_mul_of_nonneg_left ahi lp.le]
  have diff : (v0-v)*w^2=l^2*(A*(w+1)/4-B) := by
    dsimp [v0,v,l]; field_simp
    dsimp [w,A]; field_simp; ring
  have inside : 0<A*(w+1)/4-B := by nlinarith only [alo,Bu,mul_le_mul_of_nonneg_left wlo ap.le]
  have inside1 : A*(w+1)/4-B≤1 := by nlinarith only [ahi,Bl,mul_le_mul_of_nonneg_left whi ap.le]
  have positive : 0<v0-v := by
    apply pos_of_mul_pos_left (b:=w^2) _ (sq_nonneg _)
    rw [diff]; positivity
  have db : |v-v0|≤l^2 := by
    rw [abs_sub_comm,abs_of_pos positive]
    have w2 : 1≤w^2 := by nlinarith only [wlo,sq_nonneg (w-1)]
    nlinarith only [diff,mul_le_mul_of_nonneg_left w2 positive.le,
      mul_le_mul_of_nonneg_left inside1 (sq_nonneg l)]
  have tail : (S:ℝ)*z-1=v*z^2 := by
    rw [ze]; dsimp [v]; field_simp; dsimp [w]; field_simp; ring
  obtain ⟨cb,dbb⟩ := small_coefficients root tail zp.ne' ha hb
  have hprod : K*(S:ℝ)* |z|≤2*K := by
    rw [abs_of_pos zp]; nlinarith only [mul_le_mul_of_nonneg_left whi hk,
      show K*(z*(S:ℝ))=K*w by rw [zs]]
  have smallc : |(c:ℝ)|≤4*K := by
    have h := mul_le_mul hprod (show 1+ |z|≤2 by rw [abs_of_pos zp]; linarith) (by positivity)
      (by positivity)
    linarith only [cb,h]
  have smalld : |((b+c*S:ℤ):ℝ)|≤6*K := by
    rw [abs_of_nonneg vp] at dbb
    linarith only [dbb,hprod,mul_le_mul smallc (vhi.trans l1) vp (by positivity)]
  have kt : 64*(D:ℝ)*K*l<1 := by dsimp [l]; field_simp; linarith only [large]
  have kt' : 64*K*l<1 := by
    nlinarith only [kt,mul_le_mul_of_nonneg_right dr (mul_nonneg hk lp.le)]
  have f := two_rounds (a:=a) (b:=b) (c:=c) (S:=S) (D:=D) (V:=V) (v0:=v0)
    an zp.ne' (by omega) den root tail
  have prod := mul_le_mul smallc db (abs_nonneg _) (by positivity)
  have lsmall : 4*K*l^2≤4*K*l := by
    nlinarith only [mul_le_mul_of_nonneg_left l1 (mul_nonneg hk lp.le)]
  have eq : v=v0 := by
    apply f
    · rw [abs_of_pos (by linarith : (0:ℝ)<D),abs_of_nonneg vp]
      have d := mul_le_mul smalld vhi vp (by positivity)
      have sum : |((b+c*S:ℤ):ℝ)| *(v*z)+ |(c:ℝ)| * |v-v0|≤10*K*l := by linarith only [prod,d,lsmall]
      nlinarith only [mul_le_mul_of_nonneg_left sum (show (0:ℝ)≤D by linarith),kt,
        mul_nonneg (show 0≤(D:ℝ) by linarith) (mul_nonneg hk lp.le)]
    · rw [abs_of_nonneg vp]
      nlinarith only [prod,vlo,mul_lt_mul_of_pos_right kt' lp, mul_nonneg hk (sq_nonneg l)]
  linarith only [eq,positive]

/-- On the independent scales U ≥ T, the four-stage target is separated
from every admissible quadratic root by more than 1/(64 S T²). -/
theorem distance {S D V a b c : ℤ} {T U K z : ℝ} (hs : (2:ℝ)≤S) (st : (S:ℝ)≤T)
    (tu : T≤U) (hd : 1≤D) (hk : 0≤K) (large : 64*(D:ℝ)*K*S<T)
    (den : (D:ℝ)*((S:ℝ)^2/(4*T))=V) (ha : |(a:ℝ)|≤K*S) (hb : |(b:ℝ)|≤K*S)
    (an : a≠0) (root : (a:ℝ)*z^2+b*z+c=0) :
    let y := (1+1/(4*T)+1/(768*T*U))/(S:ℝ)
    1/(64*(S:ℝ)*T^2)< |z-y| := by
  intro y
  by_contra! near
  have sp : (0:ℝ)<S := by linarith
  have tp : 0<T := by linarith
  have up : 0<U := by linarith
  let B := (z-y)*(S:ℝ)*T^2+T/(768*U)
  have h := mul_le_mul_of_nonneg_right near (show 0≤(S:ℝ)*T^2 by positivity)
  have cancel : 1/(64*(S:ℝ)*T^2)*((S:ℝ)*T^2)=1/64 := by field_simp
  have br : |(z-y)*(S:ℝ)*T^2|≤1/64 := by
    rw [abs_mul,abs_mul,abs_of_pos sp,abs_of_nonneg (sq_nonneg T)]
    linarith only [h,cancel]
  have bt : T/(768*U)≤1/768 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have bb : |B|≤1/32 := by
    dsimp [B]; have hp : 0≤T/(768*U) := by positivity
    have g := abs_add_le ((z-y)*(S:ℝ)*T^2) (T/(768*U)); rw [abs_of_nonneg hp] at g
    linarith only [g,br,bt]
  have ident : z=(1+(1/4+B/T)/T)/(S:ℝ) := by dsimp [B,y]; field_simp; ring
  exact strip hs st hd hk large den bb ha hb an (ident ▸ root)

/-- The primitive comparison equation has an irrational root at the same
distance scale. Its displayed integer coefficients are bounded by DS. -/
theorem matching_root {S D V : ℤ} {T : ℕ} {U : ℝ} (hs : (2:ℝ)≤S) (st : (S:ℝ)≤T)
    (tu : (T:ℝ)≤U) (hd : 1≤D) (den : (D:ℝ)*((S:ℝ)^2/(4*T))=V) :
    let y := (1+1/(4*(T:ℝ))+1/(768*(T:ℝ)*U))/(S:ℝ)
    ∃ z : ℝ, Irrational z ∧ V≠0 ∧ |(V:ℝ)|≤D*S ∧
      (V:ℝ)*z^2-(D:ℝ)*S*z+D=0 ∧ |z-y|≤1/((S:ℝ)*(T:ℝ)^2) := by
  intro y
  have sp : (0:ℝ)<S := by linarith
  have tp : (0:ℝ)<T := by linarith
  have up : 0<U := by linarith
  have dp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have tn : 2≤T := by exact_mod_cast (show (2:ℝ)≤T by linarith)
  let f : ℕ := T^2-T
  have fn : f+T=T^2 := by
    have lt : T≤T^2 := by
      simpa [pow_two] using Nat.mul_le_mul_left T (show 1≤T by omega)
    dsimp [f]; omega
  have fr : (f:ℝ)=(T:ℝ)^2-T := by
    have h : (f:ℝ)+T=(T:ℝ)^2 := by exact_mod_cast fn
    linarith
  have sf := Real.sq_sqrt (show (0:ℝ)≤f by positivity)
  have sn := Real.sqrt_nonneg (f:ℝ)
  have ns : ¬IsSquare f := by
    rintro ⟨j,hj⟩
    have jl : j<T := by
      by_contra! bad
      nlinarith only [Nat.mul_self_le_mul_self bad,fn,hj,tn]
    obtain ⟨d,dd⟩ := Nat.exists_eq_add_of_le (show j+1≤T by omega)
    rw [dd] at fn tn
    nlinarith only [fn,hj,tn,show 0≤j*d by omega,show 0≤d^2 by omega]
  let w : ℝ := 2*((T:ℝ)-Real.sqrt (f:ℝ))
  have wl : 1≤w := by
    dsimp [w]; by_contra! fail
    have test := mul_self_lt_mul_self (show 0≤(T:ℝ)-1/2 by linarith)
      (show (T:ℝ)-1/2<Real.sqrt (f:ℝ) by linarith)
    nlinarith only [test,sf,fr]
  have wh : w≤2 := by
    dsimp [w]; by_contra! fail
    have test := mul_self_lt_mul_self sn (show Real.sqrt (f:ℝ)<(T:ℝ)-1 by linarith)
    nlinarith only [test,sf,fr,st,hs]
  have eq : w^2=4*(T:ℝ)*(w-1) := by dsimp [w]; nlinarith only [sf,fr]
  let z := w/(S:ℝ)
  have iz : Irrational z := by
    rintro ⟨r,hr⟩
    apply irrational_sqrt_natCast_iff.mpr ns
    refine ⟨(T:ℚ)-(S:ℚ)*r/2,?_⟩
    push_cast
    change (r:ℝ)=w/(S:ℝ) at hr
    have h := (eq_div_iff sp.ne').mp hr
    dsimp [w] at h; linarith only [h]
  have vd : 0<(V:ℝ) := by rw [←den]; positivity
  have sz : |(V:ℝ)|≤(D:ℝ)*S := by
    rw [abs_of_pos vd,←den]
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left st sp.le,sq_nonneg (S:ℝ)]
  refine ⟨z,iz,by exact_mod_cast vd.ne',sz,?_,?_⟩
  · have drop : w^2/(4*T)=w-1 := (div_eq_iff (by positivity)).mpr (by linarith only [eq])
    calc
      _ = (D:ℝ)*(w^2/(4*T)-w+1) := by rw [←den]; dsimp only [z]; field_simp
      _ = 0 := by rw [drop]; ring
  · let B := w^2*(w+1)/16
    have pos : 0≤B := by dsimp [B]; positivity [show 0≤w+1 by linarith]
    have bound : B≤1 := by
      have w2 : w^2≤4 := by nlinarith only [mul_self_le_mul_self (show 0≤w by linarith) wh]
      have b := mul_le_mul w2 (show w+1≤3 by linarith) (show 0≤w+1 by linarith) (by norm_num)
      dsimp [B]; linarith only [b]
    have identity : w=1+1/(4*(T:ℝ))+B/(T:ℝ)^2 := by
      calc
        w = (16*(T:ℝ)^2+4*T+16*B)/(16*(T:ℝ)^2) := by
          apply (eq_div_iff (by positivity)).mpr
          dsimp only [B]; linear_combination (-4*(T:ℝ)-(w+1))*eq
        _ = _ := by field_simp; ring
    have gap : z-y=(B-(T:ℝ)/(768*U))/((S:ℝ)*(T:ℝ)^2) := by
      dsimp [z,y]; rw [identity]; field_simp; ring
    have subt : 0≤(T:ℝ)/(768*U) := by positivity
    have subt1 : (T:ℝ)/(768*U)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [gap,abs_div,abs_of_pos (show 0<(S:ℝ)*(T:ℝ)^2 by positivity)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity)

end NormalNumbers.SqrtTwoRoutes.FourStageRegion
