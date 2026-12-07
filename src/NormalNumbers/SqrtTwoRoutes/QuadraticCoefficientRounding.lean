/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Tactic

/-!
# Two integer tests on the comparison value, and the `19/2` stress shape excluded

Read `FourStageExponents.lean` and `ResultantIsolation.lean`.

For a quadratic root `z` near `1/S` write `v = (Sz − 1)/z²` and compare it with the comparison value
`v0 = S²/(4T)` of the first-two-term polynomial.  With `d = b + cS`, the root equation gives
`a + dS − c v0 = d v z + c (v − v0)`.

* `small_coefficients`: near `1/S` both `c` and `d = b + cS` are much smaller than the full height:
  `|c| ≤ H|z|(1 + |z|)` and `|d| ≤ H|z| + |c||vz|`.
* **`two_rounds`**: if `D v0 = V` is an integer and `|D|(|d||vz| + |c||v − v0|) < 1`, the integer
  `D(a + dS) − cV` vanishes; if also `|c||v − v0| < |vz|`, then `d = 0` and `v = v0` exactly.
* `stress_strip`: at `S = L⁴`, `T = L⁶`, the whole strip `t⁴(1 + t⁶(1/4 + B t⁶))`, `t = 1/L`,
  `0 ≤ B ≤ 1/32`, contains no root of an integer quadratic with `a ≠ 0`, `|a|, |b| ≤ K L⁴`, once
  `L ≥ 2` and `L² > 64K`.
* **`stress_distance`**: at the stress shape `S = L⁴`, `T = L⁶`, `U = L⁷` the normalized target
  `y = t⁴ + t¹⁰/4 + t¹⁷/768` has `|z − y| > t¹⁷/768` for every such root `z`.  No irrationality or
  bound on `c` is needed.

**Weight.**  An exclusion at one exact shape for fixed `K`: there the depth cap for proximity to
this target is `4.25 log₂ H + O_K(1)`, far below the `19/2` of
`FourStageExponents.boundary_example`.  The cutoff depends on `K`, nearby shapes need the general
`v`-test with the window-end perturbation, and no upper bound for the `{1, 31, 33}` menu follows.
The `{1, 31, 33}` upper coefficient is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadraticCoefficientRounding

/-- If a quadratic z is near 1/S, both the constant coefficient and b+cS
can be much smaller than the full coefficient height. -/
theorem small_coefficients {a b c S : ℤ} {z v H : ℝ}
    (root : (a:ℝ)*z^2+b*z+c=0) (tail : (S:ℝ)*z-1=v*z^2)
    (nz : z≠0) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) :
    |(c:ℝ)|≤H* |z| *(1+ |z|) ∧
    |((b+c*S:ℤ):ℝ)|≤H* |z| + |(c:ℝ)| * |v*z| := by
  have cform : (c:ℝ) = -((a:ℝ)*z*z+(b:ℝ)*z) := by linarith only [root]
  have dform : ((b+c*S:ℤ):ℝ) = -(a:ℝ)*z+c*(v*z) := by
    apply mul_right_cancel₀ nz
    push_cast
    linear_combination root+c*tail
  constructor
  · rw [cform,abs_neg]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    have low := mul_le_mul_of_nonneg_right ha (abs_nonneg z)
    linarith only [mul_le_mul_of_nonneg_right low (abs_nonneg z),
      mul_le_mul_of_nonneg_right hb (abs_nonneg z)]
  · rw [dform]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg z)]

/-- Two integer constraints force the real quadratic to have precisely the
comparison value v0 = (Sz−1)/z². D clears the denominator of v0. -/
theorem two_rounds {a b c S D V : ℤ} {z v v0 : ℝ}
    (an : a≠0) (nz : z≠0) (den : D≠0) (rep : (D:ℝ)*v0=V)
    (root : (a:ℝ)*z^2+b*z+c=0) (tail : (S:ℝ)*z-1=v*z^2)
    (first : |(D:ℝ)| *(|((b+c*S:ℤ):ℝ)| * |v*z| + |(c:ℝ)| * |v-v0|)<1)
    (second : |(c:ℝ)| * |v-v0| < |v*z|) : v=v0 := by
  let d : ℤ := b+c*S
  let w : ℤ := D*(a+d*S)-c*V
  have eq : (a:ℝ)+(d:ℝ)*S-c*v0=d*(v*z)+c*(v-v0) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    dsimp [d]; push_cast
    linear_combination root+((b:ℝ)*z+c*S*z+c)*tail
  have form : (w:ℝ)=(D:ℝ)*(d*(v*z)+c*(v-v0)) := by
    dsimp [w]; push_cast; rw [←rep,←eq]; ring
  have wz : w=0 := by
    have bd : |(w:ℝ)|<1 := by
      rw [form,abs_mul]
      apply lt_of_le_of_lt _ first
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans_eq (by simp only [abs_mul]; rfl)
    have small : |w|<1 := by exact_mod_cast bd
    have := abs_lt.mp small; omega
  have dn : (D:ℝ)≠0 := by exact_mod_cast den
  have eq0 : (d:ℝ)*(v*z) = -(c:ℝ)*(v-v0) := by
    rw [wz] at form
    have h := (mul_eq_zero.mp
      (show (D:ℝ)*(d*(v*z)+c*(v-v0))=0 by simpa using form.symm)).resolve_left dn
    linarith only [h]
  have dz : d=0 := by
    by_contra bad
    have d1 : (1:ℝ)≤|(d:ℝ)| := by exact_mod_cast Int.one_le_abs bad
    have h := congrArg abs eq0
    rw [abs_mul (d:ℝ) (v*z),abs_mul (-(c:ℝ)) (v-v0),abs_neg] at h
    linarith only [h,second,mul_le_mul_of_nonneg_right d1 (abs_nonneg (v*z))]
  have zero : (c:ℝ)*(v-v0)=0 := by rw [dz] at eq0; push_cast at eq0; linarith only [eq0]
  rcases mul_eq_zero.mp zero with c0|diff
  · have b0 : (b:ℝ)=0 := by
      have dz' : ((d:ℤ):ℝ)=0 := by exact_mod_cast dz
      dsimp [d] at dz'; push_cast at dz'
      simpa [c0] using dz'
    rw [b0,c0] at root
    have aa : (a:ℝ)≠0 := by exact_mod_cast an
    exact False.elim ((mul_ne_zero aa (pow_ne_zero 2 nz)) (by simpa using root))
  · linarith

/-- At S=L⁴, T=L⁶ the troublesome size configuration disappears.  The
entire strip t⁴(1+t⁶/4+B t¹²), 0 ≤ B ≤ 1/32, t=1/L, misses quadratics of
height K L⁴ once L²>64K. This includes the BFS target with U=L⁷. -/
theorem stress_strip {L a b c : ℤ} {K B : ℝ} (hL : (2:ℝ)≤L) (hk : 0≤K)
    (large : 64*K<(L:ℝ)^2) (b0 : 0≤B) (b1 : B≤1/32)
    (ha : |(a:ℝ)|≤K*(L:ℝ)^4) (hb : |(b:ℝ)|≤K*(L:ℝ)^4) (an : a≠0) :
    let t : ℝ := 1/L
    let z := t^4*(1+t^6*(1/4+B*t^6))
    (a:ℝ)*z^2+b*z+c≠0 := by
  intro t z root
  let A := 1/4+B*t^6
  let w := 1+t^6*A
  let v := (t^6*A)/z^2
  let v0 := (L:ℝ)^2/4
  have lp : (0:ℝ)<L := by linarith
  have tp : 0<t := by dsimp [t]; positivity
  have tl : t*(L:ℝ)=1 := by dsimp [t]; field_simp
  have t1 : t≤1 := by nlinarith only [tl,mul_le_mul_of_nonneg_left hL tp.le]
  have t2 : t^2≤1 := pow_le_one₀ tp.le t1
  have t4 : t^4≤1 := pow_le_one₀ tp.le t1
  have t6 : t^6≤1 := pow_le_one₀ tp.le t1
  have alo : 1/4≤A := by dsimp [A]; linarith only [mul_nonneg b0 (show 0≤t^6 by positivity)]
  have ahi : A≤1/2 := by
    dsimp [A]; linarith only [b1,mul_le_mul_of_nonneg_left t6 b0]
  have ap : 0≤A := by linarith
  have wlo : 1≤w := by dsimp [w]; linarith only [mul_nonneg (show 0≤t^6 by positivity) ap]
  have whi : w≤2 := by dsimp [w]; linarith only [ahi,mul_le_mul_of_nonneg_right t6 ap]
  have wp : 0<w := by linarith
  have ze : z=t^4*w := rfl
  have zp : 0<z := by rw [ze]; positivity
  have vzid : v*z*w=t^2*A := by
    dsimp [v]; rw [ze]; field_simp
  have vzlo : t^2/8≤v*z := by
    by_contra! bad
    have p := mul_lt_mul_of_pos_right bad wp
    nlinarith only [p,vzid,mul_le_mul_of_nonneg_left whi (show 0≤t^2 by positivity),
      mul_le_mul_of_nonneg_left alo (show 0≤t^2 by positivity)]
  have vzp : 0≤v*z := by linarith [sq_nonneg t]
  have vzhi : v*z≤t^2 := by
    nlinarith only [vzid,mul_le_mul_of_nonneg_left wlo vzp,
      mul_le_mul_of_nonneg_left ahi (sq_nonneg t)]
  have wt : w-1=t^6*A := by dsimp [w]; ring
  have diff : (v0-v)*w^2=t^4*(A*(w+1)/4-B) := by
    have v1 : v*w^2*t^2=A := by dsimp [v]; rw [ze]; field_simp
    have v2 : v0*t^2=1/4 := by dsimp [v0,t]; field_simp
    have a1 : A=1/4+B*t^6 := rfl
    apply mul_right_cancel₀ (pow_ne_zero 2 tp.ne')
    linear_combination w^2*v2-v1+((w+1)/4)*wt-a1
  have dplus : 0<A*(w+1)/4-B := by
    nlinarith only [alo,b1,mul_le_mul_of_nonneg_left wlo ap]
  have dhigh : A*(w+1)/4-B≤1 := by
    nlinarith only [ahi,b0,mul_le_mul_of_nonneg_left whi ap]
  have dp : 0<v0-v := by
    apply pos_of_mul_pos_left (b:=w^2) _ (sq_nonneg _)
    rw [diff]; positivity
  have db : v0-v≤t^4 := by
    have w2 : 1≤w^2 := by nlinarith only [wlo,sq_nonneg (w-1)]
    nlinarith only [diff,mul_le_mul_of_nonneg_left w2 dp.le,
      mul_le_mul_of_nonneg_left dhigh (show 0≤t^4 by positivity)]
  have tail : ((L^4:ℤ):ℝ)*z-1=v*z^2 := by
    push_cast; dsimp [v]; field_simp
    rw [ze]; dsimp [t]; field_simp; dsimp [w,t]; field_simp; ring
  obtain ⟨cb,dbb⟩ := small_coefficients root tail zp.ne' ha hb
  have hz : |z|≤2*t^4 := by
    rw [abs_of_pos zp,ze]
    nlinarith only [mul_le_mul_of_nonneg_left whi (show 0≤t^4 by positivity)]
  have htinv : (L:ℝ)^4*t^4=1 := by dsimp [t]; field_simp
  have hzprod := mul_le_mul_of_nonneg_left hz (show 0≤K*(L:ℝ)^4 by positivity)
  have hprod : K*(L:ℝ)^4*|z|≤2*K := by
    linarith only [hzprod,show K*((L:ℝ)^4*t^4)=K by rw [htinv,mul_one]]
  have smallc : |(c:ℝ)|≤6*K := by
    have := mul_le_mul hprod (show 1+|z|≤3 by linarith) (by positivity) (by positivity)
    linarith only [cb,this]
  have smalld : |((b+c*L^4:ℤ):ℝ)|≤8*K := by
    rw [abs_of_nonneg vzp] at dbb
    have g := mul_le_mul smallc (vzhi.trans t2) vzp (by positivity)
    linarith only [dbb,hprod,g]
  have kt : 64*K*t^2<1 := by
    have h := mul_lt_mul_of_pos_right large (sq_pos_of_pos tp)
    have inv : (L:ℝ)^2*t^2=1 := by dsimp [t]; field_simp
    linarith only [h,inv]
  have derr : |v-v0|≤t^4 := by rw [abs_sub_comm,abs_of_pos dp]; exact db
  have force := two_rounds (a:=a) (b:=b) (c:=c) (S:=L^4) (D:=4) (V:=L^2) (v0:=v0)
    an zp.ne' (by decide) (by dsimp [v0]; push_cast; ring) root tail
  have prod := mul_le_mul smallc derr (abs_nonneg _) (by positivity)
  have vzabs : |v*z|=v*z := abs_of_nonneg vzp
  have result : v=v0 := by
    apply force
    · rw [vzabs,show |((4:ℤ):ℝ)|=(4:ℝ) by norm_num]
      have d := mul_le_mul smalld vzhi vzp (by positivity)
      have h := mul_le_mul_of_nonneg_left t2 (show 0≤K*t^2 by positivity)
      linarith only [prod,d,kt,h]
    · rw [vzabs]
      have h := mul_lt_mul_of_pos_right kt (sq_pos_of_pos tp)
      nlinarith only [prod,vzlo,h,show 0≤K*t^4 by positivity]
  linarith only [result,dp]

/-- The four-stage target for S=L⁴, T=L⁶, U=L⁷ cannot even be approached
within the size of its last correction by quadratics of height K L⁴. -/
theorem stress_distance {L a b c : ℤ} {K z : ℝ} (hL : (2:ℝ)≤L) (hk : 0≤K)
    (large : 64*K<(L:ℝ)^2)
    (ha : |(a:ℝ)|≤K*(L:ℝ)^4) (hb : |(b:ℝ)|≤K*(L:ℝ)^4) (an : a≠0)
    (root : (a:ℝ)*z^2+b*z+c=0) :
    let t : ℝ := 1/L
    t^17/768 < |z-(t^4+t^10/4+t^17/768)| := by
  intro t
  by_contra! near
  have lp : (0:ℝ)<L := by linarith
  have tp : 0<t := by dsimp [t]; positivity
  have t1 : t≤1 := by dsimp [t]; apply (div_le_iff₀ lp).mpr; linarith
  let B := (z-(t^4+t^10/4))/t^16
  have bound := abs_le.mp near
  have bl : 0≤B := by apply div_nonneg _ (by positivity); linarith only [bound.1]
  have bu : B≤1/32 := by
    apply (div_le_iff₀ (show 0<t^16 by positivity)).mpr
    linarith only [bound.2,mul_le_mul_of_nonneg_left t1 (show 0≤t^16 by positivity),
      show 0≤t^16 by positivity]
  have ident : z=t^4*(1+t^6*(1/4+B*t^6)) := by dsimp [B]; field_simp; ring
  exact stress_strip hL hk large bl bu ha hb an (ident ▸ root)

end NormalNumbers.SqrtTwoRoutes.QuadraticCoefficientRounding
