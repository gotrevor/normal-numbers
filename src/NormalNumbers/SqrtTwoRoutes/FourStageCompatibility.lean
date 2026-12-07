/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# A route obstruction for four-cycle menus: the aligned `{1, 31, 33}` witness is not quadratic

Read `OneSevenNineHeight.lean` and `FiveThirdsJoint.lean`.  The witness is a BFS path
(`experiments/rigid_height/witness_r4.py`) through the four live cycles of `{1, 31, 33}`.

In shallow order the path is: initial zeros, `00`, laps of `00001`, connector `000010`, laps of
`10010`, connector `100`, tail `(10)^∞`.

* `prepend`, `laps`, `splice`, `splice_formula`: the path evaluated symbolically at arbitrary
  nonzero scales `S, T, U`: `1/(124 S) + 1/(496 S T) + 1/(95232 S T U)`.
* `aligned`: at `S = Q`, `T = U = Q²` the normalized target `124 r` is `t + t³/4 + t⁵/768`,
  `t = 1/Q`.
* `isolated`: a near-root rigidity lemma for `G(Z) = Z² − 4QZ + 4`, through the integer resultant
  `4U² + 4QUV + V²` with `U = b + 4Qa`, `V = c − 4a`.
* **`excludes`**: for `Q ≥ 4` and `Q > 30K²`, every irrational quadratic `z` with integer
  coefficients `≤ KQ` has `|z − y| > 1/(32 Q⁵)`, even with coefficients that change with `Q`.

**Weight.**  A route obstruction, not a bound on the menu: the aligned witness cannot be tracked to
`O(Q⁻⁷)` at height `O(Q)`, so this path gives no coefficient-`7` lower family.  It is the
Catalan test `AC/B² = 2` failing (the witness has `1/48`).  Other paths, spacings and mechanisms
are OPEN, and neither the upper nor the lower coefficient of `{1, 31, 33}` is known.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageCompatibility

/-- Prepend a binary word with value w and length l to a fractional tail. -/
def prepend (w l : ℕ) (z : ℚ) : ℚ := (w+z)/2^l

/-- Laps of a periodic word whose infinite repetition is p.  T is 2^(total lap length). -/
def laps (p : ℚ) (T z : ℚ) : ℚ := p+(z-p)/T

/-- The BFS path in witness_r4.py, written from the shallow end.
T and U are the scales of the 00001 and 10010 repeated words. -/
def splice (S T U : ℚ) : ℚ :=
  (prepend 0 2 (laps (1/31) T (prepend 2 6 (laps (18/31) U (prepend 4 3 (2/3))))))/S

theorem splice_formula (S T U : ℚ) (hS : S≠0) (hT : T≠0) (hU : U≠0) :
    splice S T U = 1/(124*S)+1/(496*S*T)+1/(95232*S*T*U) := by
  unfold splice prepend laps
  field_simp
  ring

/-- Multiplication by 124 normalizes the leading coefficient of the witness to 1. -/
noncomputable def target (t : ℝ) : ℝ := t+t^3/4+t^5/768

theorem aligned (Q : ℚ) (h : Q≠0) :
    124*splice Q (Q^2) (Q^2) = (1/Q)+(1/Q)^3/4+(1/Q)^5/768 := by
  rw [splice_formula Q (Q^2) (Q^2) h (pow_ne_zero _ h) (pow_ne_zero _ h)]
  field_simp
  ring

def G (q z : ℝ) : ℝ := z^2-4*q*z+4

/-- Integer resultant with the monic comparison polynomial.  Isolation applies to an
arbitrary polynomial with the stated height, including coefficients varying with q. -/
theorem isolated {q a b c : ℤ} {z K : ℝ} (hq : (1:ℝ)≤q) (hK : 0≤K)
    (ha : |(a:ℝ)|≤K*q) (hb : |(b:ℝ)|≤K*q) (hc : |(c:ℝ)|≤K*q)
    (an : a≠0) (irr : Irrational z) (hz : |z|≤1)
    (root : (a:ℝ)*z^2+b*z+c=0)
    (close : |G q z| *(15*K^2*(q:ℝ)^3)<1) : G q z=0 := by
  let U : ℤ := b+4*q*a
  let V : ℤ := c-4*a
  let R : ℤ := 4*U^2+4*q*U*V+V^2
  have hq0 : (0:ℝ)≤q := by linarith
  have kq : 0≤K*(q:ℝ) := mul_nonneg hK hq0
  have qabs : |(q:ℝ)|=q := abs_of_nonneg hq0
  have u : |(U:ℝ)|≤5*K*(q:ℝ)^2 := by
    dsimp [U]; push_cast
    calc
      _ ≤ |(b:ℝ)| +|(4:ℝ)*(q:ℝ)*(a:ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,qabs]; norm_num
        nlinarith only [hb,mul_le_mul_of_nonneg_left ha hq0,
          mul_nonneg kq (sub_nonneg.mpr hq)]
  have v : |(V:ℝ)|≤5*K*q := by
    dsimp [V]; push_cast
    calc
      _ ≤ |(c:ℝ)| +|(4:ℝ)*(a:ℝ)| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul]; norm_num; linarith
  let W := (U:ℝ)*((b:ℝ)+a*z)-a*(V:ℝ)
  have w : |W|≤15*K^2*(q:ℝ)^3 := by
    have bz : |(b:ℝ)+a*z| ≤ 2*K*q := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      linarith only [hb,ha,mul_le_mul_of_nonneg_left hz (abs_nonneg (a:ℝ))]
    dsimp [W]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have b1 := mul_le_mul u bz (abs_nonneg _) (by positivity)
    have b2 := mul_le_mul ha v (abs_nonneg _) kq
    nlinarith only [b1,b2,mul_nonneg (sq_nonneg (K*(q:ℝ))) (sub_nonneg.mpr hq)]
  have identity : (R:ℝ)=G q z*W := by
    dsimp [R,W,U,V,G]; push_cast
    linear_combination ((4*(q:ℝ)*(a:ℝ)+(b:ℝ))*(4*(q:ℝ)-z)+(c:ℝ)-4*(a:ℝ))*root
  have rsmall : |(R:ℝ)|<1 := by
    rw [identity,abs_mul]
    exact (mul_le_mul_of_nonneg_left w (abs_nonneg _)).trans_lt close
  have rz : R=0 := by
    have bound : |R|<1 := by exact_mod_cast rsmall
    have two := abs_lt.mp bound
    omega
  by_contra gn
  have wz : W=0 := (mul_eq_zero.mp (identity.symm.trans (by rw [rz]; norm_num))).resolve_left gn
  have ur : U=0 := by
    by_contra un
    apply irr
    refine ⟨((a:ℚ)*V-U*b)/(U*a),?_⟩
    push_cast
    have ua : (U:ℝ)≠0 := by exact_mod_cast un
    have aa : (a:ℝ)≠0 := by exact_mod_cast an
    apply (div_eq_iff (mul_ne_zero ua aa)).mpr
    dsimp [W] at wz; linarith only [wz]
  have vv : (V:ℝ)=0 := by
    dsimp [W] at wz; rw [ur] at wz; push_cast at wz
    have aa : (a:ℝ)≠0 := by exact_mod_cast an
    rcases mul_eq_zero.mp (show (a:ℝ)*(V:ℝ)=0 by linarith) with bad|vv
    · contradiction
    · exact vv
  have rel : (a:ℝ)*G q z+U*z+V=0 := by dsimp [U,V,G]; push_cast; linarith only [root]
  rw [ur,vv] at rel
  have aa : (a:ℝ)≠0 := by exact_mod_cast an
  exact gn ((mul_eq_zero.mp (by simpa using rel)).resolve_left aa)

theorem target_bounds {q t : ℝ} (hq : 4≤q) (tq : t*q=1) (ht : 0<t) :
    |target t| ≤ 2*t ∧ t^4/3 ≤ G q (target t) ∧ G q (target t) ≤ t^4 := by
  have small : t≤1 := by nlinarith only [tq,mul_le_mul_of_nonneg_left hq ht.le]
  have p2 : t^2≤1 := pow_le_one₀ ht.le small
  have p4 : t^4≤1 := pow_le_one₀ ht.le small
  have p6 : t^6≤1 := pow_le_one₀ ht.le small
  have t3 := mul_le_mul_of_nonneg_right p2 ht.le
  have t5 := mul_le_mul_of_nonneg_right p4 ht.le
  have tpos : 0≤target t := by unfold target; positivity
  have eval : G q (target t)=t^4*(95/192+25*t^2/384+t^4/1536+t^6/589824) := by
    unfold G target
    linear_combination (-4-t^2-t^4/192)*(tq)
  have lo : 1/3≤95/192+25*t^2/384+t^4/1536+t^6/589824 := by
    nlinarith only [sq_nonneg t,show 0≤t^4 by positivity, show 0≤t^6 by positivity]
  have hi : 95/192+25*t^2/384+t^4/1536+t^6/589824≤1 := by linarith only [p2,p4,p6]
  rw [abs_of_nonneg tpos,eval]
  refine ⟨by unfold target; linarith only [t3,t5,ht],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left lo (show 0≤t^4 by positivity)]
  · simpa using mul_le_mul_of_nonneg_left hi (show 0≤t^4 by positivity)

/-- Every irrational quadratic of height ≤ Kq misses a radius 1/(32q⁵) about
the normalized, equally spaced four-stage target once q > 30K² and q ≥ 4. -/
theorem excludes {q a b c : ℤ} {z K : ℝ} (hq : (4:ℝ)≤q) (hK : 0≤K)
    (large : 30*K^2<(q:ℝ)) (ha : |(a:ℝ)|≤K*q) (hb : |(b:ℝ)|≤K*q)
    (hc : |(c:ℝ)|≤K*q) (an : a≠0) (irr : Irrational z)
    (root : (a:ℝ)*z^2+b*z+c=0) : (1/(q:ℝ))^5/32 < |z-target (1/q)| := by
  by_contra! near
  let t : ℝ := 1/q
  have qp : (0:ℝ)<q := by linarith
  have ht : 0<t := by dsimp [t]; positivity
  have tq : t*(q:ℝ)=1 := by dsimp [t]; field_simp
  have htq := mul_le_mul_of_nonneg_left hq ht.le
  have small : t≤1 := by linarith
  have t5 := mul_le_mul_of_nonneg_right (show t^4≤1 from pow_le_one₀ ht.le small) ht.le
  obtain ⟨yb,low,high⟩ := target_bounds hq tq ht
  change |z-target t| ≤ t^5/32 at near
  have zb : |z|≤1 := by
    have tri := abs_add_le (z-target t) (target t)
    rw [sub_add_cancel] at tri
    linarith only [tri,yb,near,t5,tq,htq]
  have y1 : |target t|≤1 := by linarith
  have deriv : |z+target t-4*q|≤6*(q:ℝ) := by
    have tri := abs_sub (z+target t) (4*(q:ℝ))
    rw [abs_of_nonneg (by positivity : 0≤4*(q:ℝ))] at tri
    linarith only [tri,abs_add_le z (target t),zb,y1,hq]
  have diff : |G q z-G q (target t)|≤3*t^4/16 := by
    rw [show G q z-G q (target t)=(z-target t)*(z+target t-4*q) by unfold G; ring,abs_mul]
    have bd := mul_le_mul near deriv (abs_nonneg _) (by positivity)
    have cancel : t^5*(q:ℝ)=t^4 := by linear_combination t^4*tq
    linarith only [bd,cancel]
  have bounds := abs_le.mp diff
  have gpos : 0<G q z := by linarith only [bounds.1,low,show 0<t^4 by positivity]
  have gup : G q z≤2*t^4 := by linarith only [bounds.2,high,show 0≤t^4 by positivity]
  have close : |G q z| * (15*K^2*(q:ℝ)^3)<1 := by
    rw [abs_of_pos gpos]
    have h := mul_le_mul_of_nonneg_right gup (show 0≤15*K^2*(q:ℝ)^3 by positivity)
    have one : t^4*(q:ℝ)^3=t := by
      calc
        _ = t*(t*(q:ℝ))^3 := by ring
        _ = t := by rw [tq]; ring
    have b := mul_lt_mul_of_pos_right large ht
    nlinarith only [h,b,tq,one,show 30*K^2*(t^4*(q:ℝ)^3)=30*K^2*t by rw [one]]
  exact (ne_of_gt gpos) (isolated (by linarith) hK ha hb hc an irr zb root close)

end NormalNumbers.SqrtTwoRoutes.FourStageCompatibility
