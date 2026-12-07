/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# The `{3, 5}` height coefficient is at least `5`: two junctions

Read `HeightMenu.lean`, `FiveThirdsHeight.lean` and `FiveThirdsJoint.lean` (the upper halves).

For `I = 3(n + 1)` and `Q = 2^I`, the rational control `r = 3/(7Q) − 2/(21Q³)` keeps `3r` and `5r`
clear of `11` at every scale, every doubling phase `≤ 2/3`.  The orbit changes twice: from near
zero to a period-three orbit at scale `I`, and to a period-two or zero orbit at scale `3I`.  These
are the two rank drops of the `(3, 5)` pair certificate, one more than for the ratio `11`.

* `root`: `x n = (9/28)(√((3Q)² + 8) − 3Q)` is the positive root of `98x² + 189Qx − 81`, and `3x`
  is irrational.
* `pert`: `0 < x − r` and `(x − r) · 20Q⁵ < 1`.
* `clearance`: the rational phases stay clear of the forbidden interval.
* `avoid`: neither `3x` nor `5x` has `11` at a start `j` with `j + 2 ≤ 5I`; the height of `3x` is
  at most `2^(I+10)`.
* **`obstruction`**: for `β < 5` there is no `Uniform Hit35 α β γ`, whatever `α` and `γ`.

**Weight.**  With `FiveThirdsJoint.five_thirds_uniform_joint` the `{3, 5}` height coefficient is
exactly `5` (`FiveThirdsJoint.five_thirds_exact`).  The ratio `5/3` costs strictly more height
than the ratios `3` and `11`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ThreeFiveHeightLower
open NormalNumbers TriplePin HeightMenu
def I (n : ℕ) := 3*(n+1)
def Q (n : ℕ) := 2^I n
def H (n : ℕ) := 2^(I n+10)
noncomputable def x (n : ℕ) : ℝ := (9/28)*(Real.sqrt ((3*(Q n:ℝ))^2+8)-3*(Q n:ℝ))
noncomputable def r (n : ℕ) : ℝ := 3/(7*(Q n:ℝ))-2/(21*(Q n:ℝ)^3)
def P (n : ℕ) (w : ℝ) : ℝ := 98*w^2+189*(Q n)*w-81

theorem qlo (n : ℕ) : 8≤Q n := by
  change 2^3≤2^I n
  apply Nat.pow_le_pow_right (by decide : 0<2)
  unfold I; omega

theorem qres (n : ℕ) : Q n%14=8 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : Q (n+1)=Q n*8 := by unfold Q I; rw [show 3*(n+1+1)=3*(n+1)+3 by omega,pow_add]; ring
    rw [e,Nat.mul_mod,ih]

theorem root (n : ℕ) : 0<x n ∧ P n (x n)=0 ∧ Irrational (3*x n) := by
  let q := Q n
  have qn := qlo n
  change 8≤q at qn
  have qr : (8:ℝ)≤q := by exact_mod_cast qn
  let D := (3*q)^2+8
  have castD : (D:ℝ)=(3*(q:ℝ))^2+8 := by simp [D]
  have sq := Real.sq_sqrt (show (0:ℝ)≤D by positivity)
  have nn := Real.sqrt_nonneg (D:ℝ)
  have big : 3*(q:ℝ)<Real.sqrt D := by rw [castD] at sq; rw [castD] at nn ⊢; nlinarith
  have expr : x n=9/28*(Real.sqrt D-3*q) := by unfold x; rw [castD]
  have ns : ¬IsSquare D := by
    rintro ⟨u,hu⟩
    dsimp [D] at hu
    have lo : 3*q<u := by
      by_contra! h
      have := Nat.mul_self_le_mul_self h
      nlinarith only [this,hu]
    have := Nat.mul_self_le_mul_self (show 3*q+1≤u by omega)
    nlinarith only [this,hu,qn]
  refine ⟨by rw [expr]; linarith,?_,?_⟩
  · unfold P; rw [expr]; change 98*_+189*(q:ℝ)*_-81=0
    have sq2 : (Real.sqrt (D:ℝ))^2=(3*(q:ℝ))^2+8 := sq.trans castD
    nlinarith only [sq2]
  · rintro ⟨a,ha⟩
    apply (irrational_sqrt_natCast_iff.mpr ns)
    refine ⟨(28/27:ℚ)*a+3*q,?_⟩
    push_cast; rw [expr] at ha; linarith

theorem pert (n : ℕ) : 0 < x n-r n ∧ (x n-r n)*(20*(Q n:ℝ)^5)<1 := by
  let q := Q n
  have qr : (8:ℝ)≤q := by exact_mod_cast qlo n
  have qp : (0:ℝ)<q := by linarith
  obtain ⟨xp,rootEq,_⟩ := root n
  have rp : 0<r n := by
    dsimp [r]; change 0<3/(7*(q:ℝ))-2/(21*(q:ℝ)^3)
    field_simp; nlinarith [sq_nonneg ((q:ℝ)-1)]
  have value : 9*(q:ℝ)^6*P n (r n)=8-72*(q:ℝ)^2 := by
    have nz : (Q n:ℝ)≠0 := qp.ne'
    dsimp [P,r,q]; field_simp [nz]; ring
  have fac : (x n-r n)*(98*(x n+r n)+189*q) = -P n (r n) := by
    unfold P at *; change _ = -(98*(r n)^2+189*(q:ℝ)*r n-81)
    change 98*(x n)^2+189*(q:ℝ)*x n-81=0 at rootEq
    linear_combination rootEq
  have pr : P n (r n)<0 := by
    by_contra! hp
    have := mul_nonneg (show 0≤9*(q:ℝ)^6 by positivity) hp
    nlinarith [sq_nonneg ((q:ℝ)-1)]
  have dp : 0<x n-r n := pos_of_mul_pos_left (fac ▸ neg_pos.mpr pr) (by positivity)
  have bnd : -P n (r n)*(q:ℝ)^4<8 := by
    apply (mul_lt_mul_iff_left₀ (show 0<9*(q:ℝ)^2 by positivity)).mp
    linarith only [value]
  have f := mul_lt_mul_of_pos_left (show 160*(q:ℝ)<98*(x n+r n)+189*q by linarith) dp
  rw [fac] at f
  have g := mul_lt_mul_of_pos_right f (show 0<(q:ℝ)^4 by positivity)
  exact ⟨dp,by change (x n-r n)*(20*(q:ℝ)^5)<1; nlinarith only [g,bnd]⟩

theorem seven (m s : ℕ) (hm : m=3 ∨ m=5) :
    (2^s*(3*m))%7=1 ∨ (2^s*(3*m))%7=2 ∨ (2^s*(3*m))%7=4 := by
  induction s with
  | zero => rcases hm with rfl|rfl <;> decide
  | succ s ih =>
    rw [pow_succ,show 2^s*2*(3*m)=2^s*(3*m)*2 by ring,Nat.mul_mod]
    omega

theorem fract_lower_floor {v : ℝ} (h : 0≤v) : Int.fract v≤v := by
  have fl : (0:ℝ)≤(⌊v⌋:ℤ) := by exact_mod_cast Int.floor_nonneg.mpr h
  rw [Int.fract]; linarith

theorem clearance (n j m : ℕ) (hm : m=3 ∨ m=5) :
    Int.fract (2^j*((m:ℝ)*r n)) ≤ 2/3 := by
  let q := Q n
  have qr : (8:ℝ)≤q := by exact_mod_cast qlo n
  have qp : (0:ℝ)<q := by linarith
  have m5 : (m:ℝ)≤5 := by rcases hm with rfl|rfl <;> norm_num
  have mp : (0:ℝ) < m := by rcases hm with rfl|rfl <;> norm_num
  let e := 2^j*(m:ℝ)*2/(21*(q:ℝ)^3)
  have ep : 0≤e := by dsimp [e]; positivity
  let a := (2:ℝ)^j*(3*m)/(7*q)
  have phase : (2:ℝ)^j*(m*r n)=a-e := by dsimp [a,e,r,q]; ring
  have rr : 0 ≤ r n := by
    unfold r; change 0≤3/(7*(q:ℝ))-2/(21*(q:ℝ)^3)
    field_simp; nlinarith [sq_nonneg ((q:ℝ)-1)]
  have nonneg : 0≤a-e := by rw [←phase]; positivity
  rw [phase]
  by_cases early : j+2≤I n
  · have bud : (2:ℝ)^j*4≤q := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) early
      rw [pow_add] at t; norm_num [q,Q] at t ⊢; exact t
    have al : a≤2/3 := by
      dsimp [a]; apply (div_le_iff₀ (by positivity)).mpr
      have := mul_le_mul_of_nonneg_left m5 (show 0≤(2:ℝ)^j by positivity)
      linarith
    exact (fract_lower_floor nonneg).trans (by linarith)
  by_cases edge : j+1=I n
  · have dbl : (2:ℝ)^j*2=q := by simp [q,Q,←edge,pow_succ]
    have aa : a=(3*(m:ℝ))/14 := by
      dsimp [a]; rw [←dbl]; field_simp; ring
    rw [aa] at nonneg ⊢
    rcases hm with rfl|rfl
    · norm_num at nonneg ⊢; exact (fract_lower_floor (sub_nonneg.mpr nonneg)).trans (by linarith)
    · have small : e≤1/14 := by
        dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [show 8*(q:ℝ)≤(q:ℝ)^3 by
          nlinarith [mul_nonneg (by nlinarith [sq_nonneg ((q:ℝ)-1)] : 0≤(q:ℝ)^2-8) qp.le]]
      have flo : ⌊3*(5:ℝ)/14-e⌋=(1:ℤ) :=
        Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith)
      unfold Int.fract; push_cast; rw [flo]; norm_num; linarith
  by_cases mid : j+2≤3*I n
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show I n≤j by omega)
    have ae : a=((2^s*(3*m):ℕ):ℝ)/7 := by
      dsimp [a]; rw [hs,pow_add]; push_cast; dsimp [q,Q]; push_cast; field_simp
    have fa : Int.fract a=(((2^s*(3*m))%7:ℕ):ℝ)/7 := by
      rw [ae]; exact Int.fract_div_natCast_eq_div_natCast_mod
    have bounds : 1/7≤Int.fract a ∧ Int.fract a≤4/7 := by
      rw [fa]; rcases seven m s hm with h|h|h <;> rw [h] <;> norm_num
    have bud : (2:ℝ)^j*4≤(q:ℝ)^3 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) mid
      rw [pow_add,show 3*I n=I n*3 by omega,pow_mul] at t; norm_num [q,Q] at t ⊢; exact t
    have sm : e≤1/7 := by
      dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
      have := mul_le_mul_of_nonneg_left m5 (show 0≤(2:ℝ)^j by positivity)
      linarith [show (0:ℝ)≤2^j by positivity]
    have split : a-e=(Int.fract a-e)+(⌊a⌋:ℤ) := by rw [Int.fract]; ring
    rw [split,Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith [bounds.1],by linarith [bounds.2]⟩]
    linarith [bounds.2]
  · have dq : (9*q^2-2)%14=0 := by
      have res := qres n
      change q%14=8 at res
      have sq : q^2%14=8 := by rw [pow_two,Nat.mul_mod,res]
      omega
    let u := (9*q^2-2)/14
    have id : 9*q^2=14*u+2 := by
      dsimp [u]; have : 8≤q := qlo n
      have sq : 64≤q^2 := by nlinarith only [Nat.mul_self_le_mul_self this]
      omega
    have idr : 9*(q:ℝ)^2=14*u+2 := by exact_mod_cast id
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 3*I n ≤ j+1 by omega)
    have scale : (2:ℝ)^j*2=(q:ℝ)^3*2^s := by
      rw [←pow_succ,hs,pow_add,show 3*I n=I n*3 by omega,pow_mul]; simp [q,Q]
    have eq : a-e=((m*2^s*u:ℕ):ℝ)/3 := by
      have er : r n*(21*(q:ℝ)^3)=9*(q:ℝ)^2-2 := by
        unfold r; change (3/(7*(q:ℝ))-2/(21*(q:ℝ)^3))*_=_
        field_simp; ring
      rw [←phase]; push_cast
      apply (mul_left_inj' (show 21*(q:ℝ)^3≠0 by positivity)).mp
      calc
        (2:ℝ)^j*(m*r n)*(21*(q:ℝ)^3) = 2^j*m*(9*(q:ℝ)^2-2) := by rw [←er]; ring
        _ = (m:ℝ)*u*7*(2^j*2) := by rw [idr]; ring
        _ = _ := by rw [scale]; ring
    rw [eq,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Int.fract_div_natCast_eq_div_natCast_mod]
    have bd : (m*2^s*u)%3≤2 := by omega
    have br : (((m*2^s*u)%3:ℕ):ℝ)≤2 := by exact_mod_cast bd
    push_cast; linarith

theorem avoid (n j m : ℕ) (hm : m=3 ∨ m=5) (hj : j+2≤5*I n) :
    ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  obtain ⟨pos,small⟩ := pert n
  let a := (2:ℝ)^j*(m*r n)
  let e := (2:ℝ)^j*m*(x n-r n)
  have ep : 0≤e := by dsimp [e]; positivity
  have hi : Int.fract a≤2/3 := clearance n j m hm
  have b : (2:ℝ)^j*4≤(Q n:ℝ)^5 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    rw [pow_add,show 5*I n=I n*5 by omega,pow_mul] at h; norm_num [Q] at h ⊢; exact h
  have m5 : (m:ℝ)≤5 := by rcases hm with rfl|rfl <;> norm_num
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m5 (show 0≤(2:ℝ)^j by positivity)) pos.le
  have d := mul_le_mul_of_nonneg_right b pos.le
  have tiny : e<1/12 := by dsimp [e]; linarith only [small,c,d]
  have eq : (2:ℝ)^j*(m*x n)=(Int.fract a+e)+(⌊a⌋:ℤ) := by
    calc
      _ = a+e := by dsimp [a,e]; ring
      _ = _ := by rw [Int.fract]; ring
  have lower := Int.fract_nonneg a
  rw [HoleEntropyWall.occurs11_iff,eq,Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
  rintro ⟨bad,_⟩
  linarith

theorem obstruction {α β γ : ℝ} (hb : β<5) :
    ¬Uniform (fun x i => OccursAt 2 (3*x) [1,1] i ∨ OccursAt 2 (5*x) [1,1] i) α β γ := by
  intro all
  obtain ⟨n,hn⟩ := exists_nat_gt ((10*β+γ+2)/(5-β))
  have step : (n:ℝ)≤I n := by dsimp [I]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have f := (div_lt_iff₀ (show 0<5-β by linarith)).mp hn
  have inc := mul_le_mul_of_nonneg_right step (show 0≤5-β by linarith)
  obtain ⟨_,eq,irr⟩ := root n
  have rootY : (98:ℝ)*(3*x n)^2+((567*(Q n:ℤ):ℤ):ℝ)*(3*x n)-729=0 := by
    unfold P at eq; push_cast; linear_combination 9*eq
  have hh : (H n:ℝ)=1024*(Q n:ℝ) := by simp [H,Q,pow_add]; ring
  have qp : (8:ℝ)≤Q n := by exact_mod_cast qlo n
  obtain ⟨i,_,limit,hit⟩ := all (x n) 98 (567*(Q n:ℤ)) (-729) (H n) irr (by decide)
    (by push_cast at rootY ⊢; linarith) Nat.one_le_two_pow
    (by rw [hh]; norm_num; linarith)
    (by rw [hh]; push_cast; rw [abs_of_nonneg (by positivity)]; linarith)
    (by rw [hh]; norm_num; linarith) 0
  have logH : Nat.log 2 (H n)=I n+10 := Nat.log_pow (by decide) _
  rw [logH] at limit
  push_cast at limit
  have rr : (i:ℝ)+2≤5*(I n:ℝ) := by linarith
  have ii : i+2≤5*I n := by exact_mod_cast rr
  rcases hit with h|h
  · exact avoid n i 3 (Or.inl rfl) ii (by simpa using h)
  · exact avoid n i 5 (Or.inr rfl) ii (by simpa using h)

end NormalNumbers.SqrtTwoRoutes.ThreeFiveHeightLower
