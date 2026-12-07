/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# The `{1, 7, 9}` height coefficient is at least `5`: two junctions in a three-stream menu

Read `HeightMenu.lean`, `OneSevenNineHeight.lean` (the upper half, which imports this file) and
`ThreeFiveHeightLower.lean`.

Let `Q = 2^I` with `I` a positive multiple of `3` and `Q ≥ 64`.  The smaller root of
`49X² − 336QX + 48` lies just above `1/(7Q) + 1/(336Q³)`, with error `< 1/(36Q⁵)`.  For all three
multipliers the rational approximation has every doubling phase `≤ 2/3` after reduction modulo
`1`.  At time `3I` its phase before multiplication is `7/48`.  The quadratic therefore avoids
adjacent ones up through word starts `j + 2 ≤ 5I`, although its polynomial height grows only
proportionally to `Q`.

* `root`, `pert`: the root, its irrationality, and `0 < x − r`, `(x − r) · 36Q⁵ < 1`.
* `member m`: `m = 1 ∨ m = 7 ∨ m = 9`.  `clearance`, `late_residue`: the rational phases.
* `avoid`: no `11` in `m · x` at starts `j + 2 ≤ 5I`; the height of `3x` is at most `2^(I+10)`.
* **`obstruction`**: for `β < 5` no `Uniform` bound holds for the three streams, whatever `α`, `γ`.

**Weight.**  With `OneSevenNineHeight.one_seven_nine_uniform` the `{1, 7, 9}` height coefficient
is exactly `5` (`OneSevenNineHeight.one_seven_nine_exact`): a second menu with three blocks, and the
first that is not a pair.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneSevenNineLower
open NormalNumbers TriplePin HeightMenu

def I (n : ℕ) : ℕ := 3*(n+2)
def Q (n : ℕ) : ℕ := 2^I n
def H (n : ℕ) : ℕ := 2^(I n+10)
noncomputable def r (n : ℕ) : ℝ := 1/(7*(Q n:ℝ))+1/(336*(Q n:ℝ)^3)
noncomputable def x (n : ℕ) : ℝ := (24*(Q n:ℝ)-Real.sqrt ((24*(Q n:ℝ))^2-48))/7
def P (n : ℕ) (w : ℝ) : ℝ := 49*w^2-336*(Q n:ℝ)*w+48

theorem qlo (n : ℕ) : 64≤Q n := by
  change 2^6 ≤ 2^I n
  apply Nat.pow_le_pow_right (by decide)
  unfold I; omega

theorem qres (n : ℕ) : Q n%7=1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show Q (n+1)=Q n*8 by unfold Q I; rw [show 3*(n+1+2)=3*(n+2)+3 by omega,pow_add]; norm_num]
    rw [Nat.mul_mod,ih]

theorem root (n : ℕ) : 0<x n ∧ x n<1 ∧ P n (x n)=0 ∧ Irrational (3*x n) := by
  let q := Q n
  have qn : 64≤q := qlo n
  let D := (24*q)^2-48
  have ds : D+48=(24*q)^2 := by
    have bd : 48≤(24*q)^2 := by nlinarith only [Nat.mul_self_le_mul_self qn]
    dsimp [D]; omega
  have dr : (D:ℝ)=(24*(q:ℝ))^2-48 := by
    have t : (D:ℝ)+48=(24*(q:ℝ))^2 := by exact_mod_cast ds
    linarith
  have sq := Real.sq_sqrt (show (0:ℝ)≤D by positivity)
  have qr : (64:ℝ)≤q := by exact_mod_cast qn
  have nonneg := Real.sqrt_nonneg (D:ℝ)
  have hi : Real.sqrt (D:ℝ)<24*q := by nlinarith [sq_nonneg (Real.sqrt (D:ℝ)-24*q)]
  have lo : 24*(q:ℝ)-1<Real.sqrt (D:ℝ) := by
    by_contra! fail
    have := mul_self_le_mul_self nonneg fail
    nlinarith
  have ns : ¬IsSquare D := by
    rintro ⟨u,hu⟩
    have small : u<24*q := by
      by_contra! fail
      nlinarith only [Nat.mul_self_le_mul_self fail,hu,ds]
    have : u+1≤24*q := by omega
    have bd := Nat.mul_self_le_mul_self this
    nlinarith only [bd,hu,ds,qn,show 48≤2*u+1 ∨ u≤24 by omega,
      Nat.mul_self_le_mul_self qn]
  have expr : x n=(24*(q:ℝ)-Real.sqrt (D:ℝ))/7 := by unfold x; rw [dr]
  refine ⟨by rw [expr]; linarith, by rw [expr]; linarith, ?_, ?_⟩
  · unfold P; rw [expr]; change 49*_^2-336*(q:ℝ)*_+48=0; nlinarith only [sq,dr]
  · rintro ⟨a,ha⟩
    apply (irrational_sqrt_natCast_iff.mpr ns)
    refine ⟨24*(q:ℚ)-(7/3)*a,?_⟩
    push_cast; rw [expr] at ha; linarith

theorem pert (n : ℕ) : 0<x n-r n ∧ (x n-r n)*(36*(Q n:ℝ)^5)<1 := by
  let q : ℝ := Q n
  have qr : 64≤q := by dsimp [q]; exact_mod_cast qlo n
  have qp : 0<q := by linarith
  have xn := root n
  have rval : r n * (336*q^3)=48*q^2+1 := by
    unfold r; change (1/(7*q)+1/(336*q^3))*_=_
    field_simp; ring
  have rlo : 0<r n := by
    unfold r; positivity [show (0:ℝ)<Q n by exact_mod_cast (show 0<Q n by have := qlo n; omega)]
  have rhi : r n<1 := by
    by_contra! fail
    have := mul_le_mul_of_nonneg_right fail (show 0≤336*q^3 by positivity)
    nlinarith [mul_nonneg (show 0≤q^2 by positivity) (show 0≤q-1 by linarith),sq_nonneg (q-1)]
  have eval : P n (r n)*2304*q^6=96*q^2+1 := by
    unfold P r; change (49*(1/(7*q)+1/(336*q^3))^2-336*q*(1/(7*q)+1/(336*q^3))+48)*2304*q^6=_
    field_simp; ring
  have pos : 0<P n (r n) := by
    by_contra! fail
    nlinarith only [eval,mul_nonpos_of_nonpos_of_nonneg fail (show 0≤2304*q^6 by positivity),
      sq_nonneg q]
  have less : P n (r n)*q^4<1 := by
    by_contra! fail
    have := mul_le_mul_of_nonneg_right fail (show 0≤2304*q^2 by positivity)
    nlinarith only [this,eval,sq_nonneg (q-1),qr]
  have fac : (x n-r n)*(336*q-49*(x n+r n))=P n (r n) := by
    have eq := xn.2.2.1; unfold P at *; dsimp [q]; linear_combination -eq
  have large : 36*q<336*q-49*(x n+r n) := by linarith [xn.2.1]
  have jump := pos_of_mul_pos_left (fac ▸ pos) (by linarith : 0≤336*q-49*(x n+r n))
  have b := mul_lt_mul_of_pos_left large jump
  rw [fac] at b
  have res := mul_lt_mul_of_pos_right b (show 0<q^4 by positivity)
  exact ⟨jump,by change (x n-r n)*(36*q^5)<1; linarith only [res,less]⟩

def member (m : ℕ) : Prop := m=1 ∨ m=7 ∨ m=9

theorem seven (m s : ℕ) (hm : member m) :
    (2^s*m)%7=0 ∨ (2^s*m)%7=1 ∨ (2^s*m)%7=2 ∨ (2^s*m)%7=4 := by
  induction s with
  | zero => rcases hm with rfl|rfl|rfl <;> decide
  | succ s ih =>
    rw [pow_succ,show 2^s*2*m=2^s*m*2 by ring,Nat.mul_mod]
    omega

theorem late_residue (m s : ℕ) (hm : member m) : (2^s*(7*m))%48 ≤32 := by
  by_cases hs : s<4
  · interval_cases s <;> rcases hm with rfl|rfl|rfl <;> decide
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s by omega)
    rw [hk,pow_add,show 2^4*2^k*(7*m)=16*(2^k*(7*m)) by ring]
    omega

theorem clearance (n j m : ℕ) (hm : member m) :
    Int.fract (2^j*((m:ℝ)*r n)) ≤ 2/3 := by
  let q := Q n
  have qr : (64:ℝ)≤q := by exact_mod_cast qlo n
  have qp : (0:ℝ)<q := by linarith
  have mb : (m:ℝ)≤9 := by rcases hm with rfl|rfl|rfl <;> norm_num
  let a := (2:ℝ)^j*m/(7*q)
  let e := (2:ℝ)^j*m/(336*(q:ℝ)^3)
  have ep : 0≤e := by dsimp [e]; positivity
  have eq : (2:ℝ)^j*(m*r n)=a+e := by unfold r; dsimp [a,e,q]; ring
  by_cases pre : j<3*I n
  · have bud : (2:ℝ)^j*2≤(q:ℝ)^3 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤3*I n by omega)
      rw [pow_succ,show 3*I n=I n*3 by omega,pow_mul] at t; simpa [q,Q] using t
    have eb : e≤9/672 := by
      dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
      have := mul_le_mul_of_nonneg_left mb (show 0≤(2:ℝ)^j by positivity)
      linarith
    have bound : Int.fract a≤9/14 := by
      by_cases early : j<I n
      · have bud2 : (2:ℝ)^j*2≤q := by
          have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤I n by omega)
          simpa [q,Q,pow_succ] using t
        have ab : a≤9/14 := by
          dsimp [a]; apply (div_le_iff₀ (by positivity)).mpr
          have := mul_le_mul_of_nonneg_left mb (show 0≤(2:ℝ)^j by positivity)
          linarith
        have fl : (0:ℝ)≤(⌊a⌋:ℤ) := by
          exact_mod_cast Int.floor_nonneg.mpr (show 0≤a by dsimp [a]; positivity)
        unfold Int.fract; linarith
      · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show I n≤j by omega)
        have ae : a=((2^s*m:ℕ):ℝ)/7 := by
          dsimp [a]; rw [hs,pow_add]; push_cast; dsimp [q,Q]; push_cast; field_simp
        rw [ae,show (7:ℝ)=((7:ℕ):ℝ) by norm_num,Int.fract_div_natCast_eq_div_natCast_mod]
        rcases seven m s hm with h|h|h|h <;> rw [h] <;> norm_num
    have spl : a+e=Int.fract a+e+(⌊a⌋:ℤ) := by rw [Int.fract]; ring
    rw [eq,spl,Int.fract_add_intCast,Int.fract_eq_self.mpr
      ⟨by linarith [Int.fract_nonneg a],by linarith⟩]
    linarith
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 3*I n≤j by omega)
    have scale : (2:ℝ)^j=(q:ℝ)^3*2^s := by
      rw [hs,pow_add,show 3*I n=I n*3 by omega,pow_mul]; simp [q,Q]
    have modq : q^2%7=1 := by rw [pow_two,Nat.mul_mod,qres n]
    let u := q^2/7
    have ui : q^2=7*u+1 := by dsimp [u]; omega
    have ur : (q:ℝ)^2=7*u+1 := by exact_mod_cast ui
    have ph : (q:ℝ)^3*r n=(u:ℝ)+7/48 := by
      unfold r; change (q:ℝ)^3*(1/(7*q)+1/(336*(q:ℝ)^3))=_
      field_simp; nlinarith only [ur]
    have congr : (2:ℝ)^j*(m*r n)=((2^s*(7*m):ℕ):ℝ)/48+((2^s*m*u:ℕ):ℝ) := by
      rw [scale]; push_cast
      calc
        _ = (2:ℝ)^s*m*((q:ℝ)^3*r n) := by ring
        _ = _ := by rw [ph]; ring
    rw [congr,Int.fract_add_natCast,show (48:ℝ)=((48:ℕ):ℝ) by norm_num,
      Int.fract_div_natCast_eq_div_natCast_mod]
    have bd : (((2^s*(7*m))%48:ℕ):ℝ)≤32 := by exact_mod_cast late_residue m s hm
    linarith

theorem avoid (n j m : ℕ) (hm : member m) (hj : j+2≤5*I n) :
    ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  obtain ⟨pos,small⟩ := pert n
  let a := (2:ℝ)^j*(m*r n)
  let e := (2:ℝ)^j*m*(x n-r n)
  have ep : 0≤e := by dsimp [e]; positivity
  have hi : Int.fract a≤2/3 := clearance n j m hm
  have b : (2:ℝ)^j*4≤(Q n:ℝ)^5 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    rw [pow_add,show 5*I n=I n*5 by omega,pow_mul] at h; norm_num [Q] at h ⊢; exact h
  have m9 : (m:ℝ)≤9 := by rcases hm with rfl|rfl|rfl <;> norm_num
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m9 (show 0≤(2:ℝ)^j by positivity)) pos.le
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

private theorem heightCoeff (q : ℕ) : |((-1008*(q:ℤ):ℤ):ℝ)| ≤ 1024*(q:ℝ) := by
  push_cast; rw [abs_mul]; norm_num [abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ)≤q)]
  linarith [Nat.cast_nonneg (α:=ℝ) q]

theorem obstruction {α β γ : ℝ} (hb : β<5) :
    ¬Uniform (fun x i => ∃ m : ℕ, member m ∧ OccursAt 2 ((m:ℝ)*x) [1,1] i) α β γ := by
  intro all
  obtain ⟨n,hn⟩ := exists_nat_gt ((10*β+γ+2)/(5-β))
  have step : (n:ℝ)≤I n := by dsimp [I]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have f := (div_lt_iff₀ (show 0<5-β by linarith)).mp hn
  have inc := mul_le_mul_of_nonneg_right step (show 0≤5-β by linarith)
  obtain ⟨_,_,eq,irr⟩ := root n
  have rootY : (49:ℝ)*(3*x n)^2+((-1008*(Q n:ℤ):ℤ):ℝ)*(3*x n)+432=0 := by
    unfold P at eq; push_cast; linear_combination 9*eq
  have hh : (H n:ℝ)=1024*(Q n:ℝ) := by simp [H,Q,pow_add]; ring
  have qp : (64:ℝ)≤Q n := by exact_mod_cast qlo n
  have coeff : |((-1008*(Q n:ℤ):ℤ):ℝ)|≤(H n:ℝ) := by
    rw [hh]; exact heightCoeff (Q n)
  obtain ⟨i,_,limit,hit⟩ := all (x n) 49 (-1008*(Q n:ℤ)) 432 (H n) irr (by decide)
    (by push_cast at rootY ⊢; linarith) Nat.one_le_two_pow
    (by rw [hh]; norm_num; linarith)
    coeff
    (by rw [hh]; norm_num; linarith) 0
  have logH : Nat.log 2 (H n)=I n+10 := Nat.log_pow (by decide) _
  rw [logH] at limit
  push_cast at limit
  have rr : (i:ℝ)+2≤5*(I n:ℝ) := by linarith
  have ii : i+2≤5*I n := by exact_mod_cast rr
  obtain ⟨m,hm,occ⟩ := hit
  exact avoid n i m hm ii occ

end NormalNumbers.SqrtTwoRoutes.OneSevenNineLower
