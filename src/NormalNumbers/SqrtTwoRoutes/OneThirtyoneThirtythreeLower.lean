/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HeightMenu

/-!
# A lower bound on the height coefficient for the menu `{1, 31, 33}`

Read `OneSevenNineLower.lean` and `FourStageCompatibility.lean`.
The witness is a two-term truncation
of the `FourStageCompatibility.splice_formula` path (`experiments/rigid_height/two_term_13133.py`).

Let `Q = 2^I` with `I` a positive multiple of `5` and `Q ≥ 1024`.  The smaller root `x` of
`3844X² − 124QX + 1` lies just above `r = 1/(124Q) + 1/(496Q³)`, with error below `1/(800Q⁵)`
(`pert`).  For all three multipliers the rational approximation has every doubling phase `≤ 2/3`
after reduction modulo `1`; at time `3I` its phase before multiplication is `129/496`
(`late_residue`).

* `avoid`: no stream `x`, `31x`, `33x` has `11` starting at `j ≤ 5I + 1`.
* `lastSteps`, **`firstHit`**: the first occurrence across all three expansions starts exactly at
  `5I + 4`, in `33x`, and `33x` is the only stream hitting there.
* **`obstruction`**: no `Uniform` window with `log₂ H` coefficient `β < 5` exists for the menu
  (the primitive polynomial has height exactly `124Q` once `Q ≥ 1024`).

**Weight.**  The `{1, 31, 33}` coefficient is at least `5`, from three of its four live cycles
(zero, `00001`, `10010`): its approximation `r` never uses the fourth.  No matching upper bound is
proved, so whether the fourth cycle raises the coefficient (the `2r − 1 = 7` pattern) is OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeLower
open NormalNumbers TriplePin HeightMenu

def I (n : ℕ) : ℕ := 5*(n+2)
def Q (n : ℕ) : ℕ := 2^I n
def H (n : ℕ) : ℕ := 2^(I n+10)
noncomputable def r (n : ℕ) : ℝ := 1/(124*(Q n:ℝ))+1/(496*(Q n:ℝ)^3)
noncomputable def x (n : ℕ) : ℝ := ((Q n:ℝ)-Real.sqrt ((Q n:ℝ)^2-1))/62
def P (n : ℕ) (w : ℝ) : ℝ := 3844*w^2-124*(Q n:ℝ)*w+1

theorem qlo (n : ℕ) : 1024≤Q n := by
  change 2^10 ≤ 2^I n
  apply Nat.pow_le_pow_right (by decide)
  unfold I; omega

theorem qres (n : ℕ) : Q n%124=32 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show Q (n+1)=Q n*32 by unfold Q I; rw [show 5*(n+1+2)=5*(n+2)+5 by omega,pow_add]; norm_num]
    rw [Nat.mul_mod,ih]

theorem root (n : ℕ) : 0<x n ∧ x n<1 ∧ P n (x n)=0 ∧ Irrational (3*x n) := by
  let q := Q n
  have qn : 1024≤q := qlo n
  let D := q^2-1
  have ds : D+1=q^2 := by
    have bd : 1≤q^2 := by nlinarith only [Nat.mul_self_le_mul_self qn]
    dsimp [D]; omega
  have dr : (D:ℝ)=(q:ℝ)^2-1 := by
    have t : (D:ℝ)+1=(q:ℝ)^2 := by exact_mod_cast ds
    linarith
  have sq := Real.sq_sqrt (show (0:ℝ)≤D by positivity)
  have qr : (1024:ℝ)≤q := by exact_mod_cast qn
  have nonneg := Real.sqrt_nonneg (D:ℝ)
  have hi : Real.sqrt (D:ℝ)<q := by
    by_contra! fail
    have h := mul_self_le_mul_self (show (0:ℝ)≤q by exact_mod_cast Nat.zero_le q) fail
    nlinarith only [h,dr,sq]
  have lo : (q:ℝ)-1<Real.sqrt (D:ℝ) := by
    by_contra! fail
    have := mul_self_le_mul_self nonneg fail
    nlinarith only [this,sq,dr,qr]
  have ns : ¬IsSquare D := by
    rintro ⟨u,hu⟩
    have small : u<q := by
      by_contra! fail
      nlinarith only [Nat.mul_self_le_mul_self fail,hu,ds]
    have : u+1≤q := by omega
    have bd := Nat.mul_self_le_mul_self this
    have un : 1≤u := by
      by_contra! neg
      have uz : u=0 := by omega
      rw [uz] at hu
      nlinarith only [hu,ds,Nat.mul_self_le_mul_self qn]
    nlinarith only [bd,hu,ds,un]
  have expr : x n=((q:ℝ)-Real.sqrt (D:ℝ))/62 := by unfold x; rw [dr]
  refine ⟨by rw [expr]; linarith, by rw [expr]; linarith, ?_, ?_⟩
  · unfold P; rw [expr]; change 3844*_^2-124*(q:ℝ)*_+1=0; nlinarith only [sq,dr]
  · rintro ⟨a,ha⟩
    apply (irrational_sqrt_natCast_iff.mpr ns)
    refine ⟨(q:ℚ)-(62/3)*a,?_⟩
    push_cast; rw [expr] at ha; linarith

theorem pert (n : ℕ) : 0<x n-r n ∧ (x n-r n)*(800*(Q n:ℝ)^5)<1 ∧ 1<(x n-r n)*(1000*(Q n:ℝ)^5) := by
  let q : ℝ := Q n
  have qr : 1024≤q := by dsimp [q]; exact_mod_cast qlo n
  have qp : 0<q := by linarith
  have xn := root n
  have rval : r n * (496*q^3)=4*q^2+1 := by
    unfold r; change (1/(124*q)+1/(496*q^3))*_=_
    field_simp; ring
  have rlo : 0<r n := by
    unfold r
    positivity [show (0:ℝ)<Q n by exact_mod_cast (show 0<Q n by have := qlo n; omega)]
  have rhi : r n<1 := by
    by_contra! fail
    have := mul_le_mul_of_nonneg_right fail (show 0≤496*q^3 by positivity)
    nlinarith [mul_nonneg (show 0≤q^2 by positivity) (show 0≤q-1 by linarith),sq_nonneg (q-1)]
  have eval : P n (r n)*64*q^6=8*q^2+1 := by
    unfold P r; change (3844*(1/(124*q)+1/(496*q^3))^2-124*q*(1/(124*q)+1/(496*q^3))+1)*64*q^6=_
    field_simp; ring
  have pos : 0<P n (r n) := by
    by_contra! fail
    nlinarith only [eval,mul_nonpos_of_nonpos_of_nonneg fail (show 0≤64*q^6 by positivity),
      sq_nonneg q]
  have less : P n (r n)*q^4<11/80 := by
    by_contra! fail
    have := mul_le_mul_of_nonneg_right fail (show 0≤64*q^2 by positivity)
    nlinarith only [this,eval,sq_nonneg (q-1),qr]
  have fac : (x n-r n)*(124*q-3844*(x n+r n))=P n (r n) := by
    have eq := xn.2.2.1; unfold P at *; dsimp [q]; linear_combination -eq
  have large : 110*q<124*q-3844*(x n+r n) := by linarith [xn.2.1]
  have jump := pos_of_mul_pos_left (fac ▸ pos) (by linarith : 0≤124*q-3844*(x n+r n))
  have b := mul_lt_mul_of_pos_left large jump
  rw [fac] at b
  have res := mul_lt_mul_of_pos_right b (show 0<q^4 by positivity)
  have ge : 1/8≤P n (r n)*q^4 := by
    by_contra! fail
    have g := mul_lt_mul_of_pos_right fail (show 0<64*q^2 by positivity)
    linarith only [g,eval]
  have upper : 124*q-3844*(x n+r n)<124*q := by linarith only [xn.1,rlo]
  have t := mul_lt_mul_of_pos_left upper jump
  rw [fac] at t
  have lower := mul_lt_mul_of_pos_right t (show 0<q^4 by positivity)
  exact ⟨jump,by change (x n-r n)*(800*q^5)<1; linarith only [res,less],
    by change 1<(x n-r n)*(1000*q^5); linarith only [lower,ge]⟩

def member (m : ℕ) : Prop := m=1 ∨ m=31 ∨ m=33

theorem mod31 (m s : ℕ) (hm : member m) :
    (2^s*m)%31=0 ∨ (2^s*m)%31=1 ∨ (2^s*m)%31=2 ∨
    (2^s*m)%31=4 ∨ (2^s*m)%31=8 ∨ (2^s*m)%31=16 := by
  induction s with
  | zero => rcases hm with rfl|rfl|rfl <;> decide
  | succ s ih =>
    rw [pow_succ,show 2^s*2*m=2^s*m*2 by ring,Nat.mul_mod]; omega

theorem late_residue (m s : ℕ) (hm : member m) : (2^s*(129*m))%496 ≤328 := by
  by_cases hs : s<4
  · interval_cases s <;> rcases hm with rfl|rfl|rfl <;> decide
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s by omega)
    have orb (j : ℕ) : (2^j*(129*m))%31=0 ∨ (2^j*(129*m))%31=5 ∨
        (2^j*(129*m))%31=10 ∨ (2^j*(129*m))%31=20 ∨
        (2^j*(129*m))%31=9 ∨ (2^j*(129*m))%31=18 := by
      induction j with
      | zero => rcases hm with rfl|rfl|rfl <;> decide
      | succ j ih =>
        rw [pow_succ,show 2^j*2*(129*m)=2^j*(129*m)*2 by ring,Nat.mul_mod]; omega
    rw [hk,pow_add,show 2^4*2^k*(129*m)=16*(2^k*(129*m)) by ring,
      show 496=16*31 by decide,Nat.mul_mod_mul_left]
    have := orb k
    omega

theorem clearance (n j m : ℕ) (hm : member m) :
    Int.fract (2^j*((m:ℝ)*r n)) ≤ 2/3 := by
  let q := Q n
  have qr : (1024:ℝ)≤q := by exact_mod_cast qlo n
  have qp : (0:ℝ)<q := by linarith
  have mb : (m:ℝ)≤33 := by rcases hm with rfl|rfl|rfl <;> norm_num
  let a := (2:ℝ)^j*m/(124*q)
  let e := (2:ℝ)^j*m/(496*(q:ℝ)^3)
  have ep : 0≤e := by dsimp [e]; positivity
  have eq : (2:ℝ)^j*(m*r n)=a+e := by unfold r; dsimp [a,e,q]; ring
  by_cases pre : j<3*I n
  · have bud : (2:ℝ)^j*2≤(q:ℝ)^3 := by
      have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤3*I n by omega)
      rw [pow_succ,show 3*I n=I n*3 by omega,pow_mul] at t; simpa [q,Q] using t
    have eb : e≤33/992 := by
      dsimp [e]; apply (div_le_iff₀ (by positivity)).mpr
      have := mul_le_mul_of_nonneg_left mb (show 0≤(2:ℝ)^j by positivity)
      linarith
    have bound : Int.fract a≤3/5 := by
      by_cases early : j<I n+2
      · have bud2 : (2:ℝ)^j*2≤(q:ℝ)*4 := by
          have t := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j+1≤I n+2 by omega)
          norm_num [q,Q,pow_add,pow_succ] at t ⊢; linarith
        have ab : a≤3/5 := by
          dsimp [a]; apply (div_le_iff₀ (by positivity)).mpr
          have := mul_le_mul_of_nonneg_left mb (show 0≤(2:ℝ)^j by positivity)
          linarith
        have fl : (0:ℝ)≤(⌊a⌋:ℤ) := by
          exact_mod_cast Int.floor_nonneg.mpr (show 0≤a by dsimp [a]; positivity)
        unfold Int.fract; linarith
      · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show I n+2≤j by omega)
        have ae : a=((2^s*m:ℕ):ℝ)/31 := by
          dsimp [a]; rw [hs,pow_add,pow_add]; push_cast; dsimp [q,Q]; push_cast; field_simp; ring
        rw [ae,show (31:ℝ)=((31:ℕ):ℝ) by norm_num,Int.fract_div_natCast_eq_div_natCast_mod]
        rcases mod31 m s hm with h|h|h|h|h|h <;> rw [h] <;> norm_num
    have spl : a+e=Int.fract a+e+(⌊a⌋:ℤ) := by rw [Int.fract]; ring
    rw [eq,spl,Int.fract_add_intCast,Int.fract_eq_self.mpr
      ⟨by linarith [Int.fract_nonneg a],by linarith⟩]
    linarith
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show 3*I n≤j by omega)
    have scale : (2:ℝ)^j=(q:ℝ)^3*2^s := by
      rw [hs,pow_add,show 3*I n=I n*3 by omega,pow_mul]; simp [q,Q]
    have modq : q^2%124=32 := by rw [pow_two,Nat.mul_mod,qres n]
    let u := q^2/124
    have ui : q^2=124*u+32 := by dsimp [u]; omega
    have ur : (q:ℝ)^2=124*u+32 := by exact_mod_cast ui
    have ph : (q:ℝ)^3*r n=(u:ℝ)+129/496 := by
      unfold r; change (q:ℝ)^3*(1/(124*q)+1/(496*(q:ℝ)^3))=_
      field_simp; nlinarith only [ur]
    have congr : (2:ℝ)^j*(m*r n)=((2^s*(129*m):ℕ):ℝ)/496+((2^s*m*u:ℕ):ℝ) := by
      rw [scale]; push_cast
      calc
        _ = (2:ℝ)^s*m*((q:ℝ)^3*r n) := by ring
        _ = _ := by rw [ph]; ring
    rw [congr,Int.fract_add_natCast,show (496:ℝ)=((496:ℕ):ℝ) by norm_num,
      Int.fract_div_natCast_eq_div_natCast_mod]
    have bd : (((2^s*(129*m))%496:ℕ):ℝ)≤328 := by exact_mod_cast late_residue m s hm
    linarith

theorem avoid (n j m : ℕ) (hm : member m) (hj : j≤5*I n+1) :
    ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  obtain ⟨pos,small,_⟩ := pert n
  let a := (2:ℝ)^j*(m*r n)
  let e := (2:ℝ)^j*m*(x n-r n)
  have ep : 0≤e := by dsimp [e]; positivity
  have hi : Int.fract a≤2/3 := clearance n j m hm
  have b : (2:ℝ)^j≤(Q n:ℝ)^5*2 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    rw [pow_succ,show 5*I n=I n*5 by omega,pow_mul] at h; simpa [Q] using h
  have m33 : (m:ℝ)≤33 := by rcases hm with rfl|rfl|rfl <;> norm_num
  have c := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m33 (show 0≤(2:ℝ)^j by positivity)) pos.le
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

theorem finalPhase (n k m : ℕ) :
    Int.fract ((2:ℝ)^(5*I n+k)*(m*r n))=(((2^k*m*10)%31:ℕ):ℝ)/31 := by
  let q := Q n
  have qr : (0:ℝ)<q := by exact_mod_cast (show 0<q by have h:=qlo n; dsimp [q]; omega)
  have modQ (j : ℕ) : Q j%496=32 := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [show Q (j+1)=Q j*32 by
        unfold Q I; rw [show 5*(j+1+2)=5*(j+2)+5 by omega,pow_add]; norm_num]
      rw [Nat.mul_mod,ih]
  have mds : q^2%496=32 := by rw [pow_two,Nat.mul_mod,modQ n]
  let v := q^2/496
  have vr : (q:ℝ)^2=496*v+32 := by
    exact_mod_cast (show q^2=496*v+32 by dsimp [v]; omega)
  let u := 1984*v^2+257*v+8
  have phase : (q:ℝ)^5*r n=(u:ℝ)+10/31 := by
    unfold r; change (q:ℝ)^5*(1/(124*q)+1/(496*(q:ℝ)^3))=(u:ℝ)+10/31
    have qnz : (q:ℝ)≠0 := qr.ne'
    have f : (q:ℝ)^5*(1/(124*q)+1/(496*(q:ℝ)^3))=(4*((q:ℝ)^2)^2+(q:ℝ)^2)/496 := by
      field_simp; ring
    rw [f,vr]; dsimp [u]; push_cast; ring
  have sc : (2:ℝ)^(5*I n+k)=(q:ℝ)^5*2^k := by
    rw [pow_add, show 5*I n=I n*5 by omega,pow_mul]; simp [q,Q]
  have ph : (2:ℝ)^(5*I n+k)*(m*r n)=((2^k*m*10:ℕ):ℝ)/31+((2^k*m*u:ℕ):ℝ) := by
    rw [sc]; push_cast
    calc
      _ = (2:ℝ)^k*m*((q:ℝ)^5*r n) := by ring
      _ = _ := by rw [phase]; ring
  rw [ph,Int.fract_add_natCast,show (31:ℝ)=((31:ℕ):ℝ) by norm_num,
    Int.fract_div_natCast_eq_div_natCast_mod]

theorem lastSteps (n k m : ℕ) (hm : member m) (hk : 2≤k ∧ k≤4) :
    OccursAt 2 ((m:ℝ)*x n) [1,1] (5*I n+k) ↔ k=4 ∧ m=33 := by
  let delta := (x n-r n)*(Q n:ℝ)^5
  obtain ⟨pos,upper,lower⟩ := pert n
  have up : delta<1/800 := by dsimp [delta]; linarith only [upper]
  have lo : 1/1000<delta := by dsimp [delta]; linarith only [lower]
  let a := (2:ℝ)^(5*I n+k)*(m*r n)
  have eq : (2:ℝ)^(5*I n+k)*(m*x n) =
      (Int.fract a+(2:ℝ)^k*m*delta)+(⌊a⌋:ℤ) := by
    calc
      _ = a+(2:ℝ)^k*m*delta := by
        dsimp [a,delta,Q]; push_cast
        rw [pow_add,show 5*I n=I n*5 by omega,pow_mul]; ring
      _ = _ := by rw [Int.fract]; ring
  have ph := finalPhase n k m
  change Int.fract a=_ at ph
  rw [HoleEntropyWall.occurs11_iff,eq,Int.fract_add_intCast,ph]
  obtain ⟨kl,ku⟩ := hk
  interval_cases k <;> rcases hm with rfl|rfl|rfl <;>
    norm_num <;>
    rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩] <;>
    first | (intro h; linarith only [h,up]) | (constructor <;> linarith only [up,lo])

/-- First binary occurrence for this family, with zero-based word starts. -/
theorem firstHit (n : ℕ) :
    OccursAt 2 (33*x n) [1,1] (5*I n+4) ∧
      ∀ j<5*I n+4, ∀ m : ℕ, member m → ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  refine ⟨by simpa using (lastSteps n 4 33 (Or.inr (Or.inr rfl)) (by decide)).2 ⟨rfl,rfl⟩,?_⟩
  intro j hj m hm
  by_cases early : j≤5*I n+1
  · exact avoid n j m hm early
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5*I n≤j by omega)
    rw [hk,lastSteps n k m hm (by omega)]
    omega

private theorem heightCoeff (q : ℕ) : |((-372*(q:ℤ):ℤ):ℝ)| ≤ 1024*(q:ℝ) := by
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
  have rootY : (3844:ℝ)*(3*x n)^2+((-372*(Q n:ℤ):ℤ):ℝ)*(3*x n)+9=0 := by
    unfold P at eq; push_cast; linear_combination 9*eq
  have hh : (H n:ℝ)=1024*(Q n:ℝ) := by simp [H,Q,pow_add]; ring
  have qp : (1024:ℝ)≤Q n := by exact_mod_cast qlo n
  have coeff : |((-372*(Q n:ℤ):ℤ):ℝ)|≤(H n:ℝ) := by
    rw [hh]; exact heightCoeff (Q n)
  obtain ⟨i,_,limit,hit⟩ := all (x n) 3844 (-372*(Q n:ℤ)) 9 (H n) irr (by decide)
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
  exact avoid n i m hm (by omega) occ

end NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeLower
