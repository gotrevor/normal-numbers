/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageEqualScales
import NormalNumbers.SqrtTwoRoutes.OneThirtyoneThirtythreeLower

/-!
# A second explicit lower family for `{1, 31, 33}`

Read `FourStageEqualScales.lean` and `OneThirtyoneThirtythreeLower.lean`.

* `mid`, `y`, `disc`, `z`, `x`: for `I = 5(n + 2)`, `Q = 2^I`, `z` the positive root of the pinned
  form at `S = Q`, and `x = z/124`.
* `root`, `perturbation`, `residue`, `suffix`, `clearance`, `finalPhase`, `avoid`, `lastSteps`.
* **`firstHit`**: the earliest `11` across `x, 31x, 33x` starts at `5I + 9`, in `33x`.
* **`height`**: the `3x` polynomial has height at most `2^17 Q`.

**Weight.**  An independent lower mechanism at coefficient `5`, not a higher global lower endpoint;
the bracket is `[5, 7]` (`FourStageSeven.uniform_seven`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageEqualFamily
open NormalNumbers TriplePin
open OneThirtyoneThirtythreeLower (I Q qlo member)

/-- At equal first and second scales, the middle rational is within one unit
of the quadratic form after the denominator is squared. -/
noncomputable def mid (n : ℕ) : ℝ := (4*(Q n:ℝ)+1)/(4*(Q n:ℝ)^2)
noncomputable def y (n : ℕ) : ℝ := mid n/124
def disc (n : ℕ) : ℕ := (16*Q n+4)^2+64
noncomputable def z (n : ℕ) : ℝ :=
  (Real.sqrt (disc n:ℝ)-(16*(Q n:ℝ)-12))/(2*(8*(Q n:ℝ)-1))
noncomputable def x (n : ℕ) : ℝ := z n/124

theorem root (n : ℕ) :
    0<z n ∧ (8*(Q n:ℝ)-1)*(z n)^2+(16*(Q n:ℝ)-12)*z n-16=0 ∧ Irrational (3*x n) := by
  let q := Q n
  let w := Real.sqrt (disc n:ℝ)
  have qr : (1024:ℝ)≤q := by exact_mod_cast qlo n
  have qn : 1024≤q := qlo n
  have w0 : 0≤w := Real.sqrt_nonneg _
  have w2 : w^2=(16*(q:ℝ)+4)^2+64 := by
    dsimp [w]; rw [Real.sq_sqrt (by positivity)]; unfold disc; push_cast; rfl
  have wp : 16*(q:ℝ)+4<w := by
    by_contra! low
    have u := mul_self_le_mul_self w0 low
    nlinarith only [u,w2]
  have den : 0 < 2*(8*(q:ℝ)-1) := by linarith
  have id : z n*(2*(8*(q:ℝ)-1))=w-(16*(q:ℝ)-12) := by
    unfold z; exact div_mul_cancel₀ _ den.ne'
  have ns : ¬IsSquare (disc n) := by
    rintro ⟨v,hv⟩
    change (16*q+4)^2+64=v*v at hv
    by_cases near : v≤16*q+4
    · nlinarith only [Nat.mul_self_le_mul_self near,hv]
    · have h : 16*q+5≤v := by omega
      nlinarith only [Nat.mul_self_le_mul_self h,hv,qn]
  refine ⟨by unfold z; exact div_pos (by change 0<w-(16*(q:ℝ)-12); linarith) den,?_,?_⟩
  · change (8*(q:ℝ)-1)*(z n)^2+(16*(q:ℝ)-12)*z n-16=0
    apply (mul_left_cancel₀ (by linarith : 4*(8*(q:ℝ)-1)≠0))
    linear_combination (2*(8*(q:ℝ)-1)*z n+(16*(q:ℝ)-12)+w)*id+w2
  · rintro ⟨r,hr⟩
    apply (irrational_sqrt_natCast_iff.mpr ns)
    refine ⟨(124/3*r)*(2*(8*(q:ℚ)-1))+(16*(q:ℚ)-12),?_⟩
    push_cast
    change (r:ℝ)=3*(z n/124) at hr
    change _=w
    rw [hr]; linarith only [id]

theorem perturbation (n : ℕ) :
    0<x n-y n ∧ (x n-y n)*(30800*(Q n:ℝ)^5)<1 ∧ 1<(x n-y n)*(33500*(Q n:ℝ)^5) := by
  let q : ℝ := Q n
  let m := mid n
  let w := z n
  let A := 8*q-1
  let B := 16*q-12
  let den := A*(w+m)+B
  have qr : 1024≤q := by dsimp only [q]; exact_mod_cast qlo n
  have qp : 0<q := by linarith
  obtain ⟨wp,eq,_⟩ := root n
  change A*w^2+B*w-16=0 at eq
  change 0<w at wp
  have ap : 0<A := by dsimp [A]; linarith
  have bp : 12*q≤B := by dsimp [B]; linarith
  have wcap : q*w≤2 := by
    nlinarith only [eq,mul_nonneg ap.le (sq_nonneg w),mul_le_mul_of_nonneg_right bp wp.le]
  have midEq : m*(4*q^2)=4*q+1 := by
    change (4*q+1)/(4*q^2)*(4*q^2)=_; exact div_mul_cancel₀ _ (by positivity)
  have mp : 0 < m := by dsimp [m,mid,q]; positivity
  have mcap : q*m≤2 := by
    apply (mul_le_mul_iff_left₀ qp).mp; nlinarith only [midEq,qr]
  have ev : (4*q^2)^2*(A*m^2+B*m-16)= -1 := by
    have iso := FourStageEqualScales.unit_form (Q n:ℤ)
    have rr := congrArg (Int.cast : ℤ → ℝ) iso
    unfold JointHeightNorm.value at rr; push_cast at rr
    change A*(4*q+1)^2+B*(4*q+1)*(4*q^2)+(-16)*(4*q^2)^2= -1 at rr
    rw [←midEq] at rr
    linarith only [rr]
  have delta : (x n-y n)*(1984*q^4)*den=1 := by
    dsimp [x,y]; change (w/124-m/124)*(1984*q^4)*den=1
    dsimp [den]
    linear_combination (4*q^2)^2*eq-ev
  have lo : 16*q-12≤den := by
    dsimp [den,B]; linarith only [mul_nonneg ap.le (add_nonneg wp.le mp.le)]
  have hi : den≤16*q+32 := by
    dsimp [den,A,B]; linarith only [wcap,mcap,wp,mp]
  have pos : 0<x n-y n := by
    by_contra! neg
    have bd := mul_nonpos_of_nonpos_of_nonneg neg (show 0≤(1984*q^4)*den by
      have dn : 0≤den := by linarith
      exact mul_nonneg (by positivity) dn)
    linarith only [bd,delta]
  have cand : 0 < (x n-y n)*q^4 := mul_pos pos (by positivity)
  change 0<x n-y n ∧ (x n-y n)*(30800*q^5)<1 ∧ 1<(x n-y n)*(33500*q^5)
  have left : 30800*q<1984*den := by linarith only [lo,qr]
  have right : 1984*den<33500*q := by linarith only [hi,qr]
  exact ⟨pos,by linarith only [delta,mul_lt_mul_of_pos_left left cand],
    by linarith only [delta,mul_lt_mul_of_pos_left right cand]⟩

theorem residue (n : ℕ) : ∃ k : ℕ, Q n=31*k+1 := by
  have h := OneThirtyoneThirtythreeLower.qres n
  exact ⟨4*(Q n/124)+1,by omega⟩

/-- Deleting one period-five segment from the previously certified rational
preserves every remaining phase. -/
theorem suffix (n j m : ℕ) (hj : I n+2≤j) :
    Int.fract ((2:ℝ)^j*(m*y n)) =
    Int.fract ((2:ℝ)^(j+I n)*(m*OneThirtyoneThirtythreeLower.r n)) := by
  obtain ⟨v,hv⟩ := residue n
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hj
  have qp : (0:ℝ)<Q n := by exact_mod_cast (show 0<Q n by have := qlo n; omega)
  have vr : (Q n:ℝ)=31*v+1 := by exact_mod_cast hv
  have id : (2:ℝ)^(j+I n)*(m*OneThirtyoneThirtythreeLower.r n) =
      (2:ℝ)^j*(m*y n)+((2^i*m*v:ℕ):ℝ) := by
    rw [pow_add,hi,pow_add,pow_add]
    unfold y mid OneThirtyoneThirtythreeLower.r
    rw [show (2:ℝ)^I n=(Q n:ℝ) by simp [Q]]
    push_cast
    field_simp
    rw [vr]; ring
  rw [id,Int.fract_add_natCast]

theorem clearance (n j m : ℕ) (hm : member m) : Int.fract ((2:ℝ)^j*(m*y n)) ≤ 2/3 := by
  by_cases h : I n+2≤j
  · rw [suffix n j m h]
    exact OneThirtyoneThirtythreeLower.clearance n _ _ hm
  have lim : (2:ℝ)^j≤2*(Q n:ℝ) := by
    have d := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show j≤I n+1 by omega)
    simpa [Q,pow_succ,mul_comm] using d
  have mb : (m:ℝ)≤33 := by rcases hm with rfl|rfl|rfl <;> norm_num
  have qr : (1024:ℝ)≤Q n := by exact_mod_cast qlo n
  have qp : (0:ℝ)<Q n := by linarith
  have y0 : 0≤y n := by unfold y mid; positivity
  have xy := mul_le_mul lim mb (show (0:ℝ) ≤ m by positivity) (by positivity)
  have cap : (2:ℝ)^j*(m*y n) ≤ 2/3 := by
    have bound := mul_le_mul_of_nonneg_right xy y0
    have goal : (2*(Q n:ℝ)*33)*y n ≤ 2/3 := by
      unfold y mid; field_simp
      nlinarith only [mul_le_mul_of_nonneg_right qr qp.le,qp]
    linarith only [bound,goal]
  have fl := Int.floor_nonneg.mpr (show 0≤(2:ℝ)^j*(m*y n) by positivity)
  have flr : (0:ℝ)≤(⌊(2:ℝ)^j*(m*y n)⌋:ℤ) := by exact_mod_cast fl
  unfold Int.fract; linarith

theorem finalPhase (n k m : ℕ) :
    Int.fract ((2:ℝ)^(5*I n+k)*(m*y n))=(((2^k*m*10)%31:ℕ):ℝ)/31 := by
  have i0 : 1≤I n := by dsimp [I]; omega
  rw [suffix n _ m (by omega),show 5*I n+k+I n=5*I n+(I n+k) by omega,
    OneThirtyoneThirtythreeLower.finalPhase,pow_add]
  obtain ⟨v,hv⟩ := residue n
  change (((Q n*2^k*m*10)%31:ℕ):ℝ)/31=_
  rw [hv,show (31*v+1)*2^k*m*10=2^k*m*10+31*(v*2^k*m*10) by ring,Nat.add_mul_mod_self_left]

theorem avoid (n j m : ℕ) (hm : member m) (hj : j≤5*I n+6) :
    ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  obtain ⟨pos,small,_⟩ := perturbation n
  let a := (2:ℝ)^j*(m*y n)
  let e := (2:ℝ)^j*m*(x n-y n)
  have ep : 0≤e := by dsimp [e]; positivity
  have hi : Int.fract a≤2/3 := clearance n j m hm
  have b : (2:ℝ)^j≤(Q n:ℝ)^5*64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
    rw [pow_add,show 5*I n=I n*5 by omega,pow_mul] at h; norm_num [Q] at h ⊢; exact h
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

theorem lastSteps (n k m : ℕ) (hm : member m) (hk : 7≤k ∧ k≤9) :
    OccursAt 2 ((m:ℝ)*x n) [1,1] (5*I n+k) ↔ k=9 ∧ m=33 := by
  let delta := (x n-y n)*(Q n:ℝ)^5
  obtain ⟨pos,upper,lower⟩ := perturbation n
  have up : delta<1/30800 := by dsimp [delta]; linarith only [upper]
  have lo : 1/33500<delta := by dsimp [delta]; linarith only [lower]
  let a := (2:ℝ)^(5*I n+k)*(m*y n)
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
    OccursAt 2 (33*x n) [1,1] (5*I n+9) ∧
      ∀ j<5*I n+9, ∀ m : ℕ, member m → ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  refine ⟨by simpa using (lastSteps n 9 33 (Or.inr (Or.inr rfl)) (by decide)).2 ⟨rfl,rfl⟩,?_⟩
  intro j hj m hm
  by_cases early : j≤5*I n+6
  · exact avoid n j m hm early
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 5*I n≤j by omega)
    rw [hk,lastSteps n k m hm (by omega)]
    omega

/-- An explicit height bound in the same 3x convention as the uniform theorem. -/
theorem height (n : ℕ) :
    ∃ a b c : ℤ, a≠0 ∧
      (a:ℝ)*(3*x n)^2+b*(3*x n)+c=0 ∧
      |(a:ℝ)|≤2^17*(Q n:ℝ) ∧ |(b:ℝ)|≤2^17*(Q n:ℝ) ∧ |(c:ℝ)|≤2^17*(Q n:ℝ) := by
  have qn := qlo n
  have qr : (1024:ℝ)≤Q n := by exact_mod_cast qn
  have qi : (1024:ℤ)≤Q n := by exact_mod_cast qn
  let a : ℤ := 15376*(8*(Q n:ℤ)-1)
  let b : ℤ := 372*(16*(Q n:ℤ)-12)
  refine ⟨a,b,-144,by dsimp [a]; omega,?_,?_,?_,?_⟩
  · have eq := (root n).2.1
    dsimp [a,b,x]; push_cast
    linear_combination 9*eq
  · dsimp [a]; push_cast; apply abs_le.mpr; constructor <;> linarith only [qr]
  · dsimp [b]; push_cast; apply abs_le.mpr; constructor <;> linarith only [qr]
  · norm_num; linarith only [qr]

end NormalNumbers.SqrtTwoRoutes.FourStageEqualFamily
