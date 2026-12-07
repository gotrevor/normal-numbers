/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageSmallMiddle

/-!
# Equal scales `T = S`

Read `FourStageSmallMiddle.lean`.

* `unit_form`: the form `(8S − 1)z² + (16S − 12)z − 16` takes the value `−1` at the middle rational.
* **`pinned`**: for `T = S`, `H ≤ S²`, `U ≥ 64HS`, the quadratic is a multiple of that form.
* `detuned`, **`upper`**: hence `E ≤ H^5` there.

**Weight.**  Regime result, and the source of the explicit family in `FourStageEqualFamily`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageEqualScales
open JointHeightNorm

private theorem small_multiple {x q : ℤ} (div : q∣x) (small : |x|<q) : x=0 := by
  by_contra hn
  have d : q∣|x| := by
    by_cases h : 0≤x
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos (by omega)]; exact dvd_neg.mpr div
  exact (not_le_of_gt small) (Int.le_of_dvd (abs_pos.mpr hn) d)

/-- This form represents -1 at the middle rational for every S. -/
theorem unit_form (S : ℤ) : value (8*S-1) (16*S-12) (-16) (4*S+1) (4*S^2) = -1 := by
  unfold value; ring

/-- In a long final stage the middle value determines every coefficient of
the original form. The denominator is 4S² and 4S+1 is a unit modulo it. -/
theorem pinned {a b c H S U : ℤ} (hp : 1≤H) (sp : 0<S) (hs : H≤S^2)
    (ah : |a|≤H) (bh : |b|≤H) (late : 64*H*S≤U)
    (mid : |value a b c (4*S+1) (4*S^2)| * U ≤ H*S^2) :
    let L := value a b c (4*S+1) (4*S^2)
    a= -(8*S-1)*L ∧ b= -(16*S-12)*L ∧ c=16*L := by
  intro L
  change |L| * U≤H*S^2 at mid
  have cap : 64*|L|≤S := by
    apply (mul_le_mul_iff_left₀ (show 0<H*S by positivity)).mp
    nlinarith only [mid,mul_le_mul_of_nonneg_left late (abs_nonneg L)]
  let q := 4*S^2
  let p := 4*S+1
  have qp : 0<q := by dsimp [q]; positivity
  let A := a+(8*S-1)*L
  let B := b+(16*S-12)*L
  let C := c-16*L
  have vanish : A*p^2+B*p*q+C*q^2=0 := by
    have un := unit_form S
    change (8*S-1)*p^2+(16*S-12)*p*q+(-16)*q^2= -1 at un
    have id : a*p^2+b*p*q+c*q^2=L := rfl
    dsimp [A,B,C]
    linear_combination id+L*un
  have da : q∣A := by
    refine ⟨A*(12+32*S)-(1-8*S)*(B*p+C*q),?_⟩
    dsimp only [p,q] at *
    linear_combination (1-8*S)*vanish
  have little (x y : ℤ) (xh : |x|≤H) (yh : |y|≤16*S) : |x+y*L|<q := by
    have tri := abs_add_le x (y*L)
    rw [abs_mul] at tri
    dsimp [q]
    nlinarith only [tri,xh,hs,mul_le_mul_of_nonneg_right yh (abs_nonneg L),
      mul_le_mul_of_nonneg_right cap sp.le,sq_pos_of_pos sp]
  have az : A=0 := small_multiple da (little _ _ ah (abs_le.mpr ⟨by omega,by omega⟩))
  rw [az,zero_mul,zero_add] at vanish
  have lin : B*p+C*q=0 := by
    apply (mul_right_cancel₀ qp.ne')
    linear_combination vanish
  have db : q∣B := by
    refine ⟨4*B-(1-4*S)*C,?_⟩
    dsimp [p,q] at *
    linear_combination (1-4*S)*lin
  have bz : B=0 := small_multiple db (little _ _ bh (abs_le.mpr ⟨by omega,by omega⟩))
  rw [bz,zero_mul,zero_add] at lin
  have cz := (mul_eq_zero.mp lin).resolve_right qp.ne'
  dsimp [A] at az; dsimp [B] at bz; dsimp [C] at cz
  exact ⟨by linarith only [az],by linarith only [bz],by linarith only [cz]⟩

/-- The formal matching scale would be U=S³/3. Dyadic scales leave enough room
to absorb the lower-order terms in the exact derivative. -/
theorem detuned (s u : ℕ) (S U : ℤ) (sd : S=2^s) (ud : U=2^u) :
    16*U ≤ |64*S^3+16*S^2+8*S-2-192*U| := by
  have sp : 1≤S := by rw [sd]; exact one_le_pow₀ (by decide)
  have up : 1≤U := by rw [ud]; exact one_le_pow₀ (by decide)
  have p3 : S^3=2^(3*s) := by rw [sd,←pow_mul,Nat.mul_comm]
  have ss : S≤S^3 := by simpa using pow_le_pow_right₀ sp (show 1≤3 by decide)
  have s2 : S^2≤S^3 := pow_le_pow_right₀ sp (by decide)
  by_cases h : 3*s≤1+u
  · have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) h
    rw [←p3,pow_add,←ud,pow_one] at cap
    exact le_trans (by linarith only [cap,ss,s2]) (neg_le_abs _)
  · have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 2+u≤3*s by omega)
    rw [←p3,pow_add,←ud] at cap
    norm_num at cap
    exact le_trans (by linarith only [cap,sp,up,sq_nonneg S]) (le_abs_self _)

/-- For T=S with a sufficiently long final stage and H ≤ S², the original
quadratic satisfies the coefficient-five estimate (for S ≤ H). -/
theorem upper {a b c H E S U : ℤ} (s u : ℕ) (sd : S=2^s) (ud : U=2^u)
    (hp : 1≤H) (ep : 0<E) (sh : S≤H) (hs : H≤S^2) (ah : |a|≤H) (bh : |b|≤H)
    (late : 64*H*S≤U) (ln : value a b c (4*S+1) (4*S^2)≠0)
    (mid : |value a b c (4*S+1) (4*S^2)| * U≤H*S^2)
    (last : E*|value a b c (192*U*(4*S+1)+1) (768*S*S*U)|≤H*(S*S*U)^2) :
    E≤H^5 := by
  have sp : 0<S := by rw [sd]; positivity
  have up : 0<U := by rw [ud]; positivity
  let L := value a b c (4*S+1) (4*S^2)
  have el := pinned hp sp hs ah bh late mid
  obtain ⟨ea,eb,ec⟩ := el
  change a= -(8*S-1)*L at ea
  change b= -(16*S-12)*L at eb
  change c=16*L at ec
  let D := 64*S^3+16*S^2+8*S-2-192*U
  let F₀ := 8*S-1+192*U*D
  have fEq : value a b c (192*U*(4*S+1)+1) (768*S*S*U) = -L*F₀ := by
    unfold value F₀ D
    linear_combination (192*U*(4*S+1)+1)^2*ea +
      (192*U*(4*S+1)+1)*(768*S*S*U)*eb + (768*S*S*U)^2*ec
  have gap : 16*U≤|D| := detuned s u S U sd ud
  have tri := abs_sub F₀ (8*S-1)
  rw [show F₀-(8*S-1)=192*U*D by dsimp [F₀]; ring,abs_mul,abs_of_pos (by omega : 0<192*U),
    abs_of_nonneg (by omega : 0≤8*S-1)] at tri
  have sq : U^2 ≤ |F₀| := by
    nlinarith only [tri,mul_le_mul_of_nonneg_left gap up.le,late,
      mul_le_mul_of_nonneg_right hp sp.le,mul_le_mul_of_nonneg_left (show 1≤U by omega) up.le,up]
  have mag := mul_le_mul (Int.one_le_abs ln) sq (sq_nonneg U) (abs_nonneg L)
  rw [fEq,abs_mul,abs_neg] at last
  have cut : E≤H*S^4 := by
    apply (mul_le_mul_iff_left₀ (show 0<U^2 by positivity)).mp
    nlinarith only [last,mul_le_mul_of_nonneg_left mag ep.le]
  calc
    E ≤ H*S^4 := cut
    _ ≤ H*H^4 := by gcongr
    _ = H^5 := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageEqualScales
