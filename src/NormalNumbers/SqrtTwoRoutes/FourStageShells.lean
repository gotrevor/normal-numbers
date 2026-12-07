/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveThirdsJoint

/-!
# Norm shells at the four truncations of the splice

Read `FiveThirdsJoint.lean` and `JointHeightNorm.lean`.

* `transfer`: one precision bound becomes a bound on the homogeneous quadratic at a rational.
* `firstQ`, `midQ`, `fullQ`: the truncations `1/S`, `1/S + 1/(4ST)`, and the full splice `midQ +
  1/(768STU)`.
* `truncations`, **`norm_shells`**: from two approximation bounds and the quadratic itself,
  simultaneous homogeneous norm bounds at `0`, `1/S`, `(4T + 1)/(4ST)` and the full rational.

**Weight.**  Removes every free intermediate-shell hypothesis from the four-stage argument.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageShells
open JointHeightNorm

/-- Transfer one precision bound to the homogeneous quadratic form at a rational. -/
theorem transfer {a b c p q : ℤ} {z H M L : ℝ}
    (root : (a:ℝ)*z^2+b*z+c=0) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H)
    (qp : 0<q) (lp : 1≤L) (err : |z-(p:ℝ)/q| * L ≤ M) :
    |((value a b c p q : ℤ):ℝ)| * L ≤ (3+M)*H*M*(q:ℝ)^2 := by
  have mag := abs_nonneg (z-(p:ℝ)/q)
  have dil := mul_le_mul_of_nonneg_left lp mag
  have bound : |(p:ℝ)/q-z| ≤ M := by rw [abs_sub_comm]; linarith
  have lip := FiveThirdsJoint.quad_lipM root ha hb hc bound
  rw [abs_sub_comm ((p:ℝ)/q) z] at lip
  rw [PairHeightNorm.value_cast a b c p q (by omega),abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hp : 0 ≤ (3+M)*H := mul_nonneg (by linarith) ((abs_nonneg _).trans ha)
  have step := mul_le_mul_of_nonneg_left err hp
  have v := mul_le_mul_of_nonneg_right lip (by linarith : 0≤L)
  calc
    _ = (q:ℝ)^2*(|(a:ℝ)*((p:ℝ)/q)^2+b*((p:ℝ)/q)+c| * L) := by ring
    _ ≤ (q:ℝ)^2*((3+M)*H*M) := mul_le_mul_of_nonneg_left (by linarith only [step,v]) (sq_nonneg _)
    _ = _ := by ring

/-- Exact stages of the normalized three-term approximation. -/
noncomputable def firstQ (S : ℝ) := 1/S
noncomputable def midQ (S T : ℝ) := firstQ S + 1/(4*S*T)
noncomputable def fullQ (S T U : ℝ) := midQ S T + 1/(768*S*T*U)

/-- The full approximation gives simultaneous errors at all four truncations. -/
theorem truncations {z S T U M : ℝ} (s : 1≤S) (t : 1≤T) (u : 1≤U)
    (h : |z-fullQ S T U| * (S*T*U)≤M) :
    |z| * S ≤ M+2 ∧ |z-firstQ S| * (S*T)≤M+2 ∧ |z-midQ S T| * (S*T*U)≤M+2 := by
  have sp : 0<S := by linarith
  have tp : 0<T := by linarith
  have up : 0<U := by linarith
  have weak (R : ℝ) (r : R ≤ S*T*U) : |z-fullQ S T U| * R ≤ M :=
    (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans h
  have st : S≤S*T := by simpa using mul_le_mul_of_nonneg_left t sp.le
  have stu : S*T≤S*T*U := by simpa using mul_le_mul_of_nonneg_left u (mul_pos sp tp).le
  have base : 0≤fullQ S T U := by unfold fullQ midQ firstQ; positivity
  have q : fullQ S T U*S = 1+1/(4*T)+1/(768*T*U) := by
    unfold fullQ midQ firstQ; field_simp
  have tail₁ : (fullQ S T U-firstQ S)*(S*T) = 1/4+1/(768*U) := by
    unfold fullQ midQ; field_simp; ring
  have tail₂ : (fullQ S T U-midQ S T)*(S*T*U) = 1/768 := by
    unfold fullQ; field_simp; ring
  have er (w R C : ℝ) (rp : 0≤R) (r : R≤S*T*U) (wp : 0≤fullQ S T U-w)
      (v : (fullQ S T U-w)*R≤C) : |z-w| * R ≤ M+C := by
    have tri := abs_sub_le z (fullQ S T U) w
    rw [abs_of_nonneg wp] at tri
    linarith only [mul_le_mul_of_nonneg_right tri rp, weak R r,v]
  have third : 1/(768*U) ≤ (1:ℝ)/768 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have extra : 1/(768*T*U) ≤ (1:ℝ)/768 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith only [mul_le_mul t u (by norm_num) tp.le]
  have quarter : 1/(4*T) ≤ (1:ℝ)/4 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  refine ⟨?_,?_,?_⟩
  · simpa using er 0 S 2 sp.le (st.trans stu) (by simpa using base) (by rw [sub_zero,q]; linarith)
  · apply er _ _ _ (mul_pos sp tp).le stu (by
      unfold fullQ midQ
      linarith [show 0≤1/(4*S*T) by positivity,show 0≤1/(768*S*T*U) by positivity])
    rw [tail₁]; linarith
  · apply er _ _ _ (by positivity) le_rfl (by
      unfold fullQ; linarith [show 0≤1/(768*S*T*U) by positivity])
    rw [tail₂]; norm_num

/-- Polynomial values at the four rational truncations are simultaneously small.
The right-hand factor is linear in the height for every fixed padding constant M. -/
theorem norm_shells {z H M E : ℝ} {S T U a b c : ℤ}
    (s : 1≤S) (t : 1≤T) (u : 1≤U) (ep : 1≤E)
    (root : (a:ℝ)*z^2+b*z+c=0) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H)
    (near : |z-fullQ S T U| * ((S:ℝ)*T*U) ≤ M) (endNear : |z-fullQ S T U| * E≤M) :
    let K := (3+(M+2))*H*(M+2)
    |(c:ℝ)| * S ≤ K ∧
    |((value a b c 1 S : ℤ):ℝ)| * ((S:ℝ)*T) ≤ K*(S:ℝ)^2 ∧
    |((value a b c (4*T+1) (4*T*S) : ℤ):ℝ)| * ((S:ℝ)*T*U) ≤ K*(4*T*S:ℝ)^2 ∧
    |((value a b c (192*U*(4*T+1)+1) (768*S*T*U) : ℤ):ℝ)| * E ≤ K*(768*S*T*U:ℝ)^2 := by
  intro K
  have sr : (1:ℝ)≤S := by exact_mod_cast s
  have tr : (1:ℝ)≤T := by exact_mod_cast t
  have ur : (1:ℝ)≤U := by exact_mod_cast u
  obtain ⟨e0,e1,e2⟩ := truncations sr tr ur near
  have st : (1:ℝ)≤(S:ℝ)*T := one_le_mul_of_one_le_of_one_le sr tr
  have stu := one_le_mul_of_one_le_of_one_le st ur
  have i0 := transfer (p:=0) (q:=1) root ha hb hc (by decide) sr (by simpa using e0)
  have i1 := transfer (p:=1) (q:=S) root ha hb hc (by omega) st
    (by simpa [firstQ] using e1)
  have mEq : ((4*T+1:ℤ):ℝ)/((4*T*S:ℤ):ℝ)=midQ S T := by
    push_cast; unfold midQ firstQ; field_simp
  have fEq : ((192*U*(4*T+1)+1:ℤ):ℝ)/((768*S*T*U:ℤ):ℝ)=fullQ S T U := by
    push_cast; unfold fullQ midQ firstQ; field_simp; ring
  have i2 := transfer (M:=M+2) (p:=4*T+1) (q:=4*T*S) root ha hb hc (by positivity) stu
    (by rw [mEq]; exact e2)
  have i3 := transfer (p:=192*U*(4*T+1)+1) (q:=768*S*T*U) root ha hb hc
    (by positivity) ep (show |z-_| * E ≤ M+2 by rw [fEq]; linarith)
  refine ⟨?_,i1,?_,?_⟩
  · simpa [value,K] using i0
  · push_cast at i2; exact i2
  · push_cast at i3; exact i3

end NormalNumbers.SqrtTwoRoutes.FourStageShells
