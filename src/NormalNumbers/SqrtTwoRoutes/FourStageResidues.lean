/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PeriodicHeightNorm

/-!
# Dyadic residues of the four-stage splice

Read `PeriodicHeightNorm.lean` and `FourStageCompatibility.lean`.

* `next_residue`, `gain`: a prefix numerator `≡ 1` keeps the leading coefficient in the next two
  residue digits of the homogeneous quadratic.
* **`splice_gain`**: for `p = 192U(4T + 1) + 1`, `q = 768STU`, a common divisor `g ≥ 4|a|` of `4T`
  and `192U` gives `|P_hom(p, q)| ≥ (384U − 1)|a|`.
* `middle_alternative`: at the middle truncation the norm is `≥ 4T − |a|`, or equals `a` with `S ≤
  2|a|` when `S ∣ 4T`.
* `envelope`: the real exponent bookkeeping that turns the shells into exponent `9`.

**Weight.**  Conditional ingredients (shell hypotheses) of the four-stage upper bound; no resultant
hypothesis is needed.  Combined in `FourStageUpper`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageResidues
open JointHeightNorm

/-- A prefix numerator congruent to one preserves the leading coefficient
in the next two residue digits of the quadratic form. -/
theorem next_residue {a b c p q V g : ℤ} (gp : g ∣ p-1) (gq : g ∣ q) (gv : g ∣ V) :
    ∃ k : ℤ, value a b c (V*p+1) (V*q) = a+V*(2*a+g*k) := by
  obtain ⟨x,hx⟩ := gp
  obtain ⟨y,hy⟩ := gq
  obtain ⟨z,hz⟩ := gv
  refine ⟨2*a*x+b*y+z*value a b c p q,?_⟩
  rw [mul_comm V q, PeriodicHeightNorm.expand_dyadic]
  unfold JointHeightNorm.deriv
  linear_combination 2*a*V*hx + b*V*hy + V*value a b c p q*hz

private theorem centered (a g k : ℤ) (large : 4*|a| ≤ g) :
    2*|a| ≤ |2*a+g*k| := by
  by_cases zero : k=0
  · simp [zero,abs_mul]
  have k1 := Int.one_le_abs zero
  have gp : 0≤g := by linarith [abs_nonneg a]
  have big : g ≤ |g*k| := by
    rw [abs_mul,abs_of_nonneg gp]
    linarith only [mul_le_mul_of_nonneg_left k1 gp]
  have tri : |(2*a+g*k) - 2*a| ≤ |2*a+g*k| + |2*a| := abs_sub _ _
  rw [show 2*a+g*k-2*a=g*k by ring,abs_mul (2:ℤ) a] at tri
  norm_num only [abs_of_nonneg (by decide : (0:ℤ) ≤ 2)] at tri
  linarith

/-- Large common dyadic divisibility amplifies the last polynomial value
in proportion to the actual leading coefficient. -/
theorem gain {a b c p q V g : ℤ} (gp : g ∣ p-1) (gq : g ∣ q) (gv : g ∣ V)
    (large : 4*|a| ≤ g) (vp : 0 ≤ V) :
    (2*V-1)*|a| ≤ |value a b c (V*p+1) (V*q)| := by
  obtain ⟨k,hk⟩ := next_residue (a:=a) (b:=b) (c:=c) gp gq gv
  have mag := centered a g k large
  have tri : |(a+V*(2*a+g*k)) - a| ≤ |a+V*(2*a+g*k)| + |a| := abs_sub _ _
  rw [show a+V*(2*a+g*k)-a=V*(2*a+g*k) by ring,abs_mul,abs_of_nonneg vp] at tri
  rw [hk]
  linarith only [tri,mul_le_mul_of_nonneg_left mag vp]

/-- The actual normalized four-stage rational has numerator
192U(4T+1)+1 and denominator 768STU. -/
theorem splice_gain {a b c S T U g : ℤ}
    (gt : g ∣ 4*T) (gu : g ∣ 192*U) (large : 4*|a| ≤ g) (up : 0≤U) :
    (384*U-1)*|a| ≤ |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| := by
  have gp : g ∣ 4*T+1-1 := by simpa using gt
  have gq : g ∣ (4*T)*S := dvd_mul_of_dvd_left gt S
  have h := gain (a:=a) (b:=b) (c:=c) gp gq gu large (by omega)
  convert h using 1 <;> ring_nf

/-- At the preceding truncation either its norm is large, or it equals a
and divisibility forces the leading coefficient to have size at least S/2. -/
theorem middle_alternative {a b c S T : ℤ} (an : a≠0) (sp : 0<S)
    (st : S ∣ 4*T) (tp : 0≤T) :
    4*T-|a| ≤ |value a b c (4*T+1) (4*T*S)| ∨
      (value a b c (4*T+1) (4*T*S) = a ∧ S ≤ 2*|a|) := by
  obtain ⟨k,h⟩ := next_residue (a:=a) (b:=b) (c:=c) (p:=1) (q:=S) (g:=S)
    (by simp) (dvd_refl S) st
  simp only [mul_one] at h
  by_cases z : 2*a+S*k=0
  · right
    refine ⟨by simpa [z] using h,?_⟩
    have kn : k≠0 := by intro zero; simp [zero] at z; omega
    have sk := congrArg abs (show S*k = -(2*a) by linarith only [z])
    rw [abs_mul,abs_of_pos sp,abs_neg,abs_mul] at sk
    norm_num at sk
    linarith only [sk,mul_le_mul_of_nonneg_left (Int.one_le_abs kn) sp.le]
  · left
    rw [h]
    have tri : |a+4*T*(2*a+S*k)-a| ≤ |a+4*T*(2*a+S*k)| + |a| := abs_sub _ _
    rw [show a+4*T*(2*a+S*k)-a=4*T*(2*a+S*k) by ring,
      abs_mul (4*T),abs_of_nonneg (show 0≤4*T by omega)] at tri
    linarith only [tri,mul_le_mul_of_nonneg_left (Int.one_le_abs z) (show 0≤4*T by omega)]

/-- Exponent bookkeeping. The first two approximations put s ≤ h and t ≤ h+s.
For large t and u, the last residue gives a gain of u+v, where v is log₂|a|.
At the preceding truncation either its norm has size T, or |a| has size S.
C absorbs fixed dyadic scales and absolute constants. -/
theorem envelope {s t u e h v C : ℝ} (h0 : 0≤h) (c0 : 0≤C) (v0 : 0≤v)
    (first : s≤h+C) (second : t≤h+s+C)
    (last : e≤h+2*(s+t+u)+C)
    (pair : e ≤ max (2*h+3*(s+t)) (3*h+2*(s+t))+C)
    (both : h+C<t → h+C<u → e≤h+2*(s+t)+u-v+C)
    (middle : h+C<t → u≤h+s+C ∨ (s≤v+C ∧ u≤h+s+t-v+C)) :
    e≤9*h+16*C := by
  by_cases ts : t≤h+C
  · rcases max_cases (2*h+3*(s+t)) (3*h+2*(s+t)) with m|m <;> rw [m.1] at pair <;> linarith
  by_cases us : u≤h+C
  · linarith
  have endBound := both (lt_of_not_ge ts) (lt_of_not_ge us)
  rcases middle (lt_of_not_ge ts) with m|⟨m1,m2⟩ <;> linarith

end NormalNumbers.SqrtTwoRoutes.FourStageResidues
