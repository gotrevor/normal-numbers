/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EighthCover.State00All
import NormalNumbers.SqrtTwoRoutes.EighthCover.State01All
import NormalNumbers.SqrtTwoRoutes.EighthCover.State10All
import NormalNumbers.SqrtTwoRoutes.EighthCover.State11All

/-! Linked 16-bit cover (edge E5, the 1/8 link): the assembled kernel-checked cover
`real_cover`. -/
namespace NormalNumbers.SqrtTwoRoutes.EighthCover
/-- Exact rational interval cover for all four possible preceding-bit states. -/
theorem sibling_cover (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    Covers i j (65536*lower) (65536*upper i j) := by
  interval_cases i <;> interval_cases j
  · exact state00
  · exact state01
  · exact state10
  · exact state11


noncomputable def realSlope : ℝ := 49 / 64
noncomputable def realHi (i j : ℕ) : ℝ := (upper i j : ℝ)/2048

private theorem upper_scale (i j : ℕ) (hi : i≤1) (hj : j≤1) :
    (upper i j : ℝ) = den*realHi i j := by
  interval_cases i <;> interval_cases j <;> norm_num [upper,den,slope,lower,realHi,realSlope]

private theorem unpack_usable {i j a b : ℕ} {R : ℝ}
    (h : usable i j a b (65536*R*den)) :
    allowed i a ∧ allowed j b ∧ linked (a) (b) ∧
    realSlope*a+b+40/2048+1/2048 ≤ 65536*R ∧
    65536*R ≤ realSlope*a+b+realHi (a%2) (b%2)-1/2048 := by
  rcases h with ⟨ha,hb,hab,hl,hr⟩
  refine ⟨ha,hb,hab,?_,?_⟩
  · unfold leftEnd at hl; push_cast at hl
    norm_num [realSlope,den,slope,lower,margin] at hl ⊢
    linarith only [hl]
  · have hi : a%2≤1 := by omega
    have hj : b%2≤1 := by omega
    have hbound : margin ≤ upper (a%2) (b%2) := by
      generalize a%2=k at hi ⊢
      generalize b%2=l at hj ⊢
      interval_cases k <;> interval_cases l <;> decide
    have hsub : margin ≤ slope*a+den*b+upper (a%2) (b%2) := by omega
    rw [rightEnd,Nat.cast_sub hsub] at hr
    push_cast at hr
    rw [upper_scale _ _ hi hj] at hr
    norm_num [realSlope,den,slope,lower,margin] at hr ⊢
    linarith only [hr]

/-- The branching step before the bounded error from the square is subtracted. -/
theorem real_cover (i j : ℕ) (hi : i≤1) (hj : j≤1) (R : ℝ)
    (hl : 40/2048≤R) (hr : R≤realHi i j) :
    ∃ a b c d : ℕ, a≠c ∧
      (allowed i a ∧ allowed j b ∧ linked (a) (b) ∧
       realSlope*a+b+40/2048+1/2048 ≤ 65536*R ∧
       65536*R ≤ realSlope*a+b+realHi (a%2) (b%2)-1/2048) ∧
      (allowed i c ∧ allowed j d ∧ linked (c) (d) ∧
       realSlope*c+d+40/2048+1/2048 ≤ 65536*R ∧
       65536*R ≤ realSlope*c+d+realHi (c%2) (d%2)-1/2048) := by
  have hleft : ((65536*lower:ℕ):ℝ) ≤ 65536*R*den := by
    norm_num [lower,den]; linarith
  have hright : 65536*R*den ≤ ((65536*upper i j:ℕ):ℝ) := by
    push_cast
    rw [upper_scale i j hi hj]
    norm_num [den]; linarith
  obtain ⟨a,b,c,d,hac,h1,h2⟩ := sibling_cover i j hi hj _ hleft hright
  exact ⟨a,b,c,d,hac,unpack_usable h1,unpack_usable h2⟩


end NormalNumbers.SqrtTwoRoutes.EighthCover
