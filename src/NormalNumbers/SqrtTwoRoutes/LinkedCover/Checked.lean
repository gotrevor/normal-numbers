/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LinkedCover.State00All
import NormalNumbers.SqrtTwoRoutes.LinkedCover.State01All
import NormalNumbers.SqrtTwoRoutes.LinkedCover.State10All
import NormalNumbers.SqrtTwoRoutes.LinkedCover.State11All

/-! Linked 15-bit cover (edge E5): the assembled kernel-checked cover `real_cover`. -/
namespace NormalNumbers.SqrtTwoRoutes.LinkedCover
/-- Exact rational interval cover for all four possible preceding-bit states. -/
theorem sibling_cover (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    Covers i j (32768*lower) (32768*upper i j) := by
  interval_cases i <;> interval_cases j
  · exact state00
  · exact state01
  · exact state10
  · exact state11


noncomputable def realSlope : ℝ := 21664330 / 16777216
noncomputable def realHi (i j : ℕ) : ℝ := realSlope*(2-i)/3+(2-j)/3-1/25

private theorem upper_scale (i j : ℕ) (hi : i≤1) (hj : j≤1) :
    (upper i j : ℝ) = den*realHi i j := by
  interval_cases i <;> interval_cases j <;> norm_num [upper,den,slope,lower,realHi,realSlope]

private theorem unpack_usable {i j a b : ℕ} {R : ℝ}
    (h : usable i j a b (32768*R*den)) :
    allowed i a ∧ allowed j b ∧ a%2=(b/2)%2 ∧
    realSlope*a+b+1/25+6/1000 ≤ 32768*R ∧
    32768*R ≤ realSlope*a+b+realHi (a%2) (b%2)-6/1000 := by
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
    (hl : 1/25≤R) (hr : R≤realHi i j) :
    ∃ a b c d : ℕ, a≠c ∧
      (allowed i a ∧ allowed j b ∧ a%2=(b/2)%2 ∧
       realSlope*a+b+1/25+6/1000 ≤ 32768*R ∧
       32768*R ≤ realSlope*a+b+realHi (a%2) (b%2)-6/1000) ∧
      (allowed i c ∧ allowed j d ∧ c%2=(d/2)%2 ∧
       realSlope*c+d+1/25+6/1000 ≤ 32768*R ∧
       32768*R ≤ realSlope*c+d+realHi (c%2) (d%2)-6/1000) := by
  have hleft : ((32768*lower:ℕ):ℝ) ≤ 32768*R*den := by
    norm_num [lower,den]; linarith
  have hright : 32768*R*den ≤ ((32768*upper i j:ℕ):ℝ) := by
    push_cast
    rw [upper_scale i j hi hj]
    norm_num [den]; linarith
  obtain ⟨a,b,c,d,hac,h1,h2⟩ := sibling_cover i j hi hj _ hleft hright
  exact ⟨a,b,c,d,hac,unpack_usable h1,unpack_usable h2⟩


end NormalNumbers.SqrtTwoRoutes.LinkedCover
