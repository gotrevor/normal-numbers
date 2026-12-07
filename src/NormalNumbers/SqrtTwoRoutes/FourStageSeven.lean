/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageAsymmetric
import NormalNumbers.SqrtTwoRoutes.FourStageSmallMiddle

/-!
# Uniform coefficient `7` for `{1, 31, 33}`

Read `FourStageAsymmetric.lean`, `FourStageSmallMiddle.lean` and `FourStageHeightTransfer.lean`.

* `form_seven`: `FormBound 165 7`, from `FourStageSmallMiddle.upper` when `T ≤ 8H` and
  `FourStageAsymmetric.upper` otherwise.
* **`uniform_seven`**: `HeightMenu.Uniform` for menu `{1, 31, 33}`, word `11`, `(15, 7, 817)`: for
  every quadratic irrational `x` with `H` the height of `3x`, every `[N, 15N + 7⌊log₂ H⌋ + 817)` has
  `11` in `x`, `31x` or `33x`.

**Weight.**  The leading unconditional upper for this menu: the best height coefficient lies in `[5,
7]` (lower `5` from `OneThirtyoneThirtythreeLower` and `FourStageEqualFamily`).  No recurrence of
`11` in `√2` alone, and no longer words.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageSeven
open NormalNumbers TriplePin RigidCert TwoFrequency OneThirtyoneThirtythreeWindow JointHeightNorm
open FourStageHeightTransfer FourStageWindowHeight ZeroStartTransfer

theorem form_seven : FormBound 165 7 := by
  intro a b c H E s t u S T U sd td ud ha hp ep sh th an first ln fnz mid last
  by_cases tiny : T≤8*H
  · have z := FourStageSmallMiddle.upper s t u sd td ud hp ep ha sh tiny ln fnz mid last
    exact z.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  by_cases big : 8*H≤U
  · have z :=
      FourStageResonance.upper s t u sd td ud hp ep ha sh th (by omega) big an first mid last
    have h57 : H^5≤H^7 := pow_le_pow_right₀ hp (by decide)
    nlinarith only [z,h57,show 0≤H^7 by positivity]
  exact FourStageAsymmetric.upper s t u sd td ud hp ep ha sh th (by omega) (by omega) an first fnz
    last

/-- In every quadratic irrational input, one of x,31x,33x has a binary 11
starting between N (inclusive) and 15N+7 floor(log₂ H)+817 (exclusive).
H bounds the coefficients of an integer quadratic vanishing at 3x. -/
theorem uniform_seven :
    HeightMenu.Uniform (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 15 7 817 := by
  have z := zero_of_form form_seven (by decide) (by decide)
  have zero : AtZero (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 7 817 := by
    convert z using 1 <;> norm_num
  simpa only [show (1:ℝ)+2*7=15 by norm_num] using (menu_uniform_iff menu [1,1] 7 817).mpr zero

end NormalNumbers.SqrtTwoRoutes.FourStageSeven
