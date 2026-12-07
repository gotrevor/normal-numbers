/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskChecker

/-!
# Kernel certificate for `TrioMaskWords` at `k = 8`, `B = 21`

Eight chunks of seven five-code masks `M₁` each (`decide +kernel`, about 12 s and 3.7 GB per
chunk), combined in `check8`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioMaskCheck8

open NormalNumbers.SqrtTwoRoutes.TrioMaskChecker

/-- The masks of chunk `i`. -/
def part (i : Nat) : List Nat := (five.drop (7 * i)).take 7

theorem five_eq : five = part 0 ++ part 1 ++ part 2 ++ part 3 ++ part 4 ++ part 5 ++ part 6 ++
    part 7 := by decide

theorem c0 : (part 0).all (checkAt 8 21) = true := by decide +kernel

theorem c1 : (part 1).all (checkAt 8 21) = true := by decide +kernel

theorem c2 : (part 2).all (checkAt 8 21) = true := by decide +kernel

theorem c3 : (part 3).all (checkAt 8 21) = true := by decide +kernel

theorem c4 : (part 4).all (checkAt 8 21) = true := by decide +kernel

theorem c5 : (part 5).all (checkAt 8 21) = true := by decide +kernel

theorem c6 : (part 6).all (checkAt 8 21) = true := by decide +kernel

theorem c7 : (part 7).all (checkAt 8 21) = true := by decide +kernel

/-- **The `k = 8` certificate.** -/
theorem check8 : check 8 21 = true := by
  unfold check
  rw [five_eq]
  simp only [List.all_append, c0, c1, c2, c3, c4, c5, c6, c7, Bool.and_self]

/-- Teeth: the bound `20` fails. -/
theorem not_check8_20 : check 8 20 = false := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.TrioMaskCheck8
