/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FullDictChecker

/-!
# Kernel certificate chunk B for `FullDictWords` at `(w, k, B) = (5, 7, 119)`

`checkA 5 7 119 a` for `a = 8, ..., 15` (`decide +kernel`, about 16 s each).
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictCheck5B

open NormalNumbers.SqrtTwoRoutes.FullDictChecker

theorem c8 : checkA 5 7 119 8 = true := by decide +kernel

theorem c9 : checkA 5 7 119 9 = true := by decide +kernel

theorem c10 : checkA 5 7 119 10 = true := by decide +kernel

theorem c11 : checkA 5 7 119 11 = true := by decide +kernel

theorem c12 : checkA 5 7 119 12 = true := by decide +kernel

theorem c13 : checkA 5 7 119 13 = true := by decide +kernel

theorem c14 : checkA 5 7 119 14 = true := by decide +kernel

theorem c15 : checkA 5 7 119 15 = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FullDictCheck5B
