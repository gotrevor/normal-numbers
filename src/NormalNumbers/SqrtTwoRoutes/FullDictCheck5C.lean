/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FullDictChecker

/-!
# Kernel certificate chunk C for `FullDictWords` at `(w, k, B) = (5, 7, 119)`

`checkA 5 7 119 a` for `a = 16, ..., 23` (`decide +kernel`, about 16 s each).
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictCheck5C

open NormalNumbers.SqrtTwoRoutes.FullDictChecker

theorem c16 : checkA 5 7 119 16 = true := by decide +kernel

theorem c17 : checkA 5 7 119 17 = true := by decide +kernel

theorem c18 : checkA 5 7 119 18 = true := by decide +kernel

theorem c19 : checkA 5 7 119 19 = true := by decide +kernel

theorem c20 : checkA 5 7 119 20 = true := by decide +kernel

theorem c21 : checkA 5 7 119 21 = true := by decide +kernel

theorem c22 : checkA 5 7 119 22 = true := by decide +kernel

theorem c23 : checkA 5 7 119 23 = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FullDictCheck5C
