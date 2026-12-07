/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FullDictChecker

/-!
# Kernel certificate chunk A for `FullDictWords` at `(w, k, B) = (5, 7, 119)`

`checkA 5 7 119 a` for `a = 0, ..., 7` (`decide +kernel`, about 16 s each).
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictCheck5A

open NormalNumbers.SqrtTwoRoutes.FullDictChecker

theorem c0 : checkA 5 7 119 0 = true := by decide +kernel

theorem c1 : checkA 5 7 119 1 = true := by decide +kernel

theorem c2 : checkA 5 7 119 2 = true := by decide +kernel

theorem c3 : checkA 5 7 119 3 = true := by decide +kernel

theorem c4 : checkA 5 7 119 4 = true := by decide +kernel

theorem c5 : checkA 5 7 119 5 = true := by decide +kernel

theorem c6 : checkA 5 7 119 6 = true := by decide +kernel

theorem c7 : checkA 5 7 119 7 = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FullDictCheck5A
