/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FullDictChecker

/-!
# Kernel certificate chunk D for `FullDictWords` at `(w, k, B) = (5, 7, 119)`

`checkA 5 7 119 a` for `a = 24, ..., 31` (`decide +kernel`, about 16 s each).
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictCheck5D

open NormalNumbers.SqrtTwoRoutes.FullDictChecker

theorem c24 : checkA 5 7 119 24 = true := by decide +kernel

theorem c25 : checkA 5 7 119 25 = true := by decide +kernel

theorem c26 : checkA 5 7 119 26 = true := by decide +kernel

theorem c27 : checkA 5 7 119 27 = true := by decide +kernel

theorem c28 : checkA 5 7 119 28 = true := by decide +kernel

theorem c29 : checkA 5 7 119 29 = true := by decide +kernel

theorem c30 : checkA 5 7 119 30 = true := by decide +kernel

theorem c31 : checkA 5 7 119 31 = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FullDictCheck5D
