/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FullDictChecker

/-!
# Kernel certificates for `FullDictWords` at `(w, k, B) = (3, 6, 39)` and `(4, 6, 55)`

`decide +kernel`; the teeth show `38` and `54` fail.
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictCheck34

open NormalNumbers.SqrtTwoRoutes.FullDictChecker

theorem check3 : checkW 3 6 39 = true := by decide +kernel

theorem not_check3 : checkW 3 6 38 = false := by decide +kernel

theorem check4 : checkW 4 6 55 = true := by decide +kernel

theorem not_check4 : checkW 4 6 54 = false := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FullDictCheck34
