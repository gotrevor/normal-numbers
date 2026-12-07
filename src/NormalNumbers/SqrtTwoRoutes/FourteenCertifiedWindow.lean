/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
import NormalNumbers.SqrtTwoRoutes.RunBudget14

/-!
# Fourteen multiples of `sqrt 2`: all eight triples in every window `[N, 8N + 91995)`

`RunMenuDeadline.fourteen` applied to the kernel-checked
run-budget certificate `RunBudget14.paths14`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
open NormalNumbers MenuCert RecurrentComplexity TwoFrequencyDivergence
open DictionaryWindow

/-- **For every `N`, one of the fourteen multiples `m sqrt 2`, `m` in
(1, 3, 5, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101), shows all eight binary triples at
starts in `[N, 8N + 91995)`** (the same `m` for all eight; `m` may depend on `N`). -/
theorem fourteen_certified (N : ℕ) :
    ∃ m ∈ D14.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 8*N+91995 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w :=
  fourteen RunBudget14.paths14 N

end NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
