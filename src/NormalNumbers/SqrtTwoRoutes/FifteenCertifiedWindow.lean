/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15
import NormalNumbers.SqrtTwoRoutes.FourteenDiophantine

/-!
# Fifteen multiples of `√2`: all eight triples within `[N, 4N + 43251)`

The menu is the fourteen-menu plus 7.
**`fifteen_certified`** (unconditional) is `RunMenuDeadline.two` on the kernel-checked two-run
certificate `RunBudget15.paths15` (`Paths D15.data 30 6152 2`): slope four.
**`fifteen_bauer_bennett`** (conditional on `EffectiveFewCycle.BauerBennettMersenne 30`, a
literature hypothesis) is `FourteenDiophantine.deadline_of_rate` on the same certificate: slope
`(293/200)^2`, about `2.146`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
open MenuCert RecurrentComplexity

/-- From any binary position, one of fifteen multiples of √2 displays all eight triples
with word starts strictly before the stated deadline. -/
theorem fifteen_certified (N : ℕ) :
    ∃ m ∈ D15.data.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 4*N+43251 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w :=
  two D15.data D15.global_ok (by decide) ⟨0,by decide⟩ (by decide) RunBudget15.paths15 N

/-- The same two-run certificate gives a smaller asymptotic slope under the
Bauer–Bennett approximation hypothesis. -/
theorem fifteen_bauer_bennett (lit : EffectiveFewCycle.BauerBennettMersenne 30) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D15.data.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < (293 / 200 : ℝ)^2 * N + C ∧ qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  obtain ⟨L,hL⟩ := EffectiveFewCycle.bauerBennett_rate lit 6152
  exact ⟨_, FourteenDiophantine.deadline_of_rate D15.data D15.global_ok (by decide)
    ⟨0,by decide⟩ (by decide) RunBudget15.paths15 (by norm_num) (fun h => hL h)⟩

#print axioms fifteen_bauer_bennett
#print axioms fifteen_certified
end NormalNumbers.SqrtTwoRoutes.RunMenuDeadline
