/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18
import NormalNumbers.SqrtTwoRoutes.MenuGrid18
import NormalNumbers.SqrtTwoRoutes.RunMenuDeadlineW
import NormalNumbers.SqrtTwoRoutes.EffectiveFewCycle

/-!
# Eighteen multiples of `sqrt 2`: all eight triples within `[N, 2N + 46983)`

For every `N`, one of the eighteen multipliers
(1, 3, 5, 29, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101, 289, 325, 591)
times `sqrt 2` shows every binary triple at some start in `[N, 2N + 46983)` (the same
multiplier for all eight triples; it may depend on `N`).  Slope two, the floor of the
run-budget certificate formula (`RunBudgetFloor`).  Inputs: the one-run certificate
`RunBudget18.paths18` (kernel-checked) and `RunMenuDeadlineW.one` (`2N + 3G + 2P + 3` at
`P = 30`, `G = 15640`).
-/

namespace NormalNumbers.SqrtTwoRoutes.EighteenCertifiedWindow
open NormalNumbers MenuGridWide RecurrentComplexity TwoFrequencyDivergence DictionaryWindow

theorem eighteen (N : ℕ) :
    ∃ m ∈ D18.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 2*N+46983 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w :=
  RunMenuDeadlineW.one D18.grid D18.global_ok (by decide) ⟨0, by decide⟩ (by decide)
    RunBudget18.paths18 N

/-- **Eighteen multiples, conditional on Bauer–Bennett**: windows `[N, (293/200) N + C)`
(slope `1.465`).  Dependency: `EffectiveFewCycle.BauerBennettMersenne 30` (Bauer–Bennett 2002,
Corollary 1.4; literature hypothesis with effectively computable thresholds). -/
theorem eighteen_bauer_bennett (lit : EffectiveFewCycle.BauerBennettMersenne 30) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D18.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < (293 / 200 : ℝ) ^ 1 * N + C ∧ qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  obtain ⟨L, hL⟩ := EffectiveFewCycle.bauerBennett_rate lit 15640
  exact ⟨_, RunMenuDeadlineW.deadline_of_rate D18.grid D18.global_ok (by decide) ⟨0, by decide⟩
    (by decide) RunBudget18.paths18 (by norm_num) (fun h => hL h)⟩

/-- **Eighteen multiples, conditional on Ridout**: windows `[N, (1 + ε) N + C)` for every
`ε > 0`.  Dependency: `PairWindow.RidoutDyadic` (literature hypothesis); `C` ineffective. -/
theorem eighteen_ridout (hR : PairWindow.RidoutDyadic) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D18.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < (1 + ε) * N + C ∧ qk ((m:ℝ)*Real.sqrt 2) 3 i = w :=
  RunMenuDeadlineW.deadline_ridout hR D18.grid D18.global_ok (by decide) ⟨0, by decide⟩
    (by decide) RunBudget18.paths18 hε

end NormalNumbers.SqrtTwoRoutes.EighteenCertifiedWindow
