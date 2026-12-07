/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18
import NormalNumbers.SqrtTwoRoutes.MenuGrid18
import NormalNumbers.SqrtTwoRoutes.RunMenuDeadlineW
import NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier
import NormalNumbers.SqrtTwoRoutes.KempnerWidthProfile

/-!
# Slope two is sharp for rate-two input on the eighteen-menu

Read `../../../MAZE.md` (row "Sqrt2 window: ... 14 specified multiples").

The eighteen-menu one-run certificate (`RunBudget18.paths18`) applies to any real whose periodic
blocks obey the rate-two bound (`RunMenuDeadlineW.deadline_of_rate_x`).  For the Kempner number
`K` (`SlopeTwoBarrier.block_rate`):
* **`kempner_eighteen`**: some `C` gives, for every `N`, one menu member with all eight triples at
  starts in `[N, 2 N + C)`;
* **`kempner_sharp`**: no slope `κ < 2` works (`SlopeTwoBarrier.no_subtwo_window`).

So on the rate-two input class the certificate's slope two is attained and cannot be improved:
the kernel gives both the upper bound and the nonconverse.  Nothing here is about `√2`.

**`window_without_eleven`**: the same irrational `K` satisfies the eighteen-menu window and has
no `11` at any position from `5` on (its ones are isolated).  So the menu-window conclusion, even
with rate-two input, carries no information about `11` in the multiplier `1`; any bridge from a
menu window to `11` in `√2` itself must use more than what `K` shares with `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier

open DyadicLevels MenuGridWide RecurrentComplexity

/-- **The eighteen-menu window for `K`**: slope two. -/
theorem kempner_eighteen : ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D18.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
    (i : ℝ) < 2 * N + C ∧ qk ((m : ℝ) * K) 3 i = w := by
  refine ⟨RidoutFewCycle.ovh 2 30 15640 66 1 + 1, fun N => ?_⟩
  have h := RunMenuDeadlineW.deadline_of_rate_x K D18.grid D18.global_ok (by decide)
    ⟨0, by decide⟩ (by decide) RunBudget18.paths18 (κ := 2) (by norm_num) (L := 66)
    (fun h => RidoutFewCycle.bound_rate (by norm_num) (block_rate_real (by norm_num)) h) N
  simpa only [pow_one] using h

/-- **Sharp**: slope two is attained on `K` by the eighteen-menu and no smaller slope is. -/
theorem kempner_sharp {κ : ℝ} (hκ : κ < 2) : ¬ ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D18.grid.menu,
    ∀ w < 8, ∃ i, N ≤ i ∧ (i : ℝ) < κ * N + C ∧ qk ((m : ℝ) * K) 3 i = w := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN⟩ := no_subtwo_window D18.grid.menu hκ C
  obtain ⟨m, hm, hw⟩ := hC N
  obtain ⟨i, hi, hiC, h1⟩ := hw 1 (by norm_num)
  exact hN m hm i hi hiC h1

/-- `K` has no `11` from position `5` on. -/
theorem kempner_no_eleven (n : ℕ) (hn : 5 ≤ n) :
    ¬ (DyadicLevels.digit K n = 1 ∧ DyadicLevels.digit K (n + 1) = 1) := by
  have h := DyadicLevels.no_eleven_kempner 1 2 2 le_rfl (by norm_num)
    (by unfold FibWitness.Fib; decide) (by norm_num) n (by omega)
  simpa using h

/-- **Windows without `11`**: an irrational real with the eighteen-menu slope-two window and no
`11` past position `5`. -/
theorem window_without_eleven : ∃ x : ℝ, Irrational x ∧
    (∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D18.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < 2 * N + C ∧ qk ((m : ℝ) * x) 3 i = w) ∧
    ∀ n, 5 ≤ n → ¬ (DyadicLevels.digit x n = 1 ∧ DyadicLevels.digit x (n + 1) = 1) :=
  ⟨K, KempnerWidthProfile.irrational_K, kempner_eighteen, kempner_no_eleven⟩

end NormalNumbers.SqrtTwoRoutes.SlopeTwoBarrier
