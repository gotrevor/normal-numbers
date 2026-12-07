/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C0
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C1
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C2
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C3
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C4
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C5
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C6
import NormalNumbers.SqrtTwoRoutes.MenuGrid18C7

/-!
# The eighteen-menu cell grid

The grid of the menu
(1, 3, 5, 29, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101, 289, 325, 591) (the fourteen-menu plus
29, 289, 325, 591; a run-budget-one candidate): `D = lcm (8 m)`, `15640` cells, 14-bit
successor fields (`MenuGridWide.Grid`), written by `experiments/menu_fourteen/gen_menu_grid.py`
(`RB_AW=14`; the same generator reproduces `MenuData14G` byte for byte).
**`global_ok`**: the kernel-checked `globalOK`, assembled from eight cell chunks
(`MenuGrid18C0` to `MenuGrid18C7`) by `all_join`, since one `decide +kernel` over all `15640`
cells exceeds 26 GB.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18

/-- Adjacent ranges join under `List.all`. -/
theorem all_join {f : ℕ → Bool} {a m n : ℕ} (h1 : (List.range' a m).all f = true)
    (h2 : (List.range' (a + m) n).all f = true) : (List.range' a (m + n)).all f = true := by
  rw [← List.range'_append_1, List.all_append, h1, h2]; rfl

/-- The scalar conjuncts of `globalOK`. -/
theorem scalars_ok : (grid.P 0 == 0 && grid.P grid.K == grid.D && decide (0 < grid.K) &&
    decide (0 < grid.menu.length) && grid.menu.all (fun m => decide (0 < m))) = true := by
  decide +kernel

theorem global_ok : grid.globalOK = true := by
  have h01 := all_join cells_0 cells_1
  have h03 := all_join (all_join h01 cells_2) cells_3
  have h05 := all_join (all_join h03 cells_4) cells_5
  have h := all_join (all_join h05 cells_6) cells_7
  rw [Grid.globalOK, scalars_ok, Bool.true_and, List.range_eq_range']
  exact h

end NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18
