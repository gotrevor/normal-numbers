/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuData15G

/-!
# The fifteen-menu cell grid (the fourteen-menu plus 7)

The `MenuCert` partition for the menu
(1, 3, 5, 7, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101): `D = lcm (8 m)`, cells between the
sorted endpoints `j / (8 m)`, doubling successor ranges and the fifteen label tables
(`MenuData15G`, written by `experiments/menu_fourteen/gen_menu_grid.py`, which reproduces
`MenuData14G` byte for byte).  No branching tree is attached (`T = 0`): the run-budget
certificate `RunBudget15` replaces it.  **`global_ok`** is the kernel-checked `globalOK`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCert.D15

/-- The grid, with an empty tree. -/
def data : Data := ⟨menu, D, K, PB, Pt, Ab, Bb, Lab, 0, fun _ => ⟨0, 0, fun _ => 0, []⟩⟩

set_option maxRecDepth 100000 in
theorem global_ok : data.globalOK = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.MenuCert.D15
