/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuData14G

/-!
# The fourteen-menu cell grid without its branching tree

`MenuCert.D14.data` carries D14's branching tree (ten data files
and a 95-file kernel check).  The run-budget certificate `RunBudget14` replaces that tree, so this
repository keeps only D14's grid: `grid` has the same `menu, D, K, PB, Pt, Ab, Bb, Lab`
(`MenuData14G`) and an empty tree, and `grid.K`, `grid.A`, `grid.B`,
`grid.lab` agree with `D14.data`'s by `rfl`.  **`global_ok`**: the kernel-checked `globalOK`.
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuCert.D14

/-- D14's grid, with an empty tree. -/
def grid : Data := ⟨menu, D, K, PB, Pt, Ab, Bb, Lab, 0, fun _ => ⟨0, 0, fun _ => 0, []⟩⟩

set_option maxRecDepth 100000 in
theorem grid_global_ok : grid.globalOK = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.MenuCert.D14
