/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuData18G

/-!
# Eighteen-menu grid, cells `14000` to `15639`

One kernel-checked chunk of `MenuGrid18.global_ok` (the whole grid in one
`decide +kernel` exceeds 26 GB; a `2000`-cell chunk takes about `9` GB and `15` s).
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18

set_option maxRecDepth 100000 in
theorem cells_7 : (List.range' 14000 1640).all grid.cellOK = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18
