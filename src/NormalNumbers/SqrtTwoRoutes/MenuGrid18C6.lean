/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MenuData18G

/-!
# Eighteen-menu grid, cells `12000` to `13999`

One kernel-checked chunk of `MenuGrid18.global_ok` (the whole grid in one
`decide +kernel` exceeds 26 GB; a `2000`-cell chunk takes about `9` GB and `15` s).
-/

namespace NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18

set_option maxRecDepth 100000 in
theorem cells_6 : (List.range' 12000 2000).all grid.cellOK = true := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.MenuGridWide.D18
