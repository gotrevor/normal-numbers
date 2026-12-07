/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11

/-! # Piece 39, chunk 2: its truncated expansion (`experiments/pair_split_piece.py`) -/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth

open NormalNumbers.SqrtTwoRoutes.PairCert

set_option maxRecDepth 200000 in
theorem chunk39c2 : expandC pareto39 form39c2 = exp39c2 := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth
