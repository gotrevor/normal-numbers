/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C

/-! # Piece 14, chunk 7: its truncated expansion (`experiments/pair_split_piece.py`) -/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth

open NormalNumbers.SqrtTwoRoutes.PairCert

set_option maxRecDepth 200000 in
theorem chunk14c7 : expandC pareto14 form14c7 = exp14c7 := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth
