/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertWindow
import NormalNumbers.SqrtTwoRoutes.PairCertTripleLead
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C0
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C1
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C2
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C3
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C4
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C5
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C6
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart11_C7

/-! # Piece 39: the floor from its 8 chunks, and its cell (`experiments/pair_split_piece.py`) -/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth

open NormalNumbers.SqrtTwoRoutes.PairCert

set_option maxRecDepth 200000 in
theorem join39 : coverJoin pareto39 [exp39c0, exp39c1, exp39c2, exp39c3, exp39c4, exp39c5, exp39c6, exp39c7] = true := by decide +kernel

theorem floor39 : DyadicFloor form39 pareto39 :=
  dyadicFloor_of_split form39 pareto39 (by decide) [form39c0, form39c1, form39c2, form39c3, form39c4, form39c5, form39c6, form39c7] [exp39c0, exp39c1, exp39c2, exp39c3, exp39c4, exp39c5, exp39c6, exp39c7] (by decide +kernel)
    (List.Forall₂.cons chunk39c0 (List.Forall₂.cons chunk39c1 (List.Forall₂.cons chunk39c2 (List.Forall₂.cons chunk39c3 (List.Forall₂.cons chunk39c4 (List.Forall₂.cons chunk39c5 (List.Forall₂.cons chunk39c6 (List.Forall₂.cons chunk39c7 List.Forall₂.nil)))))))) join39

def cellData58 : CellData := ⟨578017, 620640, 1229, 1302⟩

/-- Cell 58: piece 39, `s ∈ [578017/620640, 1229/1302]`, leader `(15, 5)`. -/
theorem cell58 (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 16 cellData58 55539 j X B T t h U0) : False :=
  cell_of_region_genF form39 40 16 cellData58 (goodP (-1)) ((-28672), 15, 5) pareto39
    95 36778 1 297 55539 187 143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (good_std (projRaw form39) (-1) ((-28672), 15, 5) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) floor39 (by decide +kernel) j X B T t h U0 hR

end NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth
