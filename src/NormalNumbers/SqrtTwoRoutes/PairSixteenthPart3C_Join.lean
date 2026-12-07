/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertWindow
import NormalNumbers.SqrtTwoRoutes.PairCertTripleLead
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C0
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C1
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C2
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C3
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C4
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C5
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C6
import NormalNumbers.SqrtTwoRoutes.PairSixteenthPart3C_C7

/-! # Piece 14: the floor from its 8 chunks, and its cell (`experiments/pair_split_piece.py`) -/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth

open NormalNumbers.SqrtTwoRoutes.PairCert

set_option maxRecDepth 200000 in
theorem join14 : coverJoin pareto14 [exp14c0, exp14c1, exp14c2, exp14c3, exp14c4, exp14c5, exp14c6, exp14c7] = true := by decide +kernel

theorem floor14 : DyadicFloor form14 pareto14 :=
  dyadicFloor_of_split form14 pareto14 (by decide) [form14c0, form14c1, form14c2, form14c3, form14c4, form14c5, form14c6, form14c7] [exp14c0, exp14c1, exp14c2, exp14c3, exp14c4, exp14c5, exp14c6, exp14c7] (by decide +kernel)
    (List.Forall₂.cons chunk14c0 (List.Forall₂.cons chunk14c1 (List.Forall₂.cons chunk14c2 (List.Forall₂.cons chunk14c3 (List.Forall₂.cons chunk14c4 (List.Forall₂.cons chunk14c5 (List.Forall₂.cons chunk14c6 (List.Forall₂.cons chunk14c7 List.Forall₂.nil)))))))) join14

def cellData23 : CellData := ⟨1303, 2736, 1, 2⟩

/-- Cell 23: piece 14, `s ∈ [1303/2736, 1/2]`, leader `(4, 11)`. -/
theorem cell23 (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 16 cellData23 55539 j X B T t h U0) : False :=
  cell_of_region_genF form14 46 16 cellData23 (fun t => goodP (-1) t || t == ((246233768526649705865248768), 12, 7) || t == ((6314858228945092430848), 16, 5))
    ((-307130199933787581393212257861632), 4, 11) pareto14 95 36778 1 297 55539 187 143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (double_triple_lower (projRaw form14) (-1) (by decide +kernel) (fun t => goodP (-1) t || t == ((246233768526649705865248768), 12, 7) || t == ((6314858228945092430848), 16, 5)) ((-307130199933787581393212257861632), 4, 11) ((-30757329030139717087955255296), 10, 8) ((246233768526649705865248768), 12, 7) ((-5379650837071903281508352), 14, 6) ((6314858228945092430848), 16, 5) ((-40458841041785928448), 18, 4) (492818058936636856301809)
      [((-30757329030139717087955255296), 10, 8), ((-5379650837071903281508352), 14, 6), ((-40458841041785928448), 18, 4), ((-307130199933787581393212257861632), 4, 11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) floor14 (by decide +kernel) j X B T t h U0 hR

def cellData24 : CellData := ⟨1, 2, 665, 1324⟩

/-- Cell 24: piece 14, `s ∈ [1/2, 665/1324]`, leader `(22, 2)`. -/
theorem cell24 (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 16 cellData24 55539 j X B T t h U0) : False :=
  cell_of_region_genF form14 46 16 cellData24 (fun t => goodP (-1) t || t == ((246233768526649705865248768), 12, 7) || t == ((6314858228945092430848), 16, 5))
    ((-3165074290639), 22, 2) pareto14 95 36778 1 297 55539 187 143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (double_triple_lower (projRaw form14) (-1) (by decide +kernel) (fun t => goodP (-1) t || t == ((246233768526649705865248768), 12, 7) || t == ((6314858228945092430848), 16, 5)) ((-3165074290639), 22, 2) ((-30757329030139717087955255296), 10, 8) ((246233768526649705865248768), 12, 7) ((-5379650837071903281508352), 14, 6) ((6314858228945092430848), 16, 5) ((-40458841041785928448), 18, 4) (492818058936636856301809)
      [((-30757329030139717087955255296), 10, 8), ((-5379650837071903281508352), 14, 6), ((-40458841041785928448), 18, 4), ((-3165074290639), 22, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) floor14 (by decide +kernel) j X B T t h U0 hR

end NormalNumbers.SqrtTwoRoutes.PairCert.Sixteenth
