/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertCell

/-!
# The two `δ = 1/8` cells of piece 5 (the absorbed mixed-sign tie)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

Piece 5 of `experiments/pair_uniform_cert_1_8.json` has leader sign `−1`, but its raw term `(4, 3)`
has coefficient `+3103744` and is not `5/144` below the leader.  It sits between `(2, 4)` and `(6, 2)`
(coefficients `−25989120`, `−311424`): with `A = X'U²`, `B = X'³U`, the three are
`−(25989120 A² − 3103744 AB + 311424 B²)`, a negative definite quadratic form
(`3103744² < 4 · 25989120 · 311424`).  So the good group `p5` = negative terms plus `(4, 3)` still
has `|Σ| ≥ |c_lead| M_lead` (`five_lower`), and `cell_of_region_gen` applies.
`PairCertScalars.piece_five` is the same fact with a `1/5` margin.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert.Eighth

open NormalNumbers.SqrtTwoRoutes.PairCert

/-- Piece 5 (`J = 20`, 36 terms). -/
def form5 : Form := [(0,0,0,20,-43515904), (0,1,0,18,-96337920), (0,2,0,16,-11501568), (1,0,0,18,190578688), (1,1,0,16,276627456), (1,2,0,14,41140224), (2,0,0,16,-345047040), (2,1,0,14,-298008576), (2,2,0,12,-25989120), (3,0,0,14,332906496), (3,1,0,12,150626304), (4,0,0,12,-183625728), (4,1,0,10,-37481472), (5,0,0,10,57480192), (5,1,0,8,4778496), (6,0,0,8,-9402624), (6,1,0,6,-311424), (7,0,0,6,627840), (8,0,0,4,-1944), (9,0,0,2,-388), (10,0,0,0,-5), (0,0,1,19,43515904), (0,1,1,17,74579968), (0,2,1,15,-20348928), (1,0,1,17,-168820736), (1,1,1,15,-165806080), (2,0,1,15,266076160), (2,1,1,13,125435904), (3,0,1,13,-218251264), (3,1,1,11,-36511744), (4,0,1,11,98908160), (4,1,1,9,3103744), (5,0,1,9,-24082432), (6,0,1,7,2754048), (7,0,1,5,-90240), (8,0,1,3,-2184)]

def pareto5 : List (ℕ × ℕ) := [(0,3), (5,2), (12,1), (18,0)]

set_option maxRecDepth 100000 in
theorem cover5 : coverOK form5 pareto5 = true := by decide +kernel

/-- Good group of piece 5: the negative terms and the absorbed `(4, 3)`. -/
def p5 (t : ℤ × ℕ × ℕ) : Bool := goodP (-1) t || t == (3103744, 4, 3)

theorem five_filter_good :
    ((projRaw form5).filter p5).filter (goodP (-1)) = (projRaw form5).filter (goodP (-1)) := by
  decide +kernel

theorem five_filter_bad :
    ((projRaw form5).filter p5).filter (fun t => !goodP (-1) t) = [(3103744, 4, 3)] := by
  decide +kernel

/-- The leader bound for the good group `p5`, given the leader after `(2, 4)`, `(6, 2)`. -/
theorem five_lower (c0 : ℤ) (a b : ℕ) (hc : c0 ≤ 0)
    (hS : List.Sublist [(-25989120, 2, 4), (-311424, 6, 2), (c0, a, b)]
      ((projRaw form5).filter (goodP (-1)))) (X' U : ℝ) (hX : 0 < X') (hU : 0 < U) :
    |(c0:ℝ)| * X'^a * U^b ≤ |sval ((projRaw form5).filter p5) X' U| := by
  have hsplit := sval_filter ((projRaw form5).filter p5) (goodP (-1)) X' U
  rw [five_filter_good, five_filter_bad] at hsplit
  have hsub := sign_sublist _ _ (-1) X' U hX hU (by
    intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this) hS
  rw [sval_cons, sval_cons, sval_cons] at hsub
  rw [sval_cons] at hsplit
  have hab := neg_le_abs (sval ((projRaw form5).filter p5) X' U)
  simp only [sval, List.map_nil, List.sum_nil, add_zero, tval] at hsub hsplit hab ⊢
  push_cast at hsub hsplit
  have hc' : |(c0:ℝ)| = -(c0:ℝ) := abs_of_nonpos (by exact_mod_cast hc)
  rw [hc']
  have hq : 0 ≤ 25989120 * (X'^2 * U^4) - 3103744 * (X'^4 * U^3) + 311424 * (X'^6 * U^2) := by
    have h1 := sq_nonneg (311424 * (X'^3*U) - 1551872 * (X'*U^2))
    have h2 := sq_nonneg (X'*U^2)
    nlinarith
  have hm : 0 ≤ X'^a * U^b := by positivity
  nlinarith

def cellData7 : CellData := ⟨139, 288, 1, 2⟩

/-- Cell 7: piece 5, `s ∈ [139/288, 1/2]`, leader `(0, 5)`. -/
theorem cell7 (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 8 cellData7 32768 j X B T t h U0) : False :=
  cell_of_region_gen form5 20 8 cellData7 p5 (-20348928, 0, 5) pareto5 5 144 1 236 32768 138 1137
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (five_lower (-20348928) 0 5 (by norm_num) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cover5
    (by decide +kernel) j X B T t h U0 hR

def cellData8 : CellData := ⟨1, 2, 1297, 2340⟩

/-- Cell 8: piece 5, `s ∈ [1/2, 1297/2340]`, leader `(10, 0)`. -/
theorem cell8 (j X B T : ℤ) (t h : ℕ) (U0 : ℤ)
    (hR : CellRegion 8 cellData8 32768 j X B T t h U0) : False :=
  cell_of_region_gen form5 20 8 cellData8 p5 (-5, 10, 0) pareto5 5 144 1 236 32768 138 1137
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (five_lower (-5) 10 0 (by norm_num) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cover5
    (by decide +kernel) j X B T t h U0 hR

end NormalNumbers.SqrtTwoRoutes.PairCert.Eighth
