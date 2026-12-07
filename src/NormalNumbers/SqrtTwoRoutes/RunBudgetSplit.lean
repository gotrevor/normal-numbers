/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudgetCert

/-!
# Assembling one certificate node from separately checked parts

`Cert.nodeOK j` is the row check conjoined with the choice checks.  For the
largest nodes of the eighteen-menu certificate a single `decide +kernel` over `nodeOK` exceeds the
24 GB per-process memory cap, while each conjunct checks in about 14 GB.  **`single_of_choices`**
(a node without free choice) and **`single_of_free`** rebuild `(List.range' j 1).all nodeOK` from
the separately kernel-checked conjuncts, without reducing the whole node again.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

open RunBudgetCert

variable {G : Graph} {C : Cert} {j : ℕ}

/-- A non-free node from its rows, its multiplier bound and its eight choices. -/
theorem single_of_choices (rows : (List.range (C.size j)).all (C.rowOK G j) = true)
    (hf : C.free j = false) (hm : decide (C.mul j < G.M) = true)
    (c0 : C.choiceOK G j 0 = true) (c1 : C.choiceOK G j 1 = true)
    (c2 : C.choiceOK G j 2 = true) (c3 : C.choiceOK G j 3 = true)
    (c4 : C.choiceOK G j 4 = true) (c5 : C.choiceOK G j 5 = true)
    (c6 : C.choiceOK G j 6 = true) (c7 : C.choiceOK G j 7 = true) :
    (List.range' j 1).all (C.nodeOK G) = true := by
  have h8 : (List.range 8).all (C.choiceOK G j) = true := by
    simp [List.range_succ, c0, c1, c2, c3, c4, c5, c6, c7]
  simp [List.range'_one, Cert.nodeOK, rows, hf, h8, of_decide_eq_true hm]

/-- A free node from its rows and its single choice. -/
theorem single_of_free (rows : (List.range (C.size j)).all (C.rowOK G j) = true)
    (hf : C.free j = true) (c0 : C.choiceOK G j 0 = true) :
    (List.range' j 1).all (C.nodeOK G) = true := by
  simp [List.range'_one, Cert.nodeOK, rows, hf, c0]

end NormalNumbers.SqrtTwoRoutes.RunBudgetSplit
