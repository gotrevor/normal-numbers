/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 0..3. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p00_0 : (List.range' 0 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_rows : (List.range (C18.size 1)).all (C18.rowOK G18 1) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_free : C18.free 1 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c0 : C18.choiceOK G18 1 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c1 : C18.choiceOK G18 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c2 : C18.choiceOK G18 1 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c3 : C18.choiceOK G18 1 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c4 : C18.choiceOK G18 1 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c5 : C18.choiceOK G18 1 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c6 : C18.choiceOK G18 1 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_c7 : C18.choiceOK G18 1 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_1_mul : decide (C18.mul 1 < G18.M) = true := by
  decide +kernel

theorem p00_1 : (List.range' 1 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p00_1_rows p00_1_free p00_1_mul
    p00_1_c0 p00_1_c1 p00_1_c2 p00_1_c3 p00_1_c4 p00_1_c5 p00_1_c6 p00_1_c7

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_rows : (List.range (C18.size 2)).all (C18.rowOK G18 2) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_free : C18.free 2 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c0 : C18.choiceOK G18 2 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c1 : C18.choiceOK G18 2 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c2 : C18.choiceOK G18 2 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c3 : C18.choiceOK G18 2 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c4 : C18.choiceOK G18 2 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c5 : C18.choiceOK G18 2 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c6 : C18.choiceOK G18 2 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_c7 : C18.choiceOK G18 2 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_2_mul : decide (C18.mul 2 < G18.M) = true := by
  decide +kernel

theorem p00_2 : (List.range' 2 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p00_2_rows p00_2_free p00_2_mul
    p00_2_c0 p00_2_c1 p00_2_c2 p00_2_c3 p00_2_c4 p00_2_c5 p00_2_c6 p00_2_c7

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_rows : (List.range (C18.size 3)).all (C18.rowOK G18 3) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_free : C18.free 3 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c0 : C18.choiceOK G18 3 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c1 : C18.choiceOK G18 3 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c2 : C18.choiceOK G18 3 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c3 : C18.choiceOK G18 3 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c4 : C18.choiceOK G18 3 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c5 : C18.choiceOK G18 3 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c6 : C18.choiceOK G18 3 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_c7 : C18.choiceOK G18 3 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p00_3_mul : decide (C18.mul 3 < G18.M) = true := by
  decide +kernel

theorem p00_3 : (List.range' 3 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p00_3_rows p00_3_free p00_3_mul
    p00_3_c0 p00_3_c1 p00_3_c2 p00_3_c3 p00_3_c4 p00_3_c5 p00_3_c6 p00_3_c7

theorem q00_0 : (List.range' 0 1).all (C18.nodeOK G18) = true :=
  p00_0

theorem q00_1 : (List.range' 0 2).all (C18.nodeOK G18) = true :=
  all_comb q00_0 p00_1 (by norm_num) (by norm_num)

theorem q00_2 : (List.range' 0 3).all (C18.nodeOK G18) = true :=
  all_comb q00_1 p00_2 (by norm_num) (by norm_num)

theorem q00_3 : (List.range' 0 4).all (C18.nodeOK G18) = true :=
  all_comb q00_2 p00_3 (by norm_num) (by norm_num)

theorem ok00 : (List.range' 0 4).all (C18.nodeOK G18) = true :=
  q00_3

end NormalNumbers.SqrtTwoRoutes.RunBudget18
