/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 2757..2805. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p49_0 : (List.range' 2757 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_1 : (List.range' 2759 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_2 : (List.range' 2761 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_3 : (List.range' 2763 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_4 : (List.range' 2765 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_5 : (List.range' 2766 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_6 : (List.range' 2768 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_7 : (List.range' 2770 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_8 : (List.range' 2773 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_9 : (List.range' 2776 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_10 : (List.range' 2777 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_11 : (List.range' 2779 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_12 : (List.range' 2782 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_13 : (List.range' 2783 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_14 : (List.range' 2785 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_15 : (List.range' 2788 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_rows : (List.range (C18.size 2790)).all (C18.rowOK G18 2790) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_free : C18.free 2790 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c0 : C18.choiceOK G18 2790 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c1 : C18.choiceOK G18 2790 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c2 : C18.choiceOK G18 2790 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c3 : C18.choiceOK G18 2790 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c4 : C18.choiceOK G18 2790 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c5 : C18.choiceOK G18 2790 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c6 : C18.choiceOK G18 2790 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_c7 : C18.choiceOK G18 2790 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p49_16_mul : decide (C18.mul 2790 < G18.M) = true := by
  decide +kernel

theorem p49_16 : (List.range' 2790 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p49_16_rows p49_16_free p49_16_mul
    p49_16_c0 p49_16_c1 p49_16_c2 p49_16_c3 p49_16_c4 p49_16_c5 p49_16_c6 p49_16_c7

set_option maxRecDepth 100000 in
theorem p49_17 : (List.range' 2791 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_18 : (List.range' 2792 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_19 : (List.range' 2793 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_20 : (List.range' 2794 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_21 : (List.range' 2796 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_22 : (List.range' 2797 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_23 : (List.range' 2799 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_24 : (List.range' 2801 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_25 : (List.range' 2803 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p49_26 : (List.range' 2805 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q49_0 : (List.range' 2757 2).all (C18.nodeOK G18) = true :=
  p49_0

theorem q49_1 : (List.range' 2757 4).all (C18.nodeOK G18) = true :=
  all_comb q49_0 p49_1 (by norm_num) (by norm_num)

theorem q49_2 : (List.range' 2757 6).all (C18.nodeOK G18) = true :=
  all_comb q49_1 p49_2 (by norm_num) (by norm_num)

theorem q49_3 : (List.range' 2757 8).all (C18.nodeOK G18) = true :=
  all_comb q49_2 p49_3 (by norm_num) (by norm_num)

theorem q49_4 : (List.range' 2757 9).all (C18.nodeOK G18) = true :=
  all_comb q49_3 p49_4 (by norm_num) (by norm_num)

theorem q49_5 : (List.range' 2757 11).all (C18.nodeOK G18) = true :=
  all_comb q49_4 p49_5 (by norm_num) (by norm_num)

theorem q49_6 : (List.range' 2757 13).all (C18.nodeOK G18) = true :=
  all_comb q49_5 p49_6 (by norm_num) (by norm_num)

theorem q49_7 : (List.range' 2757 16).all (C18.nodeOK G18) = true :=
  all_comb q49_6 p49_7 (by norm_num) (by norm_num)

theorem q49_8 : (List.range' 2757 19).all (C18.nodeOK G18) = true :=
  all_comb q49_7 p49_8 (by norm_num) (by norm_num)

theorem q49_9 : (List.range' 2757 20).all (C18.nodeOK G18) = true :=
  all_comb q49_8 p49_9 (by norm_num) (by norm_num)

theorem q49_10 : (List.range' 2757 22).all (C18.nodeOK G18) = true :=
  all_comb q49_9 p49_10 (by norm_num) (by norm_num)

theorem q49_11 : (List.range' 2757 25).all (C18.nodeOK G18) = true :=
  all_comb q49_10 p49_11 (by norm_num) (by norm_num)

theorem q49_12 : (List.range' 2757 26).all (C18.nodeOK G18) = true :=
  all_comb q49_11 p49_12 (by norm_num) (by norm_num)

theorem q49_13 : (List.range' 2757 28).all (C18.nodeOK G18) = true :=
  all_comb q49_12 p49_13 (by norm_num) (by norm_num)

theorem q49_14 : (List.range' 2757 31).all (C18.nodeOK G18) = true :=
  all_comb q49_13 p49_14 (by norm_num) (by norm_num)

theorem q49_15 : (List.range' 2757 33).all (C18.nodeOK G18) = true :=
  all_comb q49_14 p49_15 (by norm_num) (by norm_num)

theorem q49_16 : (List.range' 2757 34).all (C18.nodeOK G18) = true :=
  all_comb q49_15 p49_16 (by norm_num) (by norm_num)

theorem q49_17 : (List.range' 2757 35).all (C18.nodeOK G18) = true :=
  all_comb q49_16 p49_17 (by norm_num) (by norm_num)

theorem q49_18 : (List.range' 2757 36).all (C18.nodeOK G18) = true :=
  all_comb q49_17 p49_18 (by norm_num) (by norm_num)

theorem q49_19 : (List.range' 2757 37).all (C18.nodeOK G18) = true :=
  all_comb q49_18 p49_19 (by norm_num) (by norm_num)

theorem q49_20 : (List.range' 2757 39).all (C18.nodeOK G18) = true :=
  all_comb q49_19 p49_20 (by norm_num) (by norm_num)

theorem q49_21 : (List.range' 2757 40).all (C18.nodeOK G18) = true :=
  all_comb q49_20 p49_21 (by norm_num) (by norm_num)

theorem q49_22 : (List.range' 2757 42).all (C18.nodeOK G18) = true :=
  all_comb q49_21 p49_22 (by norm_num) (by norm_num)

theorem q49_23 : (List.range' 2757 44).all (C18.nodeOK G18) = true :=
  all_comb q49_22 p49_23 (by norm_num) (by norm_num)

theorem q49_24 : (List.range' 2757 46).all (C18.nodeOK G18) = true :=
  all_comb q49_23 p49_24 (by norm_num) (by norm_num)

theorem q49_25 : (List.range' 2757 48).all (C18.nodeOK G18) = true :=
  all_comb q49_24 p49_25 (by norm_num) (by norm_num)

theorem q49_26 : (List.range' 2757 49).all (C18.nodeOK G18) = true :=
  all_comb q49_25 p49_26 (by norm_num) (by norm_num)

theorem ok49 : (List.range' 2757 49).all (C18.nodeOK G18) = true :=
  q49_26

end NormalNumbers.SqrtTwoRoutes.RunBudget18
