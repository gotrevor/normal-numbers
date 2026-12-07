/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 1617..1693. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p30_0 : (List.range' 1617 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_1 : (List.range' 1619 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_2 : (List.range' 1621 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_3 : (List.range' 1624 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_4 : (List.range' 1626 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_5 : (List.range' 1628 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_6 : (List.range' 1631 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_7 : (List.range' 1633 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_8 : (List.range' 1634 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_9 : (List.range' 1636 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_10 : (List.range' 1639 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_11 : (List.range' 1642 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_12 : (List.range' 1643 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_13 : (List.range' 1645 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_14 : (List.range' 1648 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_15 : (List.range' 1650 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_16 : (List.range' 1653 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_17 : (List.range' 1655 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_18 : (List.range' 1657 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_19 : (List.range' 1658 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_20 : (List.range' 1661 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_21 : (List.range' 1664 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_22 : (List.range' 1666 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_23 : (List.range' 1668 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_24 : (List.range' 1671 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_25 : (List.range' 1673 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_26 : (List.range' 1675 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_27 : (List.range' 1677 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_28 : (List.range' 1680 4).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_29 : (List.range' 1684 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_30 : (List.range' 1685 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_31 : (List.range' 1687 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_32 : (List.range' 1690 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_rows : (List.range (C18.size 1693)).all (C18.rowOK G18 1693) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_free : C18.free 1693 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c0 : C18.choiceOK G18 1693 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c1 : C18.choiceOK G18 1693 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c2 : C18.choiceOK G18 1693 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c3 : C18.choiceOK G18 1693 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c4 : C18.choiceOK G18 1693 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c5 : C18.choiceOK G18 1693 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c6 : C18.choiceOK G18 1693 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_c7 : C18.choiceOK G18 1693 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p30_33_mul : decide (C18.mul 1693 < G18.M) = true := by
  decide +kernel

theorem p30_33 : (List.range' 1693 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p30_33_rows p30_33_free p30_33_mul
    p30_33_c0 p30_33_c1 p30_33_c2 p30_33_c3 p30_33_c4 p30_33_c5 p30_33_c6 p30_33_c7

theorem q30_0 : (List.range' 1617 2).all (C18.nodeOK G18) = true :=
  p30_0

theorem q30_1 : (List.range' 1617 4).all (C18.nodeOK G18) = true :=
  all_comb q30_0 p30_1 (by norm_num) (by norm_num)

theorem q30_2 : (List.range' 1617 7).all (C18.nodeOK G18) = true :=
  all_comb q30_1 p30_2 (by norm_num) (by norm_num)

theorem q30_3 : (List.range' 1617 9).all (C18.nodeOK G18) = true :=
  all_comb q30_2 p30_3 (by norm_num) (by norm_num)

theorem q30_4 : (List.range' 1617 11).all (C18.nodeOK G18) = true :=
  all_comb q30_3 p30_4 (by norm_num) (by norm_num)

theorem q30_5 : (List.range' 1617 14).all (C18.nodeOK G18) = true :=
  all_comb q30_4 p30_5 (by norm_num) (by norm_num)

theorem q30_6 : (List.range' 1617 16).all (C18.nodeOK G18) = true :=
  all_comb q30_5 p30_6 (by norm_num) (by norm_num)

theorem q30_7 : (List.range' 1617 17).all (C18.nodeOK G18) = true :=
  all_comb q30_6 p30_7 (by norm_num) (by norm_num)

theorem q30_8 : (List.range' 1617 19).all (C18.nodeOK G18) = true :=
  all_comb q30_7 p30_8 (by norm_num) (by norm_num)

theorem q30_9 : (List.range' 1617 22).all (C18.nodeOK G18) = true :=
  all_comb q30_8 p30_9 (by norm_num) (by norm_num)

theorem q30_10 : (List.range' 1617 25).all (C18.nodeOK G18) = true :=
  all_comb q30_9 p30_10 (by norm_num) (by norm_num)

theorem q30_11 : (List.range' 1617 26).all (C18.nodeOK G18) = true :=
  all_comb q30_10 p30_11 (by norm_num) (by norm_num)

theorem q30_12 : (List.range' 1617 28).all (C18.nodeOK G18) = true :=
  all_comb q30_11 p30_12 (by norm_num) (by norm_num)

theorem q30_13 : (List.range' 1617 31).all (C18.nodeOK G18) = true :=
  all_comb q30_12 p30_13 (by norm_num) (by norm_num)

theorem q30_14 : (List.range' 1617 33).all (C18.nodeOK G18) = true :=
  all_comb q30_13 p30_14 (by norm_num) (by norm_num)

theorem q30_15 : (List.range' 1617 36).all (C18.nodeOK G18) = true :=
  all_comb q30_14 p30_15 (by norm_num) (by norm_num)

theorem q30_16 : (List.range' 1617 38).all (C18.nodeOK G18) = true :=
  all_comb q30_15 p30_16 (by norm_num) (by norm_num)

theorem q30_17 : (List.range' 1617 40).all (C18.nodeOK G18) = true :=
  all_comb q30_16 p30_17 (by norm_num) (by norm_num)

theorem q30_18 : (List.range' 1617 41).all (C18.nodeOK G18) = true :=
  all_comb q30_17 p30_18 (by norm_num) (by norm_num)

theorem q30_19 : (List.range' 1617 44).all (C18.nodeOK G18) = true :=
  all_comb q30_18 p30_19 (by norm_num) (by norm_num)

theorem q30_20 : (List.range' 1617 47).all (C18.nodeOK G18) = true :=
  all_comb q30_19 p30_20 (by norm_num) (by norm_num)

theorem q30_21 : (List.range' 1617 49).all (C18.nodeOK G18) = true :=
  all_comb q30_20 p30_21 (by norm_num) (by norm_num)

theorem q30_22 : (List.range' 1617 51).all (C18.nodeOK G18) = true :=
  all_comb q30_21 p30_22 (by norm_num) (by norm_num)

theorem q30_23 : (List.range' 1617 54).all (C18.nodeOK G18) = true :=
  all_comb q30_22 p30_23 (by norm_num) (by norm_num)

theorem q30_24 : (List.range' 1617 56).all (C18.nodeOK G18) = true :=
  all_comb q30_23 p30_24 (by norm_num) (by norm_num)

theorem q30_25 : (List.range' 1617 58).all (C18.nodeOK G18) = true :=
  all_comb q30_24 p30_25 (by norm_num) (by norm_num)

theorem q30_26 : (List.range' 1617 60).all (C18.nodeOK G18) = true :=
  all_comb q30_25 p30_26 (by norm_num) (by norm_num)

theorem q30_27 : (List.range' 1617 63).all (C18.nodeOK G18) = true :=
  all_comb q30_26 p30_27 (by norm_num) (by norm_num)

theorem q30_28 : (List.range' 1617 67).all (C18.nodeOK G18) = true :=
  all_comb q30_27 p30_28 (by norm_num) (by norm_num)

theorem q30_29 : (List.range' 1617 68).all (C18.nodeOK G18) = true :=
  all_comb q30_28 p30_29 (by norm_num) (by norm_num)

theorem q30_30 : (List.range' 1617 70).all (C18.nodeOK G18) = true :=
  all_comb q30_29 p30_30 (by norm_num) (by norm_num)

theorem q30_31 : (List.range' 1617 73).all (C18.nodeOK G18) = true :=
  all_comb q30_30 p30_31 (by norm_num) (by norm_num)

theorem q30_32 : (List.range' 1617 76).all (C18.nodeOK G18) = true :=
  all_comb q30_31 p30_32 (by norm_num) (by norm_num)

theorem q30_33 : (List.range' 1617 77).all (C18.nodeOK G18) = true :=
  all_comb q30_32 p30_33 (by norm_num) (by norm_num)

theorem ok30 : (List.range' 1617 77).all (C18.nodeOK G18) = true :=
  q30_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
