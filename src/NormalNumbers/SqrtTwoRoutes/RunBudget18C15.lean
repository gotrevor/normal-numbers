/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 757..824. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p15_0 : (List.range' 757 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_1 : (List.range' 759 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_2 : (List.range' 761 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_3 : (List.range' 764 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_4 : (List.range' 766 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_5 : (List.range' 767 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_6 : (List.range' 770 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_7 : (List.range' 772 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_8 : (List.range' 774 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_9 : (List.range' 775 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_10 : (List.range' 777 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_11 : (List.range' 779 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_12 : (List.range' 781 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_13 : (List.range' 783 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_14 : (List.range' 785 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_15 : (List.range' 787 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_16 : (List.range' 790 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_17 : (List.range' 792 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_18 : (List.range' 794 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_19 : (List.range' 796 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_20 : (List.range' 798 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_21 : (List.range' 799 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_22 : (List.range' 802 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_23 : (List.range' 804 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_24 : (List.range' 805 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_25 : (List.range' 806 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_26 : (List.range' 809 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_27 : (List.range' 811 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_28 : (List.range' 812 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_29 : (List.range' 813 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_30 : (List.range' 815 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_31 : (List.range' 818 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_32 : (List.range' 820 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_33 : (List.range' 822 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_34 : (List.range' 824 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q15_0 : (List.range' 757 2).all (C18.nodeOK G18) = true :=
  p15_0

theorem q15_1 : (List.range' 757 4).all (C18.nodeOK G18) = true :=
  all_comb q15_0 p15_1 (by norm_num) (by norm_num)

theorem q15_2 : (List.range' 757 7).all (C18.nodeOK G18) = true :=
  all_comb q15_1 p15_2 (by norm_num) (by norm_num)

theorem q15_3 : (List.range' 757 9).all (C18.nodeOK G18) = true :=
  all_comb q15_2 p15_3 (by norm_num) (by norm_num)

theorem q15_4 : (List.range' 757 10).all (C18.nodeOK G18) = true :=
  all_comb q15_3 p15_4 (by norm_num) (by norm_num)

theorem q15_5 : (List.range' 757 13).all (C18.nodeOK G18) = true :=
  all_comb q15_4 p15_5 (by norm_num) (by norm_num)

theorem q15_6 : (List.range' 757 15).all (C18.nodeOK G18) = true :=
  all_comb q15_5 p15_6 (by norm_num) (by norm_num)

theorem q15_7 : (List.range' 757 17).all (C18.nodeOK G18) = true :=
  all_comb q15_6 p15_7 (by norm_num) (by norm_num)

theorem q15_8 : (List.range' 757 18).all (C18.nodeOK G18) = true :=
  all_comb q15_7 p15_8 (by norm_num) (by norm_num)

theorem q15_9 : (List.range' 757 20).all (C18.nodeOK G18) = true :=
  all_comb q15_8 p15_9 (by norm_num) (by norm_num)

theorem q15_10 : (List.range' 757 22).all (C18.nodeOK G18) = true :=
  all_comb q15_9 p15_10 (by norm_num) (by norm_num)

theorem q15_11 : (List.range' 757 24).all (C18.nodeOK G18) = true :=
  all_comb q15_10 p15_11 (by norm_num) (by norm_num)

theorem q15_12 : (List.range' 757 26).all (C18.nodeOK G18) = true :=
  all_comb q15_11 p15_12 (by norm_num) (by norm_num)

theorem q15_13 : (List.range' 757 28).all (C18.nodeOK G18) = true :=
  all_comb q15_12 p15_13 (by norm_num) (by norm_num)

theorem q15_14 : (List.range' 757 30).all (C18.nodeOK G18) = true :=
  all_comb q15_13 p15_14 (by norm_num) (by norm_num)

theorem q15_15 : (List.range' 757 33).all (C18.nodeOK G18) = true :=
  all_comb q15_14 p15_15 (by norm_num) (by norm_num)

theorem q15_16 : (List.range' 757 35).all (C18.nodeOK G18) = true :=
  all_comb q15_15 p15_16 (by norm_num) (by norm_num)

theorem q15_17 : (List.range' 757 37).all (C18.nodeOK G18) = true :=
  all_comb q15_16 p15_17 (by norm_num) (by norm_num)

theorem q15_18 : (List.range' 757 39).all (C18.nodeOK G18) = true :=
  all_comb q15_17 p15_18 (by norm_num) (by norm_num)

theorem q15_19 : (List.range' 757 41).all (C18.nodeOK G18) = true :=
  all_comb q15_18 p15_19 (by norm_num) (by norm_num)

theorem q15_20 : (List.range' 757 42).all (C18.nodeOK G18) = true :=
  all_comb q15_19 p15_20 (by norm_num) (by norm_num)

theorem q15_21 : (List.range' 757 45).all (C18.nodeOK G18) = true :=
  all_comb q15_20 p15_21 (by norm_num) (by norm_num)

theorem q15_22 : (List.range' 757 47).all (C18.nodeOK G18) = true :=
  all_comb q15_21 p15_22 (by norm_num) (by norm_num)

theorem q15_23 : (List.range' 757 48).all (C18.nodeOK G18) = true :=
  all_comb q15_22 p15_23 (by norm_num) (by norm_num)

theorem q15_24 : (List.range' 757 49).all (C18.nodeOK G18) = true :=
  all_comb q15_23 p15_24 (by norm_num) (by norm_num)

theorem q15_25 : (List.range' 757 52).all (C18.nodeOK G18) = true :=
  all_comb q15_24 p15_25 (by norm_num) (by norm_num)

theorem q15_26 : (List.range' 757 54).all (C18.nodeOK G18) = true :=
  all_comb q15_25 p15_26 (by norm_num) (by norm_num)

theorem q15_27 : (List.range' 757 55).all (C18.nodeOK G18) = true :=
  all_comb q15_26 p15_27 (by norm_num) (by norm_num)

theorem q15_28 : (List.range' 757 56).all (C18.nodeOK G18) = true :=
  all_comb q15_27 p15_28 (by norm_num) (by norm_num)

theorem q15_29 : (List.range' 757 58).all (C18.nodeOK G18) = true :=
  all_comb q15_28 p15_29 (by norm_num) (by norm_num)

theorem q15_30 : (List.range' 757 61).all (C18.nodeOK G18) = true :=
  all_comb q15_29 p15_30 (by norm_num) (by norm_num)

theorem q15_31 : (List.range' 757 63).all (C18.nodeOK G18) = true :=
  all_comb q15_30 p15_31 (by norm_num) (by norm_num)

theorem q15_32 : (List.range' 757 65).all (C18.nodeOK G18) = true :=
  all_comb q15_31 p15_32 (by norm_num) (by norm_num)

theorem q15_33 : (List.range' 757 67).all (C18.nodeOK G18) = true :=
  all_comb q15_32 p15_33 (by norm_num) (by norm_num)

theorem q15_34 : (List.range' 757 68).all (C18.nodeOK G18) = true :=
  all_comb q15_33 p15_34 (by norm_num) (by norm_num)

theorem ok15 : (List.range' 757 68).all (C18.nodeOK G18) = true :=
  q15_34

end NormalNumbers.SqrtTwoRoutes.RunBudget18
