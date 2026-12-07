/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 696..756. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p14_0 : (List.range' 696 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_1 : (List.range' 697 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_2 : (List.range' 699 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_3 : (List.range' 701 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_4 : (List.range' 703 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_5 : (List.range' 705 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_6 : (List.range' 707 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_7 : (List.range' 709 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_8 : (List.range' 711 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_9 : (List.range' 713 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_10 : (List.range' 716 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_11 : (List.range' 719 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_12 : (List.range' 721 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_13 : (List.range' 723 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_14 : (List.range' 725 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_15 : (List.range' 727 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_16 : (List.range' 729 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_17 : (List.range' 731 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_18 : (List.range' 732 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_19 : (List.range' 734 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_20 : (List.range' 737 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_21 : (List.range' 738 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_22 : (List.range' 739 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_23 : (List.range' 741 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_24 : (List.range' 744 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_25 : (List.range' 747 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_26 : (List.range' 749 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_27 : (List.range' 751 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_28 : (List.range' 754 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_29 : (List.range' 755 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_30 : (List.range' 756 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q14_0 : (List.range' 696 1).all (C18.nodeOK G18) = true :=
  p14_0

theorem q14_1 : (List.range' 696 3).all (C18.nodeOK G18) = true :=
  all_comb q14_0 p14_1 (by norm_num) (by norm_num)

theorem q14_2 : (List.range' 696 5).all (C18.nodeOK G18) = true :=
  all_comb q14_1 p14_2 (by norm_num) (by norm_num)

theorem q14_3 : (List.range' 696 7).all (C18.nodeOK G18) = true :=
  all_comb q14_2 p14_3 (by norm_num) (by norm_num)

theorem q14_4 : (List.range' 696 9).all (C18.nodeOK G18) = true :=
  all_comb q14_3 p14_4 (by norm_num) (by norm_num)

theorem q14_5 : (List.range' 696 11).all (C18.nodeOK G18) = true :=
  all_comb q14_4 p14_5 (by norm_num) (by norm_num)

theorem q14_6 : (List.range' 696 13).all (C18.nodeOK G18) = true :=
  all_comb q14_5 p14_6 (by norm_num) (by norm_num)

theorem q14_7 : (List.range' 696 15).all (C18.nodeOK G18) = true :=
  all_comb q14_6 p14_7 (by norm_num) (by norm_num)

theorem q14_8 : (List.range' 696 17).all (C18.nodeOK G18) = true :=
  all_comb q14_7 p14_8 (by norm_num) (by norm_num)

theorem q14_9 : (List.range' 696 20).all (C18.nodeOK G18) = true :=
  all_comb q14_8 p14_9 (by norm_num) (by norm_num)

theorem q14_10 : (List.range' 696 23).all (C18.nodeOK G18) = true :=
  all_comb q14_9 p14_10 (by norm_num) (by norm_num)

theorem q14_11 : (List.range' 696 25).all (C18.nodeOK G18) = true :=
  all_comb q14_10 p14_11 (by norm_num) (by norm_num)

theorem q14_12 : (List.range' 696 27).all (C18.nodeOK G18) = true :=
  all_comb q14_11 p14_12 (by norm_num) (by norm_num)

theorem q14_13 : (List.range' 696 29).all (C18.nodeOK G18) = true :=
  all_comb q14_12 p14_13 (by norm_num) (by norm_num)

theorem q14_14 : (List.range' 696 31).all (C18.nodeOK G18) = true :=
  all_comb q14_13 p14_14 (by norm_num) (by norm_num)

theorem q14_15 : (List.range' 696 33).all (C18.nodeOK G18) = true :=
  all_comb q14_14 p14_15 (by norm_num) (by norm_num)

theorem q14_16 : (List.range' 696 35).all (C18.nodeOK G18) = true :=
  all_comb q14_15 p14_16 (by norm_num) (by norm_num)

theorem q14_17 : (List.range' 696 36).all (C18.nodeOK G18) = true :=
  all_comb q14_16 p14_17 (by norm_num) (by norm_num)

theorem q14_18 : (List.range' 696 38).all (C18.nodeOK G18) = true :=
  all_comb q14_17 p14_18 (by norm_num) (by norm_num)

theorem q14_19 : (List.range' 696 41).all (C18.nodeOK G18) = true :=
  all_comb q14_18 p14_19 (by norm_num) (by norm_num)

theorem q14_20 : (List.range' 696 42).all (C18.nodeOK G18) = true :=
  all_comb q14_19 p14_20 (by norm_num) (by norm_num)

theorem q14_21 : (List.range' 696 43).all (C18.nodeOK G18) = true :=
  all_comb q14_20 p14_21 (by norm_num) (by norm_num)

theorem q14_22 : (List.range' 696 45).all (C18.nodeOK G18) = true :=
  all_comb q14_21 p14_22 (by norm_num) (by norm_num)

theorem q14_23 : (List.range' 696 48).all (C18.nodeOK G18) = true :=
  all_comb q14_22 p14_23 (by norm_num) (by norm_num)

theorem q14_24 : (List.range' 696 51).all (C18.nodeOK G18) = true :=
  all_comb q14_23 p14_24 (by norm_num) (by norm_num)

theorem q14_25 : (List.range' 696 53).all (C18.nodeOK G18) = true :=
  all_comb q14_24 p14_25 (by norm_num) (by norm_num)

theorem q14_26 : (List.range' 696 55).all (C18.nodeOK G18) = true :=
  all_comb q14_25 p14_26 (by norm_num) (by norm_num)

theorem q14_27 : (List.range' 696 58).all (C18.nodeOK G18) = true :=
  all_comb q14_26 p14_27 (by norm_num) (by norm_num)

theorem q14_28 : (List.range' 696 59).all (C18.nodeOK G18) = true :=
  all_comb q14_27 p14_28 (by norm_num) (by norm_num)

theorem q14_29 : (List.range' 696 60).all (C18.nodeOK G18) = true :=
  all_comb q14_28 p14_29 (by norm_num) (by norm_num)

theorem q14_30 : (List.range' 696 61).all (C18.nodeOK G18) = true :=
  all_comb q14_29 p14_30 (by norm_num) (by norm_num)

theorem ok14 : (List.range' 696 61).all (C18.nodeOK G18) = true :=
  q14_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
