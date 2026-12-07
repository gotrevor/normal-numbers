/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2698..2756. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p48_0 : (List.range' 2698 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_1 : (List.range' 2700 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_2 : (List.range' 2702 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_3 : (List.range' 2705 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_4 : (List.range' 2706 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_5 : (List.range' 2707 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_6 : (List.range' 2709 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_7 : (List.range' 2712 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_8 : (List.range' 2714 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_9 : (List.range' 2716 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_10 : (List.range' 2718 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_11 : (List.range' 2719 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_12 : (List.range' 2720 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_13 : (List.range' 2722 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_14 : (List.range' 2725 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_15 : (List.range' 2727 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_16 : (List.range' 2729 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_17 : (List.range' 2731 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_18 : (List.range' 2734 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_19 : (List.range' 2735 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_20 : (List.range' 2736 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_21 : (List.range' 2737 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_22 : (List.range' 2739 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_23 : (List.range' 2741 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_24 : (List.range' 2743 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_25 : (List.range' 2745 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_26 : (List.range' 2747 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_27 : (List.range' 2749 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_28 : (List.range' 2751 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_29 : (List.range' 2753 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_30 : (List.range' 2755 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p48_31 : (List.range' 2756 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q48_0 : (List.range' 2698 2).all (C18.nodeOK G18) = true :=
  p48_0

theorem q48_1 : (List.range' 2698 4).all (C18.nodeOK G18) = true :=
  all_comb q48_0 p48_1 (by norm_num) (by norm_num)

theorem q48_2 : (List.range' 2698 7).all (C18.nodeOK G18) = true :=
  all_comb q48_1 p48_2 (by norm_num) (by norm_num)

theorem q48_3 : (List.range' 2698 8).all (C18.nodeOK G18) = true :=
  all_comb q48_2 p48_3 (by norm_num) (by norm_num)

theorem q48_4 : (List.range' 2698 9).all (C18.nodeOK G18) = true :=
  all_comb q48_3 p48_4 (by norm_num) (by norm_num)

theorem q48_5 : (List.range' 2698 11).all (C18.nodeOK G18) = true :=
  all_comb q48_4 p48_5 (by norm_num) (by norm_num)

theorem q48_6 : (List.range' 2698 14).all (C18.nodeOK G18) = true :=
  all_comb q48_5 p48_6 (by norm_num) (by norm_num)

theorem q48_7 : (List.range' 2698 16).all (C18.nodeOK G18) = true :=
  all_comb q48_6 p48_7 (by norm_num) (by norm_num)

theorem q48_8 : (List.range' 2698 18).all (C18.nodeOK G18) = true :=
  all_comb q48_7 p48_8 (by norm_num) (by norm_num)

theorem q48_9 : (List.range' 2698 20).all (C18.nodeOK G18) = true :=
  all_comb q48_8 p48_9 (by norm_num) (by norm_num)

theorem q48_10 : (List.range' 2698 21).all (C18.nodeOK G18) = true :=
  all_comb q48_9 p48_10 (by norm_num) (by norm_num)

theorem q48_11 : (List.range' 2698 22).all (C18.nodeOK G18) = true :=
  all_comb q48_10 p48_11 (by norm_num) (by norm_num)

theorem q48_12 : (List.range' 2698 24).all (C18.nodeOK G18) = true :=
  all_comb q48_11 p48_12 (by norm_num) (by norm_num)

theorem q48_13 : (List.range' 2698 27).all (C18.nodeOK G18) = true :=
  all_comb q48_12 p48_13 (by norm_num) (by norm_num)

theorem q48_14 : (List.range' 2698 29).all (C18.nodeOK G18) = true :=
  all_comb q48_13 p48_14 (by norm_num) (by norm_num)

theorem q48_15 : (List.range' 2698 31).all (C18.nodeOK G18) = true :=
  all_comb q48_14 p48_15 (by norm_num) (by norm_num)

theorem q48_16 : (List.range' 2698 33).all (C18.nodeOK G18) = true :=
  all_comb q48_15 p48_16 (by norm_num) (by norm_num)

theorem q48_17 : (List.range' 2698 36).all (C18.nodeOK G18) = true :=
  all_comb q48_16 p48_17 (by norm_num) (by norm_num)

theorem q48_18 : (List.range' 2698 37).all (C18.nodeOK G18) = true :=
  all_comb q48_17 p48_18 (by norm_num) (by norm_num)

theorem q48_19 : (List.range' 2698 38).all (C18.nodeOK G18) = true :=
  all_comb q48_18 p48_19 (by norm_num) (by norm_num)

theorem q48_20 : (List.range' 2698 39).all (C18.nodeOK G18) = true :=
  all_comb q48_19 p48_20 (by norm_num) (by norm_num)

theorem q48_21 : (List.range' 2698 41).all (C18.nodeOK G18) = true :=
  all_comb q48_20 p48_21 (by norm_num) (by norm_num)

theorem q48_22 : (List.range' 2698 43).all (C18.nodeOK G18) = true :=
  all_comb q48_21 p48_22 (by norm_num) (by norm_num)

theorem q48_23 : (List.range' 2698 45).all (C18.nodeOK G18) = true :=
  all_comb q48_22 p48_23 (by norm_num) (by norm_num)

theorem q48_24 : (List.range' 2698 47).all (C18.nodeOK G18) = true :=
  all_comb q48_23 p48_24 (by norm_num) (by norm_num)

theorem q48_25 : (List.range' 2698 49).all (C18.nodeOK G18) = true :=
  all_comb q48_24 p48_25 (by norm_num) (by norm_num)

theorem q48_26 : (List.range' 2698 51).all (C18.nodeOK G18) = true :=
  all_comb q48_25 p48_26 (by norm_num) (by norm_num)

theorem q48_27 : (List.range' 2698 53).all (C18.nodeOK G18) = true :=
  all_comb q48_26 p48_27 (by norm_num) (by norm_num)

theorem q48_28 : (List.range' 2698 55).all (C18.nodeOK G18) = true :=
  all_comb q48_27 p48_28 (by norm_num) (by norm_num)

theorem q48_29 : (List.range' 2698 57).all (C18.nodeOK G18) = true :=
  all_comb q48_28 p48_29 (by norm_num) (by norm_num)

theorem q48_30 : (List.range' 2698 58).all (C18.nodeOK G18) = true :=
  all_comb q48_29 p48_30 (by norm_num) (by norm_num)

theorem q48_31 : (List.range' 2698 59).all (C18.nodeOK G18) = true :=
  all_comb q48_30 p48_31 (by norm_num) (by norm_num)

theorem ok48 : (List.range' 2698 59).all (C18.nodeOK G18) = true :=
  q48_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
