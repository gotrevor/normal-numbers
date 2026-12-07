/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2644..2697. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p47_0 : (List.range' 2644 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_1 : (List.range' 2646 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_2 : (List.range' 2647 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_3 : (List.range' 2649 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_4 : (List.range' 2651 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_5 : (List.range' 2653 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_6 : (List.range' 2655 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_7 : (List.range' 2656 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_8 : (List.range' 2658 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_9 : (List.range' 2660 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_10 : (List.range' 2663 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_11 : (List.range' 2665 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_12 : (List.range' 2667 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_13 : (List.range' 2669 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_14 : (List.range' 2670 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_15 : (List.range' 2671 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_16 : (List.range' 2672 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_17 : (List.range' 2674 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_18 : (List.range' 2675 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_19 : (List.range' 2678 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_20 : (List.range' 2680 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_21 : (List.range' 2683 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_22 : (List.range' 2685 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_23 : (List.range' 2686 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_24 : (List.range' 2688 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_25 : (List.range' 2689 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_26 : (List.range' 2690 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_27 : (List.range' 2692 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_28 : (List.range' 2693 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_29 : (List.range' 2695 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p47_30 : (List.range' 2696 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q47_0 : (List.range' 2644 2).all (C18.nodeOK G18) = true :=
  p47_0

theorem q47_1 : (List.range' 2644 3).all (C18.nodeOK G18) = true :=
  all_comb q47_0 p47_1 (by norm_num) (by norm_num)

theorem q47_2 : (List.range' 2644 5).all (C18.nodeOK G18) = true :=
  all_comb q47_1 p47_2 (by norm_num) (by norm_num)

theorem q47_3 : (List.range' 2644 7).all (C18.nodeOK G18) = true :=
  all_comb q47_2 p47_3 (by norm_num) (by norm_num)

theorem q47_4 : (List.range' 2644 9).all (C18.nodeOK G18) = true :=
  all_comb q47_3 p47_4 (by norm_num) (by norm_num)

theorem q47_5 : (List.range' 2644 11).all (C18.nodeOK G18) = true :=
  all_comb q47_4 p47_5 (by norm_num) (by norm_num)

theorem q47_6 : (List.range' 2644 12).all (C18.nodeOK G18) = true :=
  all_comb q47_5 p47_6 (by norm_num) (by norm_num)

theorem q47_7 : (List.range' 2644 14).all (C18.nodeOK G18) = true :=
  all_comb q47_6 p47_7 (by norm_num) (by norm_num)

theorem q47_8 : (List.range' 2644 16).all (C18.nodeOK G18) = true :=
  all_comb q47_7 p47_8 (by norm_num) (by norm_num)

theorem q47_9 : (List.range' 2644 19).all (C18.nodeOK G18) = true :=
  all_comb q47_8 p47_9 (by norm_num) (by norm_num)

theorem q47_10 : (List.range' 2644 21).all (C18.nodeOK G18) = true :=
  all_comb q47_9 p47_10 (by norm_num) (by norm_num)

theorem q47_11 : (List.range' 2644 23).all (C18.nodeOK G18) = true :=
  all_comb q47_10 p47_11 (by norm_num) (by norm_num)

theorem q47_12 : (List.range' 2644 25).all (C18.nodeOK G18) = true :=
  all_comb q47_11 p47_12 (by norm_num) (by norm_num)

theorem q47_13 : (List.range' 2644 26).all (C18.nodeOK G18) = true :=
  all_comb q47_12 p47_13 (by norm_num) (by norm_num)

theorem q47_14 : (List.range' 2644 27).all (C18.nodeOK G18) = true :=
  all_comb q47_13 p47_14 (by norm_num) (by norm_num)

theorem q47_15 : (List.range' 2644 28).all (C18.nodeOK G18) = true :=
  all_comb q47_14 p47_15 (by norm_num) (by norm_num)

theorem q47_16 : (List.range' 2644 30).all (C18.nodeOK G18) = true :=
  all_comb q47_15 p47_16 (by norm_num) (by norm_num)

theorem q47_17 : (List.range' 2644 31).all (C18.nodeOK G18) = true :=
  all_comb q47_16 p47_17 (by norm_num) (by norm_num)

theorem q47_18 : (List.range' 2644 34).all (C18.nodeOK G18) = true :=
  all_comb q47_17 p47_18 (by norm_num) (by norm_num)

theorem q47_19 : (List.range' 2644 36).all (C18.nodeOK G18) = true :=
  all_comb q47_18 p47_19 (by norm_num) (by norm_num)

theorem q47_20 : (List.range' 2644 39).all (C18.nodeOK G18) = true :=
  all_comb q47_19 p47_20 (by norm_num) (by norm_num)

theorem q47_21 : (List.range' 2644 41).all (C18.nodeOK G18) = true :=
  all_comb q47_20 p47_21 (by norm_num) (by norm_num)

theorem q47_22 : (List.range' 2644 42).all (C18.nodeOK G18) = true :=
  all_comb q47_21 p47_22 (by norm_num) (by norm_num)

theorem q47_23 : (List.range' 2644 44).all (C18.nodeOK G18) = true :=
  all_comb q47_22 p47_23 (by norm_num) (by norm_num)

theorem q47_24 : (List.range' 2644 45).all (C18.nodeOK G18) = true :=
  all_comb q47_23 p47_24 (by norm_num) (by norm_num)

theorem q47_25 : (List.range' 2644 46).all (C18.nodeOK G18) = true :=
  all_comb q47_24 p47_25 (by norm_num) (by norm_num)

theorem q47_26 : (List.range' 2644 48).all (C18.nodeOK G18) = true :=
  all_comb q47_25 p47_26 (by norm_num) (by norm_num)

theorem q47_27 : (List.range' 2644 49).all (C18.nodeOK G18) = true :=
  all_comb q47_26 p47_27 (by norm_num) (by norm_num)

theorem q47_28 : (List.range' 2644 51).all (C18.nodeOK G18) = true :=
  all_comb q47_27 p47_28 (by norm_num) (by norm_num)

theorem q47_29 : (List.range' 2644 52).all (C18.nodeOK G18) = true :=
  all_comb q47_28 p47_29 (by norm_num) (by norm_num)

theorem q47_30 : (List.range' 2644 54).all (C18.nodeOK G18) = true :=
  all_comb q47_29 p47_30 (by norm_num) (by norm_num)

theorem ok47 : (List.range' 2644 54).all (C18.nodeOK G18) = true :=
  q47_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
