/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2579..2643. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p46_0 : (List.range' 2579 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_1 : (List.range' 2582 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_2 : (List.range' 2584 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_3 : (List.range' 2585 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_4 : (List.range' 2588 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_5 : (List.range' 2590 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_6 : (List.range' 2592 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_7 : (List.range' 2595 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_8 : (List.range' 2597 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_9 : (List.range' 2598 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_10 : (List.range' 2599 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_11 : (List.range' 2600 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_12 : (List.range' 2602 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_13 : (List.range' 2605 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_14 : (List.range' 2607 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_15 : (List.range' 2609 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_16 : (List.range' 2612 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_17 : (List.range' 2614 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_18 : (List.range' 2617 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_19 : (List.range' 2619 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_20 : (List.range' 2621 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_21 : (List.range' 2623 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_22 : (List.range' 2625 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_23 : (List.range' 2626 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_24 : (List.range' 2627 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_25 : (List.range' 2629 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_26 : (List.range' 2631 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_27 : (List.range' 2633 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_28 : (List.range' 2635 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_29 : (List.range' 2637 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_30 : (List.range' 2639 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_31 : (List.range' 2641 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p46_32 : (List.range' 2642 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q46_0 : (List.range' 2579 3).all (C18.nodeOK G18) = true :=
  p46_0

theorem q46_1 : (List.range' 2579 5).all (C18.nodeOK G18) = true :=
  all_comb q46_0 p46_1 (by norm_num) (by norm_num)

theorem q46_2 : (List.range' 2579 6).all (C18.nodeOK G18) = true :=
  all_comb q46_1 p46_2 (by norm_num) (by norm_num)

theorem q46_3 : (List.range' 2579 9).all (C18.nodeOK G18) = true :=
  all_comb q46_2 p46_3 (by norm_num) (by norm_num)

theorem q46_4 : (List.range' 2579 11).all (C18.nodeOK G18) = true :=
  all_comb q46_3 p46_4 (by norm_num) (by norm_num)

theorem q46_5 : (List.range' 2579 13).all (C18.nodeOK G18) = true :=
  all_comb q46_4 p46_5 (by norm_num) (by norm_num)

theorem q46_6 : (List.range' 2579 16).all (C18.nodeOK G18) = true :=
  all_comb q46_5 p46_6 (by norm_num) (by norm_num)

theorem q46_7 : (List.range' 2579 18).all (C18.nodeOK G18) = true :=
  all_comb q46_6 p46_7 (by norm_num) (by norm_num)

theorem q46_8 : (List.range' 2579 19).all (C18.nodeOK G18) = true :=
  all_comb q46_7 p46_8 (by norm_num) (by norm_num)

theorem q46_9 : (List.range' 2579 20).all (C18.nodeOK G18) = true :=
  all_comb q46_8 p46_9 (by norm_num) (by norm_num)

theorem q46_10 : (List.range' 2579 21).all (C18.nodeOK G18) = true :=
  all_comb q46_9 p46_10 (by norm_num) (by norm_num)

theorem q46_11 : (List.range' 2579 23).all (C18.nodeOK G18) = true :=
  all_comb q46_10 p46_11 (by norm_num) (by norm_num)

theorem q46_12 : (List.range' 2579 26).all (C18.nodeOK G18) = true :=
  all_comb q46_11 p46_12 (by norm_num) (by norm_num)

theorem q46_13 : (List.range' 2579 28).all (C18.nodeOK G18) = true :=
  all_comb q46_12 p46_13 (by norm_num) (by norm_num)

theorem q46_14 : (List.range' 2579 30).all (C18.nodeOK G18) = true :=
  all_comb q46_13 p46_14 (by norm_num) (by norm_num)

theorem q46_15 : (List.range' 2579 33).all (C18.nodeOK G18) = true :=
  all_comb q46_14 p46_15 (by norm_num) (by norm_num)

theorem q46_16 : (List.range' 2579 35).all (C18.nodeOK G18) = true :=
  all_comb q46_15 p46_16 (by norm_num) (by norm_num)

theorem q46_17 : (List.range' 2579 38).all (C18.nodeOK G18) = true :=
  all_comb q46_16 p46_17 (by norm_num) (by norm_num)

theorem q46_18 : (List.range' 2579 40).all (C18.nodeOK G18) = true :=
  all_comb q46_17 p46_18 (by norm_num) (by norm_num)

theorem q46_19 : (List.range' 2579 42).all (C18.nodeOK G18) = true :=
  all_comb q46_18 p46_19 (by norm_num) (by norm_num)

theorem q46_20 : (List.range' 2579 44).all (C18.nodeOK G18) = true :=
  all_comb q46_19 p46_20 (by norm_num) (by norm_num)

theorem q46_21 : (List.range' 2579 46).all (C18.nodeOK G18) = true :=
  all_comb q46_20 p46_21 (by norm_num) (by norm_num)

theorem q46_22 : (List.range' 2579 47).all (C18.nodeOK G18) = true :=
  all_comb q46_21 p46_22 (by norm_num) (by norm_num)

theorem q46_23 : (List.range' 2579 48).all (C18.nodeOK G18) = true :=
  all_comb q46_22 p46_23 (by norm_num) (by norm_num)

theorem q46_24 : (List.range' 2579 50).all (C18.nodeOK G18) = true :=
  all_comb q46_23 p46_24 (by norm_num) (by norm_num)

theorem q46_25 : (List.range' 2579 52).all (C18.nodeOK G18) = true :=
  all_comb q46_24 p46_25 (by norm_num) (by norm_num)

theorem q46_26 : (List.range' 2579 54).all (C18.nodeOK G18) = true :=
  all_comb q46_25 p46_26 (by norm_num) (by norm_num)

theorem q46_27 : (List.range' 2579 56).all (C18.nodeOK G18) = true :=
  all_comb q46_26 p46_27 (by norm_num) (by norm_num)

theorem q46_28 : (List.range' 2579 58).all (C18.nodeOK G18) = true :=
  all_comb q46_27 p46_28 (by norm_num) (by norm_num)

theorem q46_29 : (List.range' 2579 60).all (C18.nodeOK G18) = true :=
  all_comb q46_28 p46_29 (by norm_num) (by norm_num)

theorem q46_30 : (List.range' 2579 62).all (C18.nodeOK G18) = true :=
  all_comb q46_29 p46_30 (by norm_num) (by norm_num)

theorem q46_31 : (List.range' 2579 63).all (C18.nodeOK G18) = true :=
  all_comb q46_30 p46_31 (by norm_num) (by norm_num)

theorem q46_32 : (List.range' 2579 65).all (C18.nodeOK G18) = true :=
  all_comb q46_31 p46_32 (by norm_num) (by norm_num)

theorem ok46 : (List.range' 2579 65).all (C18.nodeOK G18) = true :=
  q46_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
