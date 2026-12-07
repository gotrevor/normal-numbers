/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 635..695. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p13_0 : (List.range' 635 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_1 : (List.range' 637 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_2 : (List.range' 638 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_3 : (List.range' 639 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_4 : (List.range' 641 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_5 : (List.range' 644 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_6 : (List.range' 645 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_7 : (List.range' 647 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_8 : (List.range' 649 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_9 : (List.range' 651 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_10 : (List.range' 653 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_11 : (List.range' 655 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_12 : (List.range' 658 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_13 : (List.range' 660 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_14 : (List.range' 662 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_15 : (List.range' 665 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_16 : (List.range' 667 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_17 : (List.range' 669 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_18 : (List.range' 671 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_19 : (List.range' 673 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_20 : (List.range' 675 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_21 : (List.range' 677 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_22 : (List.range' 679 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_23 : (List.range' 680 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_24 : (List.range' 682 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_25 : (List.range' 684 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_26 : (List.range' 685 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_27 : (List.range' 687 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_28 : (List.range' 689 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_29 : (List.range' 690 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_30 : (List.range' 692 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_31 : (List.range' 694 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q13_0 : (List.range' 635 2).all (C18.nodeOK G18) = true :=
  p13_0

theorem q13_1 : (List.range' 635 3).all (C18.nodeOK G18) = true :=
  all_comb q13_0 p13_1 (by norm_num) (by norm_num)

theorem q13_2 : (List.range' 635 4).all (C18.nodeOK G18) = true :=
  all_comb q13_1 p13_2 (by norm_num) (by norm_num)

theorem q13_3 : (List.range' 635 6).all (C18.nodeOK G18) = true :=
  all_comb q13_2 p13_3 (by norm_num) (by norm_num)

theorem q13_4 : (List.range' 635 9).all (C18.nodeOK G18) = true :=
  all_comb q13_3 p13_4 (by norm_num) (by norm_num)

theorem q13_5 : (List.range' 635 10).all (C18.nodeOK G18) = true :=
  all_comb q13_4 p13_5 (by norm_num) (by norm_num)

theorem q13_6 : (List.range' 635 12).all (C18.nodeOK G18) = true :=
  all_comb q13_5 p13_6 (by norm_num) (by norm_num)

theorem q13_7 : (List.range' 635 14).all (C18.nodeOK G18) = true :=
  all_comb q13_6 p13_7 (by norm_num) (by norm_num)

theorem q13_8 : (List.range' 635 16).all (C18.nodeOK G18) = true :=
  all_comb q13_7 p13_8 (by norm_num) (by norm_num)

theorem q13_9 : (List.range' 635 18).all (C18.nodeOK G18) = true :=
  all_comb q13_8 p13_9 (by norm_num) (by norm_num)

theorem q13_10 : (List.range' 635 20).all (C18.nodeOK G18) = true :=
  all_comb q13_9 p13_10 (by norm_num) (by norm_num)

theorem q13_11 : (List.range' 635 23).all (C18.nodeOK G18) = true :=
  all_comb q13_10 p13_11 (by norm_num) (by norm_num)

theorem q13_12 : (List.range' 635 25).all (C18.nodeOK G18) = true :=
  all_comb q13_11 p13_12 (by norm_num) (by norm_num)

theorem q13_13 : (List.range' 635 27).all (C18.nodeOK G18) = true :=
  all_comb q13_12 p13_13 (by norm_num) (by norm_num)

theorem q13_14 : (List.range' 635 30).all (C18.nodeOK G18) = true :=
  all_comb q13_13 p13_14 (by norm_num) (by norm_num)

theorem q13_15 : (List.range' 635 32).all (C18.nodeOK G18) = true :=
  all_comb q13_14 p13_15 (by norm_num) (by norm_num)

theorem q13_16 : (List.range' 635 34).all (C18.nodeOK G18) = true :=
  all_comb q13_15 p13_16 (by norm_num) (by norm_num)

theorem q13_17 : (List.range' 635 36).all (C18.nodeOK G18) = true :=
  all_comb q13_16 p13_17 (by norm_num) (by norm_num)

theorem q13_18 : (List.range' 635 38).all (C18.nodeOK G18) = true :=
  all_comb q13_17 p13_18 (by norm_num) (by norm_num)

theorem q13_19 : (List.range' 635 40).all (C18.nodeOK G18) = true :=
  all_comb q13_18 p13_19 (by norm_num) (by norm_num)

theorem q13_20 : (List.range' 635 42).all (C18.nodeOK G18) = true :=
  all_comb q13_19 p13_20 (by norm_num) (by norm_num)

theorem q13_21 : (List.range' 635 44).all (C18.nodeOK G18) = true :=
  all_comb q13_20 p13_21 (by norm_num) (by norm_num)

theorem q13_22 : (List.range' 635 45).all (C18.nodeOK G18) = true :=
  all_comb q13_21 p13_22 (by norm_num) (by norm_num)

theorem q13_23 : (List.range' 635 47).all (C18.nodeOK G18) = true :=
  all_comb q13_22 p13_23 (by norm_num) (by norm_num)

theorem q13_24 : (List.range' 635 49).all (C18.nodeOK G18) = true :=
  all_comb q13_23 p13_24 (by norm_num) (by norm_num)

theorem q13_25 : (List.range' 635 50).all (C18.nodeOK G18) = true :=
  all_comb q13_24 p13_25 (by norm_num) (by norm_num)

theorem q13_26 : (List.range' 635 52).all (C18.nodeOK G18) = true :=
  all_comb q13_25 p13_26 (by norm_num) (by norm_num)

theorem q13_27 : (List.range' 635 54).all (C18.nodeOK G18) = true :=
  all_comb q13_26 p13_27 (by norm_num) (by norm_num)

theorem q13_28 : (List.range' 635 55).all (C18.nodeOK G18) = true :=
  all_comb q13_27 p13_28 (by norm_num) (by norm_num)

theorem q13_29 : (List.range' 635 57).all (C18.nodeOK G18) = true :=
  all_comb q13_28 p13_29 (by norm_num) (by norm_num)

theorem q13_30 : (List.range' 635 59).all (C18.nodeOK G18) = true :=
  all_comb q13_29 p13_30 (by norm_num) (by norm_num)

theorem q13_31 : (List.range' 635 61).all (C18.nodeOK G18) = true :=
  all_comb q13_30 p13_31 (by norm_num) (by norm_num)

theorem ok13 : (List.range' 635 61).all (C18.nodeOK G18) = true :=
  q13_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
