/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 582..634. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p12_0 : (List.range' 582 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_1 : (List.range' 583 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_2 : (List.range' 585 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_3 : (List.range' 587 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_4 : (List.range' 589 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_5 : (List.range' 591 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_6 : (List.range' 593 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_7 : (List.range' 594 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_8 : (List.range' 596 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_9 : (List.range' 598 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_10 : (List.range' 600 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_11 : (List.range' 602 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_12 : (List.range' 604 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_13 : (List.range' 606 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_14 : (List.range' 607 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_15 : (List.range' 609 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_16 : (List.range' 611 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_17 : (List.range' 613 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_18 : (List.range' 615 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_19 : (List.range' 616 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_20 : (List.range' 617 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_21 : (List.range' 618 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_22 : (List.range' 620 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_23 : (List.range' 622 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_24 : (List.range' 623 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_25 : (List.range' 625 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_26 : (List.range' 628 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_27 : (List.range' 629 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_28 : (List.range' 631 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_29 : (List.range' 633 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_30 : (List.range' 634 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q12_0 : (List.range' 582 1).all (C18.nodeOK G18) = true :=
  p12_0

theorem q12_1 : (List.range' 582 3).all (C18.nodeOK G18) = true :=
  all_comb q12_0 p12_1 (by norm_num) (by norm_num)

theorem q12_2 : (List.range' 582 5).all (C18.nodeOK G18) = true :=
  all_comb q12_1 p12_2 (by norm_num) (by norm_num)

theorem q12_3 : (List.range' 582 7).all (C18.nodeOK G18) = true :=
  all_comb q12_2 p12_3 (by norm_num) (by norm_num)

theorem q12_4 : (List.range' 582 9).all (C18.nodeOK G18) = true :=
  all_comb q12_3 p12_4 (by norm_num) (by norm_num)

theorem q12_5 : (List.range' 582 11).all (C18.nodeOK G18) = true :=
  all_comb q12_4 p12_5 (by norm_num) (by norm_num)

theorem q12_6 : (List.range' 582 12).all (C18.nodeOK G18) = true :=
  all_comb q12_5 p12_6 (by norm_num) (by norm_num)

theorem q12_7 : (List.range' 582 14).all (C18.nodeOK G18) = true :=
  all_comb q12_6 p12_7 (by norm_num) (by norm_num)

theorem q12_8 : (List.range' 582 16).all (C18.nodeOK G18) = true :=
  all_comb q12_7 p12_8 (by norm_num) (by norm_num)

theorem q12_9 : (List.range' 582 18).all (C18.nodeOK G18) = true :=
  all_comb q12_8 p12_9 (by norm_num) (by norm_num)

theorem q12_10 : (List.range' 582 20).all (C18.nodeOK G18) = true :=
  all_comb q12_9 p12_10 (by norm_num) (by norm_num)

theorem q12_11 : (List.range' 582 22).all (C18.nodeOK G18) = true :=
  all_comb q12_10 p12_11 (by norm_num) (by norm_num)

theorem q12_12 : (List.range' 582 24).all (C18.nodeOK G18) = true :=
  all_comb q12_11 p12_12 (by norm_num) (by norm_num)

theorem q12_13 : (List.range' 582 25).all (C18.nodeOK G18) = true :=
  all_comb q12_12 p12_13 (by norm_num) (by norm_num)

theorem q12_14 : (List.range' 582 27).all (C18.nodeOK G18) = true :=
  all_comb q12_13 p12_14 (by norm_num) (by norm_num)

theorem q12_15 : (List.range' 582 29).all (C18.nodeOK G18) = true :=
  all_comb q12_14 p12_15 (by norm_num) (by norm_num)

theorem q12_16 : (List.range' 582 31).all (C18.nodeOK G18) = true :=
  all_comb q12_15 p12_16 (by norm_num) (by norm_num)

theorem q12_17 : (List.range' 582 33).all (C18.nodeOK G18) = true :=
  all_comb q12_16 p12_17 (by norm_num) (by norm_num)

theorem q12_18 : (List.range' 582 34).all (C18.nodeOK G18) = true :=
  all_comb q12_17 p12_18 (by norm_num) (by norm_num)

theorem q12_19 : (List.range' 582 35).all (C18.nodeOK G18) = true :=
  all_comb q12_18 p12_19 (by norm_num) (by norm_num)

theorem q12_20 : (List.range' 582 36).all (C18.nodeOK G18) = true :=
  all_comb q12_19 p12_20 (by norm_num) (by norm_num)

theorem q12_21 : (List.range' 582 38).all (C18.nodeOK G18) = true :=
  all_comb q12_20 p12_21 (by norm_num) (by norm_num)

theorem q12_22 : (List.range' 582 40).all (C18.nodeOK G18) = true :=
  all_comb q12_21 p12_22 (by norm_num) (by norm_num)

theorem q12_23 : (List.range' 582 41).all (C18.nodeOK G18) = true :=
  all_comb q12_22 p12_23 (by norm_num) (by norm_num)

theorem q12_24 : (List.range' 582 43).all (C18.nodeOK G18) = true :=
  all_comb q12_23 p12_24 (by norm_num) (by norm_num)

theorem q12_25 : (List.range' 582 46).all (C18.nodeOK G18) = true :=
  all_comb q12_24 p12_25 (by norm_num) (by norm_num)

theorem q12_26 : (List.range' 582 47).all (C18.nodeOK G18) = true :=
  all_comb q12_25 p12_26 (by norm_num) (by norm_num)

theorem q12_27 : (List.range' 582 49).all (C18.nodeOK G18) = true :=
  all_comb q12_26 p12_27 (by norm_num) (by norm_num)

theorem q12_28 : (List.range' 582 51).all (C18.nodeOK G18) = true :=
  all_comb q12_27 p12_28 (by norm_num) (by norm_num)

theorem q12_29 : (List.range' 582 52).all (C18.nodeOK G18) = true :=
  all_comb q12_28 p12_29 (by norm_num) (by norm_num)

theorem q12_30 : (List.range' 582 53).all (C18.nodeOK G18) = true :=
  all_comb q12_29 p12_30 (by norm_num) (by norm_num)

theorem ok12 : (List.range' 582 53).all (C18.nodeOK G18) = true :=
  q12_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
