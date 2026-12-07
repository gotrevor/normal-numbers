/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2518..2578. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p45_0 : (List.range' 2518 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_1 : (List.range' 2520 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_2 : (List.range' 2522 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_3 : (List.range' 2524 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_4 : (List.range' 2526 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_5 : (List.range' 2528 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_6 : (List.range' 2531 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_7 : (List.range' 2532 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_8 : (List.range' 2534 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_9 : (List.range' 2537 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_10 : (List.range' 2538 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_11 : (List.range' 2540 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_12 : (List.range' 2541 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_13 : (List.range' 2543 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_14 : (List.range' 2544 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_15 : (List.range' 2547 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_16 : (List.range' 2549 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_17 : (List.range' 2552 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_18 : (List.range' 2553 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_19 : (List.range' 2555 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_20 : (List.range' 2557 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_21 : (List.range' 2560 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_22 : (List.range' 2561 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_23 : (List.range' 2563 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_24 : (List.range' 2566 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_25 : (List.range' 2567 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_26 : (List.range' 2568 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_27 : (List.range' 2569 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_28 : (List.range' 2570 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_29 : (List.range' 2572 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_30 : (List.range' 2575 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p45_31 : (List.range' 2578 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q45_0 : (List.range' 2518 2).all (C18.nodeOK G18) = true :=
  p45_0

theorem q45_1 : (List.range' 2518 4).all (C18.nodeOK G18) = true :=
  all_comb q45_0 p45_1 (by norm_num) (by norm_num)

theorem q45_2 : (List.range' 2518 6).all (C18.nodeOK G18) = true :=
  all_comb q45_1 p45_2 (by norm_num) (by norm_num)

theorem q45_3 : (List.range' 2518 8).all (C18.nodeOK G18) = true :=
  all_comb q45_2 p45_3 (by norm_num) (by norm_num)

theorem q45_4 : (List.range' 2518 10).all (C18.nodeOK G18) = true :=
  all_comb q45_3 p45_4 (by norm_num) (by norm_num)

theorem q45_5 : (List.range' 2518 13).all (C18.nodeOK G18) = true :=
  all_comb q45_4 p45_5 (by norm_num) (by norm_num)

theorem q45_6 : (List.range' 2518 14).all (C18.nodeOK G18) = true :=
  all_comb q45_5 p45_6 (by norm_num) (by norm_num)

theorem q45_7 : (List.range' 2518 16).all (C18.nodeOK G18) = true :=
  all_comb q45_6 p45_7 (by norm_num) (by norm_num)

theorem q45_8 : (List.range' 2518 19).all (C18.nodeOK G18) = true :=
  all_comb q45_7 p45_8 (by norm_num) (by norm_num)

theorem q45_9 : (List.range' 2518 20).all (C18.nodeOK G18) = true :=
  all_comb q45_8 p45_9 (by norm_num) (by norm_num)

theorem q45_10 : (List.range' 2518 22).all (C18.nodeOK G18) = true :=
  all_comb q45_9 p45_10 (by norm_num) (by norm_num)

theorem q45_11 : (List.range' 2518 23).all (C18.nodeOK G18) = true :=
  all_comb q45_10 p45_11 (by norm_num) (by norm_num)

theorem q45_12 : (List.range' 2518 25).all (C18.nodeOK G18) = true :=
  all_comb q45_11 p45_12 (by norm_num) (by norm_num)

theorem q45_13 : (List.range' 2518 26).all (C18.nodeOK G18) = true :=
  all_comb q45_12 p45_13 (by norm_num) (by norm_num)

theorem q45_14 : (List.range' 2518 29).all (C18.nodeOK G18) = true :=
  all_comb q45_13 p45_14 (by norm_num) (by norm_num)

theorem q45_15 : (List.range' 2518 31).all (C18.nodeOK G18) = true :=
  all_comb q45_14 p45_15 (by norm_num) (by norm_num)

theorem q45_16 : (List.range' 2518 34).all (C18.nodeOK G18) = true :=
  all_comb q45_15 p45_16 (by norm_num) (by norm_num)

theorem q45_17 : (List.range' 2518 35).all (C18.nodeOK G18) = true :=
  all_comb q45_16 p45_17 (by norm_num) (by norm_num)

theorem q45_18 : (List.range' 2518 37).all (C18.nodeOK G18) = true :=
  all_comb q45_17 p45_18 (by norm_num) (by norm_num)

theorem q45_19 : (List.range' 2518 39).all (C18.nodeOK G18) = true :=
  all_comb q45_18 p45_19 (by norm_num) (by norm_num)

theorem q45_20 : (List.range' 2518 42).all (C18.nodeOK G18) = true :=
  all_comb q45_19 p45_20 (by norm_num) (by norm_num)

theorem q45_21 : (List.range' 2518 43).all (C18.nodeOK G18) = true :=
  all_comb q45_20 p45_21 (by norm_num) (by norm_num)

theorem q45_22 : (List.range' 2518 45).all (C18.nodeOK G18) = true :=
  all_comb q45_21 p45_22 (by norm_num) (by norm_num)

theorem q45_23 : (List.range' 2518 48).all (C18.nodeOK G18) = true :=
  all_comb q45_22 p45_23 (by norm_num) (by norm_num)

theorem q45_24 : (List.range' 2518 49).all (C18.nodeOK G18) = true :=
  all_comb q45_23 p45_24 (by norm_num) (by norm_num)

theorem q45_25 : (List.range' 2518 50).all (C18.nodeOK G18) = true :=
  all_comb q45_24 p45_25 (by norm_num) (by norm_num)

theorem q45_26 : (List.range' 2518 51).all (C18.nodeOK G18) = true :=
  all_comb q45_25 p45_26 (by norm_num) (by norm_num)

theorem q45_27 : (List.range' 2518 52).all (C18.nodeOK G18) = true :=
  all_comb q45_26 p45_27 (by norm_num) (by norm_num)

theorem q45_28 : (List.range' 2518 54).all (C18.nodeOK G18) = true :=
  all_comb q45_27 p45_28 (by norm_num) (by norm_num)

theorem q45_29 : (List.range' 2518 57).all (C18.nodeOK G18) = true :=
  all_comb q45_28 p45_29 (by norm_num) (by norm_num)

theorem q45_30 : (List.range' 2518 60).all (C18.nodeOK G18) = true :=
  all_comb q45_29 p45_30 (by norm_num) (by norm_num)

theorem q45_31 : (List.range' 2518 61).all (C18.nodeOK G18) = true :=
  all_comb q45_30 p45_31 (by norm_num) (by norm_num)

theorem ok45 : (List.range' 2518 61).all (C18.nodeOK G18) = true :=
  q45_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
