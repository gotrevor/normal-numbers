/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2453..2517. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p44_0 : (List.range' 2453 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_1 : (List.range' 2454 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_2 : (List.range' 2456 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_3 : (List.range' 2458 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_4 : (List.range' 2460 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_5 : (List.range' 2462 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_6 : (List.range' 2464 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_7 : (List.range' 2465 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_8 : (List.range' 2467 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_9 : (List.range' 2469 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_10 : (List.range' 2471 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_11 : (List.range' 2474 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_12 : (List.range' 2475 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_13 : (List.range' 2476 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_14 : (List.range' 2479 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_15 : (List.range' 2481 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_16 : (List.range' 2483 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_17 : (List.range' 2484 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_18 : (List.range' 2486 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_19 : (List.range' 2488 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_20 : (List.range' 2491 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_21 : (List.range' 2492 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_22 : (List.range' 2494 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_23 : (List.range' 2497 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_24 : (List.range' 2499 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_25 : (List.range' 2501 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_26 : (List.range' 2503 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_27 : (List.range' 2505 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_28 : (List.range' 2506 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_29 : (List.range' 2507 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_30 : (List.range' 2509 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_31 : (List.range' 2512 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_32 : (List.range' 2514 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p44_33 : (List.range' 2516 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q44_0 : (List.range' 2453 1).all (C18.nodeOK G18) = true :=
  p44_0

theorem q44_1 : (List.range' 2453 3).all (C18.nodeOK G18) = true :=
  all_comb q44_0 p44_1 (by norm_num) (by norm_num)

theorem q44_2 : (List.range' 2453 5).all (C18.nodeOK G18) = true :=
  all_comb q44_1 p44_2 (by norm_num) (by norm_num)

theorem q44_3 : (List.range' 2453 7).all (C18.nodeOK G18) = true :=
  all_comb q44_2 p44_3 (by norm_num) (by norm_num)

theorem q44_4 : (List.range' 2453 9).all (C18.nodeOK G18) = true :=
  all_comb q44_3 p44_4 (by norm_num) (by norm_num)

theorem q44_5 : (List.range' 2453 11).all (C18.nodeOK G18) = true :=
  all_comb q44_4 p44_5 (by norm_num) (by norm_num)

theorem q44_6 : (List.range' 2453 12).all (C18.nodeOK G18) = true :=
  all_comb q44_5 p44_6 (by norm_num) (by norm_num)

theorem q44_7 : (List.range' 2453 14).all (C18.nodeOK G18) = true :=
  all_comb q44_6 p44_7 (by norm_num) (by norm_num)

theorem q44_8 : (List.range' 2453 16).all (C18.nodeOK G18) = true :=
  all_comb q44_7 p44_8 (by norm_num) (by norm_num)

theorem q44_9 : (List.range' 2453 18).all (C18.nodeOK G18) = true :=
  all_comb q44_8 p44_9 (by norm_num) (by norm_num)

theorem q44_10 : (List.range' 2453 21).all (C18.nodeOK G18) = true :=
  all_comb q44_9 p44_10 (by norm_num) (by norm_num)

theorem q44_11 : (List.range' 2453 22).all (C18.nodeOK G18) = true :=
  all_comb q44_10 p44_11 (by norm_num) (by norm_num)

theorem q44_12 : (List.range' 2453 23).all (C18.nodeOK G18) = true :=
  all_comb q44_11 p44_12 (by norm_num) (by norm_num)

theorem q44_13 : (List.range' 2453 26).all (C18.nodeOK G18) = true :=
  all_comb q44_12 p44_13 (by norm_num) (by norm_num)

theorem q44_14 : (List.range' 2453 28).all (C18.nodeOK G18) = true :=
  all_comb q44_13 p44_14 (by norm_num) (by norm_num)

theorem q44_15 : (List.range' 2453 30).all (C18.nodeOK G18) = true :=
  all_comb q44_14 p44_15 (by norm_num) (by norm_num)

theorem q44_16 : (List.range' 2453 31).all (C18.nodeOK G18) = true :=
  all_comb q44_15 p44_16 (by norm_num) (by norm_num)

theorem q44_17 : (List.range' 2453 33).all (C18.nodeOK G18) = true :=
  all_comb q44_16 p44_17 (by norm_num) (by norm_num)

theorem q44_18 : (List.range' 2453 35).all (C18.nodeOK G18) = true :=
  all_comb q44_17 p44_18 (by norm_num) (by norm_num)

theorem q44_19 : (List.range' 2453 38).all (C18.nodeOK G18) = true :=
  all_comb q44_18 p44_19 (by norm_num) (by norm_num)

theorem q44_20 : (List.range' 2453 39).all (C18.nodeOK G18) = true :=
  all_comb q44_19 p44_20 (by norm_num) (by norm_num)

theorem q44_21 : (List.range' 2453 41).all (C18.nodeOK G18) = true :=
  all_comb q44_20 p44_21 (by norm_num) (by norm_num)

theorem q44_22 : (List.range' 2453 44).all (C18.nodeOK G18) = true :=
  all_comb q44_21 p44_22 (by norm_num) (by norm_num)

theorem q44_23 : (List.range' 2453 46).all (C18.nodeOK G18) = true :=
  all_comb q44_22 p44_23 (by norm_num) (by norm_num)

theorem q44_24 : (List.range' 2453 48).all (C18.nodeOK G18) = true :=
  all_comb q44_23 p44_24 (by norm_num) (by norm_num)

theorem q44_25 : (List.range' 2453 50).all (C18.nodeOK G18) = true :=
  all_comb q44_24 p44_25 (by norm_num) (by norm_num)

theorem q44_26 : (List.range' 2453 52).all (C18.nodeOK G18) = true :=
  all_comb q44_25 p44_26 (by norm_num) (by norm_num)

theorem q44_27 : (List.range' 2453 53).all (C18.nodeOK G18) = true :=
  all_comb q44_26 p44_27 (by norm_num) (by norm_num)

theorem q44_28 : (List.range' 2453 54).all (C18.nodeOK G18) = true :=
  all_comb q44_27 p44_28 (by norm_num) (by norm_num)

theorem q44_29 : (List.range' 2453 56).all (C18.nodeOK G18) = true :=
  all_comb q44_28 p44_29 (by norm_num) (by norm_num)

theorem q44_30 : (List.range' 2453 59).all (C18.nodeOK G18) = true :=
  all_comb q44_29 p44_30 (by norm_num) (by norm_num)

theorem q44_31 : (List.range' 2453 61).all (C18.nodeOK G18) = true :=
  all_comb q44_30 p44_31 (by norm_num) (by norm_num)

theorem q44_32 : (List.range' 2453 63).all (C18.nodeOK G18) = true :=
  all_comb q44_31 p44_32 (by norm_num) (by norm_num)

theorem q44_33 : (List.range' 2453 65).all (C18.nodeOK G18) = true :=
  all_comb q44_32 p44_33 (by norm_num) (by norm_num)

theorem ok44 : (List.range' 2453 65).all (C18.nodeOK G18) = true :=
  q44_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
