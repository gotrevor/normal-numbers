/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 471..529. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p10_0 : (List.range' 471 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_1 : (List.range' 472 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_2 : (List.range' 474 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_3 : (List.range' 476 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_4 : (List.range' 478 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_5 : (List.range' 480 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_6 : (List.range' 481 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_7 : (List.range' 482 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_8 : (List.range' 484 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_9 : (List.range' 486 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_10 : (List.range' 488 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_11 : (List.range' 490 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_12 : (List.range' 491 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_13 : (List.range' 493 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_14 : (List.range' 495 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_15 : (List.range' 496 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_16 : (List.range' 498 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_17 : (List.range' 499 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_18 : (List.range' 502 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_19 : (List.range' 505 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_20 : (List.range' 506 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_21 : (List.range' 507 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_22 : (List.range' 510 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_23 : (List.range' 512 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_24 : (List.range' 514 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_25 : (List.range' 516 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_26 : (List.range' 518 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_27 : (List.range' 521 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_28 : (List.range' 524 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_29 : (List.range' 525 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_30 : (List.range' 526 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_31 : (List.range' 528 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q10_0 : (List.range' 471 1).all (C18.nodeOK G18) = true :=
  p10_0

theorem q10_1 : (List.range' 471 3).all (C18.nodeOK G18) = true :=
  all_comb q10_0 p10_1 (by norm_num) (by norm_num)

theorem q10_2 : (List.range' 471 5).all (C18.nodeOK G18) = true :=
  all_comb q10_1 p10_2 (by norm_num) (by norm_num)

theorem q10_3 : (List.range' 471 7).all (C18.nodeOK G18) = true :=
  all_comb q10_2 p10_3 (by norm_num) (by norm_num)

theorem q10_4 : (List.range' 471 9).all (C18.nodeOK G18) = true :=
  all_comb q10_3 p10_4 (by norm_num) (by norm_num)

theorem q10_5 : (List.range' 471 10).all (C18.nodeOK G18) = true :=
  all_comb q10_4 p10_5 (by norm_num) (by norm_num)

theorem q10_6 : (List.range' 471 11).all (C18.nodeOK G18) = true :=
  all_comb q10_5 p10_6 (by norm_num) (by norm_num)

theorem q10_7 : (List.range' 471 13).all (C18.nodeOK G18) = true :=
  all_comb q10_6 p10_7 (by norm_num) (by norm_num)

theorem q10_8 : (List.range' 471 15).all (C18.nodeOK G18) = true :=
  all_comb q10_7 p10_8 (by norm_num) (by norm_num)

theorem q10_9 : (List.range' 471 17).all (C18.nodeOK G18) = true :=
  all_comb q10_8 p10_9 (by norm_num) (by norm_num)

theorem q10_10 : (List.range' 471 19).all (C18.nodeOK G18) = true :=
  all_comb q10_9 p10_10 (by norm_num) (by norm_num)

theorem q10_11 : (List.range' 471 20).all (C18.nodeOK G18) = true :=
  all_comb q10_10 p10_11 (by norm_num) (by norm_num)

theorem q10_12 : (List.range' 471 22).all (C18.nodeOK G18) = true :=
  all_comb q10_11 p10_12 (by norm_num) (by norm_num)

theorem q10_13 : (List.range' 471 24).all (C18.nodeOK G18) = true :=
  all_comb q10_12 p10_13 (by norm_num) (by norm_num)

theorem q10_14 : (List.range' 471 25).all (C18.nodeOK G18) = true :=
  all_comb q10_13 p10_14 (by norm_num) (by norm_num)

theorem q10_15 : (List.range' 471 27).all (C18.nodeOK G18) = true :=
  all_comb q10_14 p10_15 (by norm_num) (by norm_num)

theorem q10_16 : (List.range' 471 28).all (C18.nodeOK G18) = true :=
  all_comb q10_15 p10_16 (by norm_num) (by norm_num)

theorem q10_17 : (List.range' 471 31).all (C18.nodeOK G18) = true :=
  all_comb q10_16 p10_17 (by norm_num) (by norm_num)

theorem q10_18 : (List.range' 471 34).all (C18.nodeOK G18) = true :=
  all_comb q10_17 p10_18 (by norm_num) (by norm_num)

theorem q10_19 : (List.range' 471 35).all (C18.nodeOK G18) = true :=
  all_comb q10_18 p10_19 (by norm_num) (by norm_num)

theorem q10_20 : (List.range' 471 36).all (C18.nodeOK G18) = true :=
  all_comb q10_19 p10_20 (by norm_num) (by norm_num)

theorem q10_21 : (List.range' 471 39).all (C18.nodeOK G18) = true :=
  all_comb q10_20 p10_21 (by norm_num) (by norm_num)

theorem q10_22 : (List.range' 471 41).all (C18.nodeOK G18) = true :=
  all_comb q10_21 p10_22 (by norm_num) (by norm_num)

theorem q10_23 : (List.range' 471 43).all (C18.nodeOK G18) = true :=
  all_comb q10_22 p10_23 (by norm_num) (by norm_num)

theorem q10_24 : (List.range' 471 45).all (C18.nodeOK G18) = true :=
  all_comb q10_23 p10_24 (by norm_num) (by norm_num)

theorem q10_25 : (List.range' 471 47).all (C18.nodeOK G18) = true :=
  all_comb q10_24 p10_25 (by norm_num) (by norm_num)

theorem q10_26 : (List.range' 471 50).all (C18.nodeOK G18) = true :=
  all_comb q10_25 p10_26 (by norm_num) (by norm_num)

theorem q10_27 : (List.range' 471 53).all (C18.nodeOK G18) = true :=
  all_comb q10_26 p10_27 (by norm_num) (by norm_num)

theorem q10_28 : (List.range' 471 54).all (C18.nodeOK G18) = true :=
  all_comb q10_27 p10_28 (by norm_num) (by norm_num)

theorem q10_29 : (List.range' 471 55).all (C18.nodeOK G18) = true :=
  all_comb q10_28 p10_29 (by norm_num) (by norm_num)

theorem q10_30 : (List.range' 471 57).all (C18.nodeOK G18) = true :=
  all_comb q10_29 p10_30 (by norm_num) (by norm_num)

theorem q10_31 : (List.range' 471 59).all (C18.nodeOK G18) = true :=
  all_comb q10_30 p10_31 (by norm_num) (by norm_num)

theorem ok10 : (List.range' 471 59).all (C18.nodeOK G18) = true :=
  q10_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
