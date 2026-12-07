/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 530..581. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p11_0 : (List.range' 530 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_1 : (List.range' 532 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_2 : (List.range' 534 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_3 : (List.range' 536 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_4 : (List.range' 538 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_5 : (List.range' 541 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_6 : (List.range' 544 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_7 : (List.range' 547 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_8 : (List.range' 548 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_9 : (List.range' 549 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_10 : (List.range' 550 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_11 : (List.range' 551 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_12 : (List.range' 553 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_13 : (List.range' 555 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_14 : (List.range' 557 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_15 : (List.range' 559 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_16 : (List.range' 561 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_17 : (List.range' 563 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_18 : (List.range' 564 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_19 : (List.range' 566 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_20 : (List.range' 567 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_21 : (List.range' 569 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_22 : (List.range' 571 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_23 : (List.range' 573 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_24 : (List.range' 575 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_25 : (List.range' 577 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_26 : (List.range' 578 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_27 : (List.range' 580 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q11_0 : (List.range' 530 2).all (C18.nodeOK G18) = true :=
  p11_0

theorem q11_1 : (List.range' 530 4).all (C18.nodeOK G18) = true :=
  all_comb q11_0 p11_1 (by norm_num) (by norm_num)

theorem q11_2 : (List.range' 530 6).all (C18.nodeOK G18) = true :=
  all_comb q11_1 p11_2 (by norm_num) (by norm_num)

theorem q11_3 : (List.range' 530 8).all (C18.nodeOK G18) = true :=
  all_comb q11_2 p11_3 (by norm_num) (by norm_num)

theorem q11_4 : (List.range' 530 11).all (C18.nodeOK G18) = true :=
  all_comb q11_3 p11_4 (by norm_num) (by norm_num)

theorem q11_5 : (List.range' 530 14).all (C18.nodeOK G18) = true :=
  all_comb q11_4 p11_5 (by norm_num) (by norm_num)

theorem q11_6 : (List.range' 530 17).all (C18.nodeOK G18) = true :=
  all_comb q11_5 p11_6 (by norm_num) (by norm_num)

theorem q11_7 : (List.range' 530 18).all (C18.nodeOK G18) = true :=
  all_comb q11_6 p11_7 (by norm_num) (by norm_num)

theorem q11_8 : (List.range' 530 19).all (C18.nodeOK G18) = true :=
  all_comb q11_7 p11_8 (by norm_num) (by norm_num)

theorem q11_9 : (List.range' 530 20).all (C18.nodeOK G18) = true :=
  all_comb q11_8 p11_9 (by norm_num) (by norm_num)

theorem q11_10 : (List.range' 530 21).all (C18.nodeOK G18) = true :=
  all_comb q11_9 p11_10 (by norm_num) (by norm_num)

theorem q11_11 : (List.range' 530 23).all (C18.nodeOK G18) = true :=
  all_comb q11_10 p11_11 (by norm_num) (by norm_num)

theorem q11_12 : (List.range' 530 25).all (C18.nodeOK G18) = true :=
  all_comb q11_11 p11_12 (by norm_num) (by norm_num)

theorem q11_13 : (List.range' 530 27).all (C18.nodeOK G18) = true :=
  all_comb q11_12 p11_13 (by norm_num) (by norm_num)

theorem q11_14 : (List.range' 530 29).all (C18.nodeOK G18) = true :=
  all_comb q11_13 p11_14 (by norm_num) (by norm_num)

theorem q11_15 : (List.range' 530 31).all (C18.nodeOK G18) = true :=
  all_comb q11_14 p11_15 (by norm_num) (by norm_num)

theorem q11_16 : (List.range' 530 33).all (C18.nodeOK G18) = true :=
  all_comb q11_15 p11_16 (by norm_num) (by norm_num)

theorem q11_17 : (List.range' 530 34).all (C18.nodeOK G18) = true :=
  all_comb q11_16 p11_17 (by norm_num) (by norm_num)

theorem q11_18 : (List.range' 530 36).all (C18.nodeOK G18) = true :=
  all_comb q11_17 p11_18 (by norm_num) (by norm_num)

theorem q11_19 : (List.range' 530 37).all (C18.nodeOK G18) = true :=
  all_comb q11_18 p11_19 (by norm_num) (by norm_num)

theorem q11_20 : (List.range' 530 39).all (C18.nodeOK G18) = true :=
  all_comb q11_19 p11_20 (by norm_num) (by norm_num)

theorem q11_21 : (List.range' 530 41).all (C18.nodeOK G18) = true :=
  all_comb q11_20 p11_21 (by norm_num) (by norm_num)

theorem q11_22 : (List.range' 530 43).all (C18.nodeOK G18) = true :=
  all_comb q11_21 p11_22 (by norm_num) (by norm_num)

theorem q11_23 : (List.range' 530 45).all (C18.nodeOK G18) = true :=
  all_comb q11_22 p11_23 (by norm_num) (by norm_num)

theorem q11_24 : (List.range' 530 47).all (C18.nodeOK G18) = true :=
  all_comb q11_23 p11_24 (by norm_num) (by norm_num)

theorem q11_25 : (List.range' 530 48).all (C18.nodeOK G18) = true :=
  all_comb q11_24 p11_25 (by norm_num) (by norm_num)

theorem q11_26 : (List.range' 530 50).all (C18.nodeOK G18) = true :=
  all_comb q11_25 p11_26 (by norm_num) (by norm_num)

theorem q11_27 : (List.range' 530 52).all (C18.nodeOK G18) = true :=
  all_comb q11_26 p11_27 (by norm_num) (by norm_num)

theorem ok11 : (List.range' 530 52).all (C18.nodeOK G18) = true :=
  q11_27

end NormalNumbers.SqrtTwoRoutes.RunBudget18
