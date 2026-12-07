/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 3060..3114. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p55_0 : (List.range' 3060 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_1 : (List.range' 3062 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_2 : (List.range' 3064 4).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_3 : (List.range' 3068 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_rows : (List.range (C18.size 3070)).all (C18.rowOK G18 3070) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_free : C18.free 3070 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c0 : C18.choiceOK G18 3070 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c1 : C18.choiceOK G18 3070 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c2 : C18.choiceOK G18 3070 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c3 : C18.choiceOK G18 3070 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c4 : C18.choiceOK G18 3070 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c5 : C18.choiceOK G18 3070 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c6 : C18.choiceOK G18 3070 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_c7 : C18.choiceOK G18 3070 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p55_4_mul : decide (C18.mul 3070 < G18.M) = true := by
  decide +kernel

theorem p55_4 : (List.range' 3070 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p55_4_rows p55_4_free p55_4_mul
    p55_4_c0 p55_4_c1 p55_4_c2 p55_4_c3 p55_4_c4 p55_4_c5 p55_4_c6 p55_4_c7

set_option maxRecDepth 100000 in
theorem p55_5 : (List.range' 3071 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_6 : (List.range' 3072 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_7 : (List.range' 3073 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_8 : (List.range' 3075 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_9 : (List.range' 3077 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_10 : (List.range' 3078 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_11 : (List.range' 3079 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_12 : (List.range' 3081 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_13 : (List.range' 3083 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_14 : (List.range' 3085 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_15 : (List.range' 3086 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_16 : (List.range' 3087 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_17 : (List.range' 3090 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_18 : (List.range' 3092 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_19 : (List.range' 3095 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_20 : (List.range' 3097 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_21 : (List.range' 3099 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_22 : (List.range' 3101 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_23 : (List.range' 3103 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_24 : (List.range' 3105 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_25 : (List.range' 3107 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_26 : (List.range' 3108 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_27 : (List.range' 3109 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_28 : (List.range' 3111 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p55_29 : (List.range' 3114 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q55_0 : (List.range' 3060 2).all (C18.nodeOK G18) = true :=
  p55_0

theorem q55_1 : (List.range' 3060 4).all (C18.nodeOK G18) = true :=
  all_comb q55_0 p55_1 (by norm_num) (by norm_num)

theorem q55_2 : (List.range' 3060 8).all (C18.nodeOK G18) = true :=
  all_comb q55_1 p55_2 (by norm_num) (by norm_num)

theorem q55_3 : (List.range' 3060 10).all (C18.nodeOK G18) = true :=
  all_comb q55_2 p55_3 (by norm_num) (by norm_num)

theorem q55_4 : (List.range' 3060 11).all (C18.nodeOK G18) = true :=
  all_comb q55_3 p55_4 (by norm_num) (by norm_num)

theorem q55_5 : (List.range' 3060 12).all (C18.nodeOK G18) = true :=
  all_comb q55_4 p55_5 (by norm_num) (by norm_num)

theorem q55_6 : (List.range' 3060 13).all (C18.nodeOK G18) = true :=
  all_comb q55_5 p55_6 (by norm_num) (by norm_num)

theorem q55_7 : (List.range' 3060 15).all (C18.nodeOK G18) = true :=
  all_comb q55_6 p55_7 (by norm_num) (by norm_num)

theorem q55_8 : (List.range' 3060 17).all (C18.nodeOK G18) = true :=
  all_comb q55_7 p55_8 (by norm_num) (by norm_num)

theorem q55_9 : (List.range' 3060 18).all (C18.nodeOK G18) = true :=
  all_comb q55_8 p55_9 (by norm_num) (by norm_num)

theorem q55_10 : (List.range' 3060 19).all (C18.nodeOK G18) = true :=
  all_comb q55_9 p55_10 (by norm_num) (by norm_num)

theorem q55_11 : (List.range' 3060 21).all (C18.nodeOK G18) = true :=
  all_comb q55_10 p55_11 (by norm_num) (by norm_num)

theorem q55_12 : (List.range' 3060 23).all (C18.nodeOK G18) = true :=
  all_comb q55_11 p55_12 (by norm_num) (by norm_num)

theorem q55_13 : (List.range' 3060 25).all (C18.nodeOK G18) = true :=
  all_comb q55_12 p55_13 (by norm_num) (by norm_num)

theorem q55_14 : (List.range' 3060 26).all (C18.nodeOK G18) = true :=
  all_comb q55_13 p55_14 (by norm_num) (by norm_num)

theorem q55_15 : (List.range' 3060 27).all (C18.nodeOK G18) = true :=
  all_comb q55_14 p55_15 (by norm_num) (by norm_num)

theorem q55_16 : (List.range' 3060 30).all (C18.nodeOK G18) = true :=
  all_comb q55_15 p55_16 (by norm_num) (by norm_num)

theorem q55_17 : (List.range' 3060 32).all (C18.nodeOK G18) = true :=
  all_comb q55_16 p55_17 (by norm_num) (by norm_num)

theorem q55_18 : (List.range' 3060 35).all (C18.nodeOK G18) = true :=
  all_comb q55_17 p55_18 (by norm_num) (by norm_num)

theorem q55_19 : (List.range' 3060 37).all (C18.nodeOK G18) = true :=
  all_comb q55_18 p55_19 (by norm_num) (by norm_num)

theorem q55_20 : (List.range' 3060 39).all (C18.nodeOK G18) = true :=
  all_comb q55_19 p55_20 (by norm_num) (by norm_num)

theorem q55_21 : (List.range' 3060 41).all (C18.nodeOK G18) = true :=
  all_comb q55_20 p55_21 (by norm_num) (by norm_num)

theorem q55_22 : (List.range' 3060 43).all (C18.nodeOK G18) = true :=
  all_comb q55_21 p55_22 (by norm_num) (by norm_num)

theorem q55_23 : (List.range' 3060 45).all (C18.nodeOK G18) = true :=
  all_comb q55_22 p55_23 (by norm_num) (by norm_num)

theorem q55_24 : (List.range' 3060 47).all (C18.nodeOK G18) = true :=
  all_comb q55_23 p55_24 (by norm_num) (by norm_num)

theorem q55_25 : (List.range' 3060 48).all (C18.nodeOK G18) = true :=
  all_comb q55_24 p55_25 (by norm_num) (by norm_num)

theorem q55_26 : (List.range' 3060 49).all (C18.nodeOK G18) = true :=
  all_comb q55_25 p55_26 (by norm_num) (by norm_num)

theorem q55_27 : (List.range' 3060 51).all (C18.nodeOK G18) = true :=
  all_comb q55_26 p55_27 (by norm_num) (by norm_num)

theorem q55_28 : (List.range' 3060 54).all (C18.nodeOK G18) = true :=
  all_comb q55_27 p55_28 (by norm_num) (by norm_num)

theorem q55_29 : (List.range' 3060 55).all (C18.nodeOK G18) = true :=
  all_comb q55_28 p55_29 (by norm_num) (by norm_num)

theorem ok55 : (List.range' 3060 55).all (C18.nodeOK G18) = true :=
  q55_29

end NormalNumbers.SqrtTwoRoutes.RunBudget18
