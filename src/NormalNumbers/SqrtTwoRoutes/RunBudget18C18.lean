/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 933..967. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p18_0 : (List.range' 933 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_1 : (List.range' 935 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_2 : (List.range' 936 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_3 : (List.range' 937 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_4 : (List.range' 939 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_5 : (List.range' 941 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_rows : (List.range (C18.size 943)).all (C18.rowOK G18 943) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_free : C18.free 943 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c0 : C18.choiceOK G18 943 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c1 : C18.choiceOK G18 943 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c2 : C18.choiceOK G18 943 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c3 : C18.choiceOK G18 943 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c4 : C18.choiceOK G18 943 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c5 : C18.choiceOK G18 943 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c6 : C18.choiceOK G18 943 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_c7 : C18.choiceOK G18 943 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p18_6_mul : decide (C18.mul 943 < G18.M) = true := by
  decide +kernel

theorem p18_6 : (List.range' 943 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p18_6_rows p18_6_free p18_6_mul
    p18_6_c0 p18_6_c1 p18_6_c2 p18_6_c3 p18_6_c4 p18_6_c5 p18_6_c6 p18_6_c7

set_option maxRecDepth 100000 in
theorem p18_7 : (List.range' 944 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_8 : (List.range' 945 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_9 : (List.range' 946 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_10 : (List.range' 947 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_11 : (List.range' 948 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_12 : (List.range' 950 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_13 : (List.range' 951 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_14 : (List.range' 953 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_15 : (List.range' 955 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_16 : (List.range' 957 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_17 : (List.range' 959 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_18 : (List.range' 961 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_19 : (List.range' 963 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_20 : (List.range' 964 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_21 : (List.range' 966 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q18_0 : (List.range' 933 2).all (C18.nodeOK G18) = true :=
  p18_0

theorem q18_1 : (List.range' 933 3).all (C18.nodeOK G18) = true :=
  all_comb q18_0 p18_1 (by norm_num) (by norm_num)

theorem q18_2 : (List.range' 933 4).all (C18.nodeOK G18) = true :=
  all_comb q18_1 p18_2 (by norm_num) (by norm_num)

theorem q18_3 : (List.range' 933 6).all (C18.nodeOK G18) = true :=
  all_comb q18_2 p18_3 (by norm_num) (by norm_num)

theorem q18_4 : (List.range' 933 8).all (C18.nodeOK G18) = true :=
  all_comb q18_3 p18_4 (by norm_num) (by norm_num)

theorem q18_5 : (List.range' 933 10).all (C18.nodeOK G18) = true :=
  all_comb q18_4 p18_5 (by norm_num) (by norm_num)

theorem q18_6 : (List.range' 933 11).all (C18.nodeOK G18) = true :=
  all_comb q18_5 p18_6 (by norm_num) (by norm_num)

theorem q18_7 : (List.range' 933 12).all (C18.nodeOK G18) = true :=
  all_comb q18_6 p18_7 (by norm_num) (by norm_num)

theorem q18_8 : (List.range' 933 13).all (C18.nodeOK G18) = true :=
  all_comb q18_7 p18_8 (by norm_num) (by norm_num)

theorem q18_9 : (List.range' 933 14).all (C18.nodeOK G18) = true :=
  all_comb q18_8 p18_9 (by norm_num) (by norm_num)

theorem q18_10 : (List.range' 933 15).all (C18.nodeOK G18) = true :=
  all_comb q18_9 p18_10 (by norm_num) (by norm_num)

theorem q18_11 : (List.range' 933 17).all (C18.nodeOK G18) = true :=
  all_comb q18_10 p18_11 (by norm_num) (by norm_num)

theorem q18_12 : (List.range' 933 18).all (C18.nodeOK G18) = true :=
  all_comb q18_11 p18_12 (by norm_num) (by norm_num)

theorem q18_13 : (List.range' 933 20).all (C18.nodeOK G18) = true :=
  all_comb q18_12 p18_13 (by norm_num) (by norm_num)

theorem q18_14 : (List.range' 933 22).all (C18.nodeOK G18) = true :=
  all_comb q18_13 p18_14 (by norm_num) (by norm_num)

theorem q18_15 : (List.range' 933 24).all (C18.nodeOK G18) = true :=
  all_comb q18_14 p18_15 (by norm_num) (by norm_num)

theorem q18_16 : (List.range' 933 26).all (C18.nodeOK G18) = true :=
  all_comb q18_15 p18_16 (by norm_num) (by norm_num)

theorem q18_17 : (List.range' 933 28).all (C18.nodeOK G18) = true :=
  all_comb q18_16 p18_17 (by norm_num) (by norm_num)

theorem q18_18 : (List.range' 933 30).all (C18.nodeOK G18) = true :=
  all_comb q18_17 p18_18 (by norm_num) (by norm_num)

theorem q18_19 : (List.range' 933 31).all (C18.nodeOK G18) = true :=
  all_comb q18_18 p18_19 (by norm_num) (by norm_num)

theorem q18_20 : (List.range' 933 33).all (C18.nodeOK G18) = true :=
  all_comb q18_19 p18_20 (by norm_num) (by norm_num)

theorem q18_21 : (List.range' 933 35).all (C18.nodeOK G18) = true :=
  all_comb q18_20 p18_21 (by norm_num) (by norm_num)

theorem ok18 : (List.range' 933 35).all (C18.nodeOK G18) = true :=
  q18_21

end NormalNumbers.SqrtTwoRoutes.RunBudget18
