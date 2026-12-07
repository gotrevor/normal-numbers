/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 235..274. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p05_0 : (List.range' 235 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_1 : (List.range' 237 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_2 : (List.range' 239 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_3 : (List.range' 241 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_4 : (List.range' 242 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_5 : (List.range' 244 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_6 : (List.range' 246 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_7 : (List.range' 248 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_8 : (List.range' 250 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_9 : (List.range' 252 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_10 : (List.range' 254 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_11 : (List.range' 256 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_rows : (List.range (C18.size 258)).all (C18.rowOK G18 258) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_free : C18.free 258 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c0 : C18.choiceOK G18 258 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c1 : C18.choiceOK G18 258 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c2 : C18.choiceOK G18 258 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c3 : C18.choiceOK G18 258 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c4 : C18.choiceOK G18 258 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c5 : C18.choiceOK G18 258 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c6 : C18.choiceOK G18 258 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_c7 : C18.choiceOK G18 258 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p05_12_mul : decide (C18.mul 258 < G18.M) = true := by
  decide +kernel

theorem p05_12 : (List.range' 258 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p05_12_rows p05_12_free p05_12_mul
    p05_12_c0 p05_12_c1 p05_12_c2 p05_12_c3 p05_12_c4 p05_12_c5 p05_12_c6 p05_12_c7

set_option maxRecDepth 100000 in
theorem p05_13 : (List.range' 259 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_14 : (List.range' 260 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_15 : (List.range' 261 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_16 : (List.range' 262 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_17 : (List.range' 263 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_18 : (List.range' 264 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_19 : (List.range' 266 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_20 : (List.range' 267 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_21 : (List.range' 270 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_22 : (List.range' 271 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_23 : (List.range' 273 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q05_0 : (List.range' 235 2).all (C18.nodeOK G18) = true :=
  p05_0

theorem q05_1 : (List.range' 235 4).all (C18.nodeOK G18) = true :=
  all_comb q05_0 p05_1 (by norm_num) (by norm_num)

theorem q05_2 : (List.range' 235 6).all (C18.nodeOK G18) = true :=
  all_comb q05_1 p05_2 (by norm_num) (by norm_num)

theorem q05_3 : (List.range' 235 7).all (C18.nodeOK G18) = true :=
  all_comb q05_2 p05_3 (by norm_num) (by norm_num)

theorem q05_4 : (List.range' 235 9).all (C18.nodeOK G18) = true :=
  all_comb q05_3 p05_4 (by norm_num) (by norm_num)

theorem q05_5 : (List.range' 235 11).all (C18.nodeOK G18) = true :=
  all_comb q05_4 p05_5 (by norm_num) (by norm_num)

theorem q05_6 : (List.range' 235 13).all (C18.nodeOK G18) = true :=
  all_comb q05_5 p05_6 (by norm_num) (by norm_num)

theorem q05_7 : (List.range' 235 15).all (C18.nodeOK G18) = true :=
  all_comb q05_6 p05_7 (by norm_num) (by norm_num)

theorem q05_8 : (List.range' 235 17).all (C18.nodeOK G18) = true :=
  all_comb q05_7 p05_8 (by norm_num) (by norm_num)

theorem q05_9 : (List.range' 235 19).all (C18.nodeOK G18) = true :=
  all_comb q05_8 p05_9 (by norm_num) (by norm_num)

theorem q05_10 : (List.range' 235 21).all (C18.nodeOK G18) = true :=
  all_comb q05_9 p05_10 (by norm_num) (by norm_num)

theorem q05_11 : (List.range' 235 23).all (C18.nodeOK G18) = true :=
  all_comb q05_10 p05_11 (by norm_num) (by norm_num)

theorem q05_12 : (List.range' 235 24).all (C18.nodeOK G18) = true :=
  all_comb q05_11 p05_12 (by norm_num) (by norm_num)

theorem q05_13 : (List.range' 235 25).all (C18.nodeOK G18) = true :=
  all_comb q05_12 p05_13 (by norm_num) (by norm_num)

theorem q05_14 : (List.range' 235 26).all (C18.nodeOK G18) = true :=
  all_comb q05_13 p05_14 (by norm_num) (by norm_num)

theorem q05_15 : (List.range' 235 27).all (C18.nodeOK G18) = true :=
  all_comb q05_14 p05_15 (by norm_num) (by norm_num)

theorem q05_16 : (List.range' 235 28).all (C18.nodeOK G18) = true :=
  all_comb q05_15 p05_16 (by norm_num) (by norm_num)

theorem q05_17 : (List.range' 235 29).all (C18.nodeOK G18) = true :=
  all_comb q05_16 p05_17 (by norm_num) (by norm_num)

theorem q05_18 : (List.range' 235 31).all (C18.nodeOK G18) = true :=
  all_comb q05_17 p05_18 (by norm_num) (by norm_num)

theorem q05_19 : (List.range' 235 32).all (C18.nodeOK G18) = true :=
  all_comb q05_18 p05_19 (by norm_num) (by norm_num)

theorem q05_20 : (List.range' 235 35).all (C18.nodeOK G18) = true :=
  all_comb q05_19 p05_20 (by norm_num) (by norm_num)

theorem q05_21 : (List.range' 235 36).all (C18.nodeOK G18) = true :=
  all_comb q05_20 p05_21 (by norm_num) (by norm_num)

theorem q05_22 : (List.range' 235 38).all (C18.nodeOK G18) = true :=
  all_comb q05_21 p05_22 (by norm_num) (by norm_num)

theorem q05_23 : (List.range' 235 40).all (C18.nodeOK G18) = true :=
  all_comb q05_22 p05_23 (by norm_num) (by norm_num)

theorem ok05 : (List.range' 235 40).all (C18.nodeOK G18) = true :=
  q05_23

end NormalNumbers.SqrtTwoRoutes.RunBudget18
