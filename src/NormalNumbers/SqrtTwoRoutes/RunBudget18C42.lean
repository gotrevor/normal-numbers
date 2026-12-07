/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data
import NormalNumbers.SqrtTwoRoutes.RunBudgetSplit

/-! Kernel check of run-budget certificate nodes 2347..2391. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p42_0 : (List.range' 2347 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_1 : (List.range' 2349 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_2 : (List.range' 2351 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_3 : (List.range' 2353 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_4 : (List.range' 2354 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_5 : (List.range' 2356 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_6 : (List.range' 2359 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_7 : (List.range' 2361 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_8 : (List.range' 2362 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_9 : (List.range' 2364 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_10 : (List.range' 2366 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_11 : (List.range' 2368 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_12 : (List.range' 2370 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_13 : (List.range' 2373 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_14 : (List.range' 2375 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_15 : (List.range' 2377 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_16 : (List.range' 2379 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_17 : (List.range' 2382 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_18 : (List.range' 2384 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_19 : (List.range' 2387 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_rows : (List.range (C18.size 2389)).all (C18.rowOK G18 2389) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_free : C18.free 2389 = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c0 : C18.choiceOK G18 2389 0 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c1 : C18.choiceOK G18 2389 1 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c2 : C18.choiceOK G18 2389 2 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c3 : C18.choiceOK G18 2389 3 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c4 : C18.choiceOK G18 2389 4 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c5 : C18.choiceOK G18 2389 5 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c6 : C18.choiceOK G18 2389 6 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_c7 : C18.choiceOK G18 2389 7 = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem p42_20_mul : decide (C18.mul 2389 < G18.M) = true := by
  decide +kernel

theorem p42_20 : (List.range' 2389 1).all (C18.nodeOK G18) = true :=
  RunBudgetSplit.single_of_choices p42_20_rows p42_20_free p42_20_mul
    p42_20_c0 p42_20_c1 p42_20_c2 p42_20_c3 p42_20_c4 p42_20_c5 p42_20_c6 p42_20_c7

set_option maxRecDepth 100000 in
theorem p42_21 : (List.range' 2390 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p42_22 : (List.range' 2391 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q42_0 : (List.range' 2347 2).all (C18.nodeOK G18) = true :=
  p42_0

theorem q42_1 : (List.range' 2347 4).all (C18.nodeOK G18) = true :=
  all_comb q42_0 p42_1 (by norm_num) (by norm_num)

theorem q42_2 : (List.range' 2347 6).all (C18.nodeOK G18) = true :=
  all_comb q42_1 p42_2 (by norm_num) (by norm_num)

theorem q42_3 : (List.range' 2347 7).all (C18.nodeOK G18) = true :=
  all_comb q42_2 p42_3 (by norm_num) (by norm_num)

theorem q42_4 : (List.range' 2347 9).all (C18.nodeOK G18) = true :=
  all_comb q42_3 p42_4 (by norm_num) (by norm_num)

theorem q42_5 : (List.range' 2347 12).all (C18.nodeOK G18) = true :=
  all_comb q42_4 p42_5 (by norm_num) (by norm_num)

theorem q42_6 : (List.range' 2347 14).all (C18.nodeOK G18) = true :=
  all_comb q42_5 p42_6 (by norm_num) (by norm_num)

theorem q42_7 : (List.range' 2347 15).all (C18.nodeOK G18) = true :=
  all_comb q42_6 p42_7 (by norm_num) (by norm_num)

theorem q42_8 : (List.range' 2347 17).all (C18.nodeOK G18) = true :=
  all_comb q42_7 p42_8 (by norm_num) (by norm_num)

theorem q42_9 : (List.range' 2347 19).all (C18.nodeOK G18) = true :=
  all_comb q42_8 p42_9 (by norm_num) (by norm_num)

theorem q42_10 : (List.range' 2347 21).all (C18.nodeOK G18) = true :=
  all_comb q42_9 p42_10 (by norm_num) (by norm_num)

theorem q42_11 : (List.range' 2347 23).all (C18.nodeOK G18) = true :=
  all_comb q42_10 p42_11 (by norm_num) (by norm_num)

theorem q42_12 : (List.range' 2347 26).all (C18.nodeOK G18) = true :=
  all_comb q42_11 p42_12 (by norm_num) (by norm_num)

theorem q42_13 : (List.range' 2347 28).all (C18.nodeOK G18) = true :=
  all_comb q42_12 p42_13 (by norm_num) (by norm_num)

theorem q42_14 : (List.range' 2347 30).all (C18.nodeOK G18) = true :=
  all_comb q42_13 p42_14 (by norm_num) (by norm_num)

theorem q42_15 : (List.range' 2347 32).all (C18.nodeOK G18) = true :=
  all_comb q42_14 p42_15 (by norm_num) (by norm_num)

theorem q42_16 : (List.range' 2347 35).all (C18.nodeOK G18) = true :=
  all_comb q42_15 p42_16 (by norm_num) (by norm_num)

theorem q42_17 : (List.range' 2347 37).all (C18.nodeOK G18) = true :=
  all_comb q42_16 p42_17 (by norm_num) (by norm_num)

theorem q42_18 : (List.range' 2347 40).all (C18.nodeOK G18) = true :=
  all_comb q42_17 p42_18 (by norm_num) (by norm_num)

theorem q42_19 : (List.range' 2347 42).all (C18.nodeOK G18) = true :=
  all_comb q42_18 p42_19 (by norm_num) (by norm_num)

theorem q42_20 : (List.range' 2347 43).all (C18.nodeOK G18) = true :=
  all_comb q42_19 p42_20 (by norm_num) (by norm_num)

theorem q42_21 : (List.range' 2347 44).all (C18.nodeOK G18) = true :=
  all_comb q42_20 p42_21 (by norm_num) (by norm_num)

theorem q42_22 : (List.range' 2347 45).all (C18.nodeOK G18) = true :=
  all_comb q42_21 p42_22 (by norm_num) (by norm_num)

theorem ok42 : (List.range' 2347 45).all (C18.nodeOK G18) = true :=
  q42_22

end NormalNumbers.SqrtTwoRoutes.RunBudget18
