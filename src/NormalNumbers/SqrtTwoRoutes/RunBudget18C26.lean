/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1397..1440. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p26_0 : (List.range' 1397 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_1 : (List.range' 1398 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_2 : (List.range' 1399 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_3 : (List.range' 1400 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_4 : (List.range' 1402 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_5 : (List.range' 1403 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_6 : (List.range' 1405 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_7 : (List.range' 1406 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_8 : (List.range' 1408 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_9 : (List.range' 1409 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_10 : (List.range' 1411 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_11 : (List.range' 1412 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_12 : (List.range' 1413 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_13 : (List.range' 1414 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_14 : (List.range' 1415 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_15 : (List.range' 1417 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_16 : (List.range' 1418 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_17 : (List.range' 1419 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_18 : (List.range' 1421 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_19 : (List.range' 1422 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_20 : (List.range' 1424 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_21 : (List.range' 1427 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_22 : (List.range' 1429 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_23 : (List.range' 1430 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_24 : (List.range' 1432 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_25 : (List.range' 1433 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_26 : (List.range' 1434 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_27 : (List.range' 1435 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_28 : (List.range' 1436 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_29 : (List.range' 1438 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_30 : (List.range' 1440 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q26_0 : (List.range' 1397 1).all (C18.nodeOK G18) = true :=
  p26_0

theorem q26_1 : (List.range' 1397 2).all (C18.nodeOK G18) = true :=
  all_comb q26_0 p26_1 (by norm_num) (by norm_num)

theorem q26_2 : (List.range' 1397 3).all (C18.nodeOK G18) = true :=
  all_comb q26_1 p26_2 (by norm_num) (by norm_num)

theorem q26_3 : (List.range' 1397 5).all (C18.nodeOK G18) = true :=
  all_comb q26_2 p26_3 (by norm_num) (by norm_num)

theorem q26_4 : (List.range' 1397 6).all (C18.nodeOK G18) = true :=
  all_comb q26_3 p26_4 (by norm_num) (by norm_num)

theorem q26_5 : (List.range' 1397 8).all (C18.nodeOK G18) = true :=
  all_comb q26_4 p26_5 (by norm_num) (by norm_num)

theorem q26_6 : (List.range' 1397 9).all (C18.nodeOK G18) = true :=
  all_comb q26_5 p26_6 (by norm_num) (by norm_num)

theorem q26_7 : (List.range' 1397 11).all (C18.nodeOK G18) = true :=
  all_comb q26_6 p26_7 (by norm_num) (by norm_num)

theorem q26_8 : (List.range' 1397 12).all (C18.nodeOK G18) = true :=
  all_comb q26_7 p26_8 (by norm_num) (by norm_num)

theorem q26_9 : (List.range' 1397 14).all (C18.nodeOK G18) = true :=
  all_comb q26_8 p26_9 (by norm_num) (by norm_num)

theorem q26_10 : (List.range' 1397 15).all (C18.nodeOK G18) = true :=
  all_comb q26_9 p26_10 (by norm_num) (by norm_num)

theorem q26_11 : (List.range' 1397 16).all (C18.nodeOK G18) = true :=
  all_comb q26_10 p26_11 (by norm_num) (by norm_num)

theorem q26_12 : (List.range' 1397 17).all (C18.nodeOK G18) = true :=
  all_comb q26_11 p26_12 (by norm_num) (by norm_num)

theorem q26_13 : (List.range' 1397 18).all (C18.nodeOK G18) = true :=
  all_comb q26_12 p26_13 (by norm_num) (by norm_num)

theorem q26_14 : (List.range' 1397 20).all (C18.nodeOK G18) = true :=
  all_comb q26_13 p26_14 (by norm_num) (by norm_num)

theorem q26_15 : (List.range' 1397 21).all (C18.nodeOK G18) = true :=
  all_comb q26_14 p26_15 (by norm_num) (by norm_num)

theorem q26_16 : (List.range' 1397 22).all (C18.nodeOK G18) = true :=
  all_comb q26_15 p26_16 (by norm_num) (by norm_num)

theorem q26_17 : (List.range' 1397 24).all (C18.nodeOK G18) = true :=
  all_comb q26_16 p26_17 (by norm_num) (by norm_num)

theorem q26_18 : (List.range' 1397 25).all (C18.nodeOK G18) = true :=
  all_comb q26_17 p26_18 (by norm_num) (by norm_num)

theorem q26_19 : (List.range' 1397 27).all (C18.nodeOK G18) = true :=
  all_comb q26_18 p26_19 (by norm_num) (by norm_num)

theorem q26_20 : (List.range' 1397 30).all (C18.nodeOK G18) = true :=
  all_comb q26_19 p26_20 (by norm_num) (by norm_num)

theorem q26_21 : (List.range' 1397 32).all (C18.nodeOK G18) = true :=
  all_comb q26_20 p26_21 (by norm_num) (by norm_num)

theorem q26_22 : (List.range' 1397 33).all (C18.nodeOK G18) = true :=
  all_comb q26_21 p26_22 (by norm_num) (by norm_num)

theorem q26_23 : (List.range' 1397 35).all (C18.nodeOK G18) = true :=
  all_comb q26_22 p26_23 (by norm_num) (by norm_num)

theorem q26_24 : (List.range' 1397 36).all (C18.nodeOK G18) = true :=
  all_comb q26_23 p26_24 (by norm_num) (by norm_num)

theorem q26_25 : (List.range' 1397 37).all (C18.nodeOK G18) = true :=
  all_comb q26_24 p26_25 (by norm_num) (by norm_num)

theorem q26_26 : (List.range' 1397 38).all (C18.nodeOK G18) = true :=
  all_comb q26_25 p26_26 (by norm_num) (by norm_num)

theorem q26_27 : (List.range' 1397 39).all (C18.nodeOK G18) = true :=
  all_comb q26_26 p26_27 (by norm_num) (by norm_num)

theorem q26_28 : (List.range' 1397 41).all (C18.nodeOK G18) = true :=
  all_comb q26_27 p26_28 (by norm_num) (by norm_num)

theorem q26_29 : (List.range' 1397 43).all (C18.nodeOK G18) = true :=
  all_comb q26_28 p26_29 (by norm_num) (by norm_num)

theorem q26_30 : (List.range' 1397 44).all (C18.nodeOK G18) = true :=
  all_comb q26_29 p26_30 (by norm_num) (by norm_num)

theorem ok26 : (List.range' 1397 44).all (C18.nodeOK G18) = true :=
  q26_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
