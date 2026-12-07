/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1441..1489. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p27_0 : (List.range' 1441 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_1 : (List.range' 1443 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_2 : (List.range' 1446 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_3 : (List.range' 1448 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_4 : (List.range' 1449 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_5 : (List.range' 1451 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_6 : (List.range' 1452 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_7 : (List.range' 1453 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_8 : (List.range' 1455 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_9 : (List.range' 1457 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_10 : (List.range' 1459 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_11 : (List.range' 1460 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_12 : (List.range' 1462 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_13 : (List.range' 1464 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_14 : (List.range' 1466 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_15 : (List.range' 1468 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_16 : (List.range' 1471 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_17 : (List.range' 1473 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_18 : (List.range' 1475 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_19 : (List.range' 1477 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_20 : (List.range' 1480 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_21 : (List.range' 1482 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_22 : (List.range' 1483 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_23 : (List.range' 1485 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_24 : (List.range' 1487 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_25 : (List.range' 1488 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q27_0 : (List.range' 1441 2).all (C18.nodeOK G18) = true :=
  p27_0

theorem q27_1 : (List.range' 1441 5).all (C18.nodeOK G18) = true :=
  all_comb q27_0 p27_1 (by norm_num) (by norm_num)

theorem q27_2 : (List.range' 1441 7).all (C18.nodeOK G18) = true :=
  all_comb q27_1 p27_2 (by norm_num) (by norm_num)

theorem q27_3 : (List.range' 1441 8).all (C18.nodeOK G18) = true :=
  all_comb q27_2 p27_3 (by norm_num) (by norm_num)

theorem q27_4 : (List.range' 1441 10).all (C18.nodeOK G18) = true :=
  all_comb q27_3 p27_4 (by norm_num) (by norm_num)

theorem q27_5 : (List.range' 1441 11).all (C18.nodeOK G18) = true :=
  all_comb q27_4 p27_5 (by norm_num) (by norm_num)

theorem q27_6 : (List.range' 1441 12).all (C18.nodeOK G18) = true :=
  all_comb q27_5 p27_6 (by norm_num) (by norm_num)

theorem q27_7 : (List.range' 1441 14).all (C18.nodeOK G18) = true :=
  all_comb q27_6 p27_7 (by norm_num) (by norm_num)

theorem q27_8 : (List.range' 1441 16).all (C18.nodeOK G18) = true :=
  all_comb q27_7 p27_8 (by norm_num) (by norm_num)

theorem q27_9 : (List.range' 1441 18).all (C18.nodeOK G18) = true :=
  all_comb q27_8 p27_9 (by norm_num) (by norm_num)

theorem q27_10 : (List.range' 1441 19).all (C18.nodeOK G18) = true :=
  all_comb q27_9 p27_10 (by norm_num) (by norm_num)

theorem q27_11 : (List.range' 1441 21).all (C18.nodeOK G18) = true :=
  all_comb q27_10 p27_11 (by norm_num) (by norm_num)

theorem q27_12 : (List.range' 1441 23).all (C18.nodeOK G18) = true :=
  all_comb q27_11 p27_12 (by norm_num) (by norm_num)

theorem q27_13 : (List.range' 1441 25).all (C18.nodeOK G18) = true :=
  all_comb q27_12 p27_13 (by norm_num) (by norm_num)

theorem q27_14 : (List.range' 1441 27).all (C18.nodeOK G18) = true :=
  all_comb q27_13 p27_14 (by norm_num) (by norm_num)

theorem q27_15 : (List.range' 1441 30).all (C18.nodeOK G18) = true :=
  all_comb q27_14 p27_15 (by norm_num) (by norm_num)

theorem q27_16 : (List.range' 1441 32).all (C18.nodeOK G18) = true :=
  all_comb q27_15 p27_16 (by norm_num) (by norm_num)

theorem q27_17 : (List.range' 1441 34).all (C18.nodeOK G18) = true :=
  all_comb q27_16 p27_17 (by norm_num) (by norm_num)

theorem q27_18 : (List.range' 1441 36).all (C18.nodeOK G18) = true :=
  all_comb q27_17 p27_18 (by norm_num) (by norm_num)

theorem q27_19 : (List.range' 1441 39).all (C18.nodeOK G18) = true :=
  all_comb q27_18 p27_19 (by norm_num) (by norm_num)

theorem q27_20 : (List.range' 1441 41).all (C18.nodeOK G18) = true :=
  all_comb q27_19 p27_20 (by norm_num) (by norm_num)

theorem q27_21 : (List.range' 1441 42).all (C18.nodeOK G18) = true :=
  all_comb q27_20 p27_21 (by norm_num) (by norm_num)

theorem q27_22 : (List.range' 1441 44).all (C18.nodeOK G18) = true :=
  all_comb q27_21 p27_22 (by norm_num) (by norm_num)

theorem q27_23 : (List.range' 1441 46).all (C18.nodeOK G18) = true :=
  all_comb q27_22 p27_23 (by norm_num) (by norm_num)

theorem q27_24 : (List.range' 1441 47).all (C18.nodeOK G18) = true :=
  all_comb q27_23 p27_24 (by norm_num) (by norm_num)

theorem q27_25 : (List.range' 1441 49).all (C18.nodeOK G18) = true :=
  all_comb q27_24 p27_25 (by norm_num) (by norm_num)

theorem ok27 : (List.range' 1441 49).all (C18.nodeOK G18) = true :=
  q27_25

end NormalNumbers.SqrtTwoRoutes.RunBudget18
