/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1490..1549. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p28_0 : (List.range' 1490 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_1 : (List.range' 1492 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_2 : (List.range' 1495 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_3 : (List.range' 1497 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_4 : (List.range' 1500 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_5 : (List.range' 1501 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_6 : (List.range' 1502 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_7 : (List.range' 1503 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_8 : (List.range' 1505 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_9 : (List.range' 1508 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_10 : (List.range' 1510 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_11 : (List.range' 1512 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_12 : (List.range' 1513 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_13 : (List.range' 1515 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_14 : (List.range' 1517 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_15 : (List.range' 1519 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_16 : (List.range' 1521 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_17 : (List.range' 1523 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_18 : (List.range' 1525 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_19 : (List.range' 1527 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_20 : (List.range' 1528 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_21 : (List.range' 1530 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_22 : (List.range' 1532 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_23 : (List.range' 1533 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_24 : (List.range' 1535 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_25 : (List.range' 1536 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_26 : (List.range' 1537 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_27 : (List.range' 1538 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_28 : (List.range' 1539 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_29 : (List.range' 1542 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_30 : (List.range' 1544 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_31 : (List.range' 1547 3).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q28_0 : (List.range' 1490 2).all (C18.nodeOK G18) = true :=
  p28_0

theorem q28_1 : (List.range' 1490 5).all (C18.nodeOK G18) = true :=
  all_comb q28_0 p28_1 (by norm_num) (by norm_num)

theorem q28_2 : (List.range' 1490 7).all (C18.nodeOK G18) = true :=
  all_comb q28_1 p28_2 (by norm_num) (by norm_num)

theorem q28_3 : (List.range' 1490 10).all (C18.nodeOK G18) = true :=
  all_comb q28_2 p28_3 (by norm_num) (by norm_num)

theorem q28_4 : (List.range' 1490 11).all (C18.nodeOK G18) = true :=
  all_comb q28_3 p28_4 (by norm_num) (by norm_num)

theorem q28_5 : (List.range' 1490 12).all (C18.nodeOK G18) = true :=
  all_comb q28_4 p28_5 (by norm_num) (by norm_num)

theorem q28_6 : (List.range' 1490 13).all (C18.nodeOK G18) = true :=
  all_comb q28_5 p28_6 (by norm_num) (by norm_num)

theorem q28_7 : (List.range' 1490 15).all (C18.nodeOK G18) = true :=
  all_comb q28_6 p28_7 (by norm_num) (by norm_num)

theorem q28_8 : (List.range' 1490 18).all (C18.nodeOK G18) = true :=
  all_comb q28_7 p28_8 (by norm_num) (by norm_num)

theorem q28_9 : (List.range' 1490 20).all (C18.nodeOK G18) = true :=
  all_comb q28_8 p28_9 (by norm_num) (by norm_num)

theorem q28_10 : (List.range' 1490 22).all (C18.nodeOK G18) = true :=
  all_comb q28_9 p28_10 (by norm_num) (by norm_num)

theorem q28_11 : (List.range' 1490 23).all (C18.nodeOK G18) = true :=
  all_comb q28_10 p28_11 (by norm_num) (by norm_num)

theorem q28_12 : (List.range' 1490 25).all (C18.nodeOK G18) = true :=
  all_comb q28_11 p28_12 (by norm_num) (by norm_num)

theorem q28_13 : (List.range' 1490 27).all (C18.nodeOK G18) = true :=
  all_comb q28_12 p28_13 (by norm_num) (by norm_num)

theorem q28_14 : (List.range' 1490 29).all (C18.nodeOK G18) = true :=
  all_comb q28_13 p28_14 (by norm_num) (by norm_num)

theorem q28_15 : (List.range' 1490 31).all (C18.nodeOK G18) = true :=
  all_comb q28_14 p28_15 (by norm_num) (by norm_num)

theorem q28_16 : (List.range' 1490 33).all (C18.nodeOK G18) = true :=
  all_comb q28_15 p28_16 (by norm_num) (by norm_num)

theorem q28_17 : (List.range' 1490 35).all (C18.nodeOK G18) = true :=
  all_comb q28_16 p28_17 (by norm_num) (by norm_num)

theorem q28_18 : (List.range' 1490 37).all (C18.nodeOK G18) = true :=
  all_comb q28_17 p28_18 (by norm_num) (by norm_num)

theorem q28_19 : (List.range' 1490 38).all (C18.nodeOK G18) = true :=
  all_comb q28_18 p28_19 (by norm_num) (by norm_num)

theorem q28_20 : (List.range' 1490 40).all (C18.nodeOK G18) = true :=
  all_comb q28_19 p28_20 (by norm_num) (by norm_num)

theorem q28_21 : (List.range' 1490 42).all (C18.nodeOK G18) = true :=
  all_comb q28_20 p28_21 (by norm_num) (by norm_num)

theorem q28_22 : (List.range' 1490 43).all (C18.nodeOK G18) = true :=
  all_comb q28_21 p28_22 (by norm_num) (by norm_num)

theorem q28_23 : (List.range' 1490 45).all (C18.nodeOK G18) = true :=
  all_comb q28_22 p28_23 (by norm_num) (by norm_num)

theorem q28_24 : (List.range' 1490 46).all (C18.nodeOK G18) = true :=
  all_comb q28_23 p28_24 (by norm_num) (by norm_num)

theorem q28_25 : (List.range' 1490 47).all (C18.nodeOK G18) = true :=
  all_comb q28_24 p28_25 (by norm_num) (by norm_num)

theorem q28_26 : (List.range' 1490 48).all (C18.nodeOK G18) = true :=
  all_comb q28_25 p28_26 (by norm_num) (by norm_num)

theorem q28_27 : (List.range' 1490 49).all (C18.nodeOK G18) = true :=
  all_comb q28_26 p28_27 (by norm_num) (by norm_num)

theorem q28_28 : (List.range' 1490 52).all (C18.nodeOK G18) = true :=
  all_comb q28_27 p28_28 (by norm_num) (by norm_num)

theorem q28_29 : (List.range' 1490 54).all (C18.nodeOK G18) = true :=
  all_comb q28_28 p28_29 (by norm_num) (by norm_num)

theorem q28_30 : (List.range' 1490 57).all (C18.nodeOK G18) = true :=
  all_comb q28_29 p28_30 (by norm_num) (by norm_num)

theorem q28_31 : (List.range' 1490 60).all (C18.nodeOK G18) = true :=
  all_comb q28_30 p28_31 (by norm_num) (by norm_num)

theorem ok28 : (List.range' 1490 60).all (C18.nodeOK G18) = true :=
  q28_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
