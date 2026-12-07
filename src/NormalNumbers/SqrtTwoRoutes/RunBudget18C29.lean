/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1550..1616. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p29_0 : (List.range' 1550 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_1 : (List.range' 1551 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_2 : (List.range' 1552 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_3 : (List.range' 1554 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_4 : (List.range' 1556 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_5 : (List.range' 1558 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_6 : (List.range' 1559 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_7 : (List.range' 1561 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_8 : (List.range' 1562 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_9 : (List.range' 1564 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_10 : (List.range' 1566 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_11 : (List.range' 1569 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_12 : (List.range' 1571 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_13 : (List.range' 1573 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_14 : (List.range' 1575 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_15 : (List.range' 1578 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_16 : (List.range' 1581 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_17 : (List.range' 1584 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_18 : (List.range' 1585 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_19 : (List.range' 1587 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_20 : (List.range' 1588 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_21 : (List.range' 1590 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_22 : (List.range' 1592 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_23 : (List.range' 1594 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_24 : (List.range' 1596 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_25 : (List.range' 1598 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_26 : (List.range' 1600 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_27 : (List.range' 1602 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_28 : (List.range' 1604 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_29 : (List.range' 1606 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_30 : (List.range' 1608 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_31 : (List.range' 1611 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_32 : (List.range' 1613 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_33 : (List.range' 1614 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_34 : (List.range' 1615 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q29_0 : (List.range' 1550 1).all (C18.nodeOK G18) = true :=
  p29_0

theorem q29_1 : (List.range' 1550 2).all (C18.nodeOK G18) = true :=
  all_comb q29_0 p29_1 (by norm_num) (by norm_num)

theorem q29_2 : (List.range' 1550 4).all (C18.nodeOK G18) = true :=
  all_comb q29_1 p29_2 (by norm_num) (by norm_num)

theorem q29_3 : (List.range' 1550 6).all (C18.nodeOK G18) = true :=
  all_comb q29_2 p29_3 (by norm_num) (by norm_num)

theorem q29_4 : (List.range' 1550 8).all (C18.nodeOK G18) = true :=
  all_comb q29_3 p29_4 (by norm_num) (by norm_num)

theorem q29_5 : (List.range' 1550 9).all (C18.nodeOK G18) = true :=
  all_comb q29_4 p29_5 (by norm_num) (by norm_num)

theorem q29_6 : (List.range' 1550 11).all (C18.nodeOK G18) = true :=
  all_comb q29_5 p29_6 (by norm_num) (by norm_num)

theorem q29_7 : (List.range' 1550 12).all (C18.nodeOK G18) = true :=
  all_comb q29_6 p29_7 (by norm_num) (by norm_num)

theorem q29_8 : (List.range' 1550 14).all (C18.nodeOK G18) = true :=
  all_comb q29_7 p29_8 (by norm_num) (by norm_num)

theorem q29_9 : (List.range' 1550 16).all (C18.nodeOK G18) = true :=
  all_comb q29_8 p29_9 (by norm_num) (by norm_num)

theorem q29_10 : (List.range' 1550 19).all (C18.nodeOK G18) = true :=
  all_comb q29_9 p29_10 (by norm_num) (by norm_num)

theorem q29_11 : (List.range' 1550 21).all (C18.nodeOK G18) = true :=
  all_comb q29_10 p29_11 (by norm_num) (by norm_num)

theorem q29_12 : (List.range' 1550 23).all (C18.nodeOK G18) = true :=
  all_comb q29_11 p29_12 (by norm_num) (by norm_num)

theorem q29_13 : (List.range' 1550 25).all (C18.nodeOK G18) = true :=
  all_comb q29_12 p29_13 (by norm_num) (by norm_num)

theorem q29_14 : (List.range' 1550 28).all (C18.nodeOK G18) = true :=
  all_comb q29_13 p29_14 (by norm_num) (by norm_num)

theorem q29_15 : (List.range' 1550 31).all (C18.nodeOK G18) = true :=
  all_comb q29_14 p29_15 (by norm_num) (by norm_num)

theorem q29_16 : (List.range' 1550 34).all (C18.nodeOK G18) = true :=
  all_comb q29_15 p29_16 (by norm_num) (by norm_num)

theorem q29_17 : (List.range' 1550 35).all (C18.nodeOK G18) = true :=
  all_comb q29_16 p29_17 (by norm_num) (by norm_num)

theorem q29_18 : (List.range' 1550 37).all (C18.nodeOK G18) = true :=
  all_comb q29_17 p29_18 (by norm_num) (by norm_num)

theorem q29_19 : (List.range' 1550 38).all (C18.nodeOK G18) = true :=
  all_comb q29_18 p29_19 (by norm_num) (by norm_num)

theorem q29_20 : (List.range' 1550 40).all (C18.nodeOK G18) = true :=
  all_comb q29_19 p29_20 (by norm_num) (by norm_num)

theorem q29_21 : (List.range' 1550 42).all (C18.nodeOK G18) = true :=
  all_comb q29_20 p29_21 (by norm_num) (by norm_num)

theorem q29_22 : (List.range' 1550 44).all (C18.nodeOK G18) = true :=
  all_comb q29_21 p29_22 (by norm_num) (by norm_num)

theorem q29_23 : (List.range' 1550 46).all (C18.nodeOK G18) = true :=
  all_comb q29_22 p29_23 (by norm_num) (by norm_num)

theorem q29_24 : (List.range' 1550 48).all (C18.nodeOK G18) = true :=
  all_comb q29_23 p29_24 (by norm_num) (by norm_num)

theorem q29_25 : (List.range' 1550 50).all (C18.nodeOK G18) = true :=
  all_comb q29_24 p29_25 (by norm_num) (by norm_num)

theorem q29_26 : (List.range' 1550 52).all (C18.nodeOK G18) = true :=
  all_comb q29_25 p29_26 (by norm_num) (by norm_num)

theorem q29_27 : (List.range' 1550 54).all (C18.nodeOK G18) = true :=
  all_comb q29_26 p29_27 (by norm_num) (by norm_num)

theorem q29_28 : (List.range' 1550 56).all (C18.nodeOK G18) = true :=
  all_comb q29_27 p29_28 (by norm_num) (by norm_num)

theorem q29_29 : (List.range' 1550 58).all (C18.nodeOK G18) = true :=
  all_comb q29_28 p29_29 (by norm_num) (by norm_num)

theorem q29_30 : (List.range' 1550 61).all (C18.nodeOK G18) = true :=
  all_comb q29_29 p29_30 (by norm_num) (by norm_num)

theorem q29_31 : (List.range' 1550 63).all (C18.nodeOK G18) = true :=
  all_comb q29_30 p29_31 (by norm_num) (by norm_num)

theorem q29_32 : (List.range' 1550 64).all (C18.nodeOK G18) = true :=
  all_comb q29_31 p29_32 (by norm_num) (by norm_num)

theorem q29_33 : (List.range' 1550 65).all (C18.nodeOK G18) = true :=
  all_comb q29_32 p29_33 (by norm_num) (by norm_num)

theorem q29_34 : (List.range' 1550 67).all (C18.nodeOK G18) = true :=
  all_comb q29_33 p29_34 (by norm_num) (by norm_num)

theorem ok29 : (List.range' 1550 67).all (C18.nodeOK G18) = true :=
  q29_34

end NormalNumbers.SqrtTwoRoutes.RunBudget18
