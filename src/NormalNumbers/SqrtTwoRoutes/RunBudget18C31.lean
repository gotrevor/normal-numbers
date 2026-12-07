/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1694..1725. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p31_0 : (List.range' 1694 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_1 : (List.range' 1695 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_2 : (List.range' 1696 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_3 : (List.range' 1697 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_4 : (List.range' 1698 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_5 : (List.range' 1699 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_6 : (List.range' 1701 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_7 : (List.range' 1703 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_8 : (List.range' 1704 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_9 : (List.range' 1705 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_10 : (List.range' 1706 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_11 : (List.range' 1708 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_12 : (List.range' 1710 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_13 : (List.range' 1713 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_14 : (List.range' 1715 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_15 : (List.range' 1716 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_16 : (List.range' 1717 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_17 : (List.range' 1718 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_18 : (List.range' 1719 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_19 : (List.range' 1721 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_20 : (List.range' 1723 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_21 : (List.range' 1724 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_22 : (List.range' 1725 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q31_0 : (List.range' 1694 1).all (C18.nodeOK G18) = true :=
  p31_0

theorem q31_1 : (List.range' 1694 2).all (C18.nodeOK G18) = true :=
  all_comb q31_0 p31_1 (by norm_num) (by norm_num)

theorem q31_2 : (List.range' 1694 3).all (C18.nodeOK G18) = true :=
  all_comb q31_1 p31_2 (by norm_num) (by norm_num)

theorem q31_3 : (List.range' 1694 4).all (C18.nodeOK G18) = true :=
  all_comb q31_2 p31_3 (by norm_num) (by norm_num)

theorem q31_4 : (List.range' 1694 5).all (C18.nodeOK G18) = true :=
  all_comb q31_3 p31_4 (by norm_num) (by norm_num)

theorem q31_5 : (List.range' 1694 7).all (C18.nodeOK G18) = true :=
  all_comb q31_4 p31_5 (by norm_num) (by norm_num)

theorem q31_6 : (List.range' 1694 9).all (C18.nodeOK G18) = true :=
  all_comb q31_5 p31_6 (by norm_num) (by norm_num)

theorem q31_7 : (List.range' 1694 10).all (C18.nodeOK G18) = true :=
  all_comb q31_6 p31_7 (by norm_num) (by norm_num)

theorem q31_8 : (List.range' 1694 11).all (C18.nodeOK G18) = true :=
  all_comb q31_7 p31_8 (by norm_num) (by norm_num)

theorem q31_9 : (List.range' 1694 12).all (C18.nodeOK G18) = true :=
  all_comb q31_8 p31_9 (by norm_num) (by norm_num)

theorem q31_10 : (List.range' 1694 14).all (C18.nodeOK G18) = true :=
  all_comb q31_9 p31_10 (by norm_num) (by norm_num)

theorem q31_11 : (List.range' 1694 16).all (C18.nodeOK G18) = true :=
  all_comb q31_10 p31_11 (by norm_num) (by norm_num)

theorem q31_12 : (List.range' 1694 19).all (C18.nodeOK G18) = true :=
  all_comb q31_11 p31_12 (by norm_num) (by norm_num)

theorem q31_13 : (List.range' 1694 21).all (C18.nodeOK G18) = true :=
  all_comb q31_12 p31_13 (by norm_num) (by norm_num)

theorem q31_14 : (List.range' 1694 22).all (C18.nodeOK G18) = true :=
  all_comb q31_13 p31_14 (by norm_num) (by norm_num)

theorem q31_15 : (List.range' 1694 23).all (C18.nodeOK G18) = true :=
  all_comb q31_14 p31_15 (by norm_num) (by norm_num)

theorem q31_16 : (List.range' 1694 24).all (C18.nodeOK G18) = true :=
  all_comb q31_15 p31_16 (by norm_num) (by norm_num)

theorem q31_17 : (List.range' 1694 25).all (C18.nodeOK G18) = true :=
  all_comb q31_16 p31_17 (by norm_num) (by norm_num)

theorem q31_18 : (List.range' 1694 27).all (C18.nodeOK G18) = true :=
  all_comb q31_17 p31_18 (by norm_num) (by norm_num)

theorem q31_19 : (List.range' 1694 29).all (C18.nodeOK G18) = true :=
  all_comb q31_18 p31_19 (by norm_num) (by norm_num)

theorem q31_20 : (List.range' 1694 30).all (C18.nodeOK G18) = true :=
  all_comb q31_19 p31_20 (by norm_num) (by norm_num)

theorem q31_21 : (List.range' 1694 31).all (C18.nodeOK G18) = true :=
  all_comb q31_20 p31_21 (by norm_num) (by norm_num)

theorem q31_22 : (List.range' 1694 32).all (C18.nodeOK G18) = true :=
  all_comb q31_21 p31_22 (by norm_num) (by norm_num)

theorem ok31 : (List.range' 1694 32).all (C18.nodeOK G18) = true :=
  q31_22

end NormalNumbers.SqrtTwoRoutes.RunBudget18
