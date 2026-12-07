/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1781..1838. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p33_0 : (List.range' 1781 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_1 : (List.range' 1782 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_2 : (List.range' 1784 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_3 : (List.range' 1786 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_4 : (List.range' 1788 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_5 : (List.range' 1789 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_6 : (List.range' 1791 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_7 : (List.range' 1794 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_8 : (List.range' 1796 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_9 : (List.range' 1797 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_10 : (List.range' 1798 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_11 : (List.range' 1799 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_12 : (List.range' 1801 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_13 : (List.range' 1803 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_14 : (List.range' 1805 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_15 : (List.range' 1808 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_16 : (List.range' 1811 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_17 : (List.range' 1813 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_18 : (List.range' 1814 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_19 : (List.range' 1816 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_20 : (List.range' 1818 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_21 : (List.range' 1819 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_22 : (List.range' 1821 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_23 : (List.range' 1822 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_24 : (List.range' 1824 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_25 : (List.range' 1827 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_26 : (List.range' 1828 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_27 : (List.range' 1829 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_28 : (List.range' 1831 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_29 : (List.range' 1833 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_30 : (List.range' 1835 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_31 : (List.range' 1837 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q33_0 : (List.range' 1781 1).all (C18.nodeOK G18) = true :=
  p33_0

theorem q33_1 : (List.range' 1781 3).all (C18.nodeOK G18) = true :=
  all_comb q33_0 p33_1 (by norm_num) (by norm_num)

theorem q33_2 : (List.range' 1781 5).all (C18.nodeOK G18) = true :=
  all_comb q33_1 p33_2 (by norm_num) (by norm_num)

theorem q33_3 : (List.range' 1781 7).all (C18.nodeOK G18) = true :=
  all_comb q33_2 p33_3 (by norm_num) (by norm_num)

theorem q33_4 : (List.range' 1781 8).all (C18.nodeOK G18) = true :=
  all_comb q33_3 p33_4 (by norm_num) (by norm_num)

theorem q33_5 : (List.range' 1781 10).all (C18.nodeOK G18) = true :=
  all_comb q33_4 p33_5 (by norm_num) (by norm_num)

theorem q33_6 : (List.range' 1781 13).all (C18.nodeOK G18) = true :=
  all_comb q33_5 p33_6 (by norm_num) (by norm_num)

theorem q33_7 : (List.range' 1781 15).all (C18.nodeOK G18) = true :=
  all_comb q33_6 p33_7 (by norm_num) (by norm_num)

theorem q33_8 : (List.range' 1781 16).all (C18.nodeOK G18) = true :=
  all_comb q33_7 p33_8 (by norm_num) (by norm_num)

theorem q33_9 : (List.range' 1781 17).all (C18.nodeOK G18) = true :=
  all_comb q33_8 p33_9 (by norm_num) (by norm_num)

theorem q33_10 : (List.range' 1781 18).all (C18.nodeOK G18) = true :=
  all_comb q33_9 p33_10 (by norm_num) (by norm_num)

theorem q33_11 : (List.range' 1781 20).all (C18.nodeOK G18) = true :=
  all_comb q33_10 p33_11 (by norm_num) (by norm_num)

theorem q33_12 : (List.range' 1781 22).all (C18.nodeOK G18) = true :=
  all_comb q33_11 p33_12 (by norm_num) (by norm_num)

theorem q33_13 : (List.range' 1781 24).all (C18.nodeOK G18) = true :=
  all_comb q33_12 p33_13 (by norm_num) (by norm_num)

theorem q33_14 : (List.range' 1781 27).all (C18.nodeOK G18) = true :=
  all_comb q33_13 p33_14 (by norm_num) (by norm_num)

theorem q33_15 : (List.range' 1781 30).all (C18.nodeOK G18) = true :=
  all_comb q33_14 p33_15 (by norm_num) (by norm_num)

theorem q33_16 : (List.range' 1781 32).all (C18.nodeOK G18) = true :=
  all_comb q33_15 p33_16 (by norm_num) (by norm_num)

theorem q33_17 : (List.range' 1781 33).all (C18.nodeOK G18) = true :=
  all_comb q33_16 p33_17 (by norm_num) (by norm_num)

theorem q33_18 : (List.range' 1781 35).all (C18.nodeOK G18) = true :=
  all_comb q33_17 p33_18 (by norm_num) (by norm_num)

theorem q33_19 : (List.range' 1781 37).all (C18.nodeOK G18) = true :=
  all_comb q33_18 p33_19 (by norm_num) (by norm_num)

theorem q33_20 : (List.range' 1781 38).all (C18.nodeOK G18) = true :=
  all_comb q33_19 p33_20 (by norm_num) (by norm_num)

theorem q33_21 : (List.range' 1781 40).all (C18.nodeOK G18) = true :=
  all_comb q33_20 p33_21 (by norm_num) (by norm_num)

theorem q33_22 : (List.range' 1781 41).all (C18.nodeOK G18) = true :=
  all_comb q33_21 p33_22 (by norm_num) (by norm_num)

theorem q33_23 : (List.range' 1781 43).all (C18.nodeOK G18) = true :=
  all_comb q33_22 p33_23 (by norm_num) (by norm_num)

theorem q33_24 : (List.range' 1781 46).all (C18.nodeOK G18) = true :=
  all_comb q33_23 p33_24 (by norm_num) (by norm_num)

theorem q33_25 : (List.range' 1781 47).all (C18.nodeOK G18) = true :=
  all_comb q33_24 p33_25 (by norm_num) (by norm_num)

theorem q33_26 : (List.range' 1781 48).all (C18.nodeOK G18) = true :=
  all_comb q33_25 p33_26 (by norm_num) (by norm_num)

theorem q33_27 : (List.range' 1781 50).all (C18.nodeOK G18) = true :=
  all_comb q33_26 p33_27 (by norm_num) (by norm_num)

theorem q33_28 : (List.range' 1781 52).all (C18.nodeOK G18) = true :=
  all_comb q33_27 p33_28 (by norm_num) (by norm_num)

theorem q33_29 : (List.range' 1781 54).all (C18.nodeOK G18) = true :=
  all_comb q33_28 p33_29 (by norm_num) (by norm_num)

theorem q33_30 : (List.range' 1781 56).all (C18.nodeOK G18) = true :=
  all_comb q33_29 p33_30 (by norm_num) (by norm_num)

theorem q33_31 : (List.range' 1781 58).all (C18.nodeOK G18) = true :=
  all_comb q33_30 p33_31 (by norm_num) (by norm_num)

theorem ok33 : (List.range' 1781 58).all (C18.nodeOK G18) = true :=
  q33_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
