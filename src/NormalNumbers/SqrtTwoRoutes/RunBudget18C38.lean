/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2103..2165. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p38_0 : (List.range' 2103 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_1 : (List.range' 2105 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_2 : (List.range' 2107 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_3 : (List.range' 2108 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_4 : (List.range' 2109 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_5 : (List.range' 2111 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_6 : (List.range' 2113 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_7 : (List.range' 2115 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_8 : (List.range' 2118 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_9 : (List.range' 2121 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_10 : (List.range' 2123 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_11 : (List.range' 2125 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_12 : (List.range' 2127 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_13 : (List.range' 2130 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_14 : (List.range' 2131 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_15 : (List.range' 2133 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_16 : (List.range' 2134 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_17 : (List.range' 2136 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_18 : (List.range' 2138 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_19 : (List.range' 2141 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_20 : (List.range' 2143 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_21 : (List.range' 2145 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_22 : (List.range' 2147 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_23 : (List.range' 2149 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_24 : (List.range' 2151 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_25 : (List.range' 2153 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_26 : (List.range' 2154 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_27 : (List.range' 2155 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_28 : (List.range' 2157 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_29 : (List.range' 2159 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_30 : (List.range' 2160 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_31 : (List.range' 2162 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_32 : (List.range' 2163 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p38_33 : (List.range' 2165 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q38_0 : (List.range' 2103 2).all (C18.nodeOK G18) = true :=
  p38_0

theorem q38_1 : (List.range' 2103 4).all (C18.nodeOK G18) = true :=
  all_comb q38_0 p38_1 (by norm_num) (by norm_num)

theorem q38_2 : (List.range' 2103 5).all (C18.nodeOK G18) = true :=
  all_comb q38_1 p38_2 (by norm_num) (by norm_num)

theorem q38_3 : (List.range' 2103 6).all (C18.nodeOK G18) = true :=
  all_comb q38_2 p38_3 (by norm_num) (by norm_num)

theorem q38_4 : (List.range' 2103 8).all (C18.nodeOK G18) = true :=
  all_comb q38_3 p38_4 (by norm_num) (by norm_num)

theorem q38_5 : (List.range' 2103 10).all (C18.nodeOK G18) = true :=
  all_comb q38_4 p38_5 (by norm_num) (by norm_num)

theorem q38_6 : (List.range' 2103 12).all (C18.nodeOK G18) = true :=
  all_comb q38_5 p38_6 (by norm_num) (by norm_num)

theorem q38_7 : (List.range' 2103 15).all (C18.nodeOK G18) = true :=
  all_comb q38_6 p38_7 (by norm_num) (by norm_num)

theorem q38_8 : (List.range' 2103 18).all (C18.nodeOK G18) = true :=
  all_comb q38_7 p38_8 (by norm_num) (by norm_num)

theorem q38_9 : (List.range' 2103 20).all (C18.nodeOK G18) = true :=
  all_comb q38_8 p38_9 (by norm_num) (by norm_num)

theorem q38_10 : (List.range' 2103 22).all (C18.nodeOK G18) = true :=
  all_comb q38_9 p38_10 (by norm_num) (by norm_num)

theorem q38_11 : (List.range' 2103 24).all (C18.nodeOK G18) = true :=
  all_comb q38_10 p38_11 (by norm_num) (by norm_num)

theorem q38_12 : (List.range' 2103 27).all (C18.nodeOK G18) = true :=
  all_comb q38_11 p38_12 (by norm_num) (by norm_num)

theorem q38_13 : (List.range' 2103 28).all (C18.nodeOK G18) = true :=
  all_comb q38_12 p38_13 (by norm_num) (by norm_num)

theorem q38_14 : (List.range' 2103 30).all (C18.nodeOK G18) = true :=
  all_comb q38_13 p38_14 (by norm_num) (by norm_num)

theorem q38_15 : (List.range' 2103 31).all (C18.nodeOK G18) = true :=
  all_comb q38_14 p38_15 (by norm_num) (by norm_num)

theorem q38_16 : (List.range' 2103 33).all (C18.nodeOK G18) = true :=
  all_comb q38_15 p38_16 (by norm_num) (by norm_num)

theorem q38_17 : (List.range' 2103 35).all (C18.nodeOK G18) = true :=
  all_comb q38_16 p38_17 (by norm_num) (by norm_num)

theorem q38_18 : (List.range' 2103 38).all (C18.nodeOK G18) = true :=
  all_comb q38_17 p38_18 (by norm_num) (by norm_num)

theorem q38_19 : (List.range' 2103 40).all (C18.nodeOK G18) = true :=
  all_comb q38_18 p38_19 (by norm_num) (by norm_num)

theorem q38_20 : (List.range' 2103 42).all (C18.nodeOK G18) = true :=
  all_comb q38_19 p38_20 (by norm_num) (by norm_num)

theorem q38_21 : (List.range' 2103 44).all (C18.nodeOK G18) = true :=
  all_comb q38_20 p38_21 (by norm_num) (by norm_num)

theorem q38_22 : (List.range' 2103 46).all (C18.nodeOK G18) = true :=
  all_comb q38_21 p38_22 (by norm_num) (by norm_num)

theorem q38_23 : (List.range' 2103 48).all (C18.nodeOK G18) = true :=
  all_comb q38_22 p38_23 (by norm_num) (by norm_num)

theorem q38_24 : (List.range' 2103 50).all (C18.nodeOK G18) = true :=
  all_comb q38_23 p38_24 (by norm_num) (by norm_num)

theorem q38_25 : (List.range' 2103 51).all (C18.nodeOK G18) = true :=
  all_comb q38_24 p38_25 (by norm_num) (by norm_num)

theorem q38_26 : (List.range' 2103 52).all (C18.nodeOK G18) = true :=
  all_comb q38_25 p38_26 (by norm_num) (by norm_num)

theorem q38_27 : (List.range' 2103 54).all (C18.nodeOK G18) = true :=
  all_comb q38_26 p38_27 (by norm_num) (by norm_num)

theorem q38_28 : (List.range' 2103 56).all (C18.nodeOK G18) = true :=
  all_comb q38_27 p38_28 (by norm_num) (by norm_num)

theorem q38_29 : (List.range' 2103 57).all (C18.nodeOK G18) = true :=
  all_comb q38_28 p38_29 (by norm_num) (by norm_num)

theorem q38_30 : (List.range' 2103 59).all (C18.nodeOK G18) = true :=
  all_comb q38_29 p38_30 (by norm_num) (by norm_num)

theorem q38_31 : (List.range' 2103 60).all (C18.nodeOK G18) = true :=
  all_comb q38_30 p38_31 (by norm_num) (by norm_num)

theorem q38_32 : (List.range' 2103 62).all (C18.nodeOK G18) = true :=
  all_comb q38_31 p38_32 (by norm_num) (by norm_num)

theorem q38_33 : (List.range' 2103 63).all (C18.nodeOK G18) = true :=
  all_comb q38_32 p38_33 (by norm_num) (by norm_num)

theorem ok38 : (List.range' 2103 63).all (C18.nodeOK G18) = true :=
  q38_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
