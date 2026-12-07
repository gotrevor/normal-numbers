/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1091..1165. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p21_0 : (List.range' 1091 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_1 : (List.range' 1093 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_2 : (List.range' 1094 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_3 : (List.range' 1096 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_4 : (List.range' 1098 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_5 : (List.range' 1101 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_6 : (List.range' 1103 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_7 : (List.range' 1106 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_8 : (List.range' 1108 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_9 : (List.range' 1110 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_10 : (List.range' 1112 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_11 : (List.range' 1114 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_12 : (List.range' 1116 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_13 : (List.range' 1118 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_14 : (List.range' 1120 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_15 : (List.range' 1122 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_16 : (List.range' 1124 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_17 : (List.range' 1127 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_18 : (List.range' 1129 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_19 : (List.range' 1131 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_20 : (List.range' 1132 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_21 : (List.range' 1134 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_22 : (List.range' 1136 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_23 : (List.range' 1138 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_24 : (List.range' 1141 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_25 : (List.range' 1144 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_26 : (List.range' 1146 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_27 : (List.range' 1148 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_28 : (List.range' 1150 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_29 : (List.range' 1153 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_30 : (List.range' 1155 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_31 : (List.range' 1157 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_32 : (List.range' 1159 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_33 : (List.range' 1161 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_34 : (List.range' 1163 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_35 : (List.range' 1165 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q21_0 : (List.range' 1091 2).all (C18.nodeOK G18) = true :=
  p21_0

theorem q21_1 : (List.range' 1091 3).all (C18.nodeOK G18) = true :=
  all_comb q21_0 p21_1 (by norm_num) (by norm_num)

theorem q21_2 : (List.range' 1091 5).all (C18.nodeOK G18) = true :=
  all_comb q21_1 p21_2 (by norm_num) (by norm_num)

theorem q21_3 : (List.range' 1091 7).all (C18.nodeOK G18) = true :=
  all_comb q21_2 p21_3 (by norm_num) (by norm_num)

theorem q21_4 : (List.range' 1091 10).all (C18.nodeOK G18) = true :=
  all_comb q21_3 p21_4 (by norm_num) (by norm_num)

theorem q21_5 : (List.range' 1091 12).all (C18.nodeOK G18) = true :=
  all_comb q21_4 p21_5 (by norm_num) (by norm_num)

theorem q21_6 : (List.range' 1091 15).all (C18.nodeOK G18) = true :=
  all_comb q21_5 p21_6 (by norm_num) (by norm_num)

theorem q21_7 : (List.range' 1091 17).all (C18.nodeOK G18) = true :=
  all_comb q21_6 p21_7 (by norm_num) (by norm_num)

theorem q21_8 : (List.range' 1091 19).all (C18.nodeOK G18) = true :=
  all_comb q21_7 p21_8 (by norm_num) (by norm_num)

theorem q21_9 : (List.range' 1091 21).all (C18.nodeOK G18) = true :=
  all_comb q21_8 p21_9 (by norm_num) (by norm_num)

theorem q21_10 : (List.range' 1091 23).all (C18.nodeOK G18) = true :=
  all_comb q21_9 p21_10 (by norm_num) (by norm_num)

theorem q21_11 : (List.range' 1091 25).all (C18.nodeOK G18) = true :=
  all_comb q21_10 p21_11 (by norm_num) (by norm_num)

theorem q21_12 : (List.range' 1091 27).all (C18.nodeOK G18) = true :=
  all_comb q21_11 p21_12 (by norm_num) (by norm_num)

theorem q21_13 : (List.range' 1091 29).all (C18.nodeOK G18) = true :=
  all_comb q21_12 p21_13 (by norm_num) (by norm_num)

theorem q21_14 : (List.range' 1091 31).all (C18.nodeOK G18) = true :=
  all_comb q21_13 p21_14 (by norm_num) (by norm_num)

theorem q21_15 : (List.range' 1091 33).all (C18.nodeOK G18) = true :=
  all_comb q21_14 p21_15 (by norm_num) (by norm_num)

theorem q21_16 : (List.range' 1091 36).all (C18.nodeOK G18) = true :=
  all_comb q21_15 p21_16 (by norm_num) (by norm_num)

theorem q21_17 : (List.range' 1091 38).all (C18.nodeOK G18) = true :=
  all_comb q21_16 p21_17 (by norm_num) (by norm_num)

theorem q21_18 : (List.range' 1091 40).all (C18.nodeOK G18) = true :=
  all_comb q21_17 p21_18 (by norm_num) (by norm_num)

theorem q21_19 : (List.range' 1091 41).all (C18.nodeOK G18) = true :=
  all_comb q21_18 p21_19 (by norm_num) (by norm_num)

theorem q21_20 : (List.range' 1091 43).all (C18.nodeOK G18) = true :=
  all_comb q21_19 p21_20 (by norm_num) (by norm_num)

theorem q21_21 : (List.range' 1091 45).all (C18.nodeOK G18) = true :=
  all_comb q21_20 p21_21 (by norm_num) (by norm_num)

theorem q21_22 : (List.range' 1091 47).all (C18.nodeOK G18) = true :=
  all_comb q21_21 p21_22 (by norm_num) (by norm_num)

theorem q21_23 : (List.range' 1091 50).all (C18.nodeOK G18) = true :=
  all_comb q21_22 p21_23 (by norm_num) (by norm_num)

theorem q21_24 : (List.range' 1091 53).all (C18.nodeOK G18) = true :=
  all_comb q21_23 p21_24 (by norm_num) (by norm_num)

theorem q21_25 : (List.range' 1091 55).all (C18.nodeOK G18) = true :=
  all_comb q21_24 p21_25 (by norm_num) (by norm_num)

theorem q21_26 : (List.range' 1091 57).all (C18.nodeOK G18) = true :=
  all_comb q21_25 p21_26 (by norm_num) (by norm_num)

theorem q21_27 : (List.range' 1091 59).all (C18.nodeOK G18) = true :=
  all_comb q21_26 p21_27 (by norm_num) (by norm_num)

theorem q21_28 : (List.range' 1091 62).all (C18.nodeOK G18) = true :=
  all_comb q21_27 p21_28 (by norm_num) (by norm_num)

theorem q21_29 : (List.range' 1091 64).all (C18.nodeOK G18) = true :=
  all_comb q21_28 p21_29 (by norm_num) (by norm_num)

theorem q21_30 : (List.range' 1091 66).all (C18.nodeOK G18) = true :=
  all_comb q21_29 p21_30 (by norm_num) (by norm_num)

theorem q21_31 : (List.range' 1091 68).all (C18.nodeOK G18) = true :=
  all_comb q21_30 p21_31 (by norm_num) (by norm_num)

theorem q21_32 : (List.range' 1091 70).all (C18.nodeOK G18) = true :=
  all_comb q21_31 p21_32 (by norm_num) (by norm_num)

theorem q21_33 : (List.range' 1091 72).all (C18.nodeOK G18) = true :=
  all_comb q21_32 p21_33 (by norm_num) (by norm_num)

theorem q21_34 : (List.range' 1091 74).all (C18.nodeOK G18) = true :=
  all_comb q21_33 p21_34 (by norm_num) (by norm_num)

theorem q21_35 : (List.range' 1091 75).all (C18.nodeOK G18) = true :=
  all_comb q21_34 p21_35 (by norm_num) (by norm_num)

theorem ok21 : (List.range' 1091 75).all (C18.nodeOK G18) = true :=
  q21_35

end NormalNumbers.SqrtTwoRoutes.RunBudget18
