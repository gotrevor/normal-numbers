/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1166..1232. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p22_0 : (List.range' 1166 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_1 : (List.range' 1168 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_2 : (List.range' 1170 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_3 : (List.range' 1172 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_4 : (List.range' 1174 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_5 : (List.range' 1176 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_6 : (List.range' 1179 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_7 : (List.range' 1180 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_8 : (List.range' 1182 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_9 : (List.range' 1185 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_10 : (List.range' 1187 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_11 : (List.range' 1189 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_12 : (List.range' 1191 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_13 : (List.range' 1192 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_14 : (List.range' 1194 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_15 : (List.range' 1197 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_16 : (List.range' 1198 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_17 : (List.range' 1199 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_18 : (List.range' 1201 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_19 : (List.range' 1203 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_20 : (List.range' 1206 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_21 : (List.range' 1208 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_22 : (List.range' 1210 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_23 : (List.range' 1213 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_24 : (List.range' 1215 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_25 : (List.range' 1217 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_26 : (List.range' 1219 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_27 : (List.range' 1222 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_28 : (List.range' 1224 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_29 : (List.range' 1226 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_30 : (List.range' 1228 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_31 : (List.range' 1231 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q22_0 : (List.range' 1166 2).all (C18.nodeOK G18) = true :=
  p22_0

theorem q22_1 : (List.range' 1166 4).all (C18.nodeOK G18) = true :=
  all_comb q22_0 p22_1 (by norm_num) (by norm_num)

theorem q22_2 : (List.range' 1166 6).all (C18.nodeOK G18) = true :=
  all_comb q22_1 p22_2 (by norm_num) (by norm_num)

theorem q22_3 : (List.range' 1166 8).all (C18.nodeOK G18) = true :=
  all_comb q22_2 p22_3 (by norm_num) (by norm_num)

theorem q22_4 : (List.range' 1166 10).all (C18.nodeOK G18) = true :=
  all_comb q22_3 p22_4 (by norm_num) (by norm_num)

theorem q22_5 : (List.range' 1166 13).all (C18.nodeOK G18) = true :=
  all_comb q22_4 p22_5 (by norm_num) (by norm_num)

theorem q22_6 : (List.range' 1166 14).all (C18.nodeOK G18) = true :=
  all_comb q22_5 p22_6 (by norm_num) (by norm_num)

theorem q22_7 : (List.range' 1166 16).all (C18.nodeOK G18) = true :=
  all_comb q22_6 p22_7 (by norm_num) (by norm_num)

theorem q22_8 : (List.range' 1166 19).all (C18.nodeOK G18) = true :=
  all_comb q22_7 p22_8 (by norm_num) (by norm_num)

theorem q22_9 : (List.range' 1166 21).all (C18.nodeOK G18) = true :=
  all_comb q22_8 p22_9 (by norm_num) (by norm_num)

theorem q22_10 : (List.range' 1166 23).all (C18.nodeOK G18) = true :=
  all_comb q22_9 p22_10 (by norm_num) (by norm_num)

theorem q22_11 : (List.range' 1166 25).all (C18.nodeOK G18) = true :=
  all_comb q22_10 p22_11 (by norm_num) (by norm_num)

theorem q22_12 : (List.range' 1166 26).all (C18.nodeOK G18) = true :=
  all_comb q22_11 p22_12 (by norm_num) (by norm_num)

theorem q22_13 : (List.range' 1166 28).all (C18.nodeOK G18) = true :=
  all_comb q22_12 p22_13 (by norm_num) (by norm_num)

theorem q22_14 : (List.range' 1166 31).all (C18.nodeOK G18) = true :=
  all_comb q22_13 p22_14 (by norm_num) (by norm_num)

theorem q22_15 : (List.range' 1166 32).all (C18.nodeOK G18) = true :=
  all_comb q22_14 p22_15 (by norm_num) (by norm_num)

theorem q22_16 : (List.range' 1166 33).all (C18.nodeOK G18) = true :=
  all_comb q22_15 p22_16 (by norm_num) (by norm_num)

theorem q22_17 : (List.range' 1166 35).all (C18.nodeOK G18) = true :=
  all_comb q22_16 p22_17 (by norm_num) (by norm_num)

theorem q22_18 : (List.range' 1166 37).all (C18.nodeOK G18) = true :=
  all_comb q22_17 p22_18 (by norm_num) (by norm_num)

theorem q22_19 : (List.range' 1166 40).all (C18.nodeOK G18) = true :=
  all_comb q22_18 p22_19 (by norm_num) (by norm_num)

theorem q22_20 : (List.range' 1166 42).all (C18.nodeOK G18) = true :=
  all_comb q22_19 p22_20 (by norm_num) (by norm_num)

theorem q22_21 : (List.range' 1166 44).all (C18.nodeOK G18) = true :=
  all_comb q22_20 p22_21 (by norm_num) (by norm_num)

theorem q22_22 : (List.range' 1166 47).all (C18.nodeOK G18) = true :=
  all_comb q22_21 p22_22 (by norm_num) (by norm_num)

theorem q22_23 : (List.range' 1166 49).all (C18.nodeOK G18) = true :=
  all_comb q22_22 p22_23 (by norm_num) (by norm_num)

theorem q22_24 : (List.range' 1166 51).all (C18.nodeOK G18) = true :=
  all_comb q22_23 p22_24 (by norm_num) (by norm_num)

theorem q22_25 : (List.range' 1166 53).all (C18.nodeOK G18) = true :=
  all_comb q22_24 p22_25 (by norm_num) (by norm_num)

theorem q22_26 : (List.range' 1166 56).all (C18.nodeOK G18) = true :=
  all_comb q22_25 p22_26 (by norm_num) (by norm_num)

theorem q22_27 : (List.range' 1166 58).all (C18.nodeOK G18) = true :=
  all_comb q22_26 p22_27 (by norm_num) (by norm_num)

theorem q22_28 : (List.range' 1166 60).all (C18.nodeOK G18) = true :=
  all_comb q22_27 p22_28 (by norm_num) (by norm_num)

theorem q22_29 : (List.range' 1166 62).all (C18.nodeOK G18) = true :=
  all_comb q22_28 p22_29 (by norm_num) (by norm_num)

theorem q22_30 : (List.range' 1166 65).all (C18.nodeOK G18) = true :=
  all_comb q22_29 p22_30 (by norm_num) (by norm_num)

theorem q22_31 : (List.range' 1166 67).all (C18.nodeOK G18) = true :=
  all_comb q22_30 p22_31 (by norm_num) (by norm_num)

theorem ok22 : (List.range' 1166 67).all (C18.nodeOK G18) = true :=
  q22_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
