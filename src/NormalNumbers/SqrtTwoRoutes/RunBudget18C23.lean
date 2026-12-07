/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1233..1286. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p23_0 : (List.range' 1233 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_1 : (List.range' 1235 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_2 : (List.range' 1237 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_3 : (List.range' 1238 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_4 : (List.range' 1240 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_5 : (List.range' 1242 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_6 : (List.range' 1244 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_7 : (List.range' 1246 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_8 : (List.range' 1248 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_9 : (List.range' 1251 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_10 : (List.range' 1252 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_11 : (List.range' 1254 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_12 : (List.range' 1255 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_13 : (List.range' 1257 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_14 : (List.range' 1260 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_15 : (List.range' 1261 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_16 : (List.range' 1262 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_17 : (List.range' 1264 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_18 : (List.range' 1266 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_19 : (List.range' 1268 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_20 : (List.range' 1270 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_21 : (List.range' 1271 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_22 : (List.range' 1273 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_23 : (List.range' 1276 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_24 : (List.range' 1278 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_25 : (List.range' 1279 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_26 : (List.range' 1281 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_27 : (List.range' 1284 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_28 : (List.range' 1286 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q23_0 : (List.range' 1233 2).all (C18.nodeOK G18) = true :=
  p23_0

theorem q23_1 : (List.range' 1233 4).all (C18.nodeOK G18) = true :=
  all_comb q23_0 p23_1 (by norm_num) (by norm_num)

theorem q23_2 : (List.range' 1233 5).all (C18.nodeOK G18) = true :=
  all_comb q23_1 p23_2 (by norm_num) (by norm_num)

theorem q23_3 : (List.range' 1233 7).all (C18.nodeOK G18) = true :=
  all_comb q23_2 p23_3 (by norm_num) (by norm_num)

theorem q23_4 : (List.range' 1233 9).all (C18.nodeOK G18) = true :=
  all_comb q23_3 p23_4 (by norm_num) (by norm_num)

theorem q23_5 : (List.range' 1233 11).all (C18.nodeOK G18) = true :=
  all_comb q23_4 p23_5 (by norm_num) (by norm_num)

theorem q23_6 : (List.range' 1233 13).all (C18.nodeOK G18) = true :=
  all_comb q23_5 p23_6 (by norm_num) (by norm_num)

theorem q23_7 : (List.range' 1233 15).all (C18.nodeOK G18) = true :=
  all_comb q23_6 p23_7 (by norm_num) (by norm_num)

theorem q23_8 : (List.range' 1233 18).all (C18.nodeOK G18) = true :=
  all_comb q23_7 p23_8 (by norm_num) (by norm_num)

theorem q23_9 : (List.range' 1233 19).all (C18.nodeOK G18) = true :=
  all_comb q23_8 p23_9 (by norm_num) (by norm_num)

theorem q23_10 : (List.range' 1233 21).all (C18.nodeOK G18) = true :=
  all_comb q23_9 p23_10 (by norm_num) (by norm_num)

theorem q23_11 : (List.range' 1233 22).all (C18.nodeOK G18) = true :=
  all_comb q23_10 p23_11 (by norm_num) (by norm_num)

theorem q23_12 : (List.range' 1233 24).all (C18.nodeOK G18) = true :=
  all_comb q23_11 p23_12 (by norm_num) (by norm_num)

theorem q23_13 : (List.range' 1233 27).all (C18.nodeOK G18) = true :=
  all_comb q23_12 p23_13 (by norm_num) (by norm_num)

theorem q23_14 : (List.range' 1233 28).all (C18.nodeOK G18) = true :=
  all_comb q23_13 p23_14 (by norm_num) (by norm_num)

theorem q23_15 : (List.range' 1233 29).all (C18.nodeOK G18) = true :=
  all_comb q23_14 p23_15 (by norm_num) (by norm_num)

theorem q23_16 : (List.range' 1233 31).all (C18.nodeOK G18) = true :=
  all_comb q23_15 p23_16 (by norm_num) (by norm_num)

theorem q23_17 : (List.range' 1233 33).all (C18.nodeOK G18) = true :=
  all_comb q23_16 p23_17 (by norm_num) (by norm_num)

theorem q23_18 : (List.range' 1233 35).all (C18.nodeOK G18) = true :=
  all_comb q23_17 p23_18 (by norm_num) (by norm_num)

theorem q23_19 : (List.range' 1233 37).all (C18.nodeOK G18) = true :=
  all_comb q23_18 p23_19 (by norm_num) (by norm_num)

theorem q23_20 : (List.range' 1233 38).all (C18.nodeOK G18) = true :=
  all_comb q23_19 p23_20 (by norm_num) (by norm_num)

theorem q23_21 : (List.range' 1233 40).all (C18.nodeOK G18) = true :=
  all_comb q23_20 p23_21 (by norm_num) (by norm_num)

theorem q23_22 : (List.range' 1233 43).all (C18.nodeOK G18) = true :=
  all_comb q23_21 p23_22 (by norm_num) (by norm_num)

theorem q23_23 : (List.range' 1233 45).all (C18.nodeOK G18) = true :=
  all_comb q23_22 p23_23 (by norm_num) (by norm_num)

theorem q23_24 : (List.range' 1233 46).all (C18.nodeOK G18) = true :=
  all_comb q23_23 p23_24 (by norm_num) (by norm_num)

theorem q23_25 : (List.range' 1233 48).all (C18.nodeOK G18) = true :=
  all_comb q23_24 p23_25 (by norm_num) (by norm_num)

theorem q23_26 : (List.range' 1233 51).all (C18.nodeOK G18) = true :=
  all_comb q23_25 p23_26 (by norm_num) (by norm_num)

theorem q23_27 : (List.range' 1233 53).all (C18.nodeOK G18) = true :=
  all_comb q23_26 p23_27 (by norm_num) (by norm_num)

theorem q23_28 : (List.range' 1233 54).all (C18.nodeOK G18) = true :=
  all_comb q23_27 p23_28 (by norm_num) (by norm_num)

theorem ok23 : (List.range' 1233 54).all (C18.nodeOK G18) = true :=
  q23_28

end NormalNumbers.SqrtTwoRoutes.RunBudget18
