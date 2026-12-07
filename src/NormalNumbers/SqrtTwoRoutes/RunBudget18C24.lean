/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1287..1339. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p24_0 : (List.range' 1287 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_1 : (List.range' 1289 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_2 : (List.range' 1290 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_3 : (List.range' 1292 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_4 : (List.range' 1294 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_5 : (List.range' 1295 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_6 : (List.range' 1297 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_7 : (List.range' 1299 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_8 : (List.range' 1301 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_9 : (List.range' 1302 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_10 : (List.range' 1304 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_11 : (List.range' 1307 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_12 : (List.range' 1308 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_13 : (List.range' 1309 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_14 : (List.range' 1311 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_15 : (List.range' 1313 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_16 : (List.range' 1314 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_17 : (List.range' 1316 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_18 : (List.range' 1318 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_19 : (List.range' 1320 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_20 : (List.range' 1321 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_21 : (List.range' 1323 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_22 : (List.range' 1326 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_23 : (List.range' 1328 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_24 : (List.range' 1330 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_25 : (List.range' 1332 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_26 : (List.range' 1333 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_27 : (List.range' 1334 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_28 : (List.range' 1336 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_29 : (List.range' 1339 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q24_0 : (List.range' 1287 2).all (C18.nodeOK G18) = true :=
  p24_0

theorem q24_1 : (List.range' 1287 3).all (C18.nodeOK G18) = true :=
  all_comb q24_0 p24_1 (by norm_num) (by norm_num)

theorem q24_2 : (List.range' 1287 5).all (C18.nodeOK G18) = true :=
  all_comb q24_1 p24_2 (by norm_num) (by norm_num)

theorem q24_3 : (List.range' 1287 7).all (C18.nodeOK G18) = true :=
  all_comb q24_2 p24_3 (by norm_num) (by norm_num)

theorem q24_4 : (List.range' 1287 8).all (C18.nodeOK G18) = true :=
  all_comb q24_3 p24_4 (by norm_num) (by norm_num)

theorem q24_5 : (List.range' 1287 10).all (C18.nodeOK G18) = true :=
  all_comb q24_4 p24_5 (by norm_num) (by norm_num)

theorem q24_6 : (List.range' 1287 12).all (C18.nodeOK G18) = true :=
  all_comb q24_5 p24_6 (by norm_num) (by norm_num)

theorem q24_7 : (List.range' 1287 14).all (C18.nodeOK G18) = true :=
  all_comb q24_6 p24_7 (by norm_num) (by norm_num)

theorem q24_8 : (List.range' 1287 15).all (C18.nodeOK G18) = true :=
  all_comb q24_7 p24_8 (by norm_num) (by norm_num)

theorem q24_9 : (List.range' 1287 17).all (C18.nodeOK G18) = true :=
  all_comb q24_8 p24_9 (by norm_num) (by norm_num)

theorem q24_10 : (List.range' 1287 20).all (C18.nodeOK G18) = true :=
  all_comb q24_9 p24_10 (by norm_num) (by norm_num)

theorem q24_11 : (List.range' 1287 21).all (C18.nodeOK G18) = true :=
  all_comb q24_10 p24_11 (by norm_num) (by norm_num)

theorem q24_12 : (List.range' 1287 22).all (C18.nodeOK G18) = true :=
  all_comb q24_11 p24_12 (by norm_num) (by norm_num)

theorem q24_13 : (List.range' 1287 24).all (C18.nodeOK G18) = true :=
  all_comb q24_12 p24_13 (by norm_num) (by norm_num)

theorem q24_14 : (List.range' 1287 26).all (C18.nodeOK G18) = true :=
  all_comb q24_13 p24_14 (by norm_num) (by norm_num)

theorem q24_15 : (List.range' 1287 27).all (C18.nodeOK G18) = true :=
  all_comb q24_14 p24_15 (by norm_num) (by norm_num)

theorem q24_16 : (List.range' 1287 29).all (C18.nodeOK G18) = true :=
  all_comb q24_15 p24_16 (by norm_num) (by norm_num)

theorem q24_17 : (List.range' 1287 31).all (C18.nodeOK G18) = true :=
  all_comb q24_16 p24_17 (by norm_num) (by norm_num)

theorem q24_18 : (List.range' 1287 33).all (C18.nodeOK G18) = true :=
  all_comb q24_17 p24_18 (by norm_num) (by norm_num)

theorem q24_19 : (List.range' 1287 34).all (C18.nodeOK G18) = true :=
  all_comb q24_18 p24_19 (by norm_num) (by norm_num)

theorem q24_20 : (List.range' 1287 36).all (C18.nodeOK G18) = true :=
  all_comb q24_19 p24_20 (by norm_num) (by norm_num)

theorem q24_21 : (List.range' 1287 39).all (C18.nodeOK G18) = true :=
  all_comb q24_20 p24_21 (by norm_num) (by norm_num)

theorem q24_22 : (List.range' 1287 41).all (C18.nodeOK G18) = true :=
  all_comb q24_21 p24_22 (by norm_num) (by norm_num)

theorem q24_23 : (List.range' 1287 43).all (C18.nodeOK G18) = true :=
  all_comb q24_22 p24_23 (by norm_num) (by norm_num)

theorem q24_24 : (List.range' 1287 45).all (C18.nodeOK G18) = true :=
  all_comb q24_23 p24_24 (by norm_num) (by norm_num)

theorem q24_25 : (List.range' 1287 46).all (C18.nodeOK G18) = true :=
  all_comb q24_24 p24_25 (by norm_num) (by norm_num)

theorem q24_26 : (List.range' 1287 47).all (C18.nodeOK G18) = true :=
  all_comb q24_25 p24_26 (by norm_num) (by norm_num)

theorem q24_27 : (List.range' 1287 49).all (C18.nodeOK G18) = true :=
  all_comb q24_26 p24_27 (by norm_num) (by norm_num)

theorem q24_28 : (List.range' 1287 52).all (C18.nodeOK G18) = true :=
  all_comb q24_27 p24_28 (by norm_num) (by norm_num)

theorem q24_29 : (List.range' 1287 53).all (C18.nodeOK G18) = true :=
  all_comb q24_28 p24_29 (by norm_num) (by norm_num)

theorem ok24 : (List.range' 1287 53).all (C18.nodeOK G18) = true :=
  q24_29

end NormalNumbers.SqrtTwoRoutes.RunBudget18
