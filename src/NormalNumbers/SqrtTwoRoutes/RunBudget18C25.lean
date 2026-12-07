/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1340..1396. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p25_0 : (List.range' 1340 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_1 : (List.range' 1341 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_2 : (List.range' 1343 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_3 : (List.range' 1345 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_4 : (List.range' 1347 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_5 : (List.range' 1348 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_6 : (List.range' 1349 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_7 : (List.range' 1351 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_8 : (List.range' 1353 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_9 : (List.range' 1354 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_10 : (List.range' 1356 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_11 : (List.range' 1358 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_12 : (List.range' 1360 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_13 : (List.range' 1362 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_14 : (List.range' 1364 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_15 : (List.range' 1366 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_16 : (List.range' 1368 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_17 : (List.range' 1370 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_18 : (List.range' 1372 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_19 : (List.range' 1374 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_20 : (List.range' 1376 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_21 : (List.range' 1377 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_22 : (List.range' 1378 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_23 : (List.range' 1379 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_24 : (List.range' 1381 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_25 : (List.range' 1382 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_26 : (List.range' 1384 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_27 : (List.range' 1386 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_28 : (List.range' 1387 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_29 : (List.range' 1388 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_30 : (List.range' 1390 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_31 : (List.range' 1392 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_32 : (List.range' 1394 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_33 : (List.range' 1396 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q25_0 : (List.range' 1340 1).all (C18.nodeOK G18) = true :=
  p25_0

theorem q25_1 : (List.range' 1340 3).all (C18.nodeOK G18) = true :=
  all_comb q25_0 p25_1 (by norm_num) (by norm_num)

theorem q25_2 : (List.range' 1340 5).all (C18.nodeOK G18) = true :=
  all_comb q25_1 p25_2 (by norm_num) (by norm_num)

theorem q25_3 : (List.range' 1340 7).all (C18.nodeOK G18) = true :=
  all_comb q25_2 p25_3 (by norm_num) (by norm_num)

theorem q25_4 : (List.range' 1340 8).all (C18.nodeOK G18) = true :=
  all_comb q25_3 p25_4 (by norm_num) (by norm_num)

theorem q25_5 : (List.range' 1340 9).all (C18.nodeOK G18) = true :=
  all_comb q25_4 p25_5 (by norm_num) (by norm_num)

theorem q25_6 : (List.range' 1340 11).all (C18.nodeOK G18) = true :=
  all_comb q25_5 p25_6 (by norm_num) (by norm_num)

theorem q25_7 : (List.range' 1340 13).all (C18.nodeOK G18) = true :=
  all_comb q25_6 p25_7 (by norm_num) (by norm_num)

theorem q25_8 : (List.range' 1340 14).all (C18.nodeOK G18) = true :=
  all_comb q25_7 p25_8 (by norm_num) (by norm_num)

theorem q25_9 : (List.range' 1340 16).all (C18.nodeOK G18) = true :=
  all_comb q25_8 p25_9 (by norm_num) (by norm_num)

theorem q25_10 : (List.range' 1340 18).all (C18.nodeOK G18) = true :=
  all_comb q25_9 p25_10 (by norm_num) (by norm_num)

theorem q25_11 : (List.range' 1340 20).all (C18.nodeOK G18) = true :=
  all_comb q25_10 p25_11 (by norm_num) (by norm_num)

theorem q25_12 : (List.range' 1340 22).all (C18.nodeOK G18) = true :=
  all_comb q25_11 p25_12 (by norm_num) (by norm_num)

theorem q25_13 : (List.range' 1340 24).all (C18.nodeOK G18) = true :=
  all_comb q25_12 p25_13 (by norm_num) (by norm_num)

theorem q25_14 : (List.range' 1340 26).all (C18.nodeOK G18) = true :=
  all_comb q25_13 p25_14 (by norm_num) (by norm_num)

theorem q25_15 : (List.range' 1340 28).all (C18.nodeOK G18) = true :=
  all_comb q25_14 p25_15 (by norm_num) (by norm_num)

theorem q25_16 : (List.range' 1340 30).all (C18.nodeOK G18) = true :=
  all_comb q25_15 p25_16 (by norm_num) (by norm_num)

theorem q25_17 : (List.range' 1340 32).all (C18.nodeOK G18) = true :=
  all_comb q25_16 p25_17 (by norm_num) (by norm_num)

theorem q25_18 : (List.range' 1340 34).all (C18.nodeOK G18) = true :=
  all_comb q25_17 p25_18 (by norm_num) (by norm_num)

theorem q25_19 : (List.range' 1340 36).all (C18.nodeOK G18) = true :=
  all_comb q25_18 p25_19 (by norm_num) (by norm_num)

theorem q25_20 : (List.range' 1340 37).all (C18.nodeOK G18) = true :=
  all_comb q25_19 p25_20 (by norm_num) (by norm_num)

theorem q25_21 : (List.range' 1340 38).all (C18.nodeOK G18) = true :=
  all_comb q25_20 p25_21 (by norm_num) (by norm_num)

theorem q25_22 : (List.range' 1340 39).all (C18.nodeOK G18) = true :=
  all_comb q25_21 p25_22 (by norm_num) (by norm_num)

theorem q25_23 : (List.range' 1340 41).all (C18.nodeOK G18) = true :=
  all_comb q25_22 p25_23 (by norm_num) (by norm_num)

theorem q25_24 : (List.range' 1340 42).all (C18.nodeOK G18) = true :=
  all_comb q25_23 p25_24 (by norm_num) (by norm_num)

theorem q25_25 : (List.range' 1340 44).all (C18.nodeOK G18) = true :=
  all_comb q25_24 p25_25 (by norm_num) (by norm_num)

theorem q25_26 : (List.range' 1340 46).all (C18.nodeOK G18) = true :=
  all_comb q25_25 p25_26 (by norm_num) (by norm_num)

theorem q25_27 : (List.range' 1340 47).all (C18.nodeOK G18) = true :=
  all_comb q25_26 p25_27 (by norm_num) (by norm_num)

theorem q25_28 : (List.range' 1340 48).all (C18.nodeOK G18) = true :=
  all_comb q25_27 p25_28 (by norm_num) (by norm_num)

theorem q25_29 : (List.range' 1340 50).all (C18.nodeOK G18) = true :=
  all_comb q25_28 p25_29 (by norm_num) (by norm_num)

theorem q25_30 : (List.range' 1340 52).all (C18.nodeOK G18) = true :=
  all_comb q25_29 p25_30 (by norm_num) (by norm_num)

theorem q25_31 : (List.range' 1340 54).all (C18.nodeOK G18) = true :=
  all_comb q25_30 p25_31 (by norm_num) (by norm_num)

theorem q25_32 : (List.range' 1340 56).all (C18.nodeOK G18) = true :=
  all_comb q25_31 p25_32 (by norm_num) (by norm_num)

theorem q25_33 : (List.range' 1340 57).all (C18.nodeOK G18) = true :=
  all_comb q25_32 p25_33 (by norm_num) (by norm_num)

theorem ok25 : (List.range' 1340 57).all (C18.nodeOK G18) = true :=
  q25_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
