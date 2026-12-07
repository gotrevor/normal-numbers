/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2392..2452. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p43_0 : (List.range' 2392 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_1 : (List.range' 2393 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_2 : (List.range' 2394 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_3 : (List.range' 2396 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_4 : (List.range' 2399 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_5 : (List.range' 2401 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_6 : (List.range' 2403 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_7 : (List.range' 2405 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_8 : (List.range' 2406 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_9 : (List.range' 2407 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_10 : (List.range' 2409 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_11 : (List.range' 2411 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_12 : (List.range' 2413 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_13 : (List.range' 2415 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_14 : (List.range' 2417 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_15 : (List.range' 2419 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_16 : (List.range' 2421 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_17 : (List.range' 2423 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_18 : (List.range' 2425 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_19 : (List.range' 2427 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_20 : (List.range' 2429 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_21 : (List.range' 2431 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_22 : (List.range' 2433 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_23 : (List.range' 2435 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_24 : (List.range' 2437 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_25 : (List.range' 2439 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_26 : (List.range' 2442 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_27 : (List.range' 2443 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_28 : (List.range' 2444 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_29 : (List.range' 2446 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_30 : (List.range' 2447 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_31 : (List.range' 2449 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_32 : (List.range' 2451 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p43_33 : (List.range' 2452 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q43_0 : (List.range' 2392 1).all (C18.nodeOK G18) = true :=
  p43_0

theorem q43_1 : (List.range' 2392 2).all (C18.nodeOK G18) = true :=
  all_comb q43_0 p43_1 (by norm_num) (by norm_num)

theorem q43_2 : (List.range' 2392 4).all (C18.nodeOK G18) = true :=
  all_comb q43_1 p43_2 (by norm_num) (by norm_num)

theorem q43_3 : (List.range' 2392 7).all (C18.nodeOK G18) = true :=
  all_comb q43_2 p43_3 (by norm_num) (by norm_num)

theorem q43_4 : (List.range' 2392 9).all (C18.nodeOK G18) = true :=
  all_comb q43_3 p43_4 (by norm_num) (by norm_num)

theorem q43_5 : (List.range' 2392 11).all (C18.nodeOK G18) = true :=
  all_comb q43_4 p43_5 (by norm_num) (by norm_num)

theorem q43_6 : (List.range' 2392 13).all (C18.nodeOK G18) = true :=
  all_comb q43_5 p43_6 (by norm_num) (by norm_num)

theorem q43_7 : (List.range' 2392 14).all (C18.nodeOK G18) = true :=
  all_comb q43_6 p43_7 (by norm_num) (by norm_num)

theorem q43_8 : (List.range' 2392 15).all (C18.nodeOK G18) = true :=
  all_comb q43_7 p43_8 (by norm_num) (by norm_num)

theorem q43_9 : (List.range' 2392 17).all (C18.nodeOK G18) = true :=
  all_comb q43_8 p43_9 (by norm_num) (by norm_num)

theorem q43_10 : (List.range' 2392 19).all (C18.nodeOK G18) = true :=
  all_comb q43_9 p43_10 (by norm_num) (by norm_num)

theorem q43_11 : (List.range' 2392 21).all (C18.nodeOK G18) = true :=
  all_comb q43_10 p43_11 (by norm_num) (by norm_num)

theorem q43_12 : (List.range' 2392 23).all (C18.nodeOK G18) = true :=
  all_comb q43_11 p43_12 (by norm_num) (by norm_num)

theorem q43_13 : (List.range' 2392 25).all (C18.nodeOK G18) = true :=
  all_comb q43_12 p43_13 (by norm_num) (by norm_num)

theorem q43_14 : (List.range' 2392 27).all (C18.nodeOK G18) = true :=
  all_comb q43_13 p43_14 (by norm_num) (by norm_num)

theorem q43_15 : (List.range' 2392 29).all (C18.nodeOK G18) = true :=
  all_comb q43_14 p43_15 (by norm_num) (by norm_num)

theorem q43_16 : (List.range' 2392 31).all (C18.nodeOK G18) = true :=
  all_comb q43_15 p43_16 (by norm_num) (by norm_num)

theorem q43_17 : (List.range' 2392 33).all (C18.nodeOK G18) = true :=
  all_comb q43_16 p43_17 (by norm_num) (by norm_num)

theorem q43_18 : (List.range' 2392 35).all (C18.nodeOK G18) = true :=
  all_comb q43_17 p43_18 (by norm_num) (by norm_num)

theorem q43_19 : (List.range' 2392 37).all (C18.nodeOK G18) = true :=
  all_comb q43_18 p43_19 (by norm_num) (by norm_num)

theorem q43_20 : (List.range' 2392 39).all (C18.nodeOK G18) = true :=
  all_comb q43_19 p43_20 (by norm_num) (by norm_num)

theorem q43_21 : (List.range' 2392 41).all (C18.nodeOK G18) = true :=
  all_comb q43_20 p43_21 (by norm_num) (by norm_num)

theorem q43_22 : (List.range' 2392 43).all (C18.nodeOK G18) = true :=
  all_comb q43_21 p43_22 (by norm_num) (by norm_num)

theorem q43_23 : (List.range' 2392 45).all (C18.nodeOK G18) = true :=
  all_comb q43_22 p43_23 (by norm_num) (by norm_num)

theorem q43_24 : (List.range' 2392 47).all (C18.nodeOK G18) = true :=
  all_comb q43_23 p43_24 (by norm_num) (by norm_num)

theorem q43_25 : (List.range' 2392 50).all (C18.nodeOK G18) = true :=
  all_comb q43_24 p43_25 (by norm_num) (by norm_num)

theorem q43_26 : (List.range' 2392 51).all (C18.nodeOK G18) = true :=
  all_comb q43_25 p43_26 (by norm_num) (by norm_num)

theorem q43_27 : (List.range' 2392 52).all (C18.nodeOK G18) = true :=
  all_comb q43_26 p43_27 (by norm_num) (by norm_num)

theorem q43_28 : (List.range' 2392 54).all (C18.nodeOK G18) = true :=
  all_comb q43_27 p43_28 (by norm_num) (by norm_num)

theorem q43_29 : (List.range' 2392 55).all (C18.nodeOK G18) = true :=
  all_comb q43_28 p43_29 (by norm_num) (by norm_num)

theorem q43_30 : (List.range' 2392 57).all (C18.nodeOK G18) = true :=
  all_comb q43_29 p43_30 (by norm_num) (by norm_num)

theorem q43_31 : (List.range' 2392 59).all (C18.nodeOK G18) = true :=
  all_comb q43_30 p43_31 (by norm_num) (by norm_num)

theorem q43_32 : (List.range' 2392 60).all (C18.nodeOK G18) = true :=
  all_comb q43_31 p43_32 (by norm_num) (by norm_num)

theorem q43_33 : (List.range' 2392 61).all (C18.nodeOK G18) = true :=
  all_comb q43_32 p43_33 (by norm_num) (by norm_num)

theorem ok43 : (List.range' 2392 61).all (C18.nodeOK G18) = true :=
  q43_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
