/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 325..371. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p07_0 : (List.range' 325 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_1 : (List.range' 326 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_2 : (List.range' 328 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_3 : (List.range' 330 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_4 : (List.range' 332 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_5 : (List.range' 334 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_6 : (List.range' 335 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_7 : (List.range' 337 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_8 : (List.range' 339 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_9 : (List.range' 340 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_10 : (List.range' 342 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_11 : (List.range' 344 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_12 : (List.range' 345 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_13 : (List.range' 346 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_14 : (List.range' 347 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_15 : (List.range' 349 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_16 : (List.range' 351 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_17 : (List.range' 353 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_18 : (List.range' 356 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_19 : (List.range' 358 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_20 : (List.range' 360 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_21 : (List.range' 361 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_22 : (List.range' 363 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_23 : (List.range' 364 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_24 : (List.range' 366 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_25 : (List.range' 368 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_26 : (List.range' 370 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_27 : (List.range' 371 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q07_0 : (List.range' 325 1).all (C18.nodeOK G18) = true :=
  p07_0

theorem q07_1 : (List.range' 325 3).all (C18.nodeOK G18) = true :=
  all_comb q07_0 p07_1 (by norm_num) (by norm_num)

theorem q07_2 : (List.range' 325 5).all (C18.nodeOK G18) = true :=
  all_comb q07_1 p07_2 (by norm_num) (by norm_num)

theorem q07_3 : (List.range' 325 7).all (C18.nodeOK G18) = true :=
  all_comb q07_2 p07_3 (by norm_num) (by norm_num)

theorem q07_4 : (List.range' 325 9).all (C18.nodeOK G18) = true :=
  all_comb q07_3 p07_4 (by norm_num) (by norm_num)

theorem q07_5 : (List.range' 325 10).all (C18.nodeOK G18) = true :=
  all_comb q07_4 p07_5 (by norm_num) (by norm_num)

theorem q07_6 : (List.range' 325 12).all (C18.nodeOK G18) = true :=
  all_comb q07_5 p07_6 (by norm_num) (by norm_num)

theorem q07_7 : (List.range' 325 14).all (C18.nodeOK G18) = true :=
  all_comb q07_6 p07_7 (by norm_num) (by norm_num)

theorem q07_8 : (List.range' 325 15).all (C18.nodeOK G18) = true :=
  all_comb q07_7 p07_8 (by norm_num) (by norm_num)

theorem q07_9 : (List.range' 325 17).all (C18.nodeOK G18) = true :=
  all_comb q07_8 p07_9 (by norm_num) (by norm_num)

theorem q07_10 : (List.range' 325 19).all (C18.nodeOK G18) = true :=
  all_comb q07_9 p07_10 (by norm_num) (by norm_num)

theorem q07_11 : (List.range' 325 20).all (C18.nodeOK G18) = true :=
  all_comb q07_10 p07_11 (by norm_num) (by norm_num)

theorem q07_12 : (List.range' 325 21).all (C18.nodeOK G18) = true :=
  all_comb q07_11 p07_12 (by norm_num) (by norm_num)

theorem q07_13 : (List.range' 325 22).all (C18.nodeOK G18) = true :=
  all_comb q07_12 p07_13 (by norm_num) (by norm_num)

theorem q07_14 : (List.range' 325 24).all (C18.nodeOK G18) = true :=
  all_comb q07_13 p07_14 (by norm_num) (by norm_num)

theorem q07_15 : (List.range' 325 26).all (C18.nodeOK G18) = true :=
  all_comb q07_14 p07_15 (by norm_num) (by norm_num)

theorem q07_16 : (List.range' 325 28).all (C18.nodeOK G18) = true :=
  all_comb q07_15 p07_16 (by norm_num) (by norm_num)

theorem q07_17 : (List.range' 325 31).all (C18.nodeOK G18) = true :=
  all_comb q07_16 p07_17 (by norm_num) (by norm_num)

theorem q07_18 : (List.range' 325 33).all (C18.nodeOK G18) = true :=
  all_comb q07_17 p07_18 (by norm_num) (by norm_num)

theorem q07_19 : (List.range' 325 35).all (C18.nodeOK G18) = true :=
  all_comb q07_18 p07_19 (by norm_num) (by norm_num)

theorem q07_20 : (List.range' 325 36).all (C18.nodeOK G18) = true :=
  all_comb q07_19 p07_20 (by norm_num) (by norm_num)

theorem q07_21 : (List.range' 325 38).all (C18.nodeOK G18) = true :=
  all_comb q07_20 p07_21 (by norm_num) (by norm_num)

theorem q07_22 : (List.range' 325 39).all (C18.nodeOK G18) = true :=
  all_comb q07_21 p07_22 (by norm_num) (by norm_num)

theorem q07_23 : (List.range' 325 41).all (C18.nodeOK G18) = true :=
  all_comb q07_22 p07_23 (by norm_num) (by norm_num)

theorem q07_24 : (List.range' 325 43).all (C18.nodeOK G18) = true :=
  all_comb q07_23 p07_24 (by norm_num) (by norm_num)

theorem q07_25 : (List.range' 325 45).all (C18.nodeOK G18) = true :=
  all_comb q07_24 p07_25 (by norm_num) (by norm_num)

theorem q07_26 : (List.range' 325 46).all (C18.nodeOK G18) = true :=
  all_comb q07_25 p07_26 (by norm_num) (by norm_num)

theorem q07_27 : (List.range' 325 47).all (C18.nodeOK G18) = true :=
  all_comb q07_26 p07_27 (by norm_num) (by norm_num)

theorem ok07 : (List.range' 325 47).all (C18.nodeOK G18) = true :=
  q07_27

end NormalNumbers.SqrtTwoRoutes.RunBudget18
