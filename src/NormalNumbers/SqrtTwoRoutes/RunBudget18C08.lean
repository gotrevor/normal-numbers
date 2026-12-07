/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 372..419. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p08_0 : (List.range' 372 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_1 : (List.range' 373 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_2 : (List.range' 375 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_3 : (List.range' 376 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_4 : (List.range' 377 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_5 : (List.range' 379 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_6 : (List.range' 380 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_7 : (List.range' 381 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_8 : (List.range' 383 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_9 : (List.range' 384 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_10 : (List.range' 385 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_11 : (List.range' 386 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_12 : (List.range' 387 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_13 : (List.range' 389 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_14 : (List.range' 391 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_15 : (List.range' 393 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_16 : (List.range' 395 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_17 : (List.range' 397 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_18 : (List.range' 398 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_19 : (List.range' 400 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_20 : (List.range' 402 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_21 : (List.range' 404 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_22 : (List.range' 406 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_23 : (List.range' 409 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_24 : (List.range' 410 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_25 : (List.range' 411 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_26 : (List.range' 413 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_27 : (List.range' 414 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_28 : (List.range' 415 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_29 : (List.range' 418 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q08_0 : (List.range' 372 1).all (C18.nodeOK G18) = true :=
  p08_0

theorem q08_1 : (List.range' 372 3).all (C18.nodeOK G18) = true :=
  all_comb q08_0 p08_1 (by norm_num) (by norm_num)

theorem q08_2 : (List.range' 372 4).all (C18.nodeOK G18) = true :=
  all_comb q08_1 p08_2 (by norm_num) (by norm_num)

theorem q08_3 : (List.range' 372 5).all (C18.nodeOK G18) = true :=
  all_comb q08_2 p08_3 (by norm_num) (by norm_num)

theorem q08_4 : (List.range' 372 7).all (C18.nodeOK G18) = true :=
  all_comb q08_3 p08_4 (by norm_num) (by norm_num)

theorem q08_5 : (List.range' 372 8).all (C18.nodeOK G18) = true :=
  all_comb q08_4 p08_5 (by norm_num) (by norm_num)

theorem q08_6 : (List.range' 372 9).all (C18.nodeOK G18) = true :=
  all_comb q08_5 p08_6 (by norm_num) (by norm_num)

theorem q08_7 : (List.range' 372 11).all (C18.nodeOK G18) = true :=
  all_comb q08_6 p08_7 (by norm_num) (by norm_num)

theorem q08_8 : (List.range' 372 12).all (C18.nodeOK G18) = true :=
  all_comb q08_7 p08_8 (by norm_num) (by norm_num)

theorem q08_9 : (List.range' 372 13).all (C18.nodeOK G18) = true :=
  all_comb q08_8 p08_9 (by norm_num) (by norm_num)

theorem q08_10 : (List.range' 372 14).all (C18.nodeOK G18) = true :=
  all_comb q08_9 p08_10 (by norm_num) (by norm_num)

theorem q08_11 : (List.range' 372 15).all (C18.nodeOK G18) = true :=
  all_comb q08_10 p08_11 (by norm_num) (by norm_num)

theorem q08_12 : (List.range' 372 17).all (C18.nodeOK G18) = true :=
  all_comb q08_11 p08_12 (by norm_num) (by norm_num)

theorem q08_13 : (List.range' 372 19).all (C18.nodeOK G18) = true :=
  all_comb q08_12 p08_13 (by norm_num) (by norm_num)

theorem q08_14 : (List.range' 372 21).all (C18.nodeOK G18) = true :=
  all_comb q08_13 p08_14 (by norm_num) (by norm_num)

theorem q08_15 : (List.range' 372 23).all (C18.nodeOK G18) = true :=
  all_comb q08_14 p08_15 (by norm_num) (by norm_num)

theorem q08_16 : (List.range' 372 25).all (C18.nodeOK G18) = true :=
  all_comb q08_15 p08_16 (by norm_num) (by norm_num)

theorem q08_17 : (List.range' 372 26).all (C18.nodeOK G18) = true :=
  all_comb q08_16 p08_17 (by norm_num) (by norm_num)

theorem q08_18 : (List.range' 372 28).all (C18.nodeOK G18) = true :=
  all_comb q08_17 p08_18 (by norm_num) (by norm_num)

theorem q08_19 : (List.range' 372 30).all (C18.nodeOK G18) = true :=
  all_comb q08_18 p08_19 (by norm_num) (by norm_num)

theorem q08_20 : (List.range' 372 32).all (C18.nodeOK G18) = true :=
  all_comb q08_19 p08_20 (by norm_num) (by norm_num)

theorem q08_21 : (List.range' 372 34).all (C18.nodeOK G18) = true :=
  all_comb q08_20 p08_21 (by norm_num) (by norm_num)

theorem q08_22 : (List.range' 372 37).all (C18.nodeOK G18) = true :=
  all_comb q08_21 p08_22 (by norm_num) (by norm_num)

theorem q08_23 : (List.range' 372 38).all (C18.nodeOK G18) = true :=
  all_comb q08_22 p08_23 (by norm_num) (by norm_num)

theorem q08_24 : (List.range' 372 39).all (C18.nodeOK G18) = true :=
  all_comb q08_23 p08_24 (by norm_num) (by norm_num)

theorem q08_25 : (List.range' 372 41).all (C18.nodeOK G18) = true :=
  all_comb q08_24 p08_25 (by norm_num) (by norm_num)

theorem q08_26 : (List.range' 372 42).all (C18.nodeOK G18) = true :=
  all_comb q08_25 p08_26 (by norm_num) (by norm_num)

theorem q08_27 : (List.range' 372 43).all (C18.nodeOK G18) = true :=
  all_comb q08_26 p08_27 (by norm_num) (by norm_num)

theorem q08_28 : (List.range' 372 46).all (C18.nodeOK G18) = true :=
  all_comb q08_27 p08_28 (by norm_num) (by norm_num)

theorem q08_29 : (List.range' 372 48).all (C18.nodeOK G18) = true :=
  all_comb q08_28 p08_29 (by norm_num) (by norm_num)

theorem ok08 : (List.range' 372 48).all (C18.nodeOK G18) = true :=
  q08_29

end NormalNumbers.SqrtTwoRoutes.RunBudget18
