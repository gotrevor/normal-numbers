/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 420..470. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p09_0 : (List.range' 420 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_1 : (List.range' 421 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_2 : (List.range' 423 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_3 : (List.range' 425 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_4 : (List.range' 427 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_5 : (List.range' 429 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_6 : (List.range' 431 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_7 : (List.range' 433 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_8 : (List.range' 435 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_9 : (List.range' 436 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_10 : (List.range' 438 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_11 : (List.range' 439 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_12 : (List.range' 441 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_13 : (List.range' 443 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_14 : (List.range' 445 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_15 : (List.range' 447 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_16 : (List.range' 449 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_17 : (List.range' 451 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_18 : (List.range' 454 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_19 : (List.range' 456 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_20 : (List.range' 457 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_21 : (List.range' 459 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_22 : (List.range' 461 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_23 : (List.range' 462 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_24 : (List.range' 464 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_25 : (List.range' 465 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_26 : (List.range' 467 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_27 : (List.range' 469 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q09_0 : (List.range' 420 1).all (C18.nodeOK G18) = true :=
  p09_0

theorem q09_1 : (List.range' 420 3).all (C18.nodeOK G18) = true :=
  all_comb q09_0 p09_1 (by norm_num) (by norm_num)

theorem q09_2 : (List.range' 420 5).all (C18.nodeOK G18) = true :=
  all_comb q09_1 p09_2 (by norm_num) (by norm_num)

theorem q09_3 : (List.range' 420 7).all (C18.nodeOK G18) = true :=
  all_comb q09_2 p09_3 (by norm_num) (by norm_num)

theorem q09_4 : (List.range' 420 9).all (C18.nodeOK G18) = true :=
  all_comb q09_3 p09_4 (by norm_num) (by norm_num)

theorem q09_5 : (List.range' 420 11).all (C18.nodeOK G18) = true :=
  all_comb q09_4 p09_5 (by norm_num) (by norm_num)

theorem q09_6 : (List.range' 420 13).all (C18.nodeOK G18) = true :=
  all_comb q09_5 p09_6 (by norm_num) (by norm_num)

theorem q09_7 : (List.range' 420 15).all (C18.nodeOK G18) = true :=
  all_comb q09_6 p09_7 (by norm_num) (by norm_num)

theorem q09_8 : (List.range' 420 16).all (C18.nodeOK G18) = true :=
  all_comb q09_7 p09_8 (by norm_num) (by norm_num)

theorem q09_9 : (List.range' 420 18).all (C18.nodeOK G18) = true :=
  all_comb q09_8 p09_9 (by norm_num) (by norm_num)

theorem q09_10 : (List.range' 420 19).all (C18.nodeOK G18) = true :=
  all_comb q09_9 p09_10 (by norm_num) (by norm_num)

theorem q09_11 : (List.range' 420 21).all (C18.nodeOK G18) = true :=
  all_comb q09_10 p09_11 (by norm_num) (by norm_num)

theorem q09_12 : (List.range' 420 23).all (C18.nodeOK G18) = true :=
  all_comb q09_11 p09_12 (by norm_num) (by norm_num)

theorem q09_13 : (List.range' 420 25).all (C18.nodeOK G18) = true :=
  all_comb q09_12 p09_13 (by norm_num) (by norm_num)

theorem q09_14 : (List.range' 420 27).all (C18.nodeOK G18) = true :=
  all_comb q09_13 p09_14 (by norm_num) (by norm_num)

theorem q09_15 : (List.range' 420 29).all (C18.nodeOK G18) = true :=
  all_comb q09_14 p09_15 (by norm_num) (by norm_num)

theorem q09_16 : (List.range' 420 31).all (C18.nodeOK G18) = true :=
  all_comb q09_15 p09_16 (by norm_num) (by norm_num)

theorem q09_17 : (List.range' 420 34).all (C18.nodeOK G18) = true :=
  all_comb q09_16 p09_17 (by norm_num) (by norm_num)

theorem q09_18 : (List.range' 420 36).all (C18.nodeOK G18) = true :=
  all_comb q09_17 p09_18 (by norm_num) (by norm_num)

theorem q09_19 : (List.range' 420 37).all (C18.nodeOK G18) = true :=
  all_comb q09_18 p09_19 (by norm_num) (by norm_num)

theorem q09_20 : (List.range' 420 39).all (C18.nodeOK G18) = true :=
  all_comb q09_19 p09_20 (by norm_num) (by norm_num)

theorem q09_21 : (List.range' 420 41).all (C18.nodeOK G18) = true :=
  all_comb q09_20 p09_21 (by norm_num) (by norm_num)

theorem q09_22 : (List.range' 420 42).all (C18.nodeOK G18) = true :=
  all_comb q09_21 p09_22 (by norm_num) (by norm_num)

theorem q09_23 : (List.range' 420 44).all (C18.nodeOK G18) = true :=
  all_comb q09_22 p09_23 (by norm_num) (by norm_num)

theorem q09_24 : (List.range' 420 45).all (C18.nodeOK G18) = true :=
  all_comb q09_23 p09_24 (by norm_num) (by norm_num)

theorem q09_25 : (List.range' 420 47).all (C18.nodeOK G18) = true :=
  all_comb q09_24 p09_25 (by norm_num) (by norm_num)

theorem q09_26 : (List.range' 420 49).all (C18.nodeOK G18) = true :=
  all_comb q09_25 p09_26 (by norm_num) (by norm_num)

theorem q09_27 : (List.range' 420 51).all (C18.nodeOK G18) = true :=
  all_comb q09_26 p09_27 (by norm_num) (by norm_num)

theorem ok09 : (List.range' 420 51).all (C18.nodeOK G18) = true :=
  q09_27

end NormalNumbers.SqrtTwoRoutes.RunBudget18
