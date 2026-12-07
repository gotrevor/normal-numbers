/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 4..52. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p01_0 : (List.range' 4 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_1 : (List.range' 5 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_2 : (List.range' 6 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_3 : (List.range' 7 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_4 : (List.range' 9 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_5 : (List.range' 11 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_6 : (List.range' 13 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_7 : (List.range' 15 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_8 : (List.range' 17 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_9 : (List.range' 19 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_10 : (List.range' 20 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_11 : (List.range' 21 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_12 : (List.range' 23 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_13 : (List.range' 25 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_14 : (List.range' 28 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_15 : (List.range' 29 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_16 : (List.range' 32 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_17 : (List.range' 34 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_18 : (List.range' 35 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_19 : (List.range' 37 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_20 : (List.range' 38 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_21 : (List.range' 40 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_22 : (List.range' 41 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_23 : (List.range' 42 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_24 : (List.range' 44 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_25 : (List.range' 46 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_26 : (List.range' 48 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_27 : (List.range' 50 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_28 : (List.range' 52 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q01_0 : (List.range' 4 1).all (C18.nodeOK G18) = true :=
  p01_0

theorem q01_1 : (List.range' 4 2).all (C18.nodeOK G18) = true :=
  all_comb q01_0 p01_1 (by norm_num) (by norm_num)

theorem q01_2 : (List.range' 4 3).all (C18.nodeOK G18) = true :=
  all_comb q01_1 p01_2 (by norm_num) (by norm_num)

theorem q01_3 : (List.range' 4 5).all (C18.nodeOK G18) = true :=
  all_comb q01_2 p01_3 (by norm_num) (by norm_num)

theorem q01_4 : (List.range' 4 7).all (C18.nodeOK G18) = true :=
  all_comb q01_3 p01_4 (by norm_num) (by norm_num)

theorem q01_5 : (List.range' 4 9).all (C18.nodeOK G18) = true :=
  all_comb q01_4 p01_5 (by norm_num) (by norm_num)

theorem q01_6 : (List.range' 4 11).all (C18.nodeOK G18) = true :=
  all_comb q01_5 p01_6 (by norm_num) (by norm_num)

theorem q01_7 : (List.range' 4 13).all (C18.nodeOK G18) = true :=
  all_comb q01_6 p01_7 (by norm_num) (by norm_num)

theorem q01_8 : (List.range' 4 15).all (C18.nodeOK G18) = true :=
  all_comb q01_7 p01_8 (by norm_num) (by norm_num)

theorem q01_9 : (List.range' 4 16).all (C18.nodeOK G18) = true :=
  all_comb q01_8 p01_9 (by norm_num) (by norm_num)

theorem q01_10 : (List.range' 4 17).all (C18.nodeOK G18) = true :=
  all_comb q01_9 p01_10 (by norm_num) (by norm_num)

theorem q01_11 : (List.range' 4 19).all (C18.nodeOK G18) = true :=
  all_comb q01_10 p01_11 (by norm_num) (by norm_num)

theorem q01_12 : (List.range' 4 21).all (C18.nodeOK G18) = true :=
  all_comb q01_11 p01_12 (by norm_num) (by norm_num)

theorem q01_13 : (List.range' 4 24).all (C18.nodeOK G18) = true :=
  all_comb q01_12 p01_13 (by norm_num) (by norm_num)

theorem q01_14 : (List.range' 4 25).all (C18.nodeOK G18) = true :=
  all_comb q01_13 p01_14 (by norm_num) (by norm_num)

theorem q01_15 : (List.range' 4 28).all (C18.nodeOK G18) = true :=
  all_comb q01_14 p01_15 (by norm_num) (by norm_num)

theorem q01_16 : (List.range' 4 30).all (C18.nodeOK G18) = true :=
  all_comb q01_15 p01_16 (by norm_num) (by norm_num)

theorem q01_17 : (List.range' 4 31).all (C18.nodeOK G18) = true :=
  all_comb q01_16 p01_17 (by norm_num) (by norm_num)

theorem q01_18 : (List.range' 4 33).all (C18.nodeOK G18) = true :=
  all_comb q01_17 p01_18 (by norm_num) (by norm_num)

theorem q01_19 : (List.range' 4 34).all (C18.nodeOK G18) = true :=
  all_comb q01_18 p01_19 (by norm_num) (by norm_num)

theorem q01_20 : (List.range' 4 36).all (C18.nodeOK G18) = true :=
  all_comb q01_19 p01_20 (by norm_num) (by norm_num)

theorem q01_21 : (List.range' 4 37).all (C18.nodeOK G18) = true :=
  all_comb q01_20 p01_21 (by norm_num) (by norm_num)

theorem q01_22 : (List.range' 4 38).all (C18.nodeOK G18) = true :=
  all_comb q01_21 p01_22 (by norm_num) (by norm_num)

theorem q01_23 : (List.range' 4 40).all (C18.nodeOK G18) = true :=
  all_comb q01_22 p01_23 (by norm_num) (by norm_num)

theorem q01_24 : (List.range' 4 42).all (C18.nodeOK G18) = true :=
  all_comb q01_23 p01_24 (by norm_num) (by norm_num)

theorem q01_25 : (List.range' 4 44).all (C18.nodeOK G18) = true :=
  all_comb q01_24 p01_25 (by norm_num) (by norm_num)

theorem q01_26 : (List.range' 4 46).all (C18.nodeOK G18) = true :=
  all_comb q01_25 p01_26 (by norm_num) (by norm_num)

theorem q01_27 : (List.range' 4 48).all (C18.nodeOK G18) = true :=
  all_comb q01_26 p01_27 (by norm_num) (by norm_num)

theorem q01_28 : (List.range' 4 49).all (C18.nodeOK G18) = true :=
  all_comb q01_27 p01_28 (by norm_num) (by norm_num)

theorem ok01 : (List.range' 4 49).all (C18.nodeOK G18) = true :=
  q01_28

end NormalNumbers.SqrtTwoRoutes.RunBudget18
