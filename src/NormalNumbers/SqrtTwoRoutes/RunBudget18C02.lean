/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 53..110. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p02_0 : (List.range' 53 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_1 : (List.range' 54 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_2 : (List.range' 56 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_3 : (List.range' 58 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_4 : (List.range' 60 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_5 : (List.range' 62 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_6 : (List.range' 64 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_7 : (List.range' 66 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_8 : (List.range' 68 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_9 : (List.range' 70 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_10 : (List.range' 71 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_11 : (List.range' 73 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_12 : (List.range' 75 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_13 : (List.range' 77 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_14 : (List.range' 79 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_15 : (List.range' 82 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_16 : (List.range' 83 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_17 : (List.range' 84 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_18 : (List.range' 86 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_19 : (List.range' 88 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_20 : (List.range' 90 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_21 : (List.range' 92 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_22 : (List.range' 93 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_23 : (List.range' 96 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_24 : (List.range' 97 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_25 : (List.range' 98 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_26 : (List.range' 100 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_27 : (List.range' 101 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_28 : (List.range' 103 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_29 : (List.range' 105 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_30 : (List.range' 107 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_31 : (List.range' 108 3).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q02_0 : (List.range' 53 1).all (C18.nodeOK G18) = true :=
  p02_0

theorem q02_1 : (List.range' 53 3).all (C18.nodeOK G18) = true :=
  all_comb q02_0 p02_1 (by norm_num) (by norm_num)

theorem q02_2 : (List.range' 53 5).all (C18.nodeOK G18) = true :=
  all_comb q02_1 p02_2 (by norm_num) (by norm_num)

theorem q02_3 : (List.range' 53 7).all (C18.nodeOK G18) = true :=
  all_comb q02_2 p02_3 (by norm_num) (by norm_num)

theorem q02_4 : (List.range' 53 9).all (C18.nodeOK G18) = true :=
  all_comb q02_3 p02_4 (by norm_num) (by norm_num)

theorem q02_5 : (List.range' 53 11).all (C18.nodeOK G18) = true :=
  all_comb q02_4 p02_5 (by norm_num) (by norm_num)

theorem q02_6 : (List.range' 53 13).all (C18.nodeOK G18) = true :=
  all_comb q02_5 p02_6 (by norm_num) (by norm_num)

theorem q02_7 : (List.range' 53 15).all (C18.nodeOK G18) = true :=
  all_comb q02_6 p02_7 (by norm_num) (by norm_num)

theorem q02_8 : (List.range' 53 17).all (C18.nodeOK G18) = true :=
  all_comb q02_7 p02_8 (by norm_num) (by norm_num)

theorem q02_9 : (List.range' 53 18).all (C18.nodeOK G18) = true :=
  all_comb q02_8 p02_9 (by norm_num) (by norm_num)

theorem q02_10 : (List.range' 53 20).all (C18.nodeOK G18) = true :=
  all_comb q02_9 p02_10 (by norm_num) (by norm_num)

theorem q02_11 : (List.range' 53 22).all (C18.nodeOK G18) = true :=
  all_comb q02_10 p02_11 (by norm_num) (by norm_num)

theorem q02_12 : (List.range' 53 24).all (C18.nodeOK G18) = true :=
  all_comb q02_11 p02_12 (by norm_num) (by norm_num)

theorem q02_13 : (List.range' 53 26).all (C18.nodeOK G18) = true :=
  all_comb q02_12 p02_13 (by norm_num) (by norm_num)

theorem q02_14 : (List.range' 53 29).all (C18.nodeOK G18) = true :=
  all_comb q02_13 p02_14 (by norm_num) (by norm_num)

theorem q02_15 : (List.range' 53 30).all (C18.nodeOK G18) = true :=
  all_comb q02_14 p02_15 (by norm_num) (by norm_num)

theorem q02_16 : (List.range' 53 31).all (C18.nodeOK G18) = true :=
  all_comb q02_15 p02_16 (by norm_num) (by norm_num)

theorem q02_17 : (List.range' 53 33).all (C18.nodeOK G18) = true :=
  all_comb q02_16 p02_17 (by norm_num) (by norm_num)

theorem q02_18 : (List.range' 53 35).all (C18.nodeOK G18) = true :=
  all_comb q02_17 p02_18 (by norm_num) (by norm_num)

theorem q02_19 : (List.range' 53 37).all (C18.nodeOK G18) = true :=
  all_comb q02_18 p02_19 (by norm_num) (by norm_num)

theorem q02_20 : (List.range' 53 39).all (C18.nodeOK G18) = true :=
  all_comb q02_19 p02_20 (by norm_num) (by norm_num)

theorem q02_21 : (List.range' 53 40).all (C18.nodeOK G18) = true :=
  all_comb q02_20 p02_21 (by norm_num) (by norm_num)

theorem q02_22 : (List.range' 53 43).all (C18.nodeOK G18) = true :=
  all_comb q02_21 p02_22 (by norm_num) (by norm_num)

theorem q02_23 : (List.range' 53 44).all (C18.nodeOK G18) = true :=
  all_comb q02_22 p02_23 (by norm_num) (by norm_num)

theorem q02_24 : (List.range' 53 45).all (C18.nodeOK G18) = true :=
  all_comb q02_23 p02_24 (by norm_num) (by norm_num)

theorem q02_25 : (List.range' 53 47).all (C18.nodeOK G18) = true :=
  all_comb q02_24 p02_25 (by norm_num) (by norm_num)

theorem q02_26 : (List.range' 53 48).all (C18.nodeOK G18) = true :=
  all_comb q02_25 p02_26 (by norm_num) (by norm_num)

theorem q02_27 : (List.range' 53 50).all (C18.nodeOK G18) = true :=
  all_comb q02_26 p02_27 (by norm_num) (by norm_num)

theorem q02_28 : (List.range' 53 52).all (C18.nodeOK G18) = true :=
  all_comb q02_27 p02_28 (by norm_num) (by norm_num)

theorem q02_29 : (List.range' 53 54).all (C18.nodeOK G18) = true :=
  all_comb q02_28 p02_29 (by norm_num) (by norm_num)

theorem q02_30 : (List.range' 53 55).all (C18.nodeOK G18) = true :=
  all_comb q02_29 p02_30 (by norm_num) (by norm_num)

theorem q02_31 : (List.range' 53 58).all (C18.nodeOK G18) = true :=
  all_comb q02_30 p02_31 (by norm_num) (by norm_num)

theorem ok02 : (List.range' 53 58).all (C18.nodeOK G18) = true :=
  q02_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
