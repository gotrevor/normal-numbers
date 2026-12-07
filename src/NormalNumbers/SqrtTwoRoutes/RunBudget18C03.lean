/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 111..168. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p03_0 : (List.range' 111 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_1 : (List.range' 113 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_2 : (List.range' 114 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_3 : (List.range' 116 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_4 : (List.range' 119 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_5 : (List.range' 120 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_6 : (List.range' 121 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_7 : (List.range' 123 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_8 : (List.range' 125 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_9 : (List.range' 126 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_10 : (List.range' 128 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_11 : (List.range' 130 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_12 : (List.range' 132 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_13 : (List.range' 134 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_14 : (List.range' 137 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_15 : (List.range' 140 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_16 : (List.range' 143 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_17 : (List.range' 144 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_18 : (List.range' 146 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_19 : (List.range' 148 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_20 : (List.range' 150 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_21 : (List.range' 151 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_22 : (List.range' 153 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_23 : (List.range' 155 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_24 : (List.range' 157 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_25 : (List.range' 158 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_26 : (List.range' 160 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_27 : (List.range' 161 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_28 : (List.range' 163 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_29 : (List.range' 164 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_30 : (List.range' 165 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_31 : (List.range' 166 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_32 : (List.range' 168 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q03_0 : (List.range' 111 2).all (C18.nodeOK G18) = true :=
  p03_0

theorem q03_1 : (List.range' 111 3).all (C18.nodeOK G18) = true :=
  all_comb q03_0 p03_1 (by norm_num) (by norm_num)

theorem q03_2 : (List.range' 111 5).all (C18.nodeOK G18) = true :=
  all_comb q03_1 p03_2 (by norm_num) (by norm_num)

theorem q03_3 : (List.range' 111 8).all (C18.nodeOK G18) = true :=
  all_comb q03_2 p03_3 (by norm_num) (by norm_num)

theorem q03_4 : (List.range' 111 9).all (C18.nodeOK G18) = true :=
  all_comb q03_3 p03_4 (by norm_num) (by norm_num)

theorem q03_5 : (List.range' 111 10).all (C18.nodeOK G18) = true :=
  all_comb q03_4 p03_5 (by norm_num) (by norm_num)

theorem q03_6 : (List.range' 111 12).all (C18.nodeOK G18) = true :=
  all_comb q03_5 p03_6 (by norm_num) (by norm_num)

theorem q03_7 : (List.range' 111 14).all (C18.nodeOK G18) = true :=
  all_comb q03_6 p03_7 (by norm_num) (by norm_num)

theorem q03_8 : (List.range' 111 15).all (C18.nodeOK G18) = true :=
  all_comb q03_7 p03_8 (by norm_num) (by norm_num)

theorem q03_9 : (List.range' 111 17).all (C18.nodeOK G18) = true :=
  all_comb q03_8 p03_9 (by norm_num) (by norm_num)

theorem q03_10 : (List.range' 111 19).all (C18.nodeOK G18) = true :=
  all_comb q03_9 p03_10 (by norm_num) (by norm_num)

theorem q03_11 : (List.range' 111 21).all (C18.nodeOK G18) = true :=
  all_comb q03_10 p03_11 (by norm_num) (by norm_num)

theorem q03_12 : (List.range' 111 23).all (C18.nodeOK G18) = true :=
  all_comb q03_11 p03_12 (by norm_num) (by norm_num)

theorem q03_13 : (List.range' 111 26).all (C18.nodeOK G18) = true :=
  all_comb q03_12 p03_13 (by norm_num) (by norm_num)

theorem q03_14 : (List.range' 111 29).all (C18.nodeOK G18) = true :=
  all_comb q03_13 p03_14 (by norm_num) (by norm_num)

theorem q03_15 : (List.range' 111 32).all (C18.nodeOK G18) = true :=
  all_comb q03_14 p03_15 (by norm_num) (by norm_num)

theorem q03_16 : (List.range' 111 33).all (C18.nodeOK G18) = true :=
  all_comb q03_15 p03_16 (by norm_num) (by norm_num)

theorem q03_17 : (List.range' 111 35).all (C18.nodeOK G18) = true :=
  all_comb q03_16 p03_17 (by norm_num) (by norm_num)

theorem q03_18 : (List.range' 111 37).all (C18.nodeOK G18) = true :=
  all_comb q03_17 p03_18 (by norm_num) (by norm_num)

theorem q03_19 : (List.range' 111 39).all (C18.nodeOK G18) = true :=
  all_comb q03_18 p03_19 (by norm_num) (by norm_num)

theorem q03_20 : (List.range' 111 40).all (C18.nodeOK G18) = true :=
  all_comb q03_19 p03_20 (by norm_num) (by norm_num)

theorem q03_21 : (List.range' 111 42).all (C18.nodeOK G18) = true :=
  all_comb q03_20 p03_21 (by norm_num) (by norm_num)

theorem q03_22 : (List.range' 111 44).all (C18.nodeOK G18) = true :=
  all_comb q03_21 p03_22 (by norm_num) (by norm_num)

theorem q03_23 : (List.range' 111 46).all (C18.nodeOK G18) = true :=
  all_comb q03_22 p03_23 (by norm_num) (by norm_num)

theorem q03_24 : (List.range' 111 47).all (C18.nodeOK G18) = true :=
  all_comb q03_23 p03_24 (by norm_num) (by norm_num)

theorem q03_25 : (List.range' 111 49).all (C18.nodeOK G18) = true :=
  all_comb q03_24 p03_25 (by norm_num) (by norm_num)

theorem q03_26 : (List.range' 111 50).all (C18.nodeOK G18) = true :=
  all_comb q03_25 p03_26 (by norm_num) (by norm_num)

theorem q03_27 : (List.range' 111 52).all (C18.nodeOK G18) = true :=
  all_comb q03_26 p03_27 (by norm_num) (by norm_num)

theorem q03_28 : (List.range' 111 53).all (C18.nodeOK G18) = true :=
  all_comb q03_27 p03_28 (by norm_num) (by norm_num)

theorem q03_29 : (List.range' 111 54).all (C18.nodeOK G18) = true :=
  all_comb q03_28 p03_29 (by norm_num) (by norm_num)

theorem q03_30 : (List.range' 111 55).all (C18.nodeOK G18) = true :=
  all_comb q03_29 p03_30 (by norm_num) (by norm_num)

theorem q03_31 : (List.range' 111 57).all (C18.nodeOK G18) = true :=
  all_comb q03_30 p03_31 (by norm_num) (by norm_num)

theorem q03_32 : (List.range' 111 58).all (C18.nodeOK G18) = true :=
  all_comb q03_31 p03_32 (by norm_num) (by norm_num)

theorem ok03 : (List.range' 111 58).all (C18.nodeOK G18) = true :=
  q03_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
