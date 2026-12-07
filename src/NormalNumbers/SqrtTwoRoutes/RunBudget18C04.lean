/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 169..234. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p04_0 : (List.range' 169 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_1 : (List.range' 172 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_2 : (List.range' 174 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_3 : (List.range' 176 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_4 : (List.range' 177 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_5 : (List.range' 180 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_6 : (List.range' 182 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_7 : (List.range' 184 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_8 : (List.range' 186 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_9 : (List.range' 188 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_10 : (List.range' 190 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_11 : (List.range' 191 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_12 : (List.range' 192 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_13 : (List.range' 193 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_14 : (List.range' 195 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_15 : (List.range' 196 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_16 : (List.range' 198 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_17 : (List.range' 201 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_18 : (List.range' 203 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_19 : (List.range' 205 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_20 : (List.range' 208 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_21 : (List.range' 210 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_22 : (List.range' 211 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_23 : (List.range' 213 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_24 : (List.range' 215 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_25 : (List.range' 217 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_26 : (List.range' 220 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_27 : (List.range' 222 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_28 : (List.range' 225 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_29 : (List.range' 226 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_30 : (List.range' 228 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_31 : (List.range' 231 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_32 : (List.range' 233 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q04_0 : (List.range' 169 3).all (C18.nodeOK G18) = true :=
  p04_0

theorem q04_1 : (List.range' 169 5).all (C18.nodeOK G18) = true :=
  all_comb q04_0 p04_1 (by norm_num) (by norm_num)

theorem q04_2 : (List.range' 169 7).all (C18.nodeOK G18) = true :=
  all_comb q04_1 p04_2 (by norm_num) (by norm_num)

theorem q04_3 : (List.range' 169 8).all (C18.nodeOK G18) = true :=
  all_comb q04_2 p04_3 (by norm_num) (by norm_num)

theorem q04_4 : (List.range' 169 11).all (C18.nodeOK G18) = true :=
  all_comb q04_3 p04_4 (by norm_num) (by norm_num)

theorem q04_5 : (List.range' 169 13).all (C18.nodeOK G18) = true :=
  all_comb q04_4 p04_5 (by norm_num) (by norm_num)

theorem q04_6 : (List.range' 169 15).all (C18.nodeOK G18) = true :=
  all_comb q04_5 p04_6 (by norm_num) (by norm_num)

theorem q04_7 : (List.range' 169 17).all (C18.nodeOK G18) = true :=
  all_comb q04_6 p04_7 (by norm_num) (by norm_num)

theorem q04_8 : (List.range' 169 19).all (C18.nodeOK G18) = true :=
  all_comb q04_7 p04_8 (by norm_num) (by norm_num)

theorem q04_9 : (List.range' 169 21).all (C18.nodeOK G18) = true :=
  all_comb q04_8 p04_9 (by norm_num) (by norm_num)

theorem q04_10 : (List.range' 169 22).all (C18.nodeOK G18) = true :=
  all_comb q04_9 p04_10 (by norm_num) (by norm_num)

theorem q04_11 : (List.range' 169 23).all (C18.nodeOK G18) = true :=
  all_comb q04_10 p04_11 (by norm_num) (by norm_num)

theorem q04_12 : (List.range' 169 24).all (C18.nodeOK G18) = true :=
  all_comb q04_11 p04_12 (by norm_num) (by norm_num)

theorem q04_13 : (List.range' 169 26).all (C18.nodeOK G18) = true :=
  all_comb q04_12 p04_13 (by norm_num) (by norm_num)

theorem q04_14 : (List.range' 169 27).all (C18.nodeOK G18) = true :=
  all_comb q04_13 p04_14 (by norm_num) (by norm_num)

theorem q04_15 : (List.range' 169 29).all (C18.nodeOK G18) = true :=
  all_comb q04_14 p04_15 (by norm_num) (by norm_num)

theorem q04_16 : (List.range' 169 32).all (C18.nodeOK G18) = true :=
  all_comb q04_15 p04_16 (by norm_num) (by norm_num)

theorem q04_17 : (List.range' 169 34).all (C18.nodeOK G18) = true :=
  all_comb q04_16 p04_17 (by norm_num) (by norm_num)

theorem q04_18 : (List.range' 169 36).all (C18.nodeOK G18) = true :=
  all_comb q04_17 p04_18 (by norm_num) (by norm_num)

theorem q04_19 : (List.range' 169 39).all (C18.nodeOK G18) = true :=
  all_comb q04_18 p04_19 (by norm_num) (by norm_num)

theorem q04_20 : (List.range' 169 41).all (C18.nodeOK G18) = true :=
  all_comb q04_19 p04_20 (by norm_num) (by norm_num)

theorem q04_21 : (List.range' 169 42).all (C18.nodeOK G18) = true :=
  all_comb q04_20 p04_21 (by norm_num) (by norm_num)

theorem q04_22 : (List.range' 169 44).all (C18.nodeOK G18) = true :=
  all_comb q04_21 p04_22 (by norm_num) (by norm_num)

theorem q04_23 : (List.range' 169 46).all (C18.nodeOK G18) = true :=
  all_comb q04_22 p04_23 (by norm_num) (by norm_num)

theorem q04_24 : (List.range' 169 48).all (C18.nodeOK G18) = true :=
  all_comb q04_23 p04_24 (by norm_num) (by norm_num)

theorem q04_25 : (List.range' 169 51).all (C18.nodeOK G18) = true :=
  all_comb q04_24 p04_25 (by norm_num) (by norm_num)

theorem q04_26 : (List.range' 169 53).all (C18.nodeOK G18) = true :=
  all_comb q04_25 p04_26 (by norm_num) (by norm_num)

theorem q04_27 : (List.range' 169 56).all (C18.nodeOK G18) = true :=
  all_comb q04_26 p04_27 (by norm_num) (by norm_num)

theorem q04_28 : (List.range' 169 57).all (C18.nodeOK G18) = true :=
  all_comb q04_27 p04_28 (by norm_num) (by norm_num)

theorem q04_29 : (List.range' 169 59).all (C18.nodeOK G18) = true :=
  all_comb q04_28 p04_29 (by norm_num) (by norm_num)

theorem q04_30 : (List.range' 169 62).all (C18.nodeOK G18) = true :=
  all_comb q04_29 p04_30 (by norm_num) (by norm_num)

theorem q04_31 : (List.range' 169 64).all (C18.nodeOK G18) = true :=
  all_comb q04_30 p04_31 (by norm_num) (by norm_num)

theorem q04_32 : (List.range' 169 66).all (C18.nodeOK G18) = true :=
  all_comb q04_31 p04_32 (by norm_num) (by norm_num)

theorem ok04 : (List.range' 169 66).all (C18.nodeOK G18) = true :=
  q04_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
