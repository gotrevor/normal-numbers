/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 3170..3230. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p57_0 : (List.range' 3170 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_1 : (List.range' 3172 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_2 : (List.range' 3173 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_3 : (List.range' 3175 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_4 : (List.range' 3178 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_5 : (List.range' 3181 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_6 : (List.range' 3183 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_7 : (List.range' 3185 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_8 : (List.range' 3186 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_9 : (List.range' 3188 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_10 : (List.range' 3190 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_11 : (List.range' 3192 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_12 : (List.range' 3193 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_13 : (List.range' 3195 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_14 : (List.range' 3197 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_15 : (List.range' 3198 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_16 : (List.range' 3200 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_17 : (List.range' 3202 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_18 : (List.range' 3204 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_19 : (List.range' 3206 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_20 : (List.range' 3208 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_21 : (List.range' 3210 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_22 : (List.range' 3212 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_23 : (List.range' 3214 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_24 : (List.range' 3215 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_25 : (List.range' 3217 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_26 : (List.range' 3219 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_27 : (List.range' 3220 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_28 : (List.range' 3222 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_29 : (List.range' 3224 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_30 : (List.range' 3227 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p57_31 : (List.range' 3229 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q57_0 : (List.range' 3170 2).all (C18.nodeOK G18) = true :=
  p57_0

theorem q57_1 : (List.range' 3170 3).all (C18.nodeOK G18) = true :=
  all_comb q57_0 p57_1 (by norm_num) (by norm_num)

theorem q57_2 : (List.range' 3170 5).all (C18.nodeOK G18) = true :=
  all_comb q57_1 p57_2 (by norm_num) (by norm_num)

theorem q57_3 : (List.range' 3170 8).all (C18.nodeOK G18) = true :=
  all_comb q57_2 p57_3 (by norm_num) (by norm_num)

theorem q57_4 : (List.range' 3170 11).all (C18.nodeOK G18) = true :=
  all_comb q57_3 p57_4 (by norm_num) (by norm_num)

theorem q57_5 : (List.range' 3170 13).all (C18.nodeOK G18) = true :=
  all_comb q57_4 p57_5 (by norm_num) (by norm_num)

theorem q57_6 : (List.range' 3170 15).all (C18.nodeOK G18) = true :=
  all_comb q57_5 p57_6 (by norm_num) (by norm_num)

theorem q57_7 : (List.range' 3170 16).all (C18.nodeOK G18) = true :=
  all_comb q57_6 p57_7 (by norm_num) (by norm_num)

theorem q57_8 : (List.range' 3170 18).all (C18.nodeOK G18) = true :=
  all_comb q57_7 p57_8 (by norm_num) (by norm_num)

theorem q57_9 : (List.range' 3170 20).all (C18.nodeOK G18) = true :=
  all_comb q57_8 p57_9 (by norm_num) (by norm_num)

theorem q57_10 : (List.range' 3170 22).all (C18.nodeOK G18) = true :=
  all_comb q57_9 p57_10 (by norm_num) (by norm_num)

theorem q57_11 : (List.range' 3170 23).all (C18.nodeOK G18) = true :=
  all_comb q57_10 p57_11 (by norm_num) (by norm_num)

theorem q57_12 : (List.range' 3170 25).all (C18.nodeOK G18) = true :=
  all_comb q57_11 p57_12 (by norm_num) (by norm_num)

theorem q57_13 : (List.range' 3170 27).all (C18.nodeOK G18) = true :=
  all_comb q57_12 p57_13 (by norm_num) (by norm_num)

theorem q57_14 : (List.range' 3170 28).all (C18.nodeOK G18) = true :=
  all_comb q57_13 p57_14 (by norm_num) (by norm_num)

theorem q57_15 : (List.range' 3170 30).all (C18.nodeOK G18) = true :=
  all_comb q57_14 p57_15 (by norm_num) (by norm_num)

theorem q57_16 : (List.range' 3170 32).all (C18.nodeOK G18) = true :=
  all_comb q57_15 p57_16 (by norm_num) (by norm_num)

theorem q57_17 : (List.range' 3170 34).all (C18.nodeOK G18) = true :=
  all_comb q57_16 p57_17 (by norm_num) (by norm_num)

theorem q57_18 : (List.range' 3170 36).all (C18.nodeOK G18) = true :=
  all_comb q57_17 p57_18 (by norm_num) (by norm_num)

theorem q57_19 : (List.range' 3170 38).all (C18.nodeOK G18) = true :=
  all_comb q57_18 p57_19 (by norm_num) (by norm_num)

theorem q57_20 : (List.range' 3170 40).all (C18.nodeOK G18) = true :=
  all_comb q57_19 p57_20 (by norm_num) (by norm_num)

theorem q57_21 : (List.range' 3170 42).all (C18.nodeOK G18) = true :=
  all_comb q57_20 p57_21 (by norm_num) (by norm_num)

theorem q57_22 : (List.range' 3170 44).all (C18.nodeOK G18) = true :=
  all_comb q57_21 p57_22 (by norm_num) (by norm_num)

theorem q57_23 : (List.range' 3170 45).all (C18.nodeOK G18) = true :=
  all_comb q57_22 p57_23 (by norm_num) (by norm_num)

theorem q57_24 : (List.range' 3170 47).all (C18.nodeOK G18) = true :=
  all_comb q57_23 p57_24 (by norm_num) (by norm_num)

theorem q57_25 : (List.range' 3170 49).all (C18.nodeOK G18) = true :=
  all_comb q57_24 p57_25 (by norm_num) (by norm_num)

theorem q57_26 : (List.range' 3170 50).all (C18.nodeOK G18) = true :=
  all_comb q57_25 p57_26 (by norm_num) (by norm_num)

theorem q57_27 : (List.range' 3170 52).all (C18.nodeOK G18) = true :=
  all_comb q57_26 p57_27 (by norm_num) (by norm_num)

theorem q57_28 : (List.range' 3170 54).all (C18.nodeOK G18) = true :=
  all_comb q57_27 p57_28 (by norm_num) (by norm_num)

theorem q57_29 : (List.range' 3170 57).all (C18.nodeOK G18) = true :=
  all_comb q57_28 p57_29 (by norm_num) (by norm_num)

theorem q57_30 : (List.range' 3170 59).all (C18.nodeOK G18) = true :=
  all_comb q57_29 p57_30 (by norm_num) (by norm_num)

theorem q57_31 : (List.range' 3170 61).all (C18.nodeOK G18) = true :=
  all_comb q57_30 p57_31 (by norm_num) (by norm_num)

theorem ok57 : (List.range' 3170 61).all (C18.nodeOK G18) = true :=
  q57_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
