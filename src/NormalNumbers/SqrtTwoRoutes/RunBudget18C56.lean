/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 3115..3169. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p56_0 : (List.range' 3115 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_1 : (List.range' 3117 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_2 : (List.range' 3119 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_3 : (List.range' 3122 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_4 : (List.range' 3123 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_5 : (List.range' 3124 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_6 : (List.range' 3126 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_7 : (List.range' 3127 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_8 : (List.range' 3128 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_9 : (List.range' 3129 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_10 : (List.range' 3130 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_11 : (List.range' 3132 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_12 : (List.range' 3134 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_13 : (List.range' 3135 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_14 : (List.range' 3138 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_15 : (List.range' 3140 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_16 : (List.range' 3142 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_17 : (List.range' 3144 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_18 : (List.range' 3146 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_19 : (List.range' 3147 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_20 : (List.range' 3148 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_21 : (List.range' 3149 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_22 : (List.range' 3151 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_23 : (List.range' 3153 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_24 : (List.range' 3154 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_25 : (List.range' 3156 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_26 : (List.range' 3157 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_27 : (List.range' 3159 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_28 : (List.range' 3161 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_29 : (List.range' 3163 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_30 : (List.range' 3164 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_31 : (List.range' 3166 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p56_32 : (List.range' 3168 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q56_0 : (List.range' 3115 2).all (C18.nodeOK G18) = true :=
  p56_0

theorem q56_1 : (List.range' 3115 4).all (C18.nodeOK G18) = true :=
  all_comb q56_0 p56_1 (by norm_num) (by norm_num)

theorem q56_2 : (List.range' 3115 7).all (C18.nodeOK G18) = true :=
  all_comb q56_1 p56_2 (by norm_num) (by norm_num)

theorem q56_3 : (List.range' 3115 8).all (C18.nodeOK G18) = true :=
  all_comb q56_2 p56_3 (by norm_num) (by norm_num)

theorem q56_4 : (List.range' 3115 9).all (C18.nodeOK G18) = true :=
  all_comb q56_3 p56_4 (by norm_num) (by norm_num)

theorem q56_5 : (List.range' 3115 11).all (C18.nodeOK G18) = true :=
  all_comb q56_4 p56_5 (by norm_num) (by norm_num)

theorem q56_6 : (List.range' 3115 12).all (C18.nodeOK G18) = true :=
  all_comb q56_5 p56_6 (by norm_num) (by norm_num)

theorem q56_7 : (List.range' 3115 13).all (C18.nodeOK G18) = true :=
  all_comb q56_6 p56_7 (by norm_num) (by norm_num)

theorem q56_8 : (List.range' 3115 14).all (C18.nodeOK G18) = true :=
  all_comb q56_7 p56_8 (by norm_num) (by norm_num)

theorem q56_9 : (List.range' 3115 15).all (C18.nodeOK G18) = true :=
  all_comb q56_8 p56_9 (by norm_num) (by norm_num)

theorem q56_10 : (List.range' 3115 17).all (C18.nodeOK G18) = true :=
  all_comb q56_9 p56_10 (by norm_num) (by norm_num)

theorem q56_11 : (List.range' 3115 19).all (C18.nodeOK G18) = true :=
  all_comb q56_10 p56_11 (by norm_num) (by norm_num)

theorem q56_12 : (List.range' 3115 20).all (C18.nodeOK G18) = true :=
  all_comb q56_11 p56_12 (by norm_num) (by norm_num)

theorem q56_13 : (List.range' 3115 23).all (C18.nodeOK G18) = true :=
  all_comb q56_12 p56_13 (by norm_num) (by norm_num)

theorem q56_14 : (List.range' 3115 25).all (C18.nodeOK G18) = true :=
  all_comb q56_13 p56_14 (by norm_num) (by norm_num)

theorem q56_15 : (List.range' 3115 27).all (C18.nodeOK G18) = true :=
  all_comb q56_14 p56_15 (by norm_num) (by norm_num)

theorem q56_16 : (List.range' 3115 29).all (C18.nodeOK G18) = true :=
  all_comb q56_15 p56_16 (by norm_num) (by norm_num)

theorem q56_17 : (List.range' 3115 31).all (C18.nodeOK G18) = true :=
  all_comb q56_16 p56_17 (by norm_num) (by norm_num)

theorem q56_18 : (List.range' 3115 32).all (C18.nodeOK G18) = true :=
  all_comb q56_17 p56_18 (by norm_num) (by norm_num)

theorem q56_19 : (List.range' 3115 33).all (C18.nodeOK G18) = true :=
  all_comb q56_18 p56_19 (by norm_num) (by norm_num)

theorem q56_20 : (List.range' 3115 34).all (C18.nodeOK G18) = true :=
  all_comb q56_19 p56_20 (by norm_num) (by norm_num)

theorem q56_21 : (List.range' 3115 36).all (C18.nodeOK G18) = true :=
  all_comb q56_20 p56_21 (by norm_num) (by norm_num)

theorem q56_22 : (List.range' 3115 38).all (C18.nodeOK G18) = true :=
  all_comb q56_21 p56_22 (by norm_num) (by norm_num)

theorem q56_23 : (List.range' 3115 39).all (C18.nodeOK G18) = true :=
  all_comb q56_22 p56_23 (by norm_num) (by norm_num)

theorem q56_24 : (List.range' 3115 41).all (C18.nodeOK G18) = true :=
  all_comb q56_23 p56_24 (by norm_num) (by norm_num)

theorem q56_25 : (List.range' 3115 42).all (C18.nodeOK G18) = true :=
  all_comb q56_24 p56_25 (by norm_num) (by norm_num)

theorem q56_26 : (List.range' 3115 44).all (C18.nodeOK G18) = true :=
  all_comb q56_25 p56_26 (by norm_num) (by norm_num)

theorem q56_27 : (List.range' 3115 46).all (C18.nodeOK G18) = true :=
  all_comb q56_26 p56_27 (by norm_num) (by norm_num)

theorem q56_28 : (List.range' 3115 48).all (C18.nodeOK G18) = true :=
  all_comb q56_27 p56_28 (by norm_num) (by norm_num)

theorem q56_29 : (List.range' 3115 49).all (C18.nodeOK G18) = true :=
  all_comb q56_28 p56_29 (by norm_num) (by norm_num)

theorem q56_30 : (List.range' 3115 51).all (C18.nodeOK G18) = true :=
  all_comb q56_29 p56_30 (by norm_num) (by norm_num)

theorem q56_31 : (List.range' 3115 53).all (C18.nodeOK G18) = true :=
  all_comb q56_30 p56_31 (by norm_num) (by norm_num)

theorem q56_32 : (List.range' 3115 55).all (C18.nodeOK G18) = true :=
  all_comb q56_31 p56_32 (by norm_num) (by norm_num)

theorem ok56 : (List.range' 3115 55).all (C18.nodeOK G18) = true :=
  q56_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
