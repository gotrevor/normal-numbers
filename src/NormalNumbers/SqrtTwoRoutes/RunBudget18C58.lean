/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 3231..3293. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p58_0 : (List.range' 3231 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_1 : (List.range' 3233 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_2 : (List.range' 3236 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_3 : (List.range' 3238 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_4 : (List.range' 3239 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_5 : (List.range' 3240 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_6 : (List.range' 3241 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_7 : (List.range' 3243 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_8 : (List.range' 3245 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_9 : (List.range' 3247 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_10 : (List.range' 3249 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_11 : (List.range' 3251 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_12 : (List.range' 3252 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_13 : (List.range' 3253 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_14 : (List.range' 3255 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_15 : (List.range' 3258 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_16 : (List.range' 3260 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_17 : (List.range' 3262 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_18 : (List.range' 3264 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_19 : (List.range' 3266 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_20 : (List.range' 3268 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_21 : (List.range' 3269 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_22 : (List.range' 3271 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_23 : (List.range' 3274 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_24 : (List.range' 3276 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_25 : (List.range' 3278 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_26 : (List.range' 3280 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_27 : (List.range' 3283 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_28 : (List.range' 3284 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_29 : (List.range' 3285 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_30 : (List.range' 3286 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_31 : (List.range' 3288 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_32 : (List.range' 3290 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p58_33 : (List.range' 3292 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q58_0 : (List.range' 3231 2).all (C18.nodeOK G18) = true :=
  p58_0

theorem q58_1 : (List.range' 3231 5).all (C18.nodeOK G18) = true :=
  all_comb q58_0 p58_1 (by norm_num) (by norm_num)

theorem q58_2 : (List.range' 3231 7).all (C18.nodeOK G18) = true :=
  all_comb q58_1 p58_2 (by norm_num) (by norm_num)

theorem q58_3 : (List.range' 3231 8).all (C18.nodeOK G18) = true :=
  all_comb q58_2 p58_3 (by norm_num) (by norm_num)

theorem q58_4 : (List.range' 3231 9).all (C18.nodeOK G18) = true :=
  all_comb q58_3 p58_4 (by norm_num) (by norm_num)

theorem q58_5 : (List.range' 3231 10).all (C18.nodeOK G18) = true :=
  all_comb q58_4 p58_5 (by norm_num) (by norm_num)

theorem q58_6 : (List.range' 3231 12).all (C18.nodeOK G18) = true :=
  all_comb q58_5 p58_6 (by norm_num) (by norm_num)

theorem q58_7 : (List.range' 3231 14).all (C18.nodeOK G18) = true :=
  all_comb q58_6 p58_7 (by norm_num) (by norm_num)

theorem q58_8 : (List.range' 3231 16).all (C18.nodeOK G18) = true :=
  all_comb q58_7 p58_8 (by norm_num) (by norm_num)

theorem q58_9 : (List.range' 3231 18).all (C18.nodeOK G18) = true :=
  all_comb q58_8 p58_9 (by norm_num) (by norm_num)

theorem q58_10 : (List.range' 3231 20).all (C18.nodeOK G18) = true :=
  all_comb q58_9 p58_10 (by norm_num) (by norm_num)

theorem q58_11 : (List.range' 3231 21).all (C18.nodeOK G18) = true :=
  all_comb q58_10 p58_11 (by norm_num) (by norm_num)

theorem q58_12 : (List.range' 3231 22).all (C18.nodeOK G18) = true :=
  all_comb q58_11 p58_12 (by norm_num) (by norm_num)

theorem q58_13 : (List.range' 3231 24).all (C18.nodeOK G18) = true :=
  all_comb q58_12 p58_13 (by norm_num) (by norm_num)

theorem q58_14 : (List.range' 3231 27).all (C18.nodeOK G18) = true :=
  all_comb q58_13 p58_14 (by norm_num) (by norm_num)

theorem q58_15 : (List.range' 3231 29).all (C18.nodeOK G18) = true :=
  all_comb q58_14 p58_15 (by norm_num) (by norm_num)

theorem q58_16 : (List.range' 3231 31).all (C18.nodeOK G18) = true :=
  all_comb q58_15 p58_16 (by norm_num) (by norm_num)

theorem q58_17 : (List.range' 3231 33).all (C18.nodeOK G18) = true :=
  all_comb q58_16 p58_17 (by norm_num) (by norm_num)

theorem q58_18 : (List.range' 3231 35).all (C18.nodeOK G18) = true :=
  all_comb q58_17 p58_18 (by norm_num) (by norm_num)

theorem q58_19 : (List.range' 3231 37).all (C18.nodeOK G18) = true :=
  all_comb q58_18 p58_19 (by norm_num) (by norm_num)

theorem q58_20 : (List.range' 3231 38).all (C18.nodeOK G18) = true :=
  all_comb q58_19 p58_20 (by norm_num) (by norm_num)

theorem q58_21 : (List.range' 3231 40).all (C18.nodeOK G18) = true :=
  all_comb q58_20 p58_21 (by norm_num) (by norm_num)

theorem q58_22 : (List.range' 3231 43).all (C18.nodeOK G18) = true :=
  all_comb q58_21 p58_22 (by norm_num) (by norm_num)

theorem q58_23 : (List.range' 3231 45).all (C18.nodeOK G18) = true :=
  all_comb q58_22 p58_23 (by norm_num) (by norm_num)

theorem q58_24 : (List.range' 3231 47).all (C18.nodeOK G18) = true :=
  all_comb q58_23 p58_24 (by norm_num) (by norm_num)

theorem q58_25 : (List.range' 3231 49).all (C18.nodeOK G18) = true :=
  all_comb q58_24 p58_25 (by norm_num) (by norm_num)

theorem q58_26 : (List.range' 3231 52).all (C18.nodeOK G18) = true :=
  all_comb q58_25 p58_26 (by norm_num) (by norm_num)

theorem q58_27 : (List.range' 3231 53).all (C18.nodeOK G18) = true :=
  all_comb q58_26 p58_27 (by norm_num) (by norm_num)

theorem q58_28 : (List.range' 3231 54).all (C18.nodeOK G18) = true :=
  all_comb q58_27 p58_28 (by norm_num) (by norm_num)

theorem q58_29 : (List.range' 3231 55).all (C18.nodeOK G18) = true :=
  all_comb q58_28 p58_29 (by norm_num) (by norm_num)

theorem q58_30 : (List.range' 3231 57).all (C18.nodeOK G18) = true :=
  all_comb q58_29 p58_30 (by norm_num) (by norm_num)

theorem q58_31 : (List.range' 3231 59).all (C18.nodeOK G18) = true :=
  all_comb q58_30 p58_31 (by norm_num) (by norm_num)

theorem q58_32 : (List.range' 3231 61).all (C18.nodeOK G18) = true :=
  all_comb q58_31 p58_32 (by norm_num) (by norm_num)

theorem q58_33 : (List.range' 3231 63).all (C18.nodeOK G18) = true :=
  all_comb q58_32 p58_33 (by norm_num) (by norm_num)

theorem ok58 : (List.range' 3231 63).all (C18.nodeOK G18) = true :=
  q58_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
