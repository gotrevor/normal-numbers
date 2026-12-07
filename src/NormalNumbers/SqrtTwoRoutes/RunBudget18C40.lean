/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2219..2285. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p40_0 : (List.range' 2219 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_1 : (List.range' 2221 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_2 : (List.range' 2224 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_3 : (List.range' 2227 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_4 : (List.range' 2230 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_5 : (List.range' 2233 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_6 : (List.range' 2235 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_7 : (List.range' 2238 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_8 : (List.range' 2239 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_9 : (List.range' 2240 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_10 : (List.range' 2241 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_11 : (List.range' 2243 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_12 : (List.range' 2246 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_13 : (List.range' 2248 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_14 : (List.range' 2250 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_15 : (List.range' 2252 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_16 : (List.range' 2254 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_17 : (List.range' 2257 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_18 : (List.range' 2259 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_19 : (List.range' 2262 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_20 : (List.range' 2264 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_21 : (List.range' 2265 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_22 : (List.range' 2267 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_23 : (List.range' 2269 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_24 : (List.range' 2272 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_25 : (List.range' 2274 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_26 : (List.range' 2277 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_27 : (List.range' 2278 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_28 : (List.range' 2280 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_29 : (List.range' 2282 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_30 : (List.range' 2284 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p40_31 : (List.range' 2285 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q40_0 : (List.range' 2219 2).all (C18.nodeOK G18) = true :=
  p40_0

theorem q40_1 : (List.range' 2219 5).all (C18.nodeOK G18) = true :=
  all_comb q40_0 p40_1 (by norm_num) (by norm_num)

theorem q40_2 : (List.range' 2219 8).all (C18.nodeOK G18) = true :=
  all_comb q40_1 p40_2 (by norm_num) (by norm_num)

theorem q40_3 : (List.range' 2219 11).all (C18.nodeOK G18) = true :=
  all_comb q40_2 p40_3 (by norm_num) (by norm_num)

theorem q40_4 : (List.range' 2219 14).all (C18.nodeOK G18) = true :=
  all_comb q40_3 p40_4 (by norm_num) (by norm_num)

theorem q40_5 : (List.range' 2219 16).all (C18.nodeOK G18) = true :=
  all_comb q40_4 p40_5 (by norm_num) (by norm_num)

theorem q40_6 : (List.range' 2219 19).all (C18.nodeOK G18) = true :=
  all_comb q40_5 p40_6 (by norm_num) (by norm_num)

theorem q40_7 : (List.range' 2219 20).all (C18.nodeOK G18) = true :=
  all_comb q40_6 p40_7 (by norm_num) (by norm_num)

theorem q40_8 : (List.range' 2219 21).all (C18.nodeOK G18) = true :=
  all_comb q40_7 p40_8 (by norm_num) (by norm_num)

theorem q40_9 : (List.range' 2219 22).all (C18.nodeOK G18) = true :=
  all_comb q40_8 p40_9 (by norm_num) (by norm_num)

theorem q40_10 : (List.range' 2219 24).all (C18.nodeOK G18) = true :=
  all_comb q40_9 p40_10 (by norm_num) (by norm_num)

theorem q40_11 : (List.range' 2219 27).all (C18.nodeOK G18) = true :=
  all_comb q40_10 p40_11 (by norm_num) (by norm_num)

theorem q40_12 : (List.range' 2219 29).all (C18.nodeOK G18) = true :=
  all_comb q40_11 p40_12 (by norm_num) (by norm_num)

theorem q40_13 : (List.range' 2219 31).all (C18.nodeOK G18) = true :=
  all_comb q40_12 p40_13 (by norm_num) (by norm_num)

theorem q40_14 : (List.range' 2219 33).all (C18.nodeOK G18) = true :=
  all_comb q40_13 p40_14 (by norm_num) (by norm_num)

theorem q40_15 : (List.range' 2219 35).all (C18.nodeOK G18) = true :=
  all_comb q40_14 p40_15 (by norm_num) (by norm_num)

theorem q40_16 : (List.range' 2219 38).all (C18.nodeOK G18) = true :=
  all_comb q40_15 p40_16 (by norm_num) (by norm_num)

theorem q40_17 : (List.range' 2219 40).all (C18.nodeOK G18) = true :=
  all_comb q40_16 p40_17 (by norm_num) (by norm_num)

theorem q40_18 : (List.range' 2219 43).all (C18.nodeOK G18) = true :=
  all_comb q40_17 p40_18 (by norm_num) (by norm_num)

theorem q40_19 : (List.range' 2219 45).all (C18.nodeOK G18) = true :=
  all_comb q40_18 p40_19 (by norm_num) (by norm_num)

theorem q40_20 : (List.range' 2219 46).all (C18.nodeOK G18) = true :=
  all_comb q40_19 p40_20 (by norm_num) (by norm_num)

theorem q40_21 : (List.range' 2219 48).all (C18.nodeOK G18) = true :=
  all_comb q40_20 p40_21 (by norm_num) (by norm_num)

theorem q40_22 : (List.range' 2219 50).all (C18.nodeOK G18) = true :=
  all_comb q40_21 p40_22 (by norm_num) (by norm_num)

theorem q40_23 : (List.range' 2219 53).all (C18.nodeOK G18) = true :=
  all_comb q40_22 p40_23 (by norm_num) (by norm_num)

theorem q40_24 : (List.range' 2219 55).all (C18.nodeOK G18) = true :=
  all_comb q40_23 p40_24 (by norm_num) (by norm_num)

theorem q40_25 : (List.range' 2219 58).all (C18.nodeOK G18) = true :=
  all_comb q40_24 p40_25 (by norm_num) (by norm_num)

theorem q40_26 : (List.range' 2219 59).all (C18.nodeOK G18) = true :=
  all_comb q40_25 p40_26 (by norm_num) (by norm_num)

theorem q40_27 : (List.range' 2219 61).all (C18.nodeOK G18) = true :=
  all_comb q40_26 p40_27 (by norm_num) (by norm_num)

theorem q40_28 : (List.range' 2219 63).all (C18.nodeOK G18) = true :=
  all_comb q40_27 p40_28 (by norm_num) (by norm_num)

theorem q40_29 : (List.range' 2219 65).all (C18.nodeOK G18) = true :=
  all_comb q40_28 p40_29 (by norm_num) (by norm_num)

theorem q40_30 : (List.range' 2219 66).all (C18.nodeOK G18) = true :=
  all_comb q40_29 p40_30 (by norm_num) (by norm_num)

theorem q40_31 : (List.range' 2219 67).all (C18.nodeOK G18) = true :=
  all_comb q40_30 p40_31 (by norm_num) (by norm_num)

theorem ok40 : (List.range' 2219 67).all (C18.nodeOK G18) = true :=
  q40_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
