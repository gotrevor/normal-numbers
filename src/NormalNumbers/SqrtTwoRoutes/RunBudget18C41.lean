/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2286..2346. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p41_0 : (List.range' 2286 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_1 : (List.range' 2287 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_2 : (List.range' 2289 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_3 : (List.range' 2291 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_4 : (List.range' 2293 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_5 : (List.range' 2295 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_6 : (List.range' 2296 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_7 : (List.range' 2298 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_8 : (List.range' 2300 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_9 : (List.range' 2302 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_10 : (List.range' 2303 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_11 : (List.range' 2304 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_12 : (List.range' 2306 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_13 : (List.range' 2309 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_14 : (List.range' 2311 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_15 : (List.range' 2312 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_16 : (List.range' 2314 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_17 : (List.range' 2317 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_18 : (List.range' 2319 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_19 : (List.range' 2320 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_20 : (List.range' 2321 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_21 : (List.range' 2322 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_22 : (List.range' 2324 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_23 : (List.range' 2326 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_24 : (List.range' 2328 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_25 : (List.range' 2329 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_26 : (List.range' 2332 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_27 : (List.range' 2334 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_28 : (List.range' 2335 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_29 : (List.range' 2337 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_30 : (List.range' 2340 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_31 : (List.range' 2342 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_32 : (List.range' 2343 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_33 : (List.range' 2345 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p41_34 : (List.range' 2346 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q41_0 : (List.range' 2286 1).all (C18.nodeOK G18) = true :=
  p41_0

theorem q41_1 : (List.range' 2286 3).all (C18.nodeOK G18) = true :=
  all_comb q41_0 p41_1 (by norm_num) (by norm_num)

theorem q41_2 : (List.range' 2286 5).all (C18.nodeOK G18) = true :=
  all_comb q41_1 p41_2 (by norm_num) (by norm_num)

theorem q41_3 : (List.range' 2286 7).all (C18.nodeOK G18) = true :=
  all_comb q41_2 p41_3 (by norm_num) (by norm_num)

theorem q41_4 : (List.range' 2286 9).all (C18.nodeOK G18) = true :=
  all_comb q41_3 p41_4 (by norm_num) (by norm_num)

theorem q41_5 : (List.range' 2286 10).all (C18.nodeOK G18) = true :=
  all_comb q41_4 p41_5 (by norm_num) (by norm_num)

theorem q41_6 : (List.range' 2286 12).all (C18.nodeOK G18) = true :=
  all_comb q41_5 p41_6 (by norm_num) (by norm_num)

theorem q41_7 : (List.range' 2286 14).all (C18.nodeOK G18) = true :=
  all_comb q41_6 p41_7 (by norm_num) (by norm_num)

theorem q41_8 : (List.range' 2286 16).all (C18.nodeOK G18) = true :=
  all_comb q41_7 p41_8 (by norm_num) (by norm_num)

theorem q41_9 : (List.range' 2286 17).all (C18.nodeOK G18) = true :=
  all_comb q41_8 p41_9 (by norm_num) (by norm_num)

theorem q41_10 : (List.range' 2286 18).all (C18.nodeOK G18) = true :=
  all_comb q41_9 p41_10 (by norm_num) (by norm_num)

theorem q41_11 : (List.range' 2286 20).all (C18.nodeOK G18) = true :=
  all_comb q41_10 p41_11 (by norm_num) (by norm_num)

theorem q41_12 : (List.range' 2286 23).all (C18.nodeOK G18) = true :=
  all_comb q41_11 p41_12 (by norm_num) (by norm_num)

theorem q41_13 : (List.range' 2286 25).all (C18.nodeOK G18) = true :=
  all_comb q41_12 p41_13 (by norm_num) (by norm_num)

theorem q41_14 : (List.range' 2286 26).all (C18.nodeOK G18) = true :=
  all_comb q41_13 p41_14 (by norm_num) (by norm_num)

theorem q41_15 : (List.range' 2286 28).all (C18.nodeOK G18) = true :=
  all_comb q41_14 p41_15 (by norm_num) (by norm_num)

theorem q41_16 : (List.range' 2286 31).all (C18.nodeOK G18) = true :=
  all_comb q41_15 p41_16 (by norm_num) (by norm_num)

theorem q41_17 : (List.range' 2286 33).all (C18.nodeOK G18) = true :=
  all_comb q41_16 p41_17 (by norm_num) (by norm_num)

theorem q41_18 : (List.range' 2286 34).all (C18.nodeOK G18) = true :=
  all_comb q41_17 p41_18 (by norm_num) (by norm_num)

theorem q41_19 : (List.range' 2286 35).all (C18.nodeOK G18) = true :=
  all_comb q41_18 p41_19 (by norm_num) (by norm_num)

theorem q41_20 : (List.range' 2286 36).all (C18.nodeOK G18) = true :=
  all_comb q41_19 p41_20 (by norm_num) (by norm_num)

theorem q41_21 : (List.range' 2286 38).all (C18.nodeOK G18) = true :=
  all_comb q41_20 p41_21 (by norm_num) (by norm_num)

theorem q41_22 : (List.range' 2286 40).all (C18.nodeOK G18) = true :=
  all_comb q41_21 p41_22 (by norm_num) (by norm_num)

theorem q41_23 : (List.range' 2286 42).all (C18.nodeOK G18) = true :=
  all_comb q41_22 p41_23 (by norm_num) (by norm_num)

theorem q41_24 : (List.range' 2286 43).all (C18.nodeOK G18) = true :=
  all_comb q41_23 p41_24 (by norm_num) (by norm_num)

theorem q41_25 : (List.range' 2286 46).all (C18.nodeOK G18) = true :=
  all_comb q41_24 p41_25 (by norm_num) (by norm_num)

theorem q41_26 : (List.range' 2286 48).all (C18.nodeOK G18) = true :=
  all_comb q41_25 p41_26 (by norm_num) (by norm_num)

theorem q41_27 : (List.range' 2286 49).all (C18.nodeOK G18) = true :=
  all_comb q41_26 p41_27 (by norm_num) (by norm_num)

theorem q41_28 : (List.range' 2286 51).all (C18.nodeOK G18) = true :=
  all_comb q41_27 p41_28 (by norm_num) (by norm_num)

theorem q41_29 : (List.range' 2286 54).all (C18.nodeOK G18) = true :=
  all_comb q41_28 p41_29 (by norm_num) (by norm_num)

theorem q41_30 : (List.range' 2286 56).all (C18.nodeOK G18) = true :=
  all_comb q41_29 p41_30 (by norm_num) (by norm_num)

theorem q41_31 : (List.range' 2286 57).all (C18.nodeOK G18) = true :=
  all_comb q41_30 p41_31 (by norm_num) (by norm_num)

theorem q41_32 : (List.range' 2286 59).all (C18.nodeOK G18) = true :=
  all_comb q41_31 p41_32 (by norm_num) (by norm_num)

theorem q41_33 : (List.range' 2286 60).all (C18.nodeOK G18) = true :=
  all_comb q41_32 p41_33 (by norm_num) (by norm_num)

theorem q41_34 : (List.range' 2286 61).all (C18.nodeOK G18) = true :=
  all_comb q41_33 p41_34 (by norm_num) (by norm_num)

theorem ok41 : (List.range' 2286 61).all (C18.nodeOK G18) = true :=
  q41_34

end NormalNumbers.SqrtTwoRoutes.RunBudget18
