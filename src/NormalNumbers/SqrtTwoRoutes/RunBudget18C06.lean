/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 275..324. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p06_0 : (List.range' 275 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_1 : (List.range' 277 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_2 : (List.range' 279 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_3 : (List.range' 280 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_4 : (List.range' 281 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_5 : (List.range' 282 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_6 : (List.range' 284 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_7 : (List.range' 286 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_8 : (List.range' 288 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_9 : (List.range' 289 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_10 : (List.range' 290 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_11 : (List.range' 291 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_12 : (List.range' 293 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_13 : (List.range' 295 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_14 : (List.range' 296 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_15 : (List.range' 297 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_16 : (List.range' 299 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_17 : (List.range' 301 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_18 : (List.range' 303 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_19 : (List.range' 304 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_20 : (List.range' 305 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_21 : (List.range' 307 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_22 : (List.range' 308 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_23 : (List.range' 309 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_24 : (List.range' 311 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_25 : (List.range' 312 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_26 : (List.range' 314 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_27 : (List.range' 316 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_28 : (List.range' 318 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_29 : (List.range' 320 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_30 : (List.range' 322 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_31 : (List.range' 323 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q06_0 : (List.range' 275 2).all (C18.nodeOK G18) = true :=
  p06_0

theorem q06_1 : (List.range' 275 4).all (C18.nodeOK G18) = true :=
  all_comb q06_0 p06_1 (by norm_num) (by norm_num)

theorem q06_2 : (List.range' 275 5).all (C18.nodeOK G18) = true :=
  all_comb q06_1 p06_2 (by norm_num) (by norm_num)

theorem q06_3 : (List.range' 275 6).all (C18.nodeOK G18) = true :=
  all_comb q06_2 p06_3 (by norm_num) (by norm_num)

theorem q06_4 : (List.range' 275 7).all (C18.nodeOK G18) = true :=
  all_comb q06_3 p06_4 (by norm_num) (by norm_num)

theorem q06_5 : (List.range' 275 9).all (C18.nodeOK G18) = true :=
  all_comb q06_4 p06_5 (by norm_num) (by norm_num)

theorem q06_6 : (List.range' 275 11).all (C18.nodeOK G18) = true :=
  all_comb q06_5 p06_6 (by norm_num) (by norm_num)

theorem q06_7 : (List.range' 275 13).all (C18.nodeOK G18) = true :=
  all_comb q06_6 p06_7 (by norm_num) (by norm_num)

theorem q06_8 : (List.range' 275 14).all (C18.nodeOK G18) = true :=
  all_comb q06_7 p06_8 (by norm_num) (by norm_num)

theorem q06_9 : (List.range' 275 15).all (C18.nodeOK G18) = true :=
  all_comb q06_8 p06_9 (by norm_num) (by norm_num)

theorem q06_10 : (List.range' 275 16).all (C18.nodeOK G18) = true :=
  all_comb q06_9 p06_10 (by norm_num) (by norm_num)

theorem q06_11 : (List.range' 275 18).all (C18.nodeOK G18) = true :=
  all_comb q06_10 p06_11 (by norm_num) (by norm_num)

theorem q06_12 : (List.range' 275 20).all (C18.nodeOK G18) = true :=
  all_comb q06_11 p06_12 (by norm_num) (by norm_num)

theorem q06_13 : (List.range' 275 21).all (C18.nodeOK G18) = true :=
  all_comb q06_12 p06_13 (by norm_num) (by norm_num)

theorem q06_14 : (List.range' 275 22).all (C18.nodeOK G18) = true :=
  all_comb q06_13 p06_14 (by norm_num) (by norm_num)

theorem q06_15 : (List.range' 275 24).all (C18.nodeOK G18) = true :=
  all_comb q06_14 p06_15 (by norm_num) (by norm_num)

theorem q06_16 : (List.range' 275 26).all (C18.nodeOK G18) = true :=
  all_comb q06_15 p06_16 (by norm_num) (by norm_num)

theorem q06_17 : (List.range' 275 28).all (C18.nodeOK G18) = true :=
  all_comb q06_16 p06_17 (by norm_num) (by norm_num)

theorem q06_18 : (List.range' 275 29).all (C18.nodeOK G18) = true :=
  all_comb q06_17 p06_18 (by norm_num) (by norm_num)

theorem q06_19 : (List.range' 275 30).all (C18.nodeOK G18) = true :=
  all_comb q06_18 p06_19 (by norm_num) (by norm_num)

theorem q06_20 : (List.range' 275 32).all (C18.nodeOK G18) = true :=
  all_comb q06_19 p06_20 (by norm_num) (by norm_num)

theorem q06_21 : (List.range' 275 33).all (C18.nodeOK G18) = true :=
  all_comb q06_20 p06_21 (by norm_num) (by norm_num)

theorem q06_22 : (List.range' 275 34).all (C18.nodeOK G18) = true :=
  all_comb q06_21 p06_22 (by norm_num) (by norm_num)

theorem q06_23 : (List.range' 275 36).all (C18.nodeOK G18) = true :=
  all_comb q06_22 p06_23 (by norm_num) (by norm_num)

theorem q06_24 : (List.range' 275 37).all (C18.nodeOK G18) = true :=
  all_comb q06_23 p06_24 (by norm_num) (by norm_num)

theorem q06_25 : (List.range' 275 39).all (C18.nodeOK G18) = true :=
  all_comb q06_24 p06_25 (by norm_num) (by norm_num)

theorem q06_26 : (List.range' 275 41).all (C18.nodeOK G18) = true :=
  all_comb q06_25 p06_26 (by norm_num) (by norm_num)

theorem q06_27 : (List.range' 275 43).all (C18.nodeOK G18) = true :=
  all_comb q06_26 p06_27 (by norm_num) (by norm_num)

theorem q06_28 : (List.range' 275 45).all (C18.nodeOK G18) = true :=
  all_comb q06_27 p06_28 (by norm_num) (by norm_num)

theorem q06_29 : (List.range' 275 47).all (C18.nodeOK G18) = true :=
  all_comb q06_28 p06_29 (by norm_num) (by norm_num)

theorem q06_30 : (List.range' 275 48).all (C18.nodeOK G18) = true :=
  all_comb q06_29 p06_30 (by norm_num) (by norm_num)

theorem q06_31 : (List.range' 275 50).all (C18.nodeOK G18) = true :=
  all_comb q06_30 p06_31 (by norm_num) (by norm_num)

theorem ok06 : (List.range' 275 50).all (C18.nodeOK G18) = true :=
  q06_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
