/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 0..416. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p00_0 : (List.range' 0 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_1 : (List.range' 1 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_2 : (List.range' 2 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_3 : (List.range' 3 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_4 : (List.range' 4 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_5 : (List.range' 6 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_6 : (List.range' 21 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_7 : (List.range' 41 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_8 : (List.range' 63 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_9 : (List.range' 78 27).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_10 : (List.range' 105 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_11 : (List.range' 124 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_12 : (List.range' 134 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_13 : (List.range' 148 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_14 : (List.range' 160 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_15 : (List.range' 176 4).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_16 : (List.range' 180 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_17 : (List.range' 197 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_18 : (List.range' 219 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_19 : (List.range' 235 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_20 : (List.range' 247 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_21 : (List.range' 266 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_22 : (List.range' 276 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_23 : (List.range' 292 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_24 : (List.range' 309 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_25 : (List.range' 331 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_26 : (List.range' 341 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_27 : (List.range' 351 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_28 : (List.range' 361 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_29 : (List.range' 374 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_30 : (List.range' 391 6).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_31 : (List.range' 397 5).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_32 : (List.range' 402 15).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q00_0 : (List.range' 0 1).all (C14.nodeOK G14) = true :=
  p00_0

theorem q00_1 : (List.range' 0 2).all (C14.nodeOK G14) = true :=
  all_comb q00_0 p00_1 (by norm_num) (by norm_num)

theorem q00_2 : (List.range' 0 3).all (C14.nodeOK G14) = true :=
  all_comb q00_1 p00_2 (by norm_num) (by norm_num)

theorem q00_3 : (List.range' 0 4).all (C14.nodeOK G14) = true :=
  all_comb q00_2 p00_3 (by norm_num) (by norm_num)

theorem q00_4 : (List.range' 0 6).all (C14.nodeOK G14) = true :=
  all_comb q00_3 p00_4 (by norm_num) (by norm_num)

theorem q00_5 : (List.range' 0 21).all (C14.nodeOK G14) = true :=
  all_comb q00_4 p00_5 (by norm_num) (by norm_num)

theorem q00_6 : (List.range' 0 41).all (C14.nodeOK G14) = true :=
  all_comb q00_5 p00_6 (by norm_num) (by norm_num)

theorem q00_7 : (List.range' 0 63).all (C14.nodeOK G14) = true :=
  all_comb q00_6 p00_7 (by norm_num) (by norm_num)

theorem q00_8 : (List.range' 0 78).all (C14.nodeOK G14) = true :=
  all_comb q00_7 p00_8 (by norm_num) (by norm_num)

theorem q00_9 : (List.range' 0 105).all (C14.nodeOK G14) = true :=
  all_comb q00_8 p00_9 (by norm_num) (by norm_num)

theorem q00_10 : (List.range' 0 124).all (C14.nodeOK G14) = true :=
  all_comb q00_9 p00_10 (by norm_num) (by norm_num)

theorem q00_11 : (List.range' 0 134).all (C14.nodeOK G14) = true :=
  all_comb q00_10 p00_11 (by norm_num) (by norm_num)

theorem q00_12 : (List.range' 0 148).all (C14.nodeOK G14) = true :=
  all_comb q00_11 p00_12 (by norm_num) (by norm_num)

theorem q00_13 : (List.range' 0 160).all (C14.nodeOK G14) = true :=
  all_comb q00_12 p00_13 (by norm_num) (by norm_num)

theorem q00_14 : (List.range' 0 176).all (C14.nodeOK G14) = true :=
  all_comb q00_13 p00_14 (by norm_num) (by norm_num)

theorem q00_15 : (List.range' 0 180).all (C14.nodeOK G14) = true :=
  all_comb q00_14 p00_15 (by norm_num) (by norm_num)

theorem q00_16 : (List.range' 0 197).all (C14.nodeOK G14) = true :=
  all_comb q00_15 p00_16 (by norm_num) (by norm_num)

theorem q00_17 : (List.range' 0 219).all (C14.nodeOK G14) = true :=
  all_comb q00_16 p00_17 (by norm_num) (by norm_num)

theorem q00_18 : (List.range' 0 235).all (C14.nodeOK G14) = true :=
  all_comb q00_17 p00_18 (by norm_num) (by norm_num)

theorem q00_19 : (List.range' 0 247).all (C14.nodeOK G14) = true :=
  all_comb q00_18 p00_19 (by norm_num) (by norm_num)

theorem q00_20 : (List.range' 0 266).all (C14.nodeOK G14) = true :=
  all_comb q00_19 p00_20 (by norm_num) (by norm_num)

theorem q00_21 : (List.range' 0 276).all (C14.nodeOK G14) = true :=
  all_comb q00_20 p00_21 (by norm_num) (by norm_num)

theorem q00_22 : (List.range' 0 292).all (C14.nodeOK G14) = true :=
  all_comb q00_21 p00_22 (by norm_num) (by norm_num)

theorem q00_23 : (List.range' 0 309).all (C14.nodeOK G14) = true :=
  all_comb q00_22 p00_23 (by norm_num) (by norm_num)

theorem q00_24 : (List.range' 0 331).all (C14.nodeOK G14) = true :=
  all_comb q00_23 p00_24 (by norm_num) (by norm_num)

theorem q00_25 : (List.range' 0 341).all (C14.nodeOK G14) = true :=
  all_comb q00_24 p00_25 (by norm_num) (by norm_num)

theorem q00_26 : (List.range' 0 351).all (C14.nodeOK G14) = true :=
  all_comb q00_25 p00_26 (by norm_num) (by norm_num)

theorem q00_27 : (List.range' 0 361).all (C14.nodeOK G14) = true :=
  all_comb q00_26 p00_27 (by norm_num) (by norm_num)

theorem q00_28 : (List.range' 0 374).all (C14.nodeOK G14) = true :=
  all_comb q00_27 p00_28 (by norm_num) (by norm_num)

theorem q00_29 : (List.range' 0 391).all (C14.nodeOK G14) = true :=
  all_comb q00_28 p00_29 (by norm_num) (by norm_num)

theorem q00_30 : (List.range' 0 397).all (C14.nodeOK G14) = true :=
  all_comb q00_29 p00_30 (by norm_num) (by norm_num)

theorem q00_31 : (List.range' 0 402).all (C14.nodeOK G14) = true :=
  all_comb q00_30 p00_31 (by norm_num) (by norm_num)

theorem q00_32 : (List.range' 0 417).all (C14.nodeOK G14) = true :=
  all_comb q00_31 p00_32 (by norm_num) (by norm_num)

theorem ok00 : (List.range' 0 417).all (C14.nodeOK G14) = true :=
  q00_32

end NormalNumbers.SqrtTwoRoutes.RunBudget14
