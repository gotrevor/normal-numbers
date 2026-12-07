/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 0..461. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p00_0 : (List.range' 0 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_1 : (List.range' 1 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_2 : (List.range' 2 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_3 : (List.range' 3 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_4 : (List.range' 4 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_5 : (List.range' 6 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_6 : (List.range' 16 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_7 : (List.range' 39 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_8 : (List.range' 47 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_9 : (List.range' 65 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_10 : (List.range' 78 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_11 : (List.range' 89 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_12 : (List.range' 111 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_13 : (List.range' 132 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_14 : (List.range' 145 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_15 : (List.range' 155 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_16 : (List.range' 168 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_17 : (List.range' 175 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_18 : (List.range' 202 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_19 : (List.range' 216 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_20 : (List.range' 219 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_21 : (List.range' 239 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_22 : (List.range' 256 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_23 : (List.range' 279 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_24 : (List.range' 302 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_25 : (List.range' 327 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_26 : (List.range' 341 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_27 : (List.range' 355 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_28 : (List.range' 376 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_29 : (List.range' 389 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_30 : (List.range' 399 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_31 : (List.range' 405 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_32 : (List.range' 419 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_33 : (List.range' 425 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_34 : (List.range' 437 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p00_35 : (List.range' 455 7).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q00_0 : (List.range' 0 1).all (C15.nodeOK G15) = true :=
  p00_0

theorem q00_1 : (List.range' 0 2).all (C15.nodeOK G15) = true :=
  all_comb q00_0 p00_1 (by norm_num) (by norm_num)

theorem q00_2 : (List.range' 0 3).all (C15.nodeOK G15) = true :=
  all_comb q00_1 p00_2 (by norm_num) (by norm_num)

theorem q00_3 : (List.range' 0 4).all (C15.nodeOK G15) = true :=
  all_comb q00_2 p00_3 (by norm_num) (by norm_num)

theorem q00_4 : (List.range' 0 6).all (C15.nodeOK G15) = true :=
  all_comb q00_3 p00_4 (by norm_num) (by norm_num)

theorem q00_5 : (List.range' 0 16).all (C15.nodeOK G15) = true :=
  all_comb q00_4 p00_5 (by norm_num) (by norm_num)

theorem q00_6 : (List.range' 0 39).all (C15.nodeOK G15) = true :=
  all_comb q00_5 p00_6 (by norm_num) (by norm_num)

theorem q00_7 : (List.range' 0 47).all (C15.nodeOK G15) = true :=
  all_comb q00_6 p00_7 (by norm_num) (by norm_num)

theorem q00_8 : (List.range' 0 65).all (C15.nodeOK G15) = true :=
  all_comb q00_7 p00_8 (by norm_num) (by norm_num)

theorem q00_9 : (List.range' 0 78).all (C15.nodeOK G15) = true :=
  all_comb q00_8 p00_9 (by norm_num) (by norm_num)

theorem q00_10 : (List.range' 0 89).all (C15.nodeOK G15) = true :=
  all_comb q00_9 p00_10 (by norm_num) (by norm_num)

theorem q00_11 : (List.range' 0 111).all (C15.nodeOK G15) = true :=
  all_comb q00_10 p00_11 (by norm_num) (by norm_num)

theorem q00_12 : (List.range' 0 132).all (C15.nodeOK G15) = true :=
  all_comb q00_11 p00_12 (by norm_num) (by norm_num)

theorem q00_13 : (List.range' 0 145).all (C15.nodeOK G15) = true :=
  all_comb q00_12 p00_13 (by norm_num) (by norm_num)

theorem q00_14 : (List.range' 0 155).all (C15.nodeOK G15) = true :=
  all_comb q00_13 p00_14 (by norm_num) (by norm_num)

theorem q00_15 : (List.range' 0 168).all (C15.nodeOK G15) = true :=
  all_comb q00_14 p00_15 (by norm_num) (by norm_num)

theorem q00_16 : (List.range' 0 175).all (C15.nodeOK G15) = true :=
  all_comb q00_15 p00_16 (by norm_num) (by norm_num)

theorem q00_17 : (List.range' 0 202).all (C15.nodeOK G15) = true :=
  all_comb q00_16 p00_17 (by norm_num) (by norm_num)

theorem q00_18 : (List.range' 0 216).all (C15.nodeOK G15) = true :=
  all_comb q00_17 p00_18 (by norm_num) (by norm_num)

theorem q00_19 : (List.range' 0 219).all (C15.nodeOK G15) = true :=
  all_comb q00_18 p00_19 (by norm_num) (by norm_num)

theorem q00_20 : (List.range' 0 239).all (C15.nodeOK G15) = true :=
  all_comb q00_19 p00_20 (by norm_num) (by norm_num)

theorem q00_21 : (List.range' 0 256).all (C15.nodeOK G15) = true :=
  all_comb q00_20 p00_21 (by norm_num) (by norm_num)

theorem q00_22 : (List.range' 0 279).all (C15.nodeOK G15) = true :=
  all_comb q00_21 p00_22 (by norm_num) (by norm_num)

theorem q00_23 : (List.range' 0 302).all (C15.nodeOK G15) = true :=
  all_comb q00_22 p00_23 (by norm_num) (by norm_num)

theorem q00_24 : (List.range' 0 327).all (C15.nodeOK G15) = true :=
  all_comb q00_23 p00_24 (by norm_num) (by norm_num)

theorem q00_25 : (List.range' 0 341).all (C15.nodeOK G15) = true :=
  all_comb q00_24 p00_25 (by norm_num) (by norm_num)

theorem q00_26 : (List.range' 0 355).all (C15.nodeOK G15) = true :=
  all_comb q00_25 p00_26 (by norm_num) (by norm_num)

theorem q00_27 : (List.range' 0 376).all (C15.nodeOK G15) = true :=
  all_comb q00_26 p00_27 (by norm_num) (by norm_num)

theorem q00_28 : (List.range' 0 389).all (C15.nodeOK G15) = true :=
  all_comb q00_27 p00_28 (by norm_num) (by norm_num)

theorem q00_29 : (List.range' 0 399).all (C15.nodeOK G15) = true :=
  all_comb q00_28 p00_29 (by norm_num) (by norm_num)

theorem q00_30 : (List.range' 0 405).all (C15.nodeOK G15) = true :=
  all_comb q00_29 p00_30 (by norm_num) (by norm_num)

theorem q00_31 : (List.range' 0 419).all (C15.nodeOK G15) = true :=
  all_comb q00_30 p00_31 (by norm_num) (by norm_num)

theorem q00_32 : (List.range' 0 425).all (C15.nodeOK G15) = true :=
  all_comb q00_31 p00_32 (by norm_num) (by norm_num)

theorem q00_33 : (List.range' 0 437).all (C15.nodeOK G15) = true :=
  all_comb q00_32 p00_33 (by norm_num) (by norm_num)

theorem q00_34 : (List.range' 0 455).all (C15.nodeOK G15) = true :=
  all_comb q00_33 p00_34 (by norm_num) (by norm_num)

theorem q00_35 : (List.range' 0 462).all (C15.nodeOK G15) = true :=
  all_comb q00_34 p00_35 (by norm_num) (by norm_num)

theorem ok00 : (List.range' 0 462).all (C15.nodeOK G15) = true :=
  q00_35

end NormalNumbers.SqrtTwoRoutes.RunBudget15
