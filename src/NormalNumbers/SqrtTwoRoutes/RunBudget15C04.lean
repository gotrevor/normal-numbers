/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 2921..3752. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p04_0 : (List.range' 2921 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_1 : (List.range' 2931 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_2 : (List.range' 2948 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_3 : (List.range' 2957 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_4 : (List.range' 2960 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_5 : (List.range' 2978 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_6 : (List.range' 2996 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_7 : (List.range' 3016 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_8 : (List.range' 3035 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_9 : (List.range' 3067 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_10 : (List.range' 3092 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_11 : (List.range' 3095 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_12 : (List.range' 3118 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_13 : (List.range' 3140 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_14 : (List.range' 3163 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_15 : (List.range' 3171 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_16 : (List.range' 3180 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_17 : (List.range' 3199 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_18 : (List.range' 3217 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_19 : (List.range' 3226 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_20 : (List.range' 3245 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_21 : (List.range' 3257 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_22 : (List.range' 3282 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_23 : (List.range' 3290 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_24 : (List.range' 3304 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_25 : (List.range' 3323 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_26 : (List.range' 3344 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_27 : (List.range' 3363 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_28 : (List.range' 3381 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_29 : (List.range' 3399 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_30 : (List.range' 3412 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_31 : (List.range' 3434 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_32 : (List.range' 3452 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_33 : (List.range' 3463 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_34 : (List.range' 3500 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_35 : (List.range' 3524 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_36 : (List.range' 3536 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_37 : (List.range' 3546 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_38 : (List.range' 3562 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_39 : (List.range' 3577 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_40 : (List.range' 3588 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_41 : (List.range' 3606 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_42 : (List.range' 3628 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_43 : (List.range' 3648 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_44 : (List.range' 3652 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_45 : (List.range' 3669 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_46 : (List.range' 3688 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_47 : (List.range' 3702 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_48 : (List.range' 3710 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_49 : (List.range' 3727 26).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q04_0 : (List.range' 2921 10).all (C15.nodeOK G15) = true :=
  p04_0

theorem q04_1 : (List.range' 2921 27).all (C15.nodeOK G15) = true :=
  all_comb q04_0 p04_1 (by norm_num) (by norm_num)

theorem q04_2 : (List.range' 2921 36).all (C15.nodeOK G15) = true :=
  all_comb q04_1 p04_2 (by norm_num) (by norm_num)

theorem q04_3 : (List.range' 2921 39).all (C15.nodeOK G15) = true :=
  all_comb q04_2 p04_3 (by norm_num) (by norm_num)

theorem q04_4 : (List.range' 2921 57).all (C15.nodeOK G15) = true :=
  all_comb q04_3 p04_4 (by norm_num) (by norm_num)

theorem q04_5 : (List.range' 2921 75).all (C15.nodeOK G15) = true :=
  all_comb q04_4 p04_5 (by norm_num) (by norm_num)

theorem q04_6 : (List.range' 2921 95).all (C15.nodeOK G15) = true :=
  all_comb q04_5 p04_6 (by norm_num) (by norm_num)

theorem q04_7 : (List.range' 2921 114).all (C15.nodeOK G15) = true :=
  all_comb q04_6 p04_7 (by norm_num) (by norm_num)

theorem q04_8 : (List.range' 2921 146).all (C15.nodeOK G15) = true :=
  all_comb q04_7 p04_8 (by norm_num) (by norm_num)

theorem q04_9 : (List.range' 2921 171).all (C15.nodeOK G15) = true :=
  all_comb q04_8 p04_9 (by norm_num) (by norm_num)

theorem q04_10 : (List.range' 2921 174).all (C15.nodeOK G15) = true :=
  all_comb q04_9 p04_10 (by norm_num) (by norm_num)

theorem q04_11 : (List.range' 2921 197).all (C15.nodeOK G15) = true :=
  all_comb q04_10 p04_11 (by norm_num) (by norm_num)

theorem q04_12 : (List.range' 2921 219).all (C15.nodeOK G15) = true :=
  all_comb q04_11 p04_12 (by norm_num) (by norm_num)

theorem q04_13 : (List.range' 2921 242).all (C15.nodeOK G15) = true :=
  all_comb q04_12 p04_13 (by norm_num) (by norm_num)

theorem q04_14 : (List.range' 2921 250).all (C15.nodeOK G15) = true :=
  all_comb q04_13 p04_14 (by norm_num) (by norm_num)

theorem q04_15 : (List.range' 2921 259).all (C15.nodeOK G15) = true :=
  all_comb q04_14 p04_15 (by norm_num) (by norm_num)

theorem q04_16 : (List.range' 2921 278).all (C15.nodeOK G15) = true :=
  all_comb q04_15 p04_16 (by norm_num) (by norm_num)

theorem q04_17 : (List.range' 2921 296).all (C15.nodeOK G15) = true :=
  all_comb q04_16 p04_17 (by norm_num) (by norm_num)

theorem q04_18 : (List.range' 2921 305).all (C15.nodeOK G15) = true :=
  all_comb q04_17 p04_18 (by norm_num) (by norm_num)

theorem q04_19 : (List.range' 2921 324).all (C15.nodeOK G15) = true :=
  all_comb q04_18 p04_19 (by norm_num) (by norm_num)

theorem q04_20 : (List.range' 2921 336).all (C15.nodeOK G15) = true :=
  all_comb q04_19 p04_20 (by norm_num) (by norm_num)

theorem q04_21 : (List.range' 2921 361).all (C15.nodeOK G15) = true :=
  all_comb q04_20 p04_21 (by norm_num) (by norm_num)

theorem q04_22 : (List.range' 2921 369).all (C15.nodeOK G15) = true :=
  all_comb q04_21 p04_22 (by norm_num) (by norm_num)

theorem q04_23 : (List.range' 2921 383).all (C15.nodeOK G15) = true :=
  all_comb q04_22 p04_23 (by norm_num) (by norm_num)

theorem q04_24 : (List.range' 2921 402).all (C15.nodeOK G15) = true :=
  all_comb q04_23 p04_24 (by norm_num) (by norm_num)

theorem q04_25 : (List.range' 2921 423).all (C15.nodeOK G15) = true :=
  all_comb q04_24 p04_25 (by norm_num) (by norm_num)

theorem q04_26 : (List.range' 2921 442).all (C15.nodeOK G15) = true :=
  all_comb q04_25 p04_26 (by norm_num) (by norm_num)

theorem q04_27 : (List.range' 2921 460).all (C15.nodeOK G15) = true :=
  all_comb q04_26 p04_27 (by norm_num) (by norm_num)

theorem q04_28 : (List.range' 2921 478).all (C15.nodeOK G15) = true :=
  all_comb q04_27 p04_28 (by norm_num) (by norm_num)

theorem q04_29 : (List.range' 2921 491).all (C15.nodeOK G15) = true :=
  all_comb q04_28 p04_29 (by norm_num) (by norm_num)

theorem q04_30 : (List.range' 2921 513).all (C15.nodeOK G15) = true :=
  all_comb q04_29 p04_30 (by norm_num) (by norm_num)

theorem q04_31 : (List.range' 2921 531).all (C15.nodeOK G15) = true :=
  all_comb q04_30 p04_31 (by norm_num) (by norm_num)

theorem q04_32 : (List.range' 2921 542).all (C15.nodeOK G15) = true :=
  all_comb q04_31 p04_32 (by norm_num) (by norm_num)

theorem q04_33 : (List.range' 2921 579).all (C15.nodeOK G15) = true :=
  all_comb q04_32 p04_33 (by norm_num) (by norm_num)

theorem q04_34 : (List.range' 2921 603).all (C15.nodeOK G15) = true :=
  all_comb q04_33 p04_34 (by norm_num) (by norm_num)

theorem q04_35 : (List.range' 2921 615).all (C15.nodeOK G15) = true :=
  all_comb q04_34 p04_35 (by norm_num) (by norm_num)

theorem q04_36 : (List.range' 2921 625).all (C15.nodeOK G15) = true :=
  all_comb q04_35 p04_36 (by norm_num) (by norm_num)

theorem q04_37 : (List.range' 2921 641).all (C15.nodeOK G15) = true :=
  all_comb q04_36 p04_37 (by norm_num) (by norm_num)

theorem q04_38 : (List.range' 2921 656).all (C15.nodeOK G15) = true :=
  all_comb q04_37 p04_38 (by norm_num) (by norm_num)

theorem q04_39 : (List.range' 2921 667).all (C15.nodeOK G15) = true :=
  all_comb q04_38 p04_39 (by norm_num) (by norm_num)

theorem q04_40 : (List.range' 2921 685).all (C15.nodeOK G15) = true :=
  all_comb q04_39 p04_40 (by norm_num) (by norm_num)

theorem q04_41 : (List.range' 2921 707).all (C15.nodeOK G15) = true :=
  all_comb q04_40 p04_41 (by norm_num) (by norm_num)

theorem q04_42 : (List.range' 2921 727).all (C15.nodeOK G15) = true :=
  all_comb q04_41 p04_42 (by norm_num) (by norm_num)

theorem q04_43 : (List.range' 2921 731).all (C15.nodeOK G15) = true :=
  all_comb q04_42 p04_43 (by norm_num) (by norm_num)

theorem q04_44 : (List.range' 2921 748).all (C15.nodeOK G15) = true :=
  all_comb q04_43 p04_44 (by norm_num) (by norm_num)

theorem q04_45 : (List.range' 2921 767).all (C15.nodeOK G15) = true :=
  all_comb q04_44 p04_45 (by norm_num) (by norm_num)

theorem q04_46 : (List.range' 2921 781).all (C15.nodeOK G15) = true :=
  all_comb q04_45 p04_46 (by norm_num) (by norm_num)

theorem q04_47 : (List.range' 2921 789).all (C15.nodeOK G15) = true :=
  all_comb q04_46 p04_47 (by norm_num) (by norm_num)

theorem q04_48 : (List.range' 2921 806).all (C15.nodeOK G15) = true :=
  all_comb q04_47 p04_48 (by norm_num) (by norm_num)

theorem q04_49 : (List.range' 2921 832).all (C15.nodeOK G15) = true :=
  all_comb q04_48 p04_49 (by norm_num) (by norm_num)

theorem ok04 : (List.range' 2921 832).all (C15.nodeOK G15) = true :=
  q04_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
