/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 3294..4961. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p59_0 : (List.range' 3294 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_1 : (List.range' 3296 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_2 : (List.range' 3297 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_3 : (List.range' 3299 4).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_4 : (List.range' 3303 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_5 : (List.range' 3305 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_6 : (List.range' 3307 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_7 : (List.range' 3308 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_8 : (List.range' 3311 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_9 : (List.range' 3312 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_10 : (List.range' 3314 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_11 : (List.range' 3316 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_12 : (List.range' 3318 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_13 : (List.range' 3320 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_14 : (List.range' 3321 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_15 : (List.range' 3323 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_16 : (List.range' 3326 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_17 : (List.range' 3373 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_18 : (List.range' 3435 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_19 : (List.range' 3512 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_20 : (List.range' 3577 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_21 : (List.range' 3648 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_22 : (List.range' 3715 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_23 : (List.range' 3782 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_24 : (List.range' 3846 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_25 : (List.range' 3887 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_26 : (List.range' 3932 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_27 : (List.range' 4007 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_28 : (List.range' 4070 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_29 : (List.range' 4141 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_30 : (List.range' 4218 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_31 : (List.range' 4267 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_32 : (List.range' 4330 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_33 : (List.range' 4406 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_34 : (List.range' 4471 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_35 : (List.range' 4536 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_36 : (List.range' 4583 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_37 : (List.range' 4647 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_38 : (List.range' 4706 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_39 : (List.range' 4777 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_40 : (List.range' 4825 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p59_41 : (List.range' 4899 63).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q59_0 : (List.range' 3294 2).all (C18.nodeOK G18) = true :=
  p59_0

theorem q59_1 : (List.range' 3294 3).all (C18.nodeOK G18) = true :=
  all_comb q59_0 p59_1 (by norm_num) (by norm_num)

theorem q59_2 : (List.range' 3294 5).all (C18.nodeOK G18) = true :=
  all_comb q59_1 p59_2 (by norm_num) (by norm_num)

theorem q59_3 : (List.range' 3294 9).all (C18.nodeOK G18) = true :=
  all_comb q59_2 p59_3 (by norm_num) (by norm_num)

theorem q59_4 : (List.range' 3294 11).all (C18.nodeOK G18) = true :=
  all_comb q59_3 p59_4 (by norm_num) (by norm_num)

theorem q59_5 : (List.range' 3294 13).all (C18.nodeOK G18) = true :=
  all_comb q59_4 p59_5 (by norm_num) (by norm_num)

theorem q59_6 : (List.range' 3294 14).all (C18.nodeOK G18) = true :=
  all_comb q59_5 p59_6 (by norm_num) (by norm_num)

theorem q59_7 : (List.range' 3294 17).all (C18.nodeOK G18) = true :=
  all_comb q59_6 p59_7 (by norm_num) (by norm_num)

theorem q59_8 : (List.range' 3294 18).all (C18.nodeOK G18) = true :=
  all_comb q59_7 p59_8 (by norm_num) (by norm_num)

theorem q59_9 : (List.range' 3294 20).all (C18.nodeOK G18) = true :=
  all_comb q59_8 p59_9 (by norm_num) (by norm_num)

theorem q59_10 : (List.range' 3294 22).all (C18.nodeOK G18) = true :=
  all_comb q59_9 p59_10 (by norm_num) (by norm_num)

theorem q59_11 : (List.range' 3294 24).all (C18.nodeOK G18) = true :=
  all_comb q59_10 p59_11 (by norm_num) (by norm_num)

theorem q59_12 : (List.range' 3294 26).all (C18.nodeOK G18) = true :=
  all_comb q59_11 p59_12 (by norm_num) (by norm_num)

theorem q59_13 : (List.range' 3294 27).all (C18.nodeOK G18) = true :=
  all_comb q59_12 p59_13 (by norm_num) (by norm_num)

theorem q59_14 : (List.range' 3294 29).all (C18.nodeOK G18) = true :=
  all_comb q59_13 p59_14 (by norm_num) (by norm_num)

theorem q59_15 : (List.range' 3294 32).all (C18.nodeOK G18) = true :=
  all_comb q59_14 p59_15 (by norm_num) (by norm_num)

theorem q59_16 : (List.range' 3294 79).all (C18.nodeOK G18) = true :=
  all_comb q59_15 p59_16 (by norm_num) (by norm_num)

theorem q59_17 : (List.range' 3294 141).all (C18.nodeOK G18) = true :=
  all_comb q59_16 p59_17 (by norm_num) (by norm_num)

theorem q59_18 : (List.range' 3294 218).all (C18.nodeOK G18) = true :=
  all_comb q59_17 p59_18 (by norm_num) (by norm_num)

theorem q59_19 : (List.range' 3294 283).all (C18.nodeOK G18) = true :=
  all_comb q59_18 p59_19 (by norm_num) (by norm_num)

theorem q59_20 : (List.range' 3294 354).all (C18.nodeOK G18) = true :=
  all_comb q59_19 p59_20 (by norm_num) (by norm_num)

theorem q59_21 : (List.range' 3294 421).all (C18.nodeOK G18) = true :=
  all_comb q59_20 p59_21 (by norm_num) (by norm_num)

theorem q59_22 : (List.range' 3294 488).all (C18.nodeOK G18) = true :=
  all_comb q59_21 p59_22 (by norm_num) (by norm_num)

theorem q59_23 : (List.range' 3294 552).all (C18.nodeOK G18) = true :=
  all_comb q59_22 p59_23 (by norm_num) (by norm_num)

theorem q59_24 : (List.range' 3294 593).all (C18.nodeOK G18) = true :=
  all_comb q59_23 p59_24 (by norm_num) (by norm_num)

theorem q59_25 : (List.range' 3294 638).all (C18.nodeOK G18) = true :=
  all_comb q59_24 p59_25 (by norm_num) (by norm_num)

theorem q59_26 : (List.range' 3294 713).all (C18.nodeOK G18) = true :=
  all_comb q59_25 p59_26 (by norm_num) (by norm_num)

theorem q59_27 : (List.range' 3294 776).all (C18.nodeOK G18) = true :=
  all_comb q59_26 p59_27 (by norm_num) (by norm_num)

theorem q59_28 : (List.range' 3294 847).all (C18.nodeOK G18) = true :=
  all_comb q59_27 p59_28 (by norm_num) (by norm_num)

theorem q59_29 : (List.range' 3294 924).all (C18.nodeOK G18) = true :=
  all_comb q59_28 p59_29 (by norm_num) (by norm_num)

theorem q59_30 : (List.range' 3294 973).all (C18.nodeOK G18) = true :=
  all_comb q59_29 p59_30 (by norm_num) (by norm_num)

theorem q59_31 : (List.range' 3294 1036).all (C18.nodeOK G18) = true :=
  all_comb q59_30 p59_31 (by norm_num) (by norm_num)

theorem q59_32 : (List.range' 3294 1112).all (C18.nodeOK G18) = true :=
  all_comb q59_31 p59_32 (by norm_num) (by norm_num)

theorem q59_33 : (List.range' 3294 1177).all (C18.nodeOK G18) = true :=
  all_comb q59_32 p59_33 (by norm_num) (by norm_num)

theorem q59_34 : (List.range' 3294 1242).all (C18.nodeOK G18) = true :=
  all_comb q59_33 p59_34 (by norm_num) (by norm_num)

theorem q59_35 : (List.range' 3294 1289).all (C18.nodeOK G18) = true :=
  all_comb q59_34 p59_35 (by norm_num) (by norm_num)

theorem q59_36 : (List.range' 3294 1353).all (C18.nodeOK G18) = true :=
  all_comb q59_35 p59_36 (by norm_num) (by norm_num)

theorem q59_37 : (List.range' 3294 1412).all (C18.nodeOK G18) = true :=
  all_comb q59_36 p59_37 (by norm_num) (by norm_num)

theorem q59_38 : (List.range' 3294 1483).all (C18.nodeOK G18) = true :=
  all_comb q59_37 p59_38 (by norm_num) (by norm_num)

theorem q59_39 : (List.range' 3294 1531).all (C18.nodeOK G18) = true :=
  all_comb q59_38 p59_39 (by norm_num) (by norm_num)

theorem q59_40 : (List.range' 3294 1605).all (C18.nodeOK G18) = true :=
  all_comb q59_39 p59_40 (by norm_num) (by norm_num)

theorem q59_41 : (List.range' 3294 1668).all (C18.nodeOK G18) = true :=
  all_comb q59_40 p59_41 (by norm_num) (by norm_num)

theorem ok59 : (List.range' 3294 1668).all (C18.nodeOK G18) = true :=
  q59_41

end NormalNumbers.SqrtTwoRoutes.RunBudget18
