/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 3753..4706. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p05_0 : (List.range' 3753 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_1 : (List.range' 3774 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_2 : (List.range' 3789 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_3 : (List.range' 3810 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_4 : (List.range' 3827 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_5 : (List.range' 3854 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_6 : (List.range' 3869 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_7 : (List.range' 3892 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_8 : (List.range' 3912 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_9 : (List.range' 3940 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_10 : (List.range' 3966 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_11 : (List.range' 3969 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_12 : (List.range' 3990 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_13 : (List.range' 4002 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_14 : (List.range' 4023 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_15 : (List.range' 4038 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_16 : (List.range' 4055 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_17 : (List.range' 4077 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_18 : (List.range' 4095 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_19 : (List.range' 4109 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_20 : (List.range' 4135 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_21 : (List.range' 4150 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_22 : (List.range' 4170 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_23 : (List.range' 4186 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_24 : (List.range' 4201 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_25 : (List.range' 4234 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_26 : (List.range' 4251 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_27 : (List.range' 4276 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_28 : (List.range' 4301 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_29 : (List.range' 4315 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_30 : (List.range' 4330 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_31 : (List.range' 4354 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_32 : (List.range' 4373 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_33 : (List.range' 4397 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_34 : (List.range' 4413 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_35 : (List.range' 4447 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_36 : (List.range' 4457 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_37 : (List.range' 4466 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_38 : (List.range' 4477 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_39 : (List.range' 4494 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_40 : (List.range' 4511 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_41 : (List.range' 4527 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_42 : (List.range' 4542 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_43 : (List.range' 4558 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_44 : (List.range' 4580 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_45 : (List.range' 4607 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_46 : (List.range' 4617 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_47 : (List.range' 4632 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_48 : (List.range' 4650 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_49 : (List.range' 4673 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p05_50 : (List.range' 4692 15).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q05_0 : (List.range' 3753 21).all (C15.nodeOK G15) = true :=
  p05_0

theorem q05_1 : (List.range' 3753 36).all (C15.nodeOK G15) = true :=
  all_comb q05_0 p05_1 (by norm_num) (by norm_num)

theorem q05_2 : (List.range' 3753 57).all (C15.nodeOK G15) = true :=
  all_comb q05_1 p05_2 (by norm_num) (by norm_num)

theorem q05_3 : (List.range' 3753 74).all (C15.nodeOK G15) = true :=
  all_comb q05_2 p05_3 (by norm_num) (by norm_num)

theorem q05_4 : (List.range' 3753 101).all (C15.nodeOK G15) = true :=
  all_comb q05_3 p05_4 (by norm_num) (by norm_num)

theorem q05_5 : (List.range' 3753 116).all (C15.nodeOK G15) = true :=
  all_comb q05_4 p05_5 (by norm_num) (by norm_num)

theorem q05_6 : (List.range' 3753 139).all (C15.nodeOK G15) = true :=
  all_comb q05_5 p05_6 (by norm_num) (by norm_num)

theorem q05_7 : (List.range' 3753 159).all (C15.nodeOK G15) = true :=
  all_comb q05_6 p05_7 (by norm_num) (by norm_num)

theorem q05_8 : (List.range' 3753 187).all (C15.nodeOK G15) = true :=
  all_comb q05_7 p05_8 (by norm_num) (by norm_num)

theorem q05_9 : (List.range' 3753 213).all (C15.nodeOK G15) = true :=
  all_comb q05_8 p05_9 (by norm_num) (by norm_num)

theorem q05_10 : (List.range' 3753 216).all (C15.nodeOK G15) = true :=
  all_comb q05_9 p05_10 (by norm_num) (by norm_num)

theorem q05_11 : (List.range' 3753 237).all (C15.nodeOK G15) = true :=
  all_comb q05_10 p05_11 (by norm_num) (by norm_num)

theorem q05_12 : (List.range' 3753 249).all (C15.nodeOK G15) = true :=
  all_comb q05_11 p05_12 (by norm_num) (by norm_num)

theorem q05_13 : (List.range' 3753 270).all (C15.nodeOK G15) = true :=
  all_comb q05_12 p05_13 (by norm_num) (by norm_num)

theorem q05_14 : (List.range' 3753 285).all (C15.nodeOK G15) = true :=
  all_comb q05_13 p05_14 (by norm_num) (by norm_num)

theorem q05_15 : (List.range' 3753 302).all (C15.nodeOK G15) = true :=
  all_comb q05_14 p05_15 (by norm_num) (by norm_num)

theorem q05_16 : (List.range' 3753 324).all (C15.nodeOK G15) = true :=
  all_comb q05_15 p05_16 (by norm_num) (by norm_num)

theorem q05_17 : (List.range' 3753 342).all (C15.nodeOK G15) = true :=
  all_comb q05_16 p05_17 (by norm_num) (by norm_num)

theorem q05_18 : (List.range' 3753 356).all (C15.nodeOK G15) = true :=
  all_comb q05_17 p05_18 (by norm_num) (by norm_num)

theorem q05_19 : (List.range' 3753 382).all (C15.nodeOK G15) = true :=
  all_comb q05_18 p05_19 (by norm_num) (by norm_num)

theorem q05_20 : (List.range' 3753 397).all (C15.nodeOK G15) = true :=
  all_comb q05_19 p05_20 (by norm_num) (by norm_num)

theorem q05_21 : (List.range' 3753 417).all (C15.nodeOK G15) = true :=
  all_comb q05_20 p05_21 (by norm_num) (by norm_num)

theorem q05_22 : (List.range' 3753 433).all (C15.nodeOK G15) = true :=
  all_comb q05_21 p05_22 (by norm_num) (by norm_num)

theorem q05_23 : (List.range' 3753 448).all (C15.nodeOK G15) = true :=
  all_comb q05_22 p05_23 (by norm_num) (by norm_num)

theorem q05_24 : (List.range' 3753 481).all (C15.nodeOK G15) = true :=
  all_comb q05_23 p05_24 (by norm_num) (by norm_num)

theorem q05_25 : (List.range' 3753 498).all (C15.nodeOK G15) = true :=
  all_comb q05_24 p05_25 (by norm_num) (by norm_num)

theorem q05_26 : (List.range' 3753 523).all (C15.nodeOK G15) = true :=
  all_comb q05_25 p05_26 (by norm_num) (by norm_num)

theorem q05_27 : (List.range' 3753 548).all (C15.nodeOK G15) = true :=
  all_comb q05_26 p05_27 (by norm_num) (by norm_num)

theorem q05_28 : (List.range' 3753 562).all (C15.nodeOK G15) = true :=
  all_comb q05_27 p05_28 (by norm_num) (by norm_num)

theorem q05_29 : (List.range' 3753 577).all (C15.nodeOK G15) = true :=
  all_comb q05_28 p05_29 (by norm_num) (by norm_num)

theorem q05_30 : (List.range' 3753 601).all (C15.nodeOK G15) = true :=
  all_comb q05_29 p05_30 (by norm_num) (by norm_num)

theorem q05_31 : (List.range' 3753 620).all (C15.nodeOK G15) = true :=
  all_comb q05_30 p05_31 (by norm_num) (by norm_num)

theorem q05_32 : (List.range' 3753 644).all (C15.nodeOK G15) = true :=
  all_comb q05_31 p05_32 (by norm_num) (by norm_num)

theorem q05_33 : (List.range' 3753 660).all (C15.nodeOK G15) = true :=
  all_comb q05_32 p05_33 (by norm_num) (by norm_num)

theorem q05_34 : (List.range' 3753 694).all (C15.nodeOK G15) = true :=
  all_comb q05_33 p05_34 (by norm_num) (by norm_num)

theorem q05_35 : (List.range' 3753 704).all (C15.nodeOK G15) = true :=
  all_comb q05_34 p05_35 (by norm_num) (by norm_num)

theorem q05_36 : (List.range' 3753 713).all (C15.nodeOK G15) = true :=
  all_comb q05_35 p05_36 (by norm_num) (by norm_num)

theorem q05_37 : (List.range' 3753 724).all (C15.nodeOK G15) = true :=
  all_comb q05_36 p05_37 (by norm_num) (by norm_num)

theorem q05_38 : (List.range' 3753 741).all (C15.nodeOK G15) = true :=
  all_comb q05_37 p05_38 (by norm_num) (by norm_num)

theorem q05_39 : (List.range' 3753 758).all (C15.nodeOK G15) = true :=
  all_comb q05_38 p05_39 (by norm_num) (by norm_num)

theorem q05_40 : (List.range' 3753 774).all (C15.nodeOK G15) = true :=
  all_comb q05_39 p05_40 (by norm_num) (by norm_num)

theorem q05_41 : (List.range' 3753 789).all (C15.nodeOK G15) = true :=
  all_comb q05_40 p05_41 (by norm_num) (by norm_num)

theorem q05_42 : (List.range' 3753 805).all (C15.nodeOK G15) = true :=
  all_comb q05_41 p05_42 (by norm_num) (by norm_num)

theorem q05_43 : (List.range' 3753 827).all (C15.nodeOK G15) = true :=
  all_comb q05_42 p05_43 (by norm_num) (by norm_num)

theorem q05_44 : (List.range' 3753 854).all (C15.nodeOK G15) = true :=
  all_comb q05_43 p05_44 (by norm_num) (by norm_num)

theorem q05_45 : (List.range' 3753 864).all (C15.nodeOK G15) = true :=
  all_comb q05_44 p05_45 (by norm_num) (by norm_num)

theorem q05_46 : (List.range' 3753 879).all (C15.nodeOK G15) = true :=
  all_comb q05_45 p05_46 (by norm_num) (by norm_num)

theorem q05_47 : (List.range' 3753 897).all (C15.nodeOK G15) = true :=
  all_comb q05_46 p05_47 (by norm_num) (by norm_num)

theorem q05_48 : (List.range' 3753 920).all (C15.nodeOK G15) = true :=
  all_comb q05_47 p05_48 (by norm_num) (by norm_num)

theorem q05_49 : (List.range' 3753 939).all (C15.nodeOK G15) = true :=
  all_comb q05_48 p05_49 (by norm_num) (by norm_num)

theorem q05_50 : (List.range' 3753 954).all (C15.nodeOK G15) = true :=
  all_comb q05_49 p05_50 (by norm_num) (by norm_num)

theorem ok05 : (List.range' 3753 954).all (C15.nodeOK G15) = true :=
  q05_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
