/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 17065..19096. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p65_0 : (List.range' 17065 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_1 : (List.range' 17113 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_2 : (List.range' 17171 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_3 : (List.range' 17213 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_4 : (List.range' 17253 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_5 : (List.range' 17293 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_6 : (List.range' 17341 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_7 : (List.range' 17389 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_8 : (List.range' 17431 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_9 : (List.range' 17484 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_10 : (List.range' 17517 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_11 : (List.range' 17566 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_12 : (List.range' 17608 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_13 : (List.range' 17653 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_14 : (List.range' 17696 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_15 : (List.range' 17766 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_16 : (List.range' 17817 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_17 : (List.range' 17835 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_18 : (List.range' 17884 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_19 : (List.range' 17945 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_20 : (List.range' 17989 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_21 : (List.range' 18033 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_22 : (List.range' 18096 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_23 : (List.range' 18122 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_24 : (List.range' 18158 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_25 : (List.range' 18189 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_26 : (List.range' 18211 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_27 : (List.range' 18262 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_28 : (List.range' 18308 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_29 : (List.range' 18335 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_30 : (List.range' 18370 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_31 : (List.range' 18389 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_32 : (List.range' 18418 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_33 : (List.range' 18452 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_34 : (List.range' 18478 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_35 : (List.range' 18538 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_36 : (List.range' 18590 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_37 : (List.range' 18615 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_38 : (List.range' 18653 17).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_39 : (List.range' 18670 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_40 : (List.range' 18710 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_41 : (List.range' 18749 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_42 : (List.range' 18778 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_43 : (List.range' 18816 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_44 : (List.range' 18896 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_45 : (List.range' 18971 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p65_46 : (List.range' 19032 65).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q65_0 : (List.range' 17065 48).all (C18.nodeOK G18) = true :=
  p65_0

theorem q65_1 : (List.range' 17065 106).all (C18.nodeOK G18) = true :=
  all_comb q65_0 p65_1 (by norm_num) (by norm_num)

theorem q65_2 : (List.range' 17065 148).all (C18.nodeOK G18) = true :=
  all_comb q65_1 p65_2 (by norm_num) (by norm_num)

theorem q65_3 : (List.range' 17065 188).all (C18.nodeOK G18) = true :=
  all_comb q65_2 p65_3 (by norm_num) (by norm_num)

theorem q65_4 : (List.range' 17065 228).all (C18.nodeOK G18) = true :=
  all_comb q65_3 p65_4 (by norm_num) (by norm_num)

theorem q65_5 : (List.range' 17065 276).all (C18.nodeOK G18) = true :=
  all_comb q65_4 p65_5 (by norm_num) (by norm_num)

theorem q65_6 : (List.range' 17065 324).all (C18.nodeOK G18) = true :=
  all_comb q65_5 p65_6 (by norm_num) (by norm_num)

theorem q65_7 : (List.range' 17065 366).all (C18.nodeOK G18) = true :=
  all_comb q65_6 p65_7 (by norm_num) (by norm_num)

theorem q65_8 : (List.range' 17065 419).all (C18.nodeOK G18) = true :=
  all_comb q65_7 p65_8 (by norm_num) (by norm_num)

theorem q65_9 : (List.range' 17065 452).all (C18.nodeOK G18) = true :=
  all_comb q65_8 p65_9 (by norm_num) (by norm_num)

theorem q65_10 : (List.range' 17065 501).all (C18.nodeOK G18) = true :=
  all_comb q65_9 p65_10 (by norm_num) (by norm_num)

theorem q65_11 : (List.range' 17065 543).all (C18.nodeOK G18) = true :=
  all_comb q65_10 p65_11 (by norm_num) (by norm_num)

theorem q65_12 : (List.range' 17065 588).all (C18.nodeOK G18) = true :=
  all_comb q65_11 p65_12 (by norm_num) (by norm_num)

theorem q65_13 : (List.range' 17065 631).all (C18.nodeOK G18) = true :=
  all_comb q65_12 p65_13 (by norm_num) (by norm_num)

theorem q65_14 : (List.range' 17065 701).all (C18.nodeOK G18) = true :=
  all_comb q65_13 p65_14 (by norm_num) (by norm_num)

theorem q65_15 : (List.range' 17065 752).all (C18.nodeOK G18) = true :=
  all_comb q65_14 p65_15 (by norm_num) (by norm_num)

theorem q65_16 : (List.range' 17065 770).all (C18.nodeOK G18) = true :=
  all_comb q65_15 p65_16 (by norm_num) (by norm_num)

theorem q65_17 : (List.range' 17065 819).all (C18.nodeOK G18) = true :=
  all_comb q65_16 p65_17 (by norm_num) (by norm_num)

theorem q65_18 : (List.range' 17065 880).all (C18.nodeOK G18) = true :=
  all_comb q65_17 p65_18 (by norm_num) (by norm_num)

theorem q65_19 : (List.range' 17065 924).all (C18.nodeOK G18) = true :=
  all_comb q65_18 p65_19 (by norm_num) (by norm_num)

theorem q65_20 : (List.range' 17065 968).all (C18.nodeOK G18) = true :=
  all_comb q65_19 p65_20 (by norm_num) (by norm_num)

theorem q65_21 : (List.range' 17065 1031).all (C18.nodeOK G18) = true :=
  all_comb q65_20 p65_21 (by norm_num) (by norm_num)

theorem q65_22 : (List.range' 17065 1057).all (C18.nodeOK G18) = true :=
  all_comb q65_21 p65_22 (by norm_num) (by norm_num)

theorem q65_23 : (List.range' 17065 1093).all (C18.nodeOK G18) = true :=
  all_comb q65_22 p65_23 (by norm_num) (by norm_num)

theorem q65_24 : (List.range' 17065 1124).all (C18.nodeOK G18) = true :=
  all_comb q65_23 p65_24 (by norm_num) (by norm_num)

theorem q65_25 : (List.range' 17065 1146).all (C18.nodeOK G18) = true :=
  all_comb q65_24 p65_25 (by norm_num) (by norm_num)

theorem q65_26 : (List.range' 17065 1197).all (C18.nodeOK G18) = true :=
  all_comb q65_25 p65_26 (by norm_num) (by norm_num)

theorem q65_27 : (List.range' 17065 1243).all (C18.nodeOK G18) = true :=
  all_comb q65_26 p65_27 (by norm_num) (by norm_num)

theorem q65_28 : (List.range' 17065 1270).all (C18.nodeOK G18) = true :=
  all_comb q65_27 p65_28 (by norm_num) (by norm_num)

theorem q65_29 : (List.range' 17065 1305).all (C18.nodeOK G18) = true :=
  all_comb q65_28 p65_29 (by norm_num) (by norm_num)

theorem q65_30 : (List.range' 17065 1324).all (C18.nodeOK G18) = true :=
  all_comb q65_29 p65_30 (by norm_num) (by norm_num)

theorem q65_31 : (List.range' 17065 1353).all (C18.nodeOK G18) = true :=
  all_comb q65_30 p65_31 (by norm_num) (by norm_num)

theorem q65_32 : (List.range' 17065 1387).all (C18.nodeOK G18) = true :=
  all_comb q65_31 p65_32 (by norm_num) (by norm_num)

theorem q65_33 : (List.range' 17065 1413).all (C18.nodeOK G18) = true :=
  all_comb q65_32 p65_33 (by norm_num) (by norm_num)

theorem q65_34 : (List.range' 17065 1473).all (C18.nodeOK G18) = true :=
  all_comb q65_33 p65_34 (by norm_num) (by norm_num)

theorem q65_35 : (List.range' 17065 1525).all (C18.nodeOK G18) = true :=
  all_comb q65_34 p65_35 (by norm_num) (by norm_num)

theorem q65_36 : (List.range' 17065 1550).all (C18.nodeOK G18) = true :=
  all_comb q65_35 p65_36 (by norm_num) (by norm_num)

theorem q65_37 : (List.range' 17065 1588).all (C18.nodeOK G18) = true :=
  all_comb q65_36 p65_37 (by norm_num) (by norm_num)

theorem q65_38 : (List.range' 17065 1605).all (C18.nodeOK G18) = true :=
  all_comb q65_37 p65_38 (by norm_num) (by norm_num)

theorem q65_39 : (List.range' 17065 1645).all (C18.nodeOK G18) = true :=
  all_comb q65_38 p65_39 (by norm_num) (by norm_num)

theorem q65_40 : (List.range' 17065 1684).all (C18.nodeOK G18) = true :=
  all_comb q65_39 p65_40 (by norm_num) (by norm_num)

theorem q65_41 : (List.range' 17065 1713).all (C18.nodeOK G18) = true :=
  all_comb q65_40 p65_41 (by norm_num) (by norm_num)

theorem q65_42 : (List.range' 17065 1751).all (C18.nodeOK G18) = true :=
  all_comb q65_41 p65_42 (by norm_num) (by norm_num)

theorem q65_43 : (List.range' 17065 1831).all (C18.nodeOK G18) = true :=
  all_comb q65_42 p65_43 (by norm_num) (by norm_num)

theorem q65_44 : (List.range' 17065 1906).all (C18.nodeOK G18) = true :=
  all_comb q65_43 p65_44 (by norm_num) (by norm_num)

theorem q65_45 : (List.range' 17065 1967).all (C18.nodeOK G18) = true :=
  all_comb q65_44 p65_45 (by norm_num) (by norm_num)

theorem q65_46 : (List.range' 17065 2032).all (C18.nodeOK G18) = true :=
  all_comb q65_45 p65_46 (by norm_num) (by norm_num)

theorem ok65 : (List.range' 17065 2032).all (C18.nodeOK G18) = true :=
  q65_46

end NormalNumbers.SqrtTwoRoutes.RunBudget18
