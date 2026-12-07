/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 112232..114638. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p107_0 : (List.range' 112232 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_1 : (List.range' 112294 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_2 : (List.range' 112349 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_3 : (List.range' 112396 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_4 : (List.range' 112428 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_5 : (List.range' 112465 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_6 : (List.range' 112502 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_7 : (List.range' 112542 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_8 : (List.range' 112583 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_9 : (List.range' 112605 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_10 : (List.range' 112654 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_11 : (List.range' 112698 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_12 : (List.range' 112765 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_13 : (List.range' 112822 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_14 : (List.range' 112881 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_15 : (List.range' 112912 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_16 : (List.range' 112987 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_17 : (List.range' 113037 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_18 : (List.range' 113097 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_19 : (List.range' 113141 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_20 : (List.range' 113179 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_21 : (List.range' 113243 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_22 : (List.range' 113309 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_23 : (List.range' 113341 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_24 : (List.range' 113393 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_25 : (List.range' 113428 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_26 : (List.range' 113498 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_27 : (List.range' 113532 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_28 : (List.range' 113606 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_29 : (List.range' 113657 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_30 : (List.range' 113705 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_31 : (List.range' 113744 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_32 : (List.range' 113792 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_33 : (List.range' 113828 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_34 : (List.range' 113876 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_35 : (List.range' 113932 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_36 : (List.range' 113980 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_37 : (List.range' 114040 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_38 : (List.range' 114089 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_39 : (List.range' 114151 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_40 : (List.range' 114203 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_41 : (List.range' 114257 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_42 : (List.range' 114299 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_43 : (List.range' 114342 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_44 : (List.range' 114374 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_45 : (List.range' 114423 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_46 : (List.range' 114486 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_47 : (List.range' 114536 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p107_48 : (List.range' 114604 35).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q107_0 : (List.range' 112232 62).all (C18.nodeOK G18) = true :=
  p107_0

theorem q107_1 : (List.range' 112232 117).all (C18.nodeOK G18) = true :=
  all_comb q107_0 p107_1 (by norm_num) (by norm_num)

theorem q107_2 : (List.range' 112232 164).all (C18.nodeOK G18) = true :=
  all_comb q107_1 p107_2 (by norm_num) (by norm_num)

theorem q107_3 : (List.range' 112232 196).all (C18.nodeOK G18) = true :=
  all_comb q107_2 p107_3 (by norm_num) (by norm_num)

theorem q107_4 : (List.range' 112232 233).all (C18.nodeOK G18) = true :=
  all_comb q107_3 p107_4 (by norm_num) (by norm_num)

theorem q107_5 : (List.range' 112232 270).all (C18.nodeOK G18) = true :=
  all_comb q107_4 p107_5 (by norm_num) (by norm_num)

theorem q107_6 : (List.range' 112232 310).all (C18.nodeOK G18) = true :=
  all_comb q107_5 p107_6 (by norm_num) (by norm_num)

theorem q107_7 : (List.range' 112232 351).all (C18.nodeOK G18) = true :=
  all_comb q107_6 p107_7 (by norm_num) (by norm_num)

theorem q107_8 : (List.range' 112232 373).all (C18.nodeOK G18) = true :=
  all_comb q107_7 p107_8 (by norm_num) (by norm_num)

theorem q107_9 : (List.range' 112232 422).all (C18.nodeOK G18) = true :=
  all_comb q107_8 p107_9 (by norm_num) (by norm_num)

theorem q107_10 : (List.range' 112232 466).all (C18.nodeOK G18) = true :=
  all_comb q107_9 p107_10 (by norm_num) (by norm_num)

theorem q107_11 : (List.range' 112232 533).all (C18.nodeOK G18) = true :=
  all_comb q107_10 p107_11 (by norm_num) (by norm_num)

theorem q107_12 : (List.range' 112232 590).all (C18.nodeOK G18) = true :=
  all_comb q107_11 p107_12 (by norm_num) (by norm_num)

theorem q107_13 : (List.range' 112232 649).all (C18.nodeOK G18) = true :=
  all_comb q107_12 p107_13 (by norm_num) (by norm_num)

theorem q107_14 : (List.range' 112232 680).all (C18.nodeOK G18) = true :=
  all_comb q107_13 p107_14 (by norm_num) (by norm_num)

theorem q107_15 : (List.range' 112232 755).all (C18.nodeOK G18) = true :=
  all_comb q107_14 p107_15 (by norm_num) (by norm_num)

theorem q107_16 : (List.range' 112232 805).all (C18.nodeOK G18) = true :=
  all_comb q107_15 p107_16 (by norm_num) (by norm_num)

theorem q107_17 : (List.range' 112232 865).all (C18.nodeOK G18) = true :=
  all_comb q107_16 p107_17 (by norm_num) (by norm_num)

theorem q107_18 : (List.range' 112232 909).all (C18.nodeOK G18) = true :=
  all_comb q107_17 p107_18 (by norm_num) (by norm_num)

theorem q107_19 : (List.range' 112232 947).all (C18.nodeOK G18) = true :=
  all_comb q107_18 p107_19 (by norm_num) (by norm_num)

theorem q107_20 : (List.range' 112232 1011).all (C18.nodeOK G18) = true :=
  all_comb q107_19 p107_20 (by norm_num) (by norm_num)

theorem q107_21 : (List.range' 112232 1077).all (C18.nodeOK G18) = true :=
  all_comb q107_20 p107_21 (by norm_num) (by norm_num)

theorem q107_22 : (List.range' 112232 1109).all (C18.nodeOK G18) = true :=
  all_comb q107_21 p107_22 (by norm_num) (by norm_num)

theorem q107_23 : (List.range' 112232 1161).all (C18.nodeOK G18) = true :=
  all_comb q107_22 p107_23 (by norm_num) (by norm_num)

theorem q107_24 : (List.range' 112232 1196).all (C18.nodeOK G18) = true :=
  all_comb q107_23 p107_24 (by norm_num) (by norm_num)

theorem q107_25 : (List.range' 112232 1266).all (C18.nodeOK G18) = true :=
  all_comb q107_24 p107_25 (by norm_num) (by norm_num)

theorem q107_26 : (List.range' 112232 1300).all (C18.nodeOK G18) = true :=
  all_comb q107_25 p107_26 (by norm_num) (by norm_num)

theorem q107_27 : (List.range' 112232 1374).all (C18.nodeOK G18) = true :=
  all_comb q107_26 p107_27 (by norm_num) (by norm_num)

theorem q107_28 : (List.range' 112232 1425).all (C18.nodeOK G18) = true :=
  all_comb q107_27 p107_28 (by norm_num) (by norm_num)

theorem q107_29 : (List.range' 112232 1473).all (C18.nodeOK G18) = true :=
  all_comb q107_28 p107_29 (by norm_num) (by norm_num)

theorem q107_30 : (List.range' 112232 1512).all (C18.nodeOK G18) = true :=
  all_comb q107_29 p107_30 (by norm_num) (by norm_num)

theorem q107_31 : (List.range' 112232 1560).all (C18.nodeOK G18) = true :=
  all_comb q107_30 p107_31 (by norm_num) (by norm_num)

theorem q107_32 : (List.range' 112232 1596).all (C18.nodeOK G18) = true :=
  all_comb q107_31 p107_32 (by norm_num) (by norm_num)

theorem q107_33 : (List.range' 112232 1644).all (C18.nodeOK G18) = true :=
  all_comb q107_32 p107_33 (by norm_num) (by norm_num)

theorem q107_34 : (List.range' 112232 1700).all (C18.nodeOK G18) = true :=
  all_comb q107_33 p107_34 (by norm_num) (by norm_num)

theorem q107_35 : (List.range' 112232 1748).all (C18.nodeOK G18) = true :=
  all_comb q107_34 p107_35 (by norm_num) (by norm_num)

theorem q107_36 : (List.range' 112232 1808).all (C18.nodeOK G18) = true :=
  all_comb q107_35 p107_36 (by norm_num) (by norm_num)

theorem q107_37 : (List.range' 112232 1857).all (C18.nodeOK G18) = true :=
  all_comb q107_36 p107_37 (by norm_num) (by norm_num)

theorem q107_38 : (List.range' 112232 1919).all (C18.nodeOK G18) = true :=
  all_comb q107_37 p107_38 (by norm_num) (by norm_num)

theorem q107_39 : (List.range' 112232 1971).all (C18.nodeOK G18) = true :=
  all_comb q107_38 p107_39 (by norm_num) (by norm_num)

theorem q107_40 : (List.range' 112232 2025).all (C18.nodeOK G18) = true :=
  all_comb q107_39 p107_40 (by norm_num) (by norm_num)

theorem q107_41 : (List.range' 112232 2067).all (C18.nodeOK G18) = true :=
  all_comb q107_40 p107_41 (by norm_num) (by norm_num)

theorem q107_42 : (List.range' 112232 2110).all (C18.nodeOK G18) = true :=
  all_comb q107_41 p107_42 (by norm_num) (by norm_num)

theorem q107_43 : (List.range' 112232 2142).all (C18.nodeOK G18) = true :=
  all_comb q107_42 p107_43 (by norm_num) (by norm_num)

theorem q107_44 : (List.range' 112232 2191).all (C18.nodeOK G18) = true :=
  all_comb q107_43 p107_44 (by norm_num) (by norm_num)

theorem q107_45 : (List.range' 112232 2254).all (C18.nodeOK G18) = true :=
  all_comb q107_44 p107_45 (by norm_num) (by norm_num)

theorem q107_46 : (List.range' 112232 2304).all (C18.nodeOK G18) = true :=
  all_comb q107_45 p107_46 (by norm_num) (by norm_num)

theorem q107_47 : (List.range' 112232 2372).all (C18.nodeOK G18) = true :=
  all_comb q107_46 p107_47 (by norm_num) (by norm_num)

theorem q107_48 : (List.range' 112232 2407).all (C18.nodeOK G18) = true :=
  all_comb q107_47 p107_48 (by norm_num) (by norm_num)

theorem ok107 : (List.range' 112232 2407).all (C18.nodeOK G18) = true :=
  q107_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
