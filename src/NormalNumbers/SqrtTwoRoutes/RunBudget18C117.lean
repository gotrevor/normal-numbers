/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 135124..137371. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p117_0 : (List.range' 135124 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_1 : (List.range' 135165 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_2 : (List.range' 135210 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_3 : (List.range' 135246 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_4 : (List.range' 135300 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_5 : (List.range' 135326 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_6 : (List.range' 135352 17).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_7 : (List.range' 135369 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_8 : (List.range' 135431 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_9 : (List.range' 135494 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_10 : (List.range' 135536 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_11 : (List.range' 135588 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_12 : (List.range' 135622 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_13 : (List.range' 135659 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_14 : (List.range' 135702 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_15 : (List.range' 135755 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_16 : (List.range' 135821 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_17 : (List.range' 135858 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_18 : (List.range' 135905 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_19 : (List.range' 135961 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_20 : (List.range' 136007 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_21 : (List.range' 136036 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_22 : (List.range' 136079 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_23 : (List.range' 136143 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_24 : (List.range' 136179 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_25 : (List.range' 136224 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_26 : (List.range' 136280 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_27 : (List.range' 136328 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_28 : (List.range' 136375 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_29 : (List.range' 136421 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_30 : (List.range' 136480 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_31 : (List.range' 136526 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_32 : (List.range' 136560 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_33 : (List.range' 136617 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_34 : (List.range' 136647 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_35 : (List.range' 136690 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_36 : (List.range' 136735 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_37 : (List.range' 136782 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_38 : (List.range' 136841 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_39 : (List.range' 136901 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_40 : (List.range' 136952 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_41 : (List.range' 137020 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_42 : (List.range' 137059 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_43 : (List.range' 137094 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_44 : (List.range' 137145 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_45 : (List.range' 137227 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_46 : (List.range' 137285 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_47 : (List.range' 137328 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p117_48 : (List.range' 137367 5).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q117_0 : (List.range' 135124 41).all (C18.nodeOK G18) = true :=
  p117_0

theorem q117_1 : (List.range' 135124 86).all (C18.nodeOK G18) = true :=
  all_comb q117_0 p117_1 (by norm_num) (by norm_num)

theorem q117_2 : (List.range' 135124 122).all (C18.nodeOK G18) = true :=
  all_comb q117_1 p117_2 (by norm_num) (by norm_num)

theorem q117_3 : (List.range' 135124 176).all (C18.nodeOK G18) = true :=
  all_comb q117_2 p117_3 (by norm_num) (by norm_num)

theorem q117_4 : (List.range' 135124 202).all (C18.nodeOK G18) = true :=
  all_comb q117_3 p117_4 (by norm_num) (by norm_num)

theorem q117_5 : (List.range' 135124 228).all (C18.nodeOK G18) = true :=
  all_comb q117_4 p117_5 (by norm_num) (by norm_num)

theorem q117_6 : (List.range' 135124 245).all (C18.nodeOK G18) = true :=
  all_comb q117_5 p117_6 (by norm_num) (by norm_num)

theorem q117_7 : (List.range' 135124 307).all (C18.nodeOK G18) = true :=
  all_comb q117_6 p117_7 (by norm_num) (by norm_num)

theorem q117_8 : (List.range' 135124 370).all (C18.nodeOK G18) = true :=
  all_comb q117_7 p117_8 (by norm_num) (by norm_num)

theorem q117_9 : (List.range' 135124 412).all (C18.nodeOK G18) = true :=
  all_comb q117_8 p117_9 (by norm_num) (by norm_num)

theorem q117_10 : (List.range' 135124 464).all (C18.nodeOK G18) = true :=
  all_comb q117_9 p117_10 (by norm_num) (by norm_num)

theorem q117_11 : (List.range' 135124 498).all (C18.nodeOK G18) = true :=
  all_comb q117_10 p117_11 (by norm_num) (by norm_num)

theorem q117_12 : (List.range' 135124 535).all (C18.nodeOK G18) = true :=
  all_comb q117_11 p117_12 (by norm_num) (by norm_num)

theorem q117_13 : (List.range' 135124 578).all (C18.nodeOK G18) = true :=
  all_comb q117_12 p117_13 (by norm_num) (by norm_num)

theorem q117_14 : (List.range' 135124 631).all (C18.nodeOK G18) = true :=
  all_comb q117_13 p117_14 (by norm_num) (by norm_num)

theorem q117_15 : (List.range' 135124 697).all (C18.nodeOK G18) = true :=
  all_comb q117_14 p117_15 (by norm_num) (by norm_num)

theorem q117_16 : (List.range' 135124 734).all (C18.nodeOK G18) = true :=
  all_comb q117_15 p117_16 (by norm_num) (by norm_num)

theorem q117_17 : (List.range' 135124 781).all (C18.nodeOK G18) = true :=
  all_comb q117_16 p117_17 (by norm_num) (by norm_num)

theorem q117_18 : (List.range' 135124 837).all (C18.nodeOK G18) = true :=
  all_comb q117_17 p117_18 (by norm_num) (by norm_num)

theorem q117_19 : (List.range' 135124 883).all (C18.nodeOK G18) = true :=
  all_comb q117_18 p117_19 (by norm_num) (by norm_num)

theorem q117_20 : (List.range' 135124 912).all (C18.nodeOK G18) = true :=
  all_comb q117_19 p117_20 (by norm_num) (by norm_num)

theorem q117_21 : (List.range' 135124 955).all (C18.nodeOK G18) = true :=
  all_comb q117_20 p117_21 (by norm_num) (by norm_num)

theorem q117_22 : (List.range' 135124 1019).all (C18.nodeOK G18) = true :=
  all_comb q117_21 p117_22 (by norm_num) (by norm_num)

theorem q117_23 : (List.range' 135124 1055).all (C18.nodeOK G18) = true :=
  all_comb q117_22 p117_23 (by norm_num) (by norm_num)

theorem q117_24 : (List.range' 135124 1100).all (C18.nodeOK G18) = true :=
  all_comb q117_23 p117_24 (by norm_num) (by norm_num)

theorem q117_25 : (List.range' 135124 1156).all (C18.nodeOK G18) = true :=
  all_comb q117_24 p117_25 (by norm_num) (by norm_num)

theorem q117_26 : (List.range' 135124 1204).all (C18.nodeOK G18) = true :=
  all_comb q117_25 p117_26 (by norm_num) (by norm_num)

theorem q117_27 : (List.range' 135124 1251).all (C18.nodeOK G18) = true :=
  all_comb q117_26 p117_27 (by norm_num) (by norm_num)

theorem q117_28 : (List.range' 135124 1297).all (C18.nodeOK G18) = true :=
  all_comb q117_27 p117_28 (by norm_num) (by norm_num)

theorem q117_29 : (List.range' 135124 1356).all (C18.nodeOK G18) = true :=
  all_comb q117_28 p117_29 (by norm_num) (by norm_num)

theorem q117_30 : (List.range' 135124 1402).all (C18.nodeOK G18) = true :=
  all_comb q117_29 p117_30 (by norm_num) (by norm_num)

theorem q117_31 : (List.range' 135124 1436).all (C18.nodeOK G18) = true :=
  all_comb q117_30 p117_31 (by norm_num) (by norm_num)

theorem q117_32 : (List.range' 135124 1493).all (C18.nodeOK G18) = true :=
  all_comb q117_31 p117_32 (by norm_num) (by norm_num)

theorem q117_33 : (List.range' 135124 1523).all (C18.nodeOK G18) = true :=
  all_comb q117_32 p117_33 (by norm_num) (by norm_num)

theorem q117_34 : (List.range' 135124 1566).all (C18.nodeOK G18) = true :=
  all_comb q117_33 p117_34 (by norm_num) (by norm_num)

theorem q117_35 : (List.range' 135124 1611).all (C18.nodeOK G18) = true :=
  all_comb q117_34 p117_35 (by norm_num) (by norm_num)

theorem q117_36 : (List.range' 135124 1658).all (C18.nodeOK G18) = true :=
  all_comb q117_35 p117_36 (by norm_num) (by norm_num)

theorem q117_37 : (List.range' 135124 1717).all (C18.nodeOK G18) = true :=
  all_comb q117_36 p117_37 (by norm_num) (by norm_num)

theorem q117_38 : (List.range' 135124 1777).all (C18.nodeOK G18) = true :=
  all_comb q117_37 p117_38 (by norm_num) (by norm_num)

theorem q117_39 : (List.range' 135124 1828).all (C18.nodeOK G18) = true :=
  all_comb q117_38 p117_39 (by norm_num) (by norm_num)

theorem q117_40 : (List.range' 135124 1896).all (C18.nodeOK G18) = true :=
  all_comb q117_39 p117_40 (by norm_num) (by norm_num)

theorem q117_41 : (List.range' 135124 1935).all (C18.nodeOK G18) = true :=
  all_comb q117_40 p117_41 (by norm_num) (by norm_num)

theorem q117_42 : (List.range' 135124 1970).all (C18.nodeOK G18) = true :=
  all_comb q117_41 p117_42 (by norm_num) (by norm_num)

theorem q117_43 : (List.range' 135124 2021).all (C18.nodeOK G18) = true :=
  all_comb q117_42 p117_43 (by norm_num) (by norm_num)

theorem q117_44 : (List.range' 135124 2103).all (C18.nodeOK G18) = true :=
  all_comb q117_43 p117_44 (by norm_num) (by norm_num)

theorem q117_45 : (List.range' 135124 2161).all (C18.nodeOK G18) = true :=
  all_comb q117_44 p117_45 (by norm_num) (by norm_num)

theorem q117_46 : (List.range' 135124 2204).all (C18.nodeOK G18) = true :=
  all_comb q117_45 p117_46 (by norm_num) (by norm_num)

theorem q117_47 : (List.range' 135124 2243).all (C18.nodeOK G18) = true :=
  all_comb q117_46 p117_47 (by norm_num) (by norm_num)

theorem q117_48 : (List.range' 135124 2248).all (C18.nodeOK G18) = true :=
  all_comb q117_47 p117_48 (by norm_num) (by norm_num)

theorem ok117 : (List.range' 135124 2248).all (C18.nodeOK G18) = true :=
  q117_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
