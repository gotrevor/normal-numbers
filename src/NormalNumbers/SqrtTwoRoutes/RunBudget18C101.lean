/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 98467..100830. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p101_0 : (List.range' 98467 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_1 : (List.range' 98491 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_2 : (List.range' 98520 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_3 : (List.range' 98568 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_4 : (List.range' 98624 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_5 : (List.range' 98658 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_6 : (List.range' 98713 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_7 : (List.range' 98778 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_8 : (List.range' 98813 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_9 : (List.range' 98853 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_10 : (List.range' 98920 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_11 : (List.range' 98977 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_12 : (List.range' 99031 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_13 : (List.range' 99092 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_14 : (List.range' 99130 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_15 : (List.range' 99171 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_16 : (List.range' 99203 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_17 : (List.range' 99265 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_18 : (List.range' 99311 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_19 : (List.range' 99329 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_20 : (List.range' 99375 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_21 : (List.range' 99412 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_22 : (List.range' 99462 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_23 : (List.range' 99510 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_24 : (List.range' 99570 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_25 : (List.range' 99601 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_26 : (List.range' 99638 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_27 : (List.range' 99690 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_28 : (List.range' 99744 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_29 : (List.range' 99785 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_30 : (List.range' 99832 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_31 : (List.range' 99881 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_32 : (List.range' 99929 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_33 : (List.range' 99972 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_34 : (List.range' 100025 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_35 : (List.range' 100077 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_36 : (List.range' 100130 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_37 : (List.range' 100187 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_38 : (List.range' 100259 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_39 : (List.range' 100309 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_40 : (List.range' 100383 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_41 : (List.range' 100418 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_42 : (List.range' 100458 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_43 : (List.range' 100526 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_44 : (List.range' 100596 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_45 : (List.range' 100658 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_46 : (List.range' 100722 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p101_47 : (List.range' 100763 68).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q101_0 : (List.range' 98467 24).all (C18.nodeOK G18) = true :=
  p101_0

theorem q101_1 : (List.range' 98467 53).all (C18.nodeOK G18) = true :=
  all_comb q101_0 p101_1 (by norm_num) (by norm_num)

theorem q101_2 : (List.range' 98467 101).all (C18.nodeOK G18) = true :=
  all_comb q101_1 p101_2 (by norm_num) (by norm_num)

theorem q101_3 : (List.range' 98467 157).all (C18.nodeOK G18) = true :=
  all_comb q101_2 p101_3 (by norm_num) (by norm_num)

theorem q101_4 : (List.range' 98467 191).all (C18.nodeOK G18) = true :=
  all_comb q101_3 p101_4 (by norm_num) (by norm_num)

theorem q101_5 : (List.range' 98467 246).all (C18.nodeOK G18) = true :=
  all_comb q101_4 p101_5 (by norm_num) (by norm_num)

theorem q101_6 : (List.range' 98467 311).all (C18.nodeOK G18) = true :=
  all_comb q101_5 p101_6 (by norm_num) (by norm_num)

theorem q101_7 : (List.range' 98467 346).all (C18.nodeOK G18) = true :=
  all_comb q101_6 p101_7 (by norm_num) (by norm_num)

theorem q101_8 : (List.range' 98467 386).all (C18.nodeOK G18) = true :=
  all_comb q101_7 p101_8 (by norm_num) (by norm_num)

theorem q101_9 : (List.range' 98467 453).all (C18.nodeOK G18) = true :=
  all_comb q101_8 p101_9 (by norm_num) (by norm_num)

theorem q101_10 : (List.range' 98467 510).all (C18.nodeOK G18) = true :=
  all_comb q101_9 p101_10 (by norm_num) (by norm_num)

theorem q101_11 : (List.range' 98467 564).all (C18.nodeOK G18) = true :=
  all_comb q101_10 p101_11 (by norm_num) (by norm_num)

theorem q101_12 : (List.range' 98467 625).all (C18.nodeOK G18) = true :=
  all_comb q101_11 p101_12 (by norm_num) (by norm_num)

theorem q101_13 : (List.range' 98467 663).all (C18.nodeOK G18) = true :=
  all_comb q101_12 p101_13 (by norm_num) (by norm_num)

theorem q101_14 : (List.range' 98467 704).all (C18.nodeOK G18) = true :=
  all_comb q101_13 p101_14 (by norm_num) (by norm_num)

theorem q101_15 : (List.range' 98467 736).all (C18.nodeOK G18) = true :=
  all_comb q101_14 p101_15 (by norm_num) (by norm_num)

theorem q101_16 : (List.range' 98467 798).all (C18.nodeOK G18) = true :=
  all_comb q101_15 p101_16 (by norm_num) (by norm_num)

theorem q101_17 : (List.range' 98467 844).all (C18.nodeOK G18) = true :=
  all_comb q101_16 p101_17 (by norm_num) (by norm_num)

theorem q101_18 : (List.range' 98467 862).all (C18.nodeOK G18) = true :=
  all_comb q101_17 p101_18 (by norm_num) (by norm_num)

theorem q101_19 : (List.range' 98467 908).all (C18.nodeOK G18) = true :=
  all_comb q101_18 p101_19 (by norm_num) (by norm_num)

theorem q101_20 : (List.range' 98467 945).all (C18.nodeOK G18) = true :=
  all_comb q101_19 p101_20 (by norm_num) (by norm_num)

theorem q101_21 : (List.range' 98467 995).all (C18.nodeOK G18) = true :=
  all_comb q101_20 p101_21 (by norm_num) (by norm_num)

theorem q101_22 : (List.range' 98467 1043).all (C18.nodeOK G18) = true :=
  all_comb q101_21 p101_22 (by norm_num) (by norm_num)

theorem q101_23 : (List.range' 98467 1103).all (C18.nodeOK G18) = true :=
  all_comb q101_22 p101_23 (by norm_num) (by norm_num)

theorem q101_24 : (List.range' 98467 1134).all (C18.nodeOK G18) = true :=
  all_comb q101_23 p101_24 (by norm_num) (by norm_num)

theorem q101_25 : (List.range' 98467 1171).all (C18.nodeOK G18) = true :=
  all_comb q101_24 p101_25 (by norm_num) (by norm_num)

theorem q101_26 : (List.range' 98467 1223).all (C18.nodeOK G18) = true :=
  all_comb q101_25 p101_26 (by norm_num) (by norm_num)

theorem q101_27 : (List.range' 98467 1277).all (C18.nodeOK G18) = true :=
  all_comb q101_26 p101_27 (by norm_num) (by norm_num)

theorem q101_28 : (List.range' 98467 1318).all (C18.nodeOK G18) = true :=
  all_comb q101_27 p101_28 (by norm_num) (by norm_num)

theorem q101_29 : (List.range' 98467 1365).all (C18.nodeOK G18) = true :=
  all_comb q101_28 p101_29 (by norm_num) (by norm_num)

theorem q101_30 : (List.range' 98467 1414).all (C18.nodeOK G18) = true :=
  all_comb q101_29 p101_30 (by norm_num) (by norm_num)

theorem q101_31 : (List.range' 98467 1462).all (C18.nodeOK G18) = true :=
  all_comb q101_30 p101_31 (by norm_num) (by norm_num)

theorem q101_32 : (List.range' 98467 1505).all (C18.nodeOK G18) = true :=
  all_comb q101_31 p101_32 (by norm_num) (by norm_num)

theorem q101_33 : (List.range' 98467 1558).all (C18.nodeOK G18) = true :=
  all_comb q101_32 p101_33 (by norm_num) (by norm_num)

theorem q101_34 : (List.range' 98467 1610).all (C18.nodeOK G18) = true :=
  all_comb q101_33 p101_34 (by norm_num) (by norm_num)

theorem q101_35 : (List.range' 98467 1663).all (C18.nodeOK G18) = true :=
  all_comb q101_34 p101_35 (by norm_num) (by norm_num)

theorem q101_36 : (List.range' 98467 1720).all (C18.nodeOK G18) = true :=
  all_comb q101_35 p101_36 (by norm_num) (by norm_num)

theorem q101_37 : (List.range' 98467 1792).all (C18.nodeOK G18) = true :=
  all_comb q101_36 p101_37 (by norm_num) (by norm_num)

theorem q101_38 : (List.range' 98467 1842).all (C18.nodeOK G18) = true :=
  all_comb q101_37 p101_38 (by norm_num) (by norm_num)

theorem q101_39 : (List.range' 98467 1916).all (C18.nodeOK G18) = true :=
  all_comb q101_38 p101_39 (by norm_num) (by norm_num)

theorem q101_40 : (List.range' 98467 1951).all (C18.nodeOK G18) = true :=
  all_comb q101_39 p101_40 (by norm_num) (by norm_num)

theorem q101_41 : (List.range' 98467 1991).all (C18.nodeOK G18) = true :=
  all_comb q101_40 p101_41 (by norm_num) (by norm_num)

theorem q101_42 : (List.range' 98467 2059).all (C18.nodeOK G18) = true :=
  all_comb q101_41 p101_42 (by norm_num) (by norm_num)

theorem q101_43 : (List.range' 98467 2129).all (C18.nodeOK G18) = true :=
  all_comb q101_42 p101_43 (by norm_num) (by norm_num)

theorem q101_44 : (List.range' 98467 2191).all (C18.nodeOK G18) = true :=
  all_comb q101_43 p101_44 (by norm_num) (by norm_num)

theorem q101_45 : (List.range' 98467 2255).all (C18.nodeOK G18) = true :=
  all_comb q101_44 p101_45 (by norm_num) (by norm_num)

theorem q101_46 : (List.range' 98467 2296).all (C18.nodeOK G18) = true :=
  all_comb q101_45 p101_46 (by norm_num) (by norm_num)

theorem q101_47 : (List.range' 98467 2364).all (C18.nodeOK G18) = true :=
  all_comb q101_46 p101_47 (by norm_num) (by norm_num)

theorem ok101 : (List.range' 98467 2364).all (C18.nodeOK G18) = true :=
  q101_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
