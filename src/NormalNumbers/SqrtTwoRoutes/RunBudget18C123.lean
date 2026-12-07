/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 149214..152113. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p123_0 : (List.range' 149214 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_1 : (List.range' 149272 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_2 : (List.range' 149334 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_3 : (List.range' 149397 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_4 : (List.range' 149459 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_5 : (List.range' 149521 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_6 : (List.range' 149587 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_7 : (List.range' 149642 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_8 : (List.range' 149705 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_9 : (List.range' 149774 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_10 : (List.range' 149830 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_11 : (List.range' 149857 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_12 : (List.range' 149930 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_13 : (List.range' 149975 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_14 : (List.range' 150020 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_15 : (List.range' 150058 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_16 : (List.range' 150117 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_17 : (List.range' 150173 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_18 : (List.range' 150237 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_19 : (List.range' 150285 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_20 : (List.range' 150329 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_21 : (List.range' 150403 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_22 : (List.range' 150473 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_23 : (List.range' 150521 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_24 : (List.range' 150580 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_25 : (List.range' 150649 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_26 : (List.range' 150707 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_27 : (List.range' 150762 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_28 : (List.range' 150830 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_29 : (List.range' 150880 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_30 : (List.range' 150960 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_31 : (List.range' 151013 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_32 : (List.range' 151076 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_33 : (List.range' 151138 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_34 : (List.range' 151185 91).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_35 : (List.range' 151276 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_36 : (List.range' 151341 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_37 : (List.range' 151398 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_38 : (List.range' 151464 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_39 : (List.range' 151518 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_40 : (List.range' 151576 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_41 : (List.range' 151643 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_42 : (List.range' 151705 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_43 : (List.range' 151787 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_44 : (List.range' 151854 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_45 : (List.range' 151922 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_46 : (List.range' 151982 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_47 : (List.range' 152032 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p123_48 : (List.range' 152080 34).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q123_0 : (List.range' 149214 58).all (C18.nodeOK G18) = true :=
  p123_0

theorem q123_1 : (List.range' 149214 120).all (C18.nodeOK G18) = true :=
  all_comb q123_0 p123_1 (by norm_num) (by norm_num)

theorem q123_2 : (List.range' 149214 183).all (C18.nodeOK G18) = true :=
  all_comb q123_1 p123_2 (by norm_num) (by norm_num)

theorem q123_3 : (List.range' 149214 245).all (C18.nodeOK G18) = true :=
  all_comb q123_2 p123_3 (by norm_num) (by norm_num)

theorem q123_4 : (List.range' 149214 307).all (C18.nodeOK G18) = true :=
  all_comb q123_3 p123_4 (by norm_num) (by norm_num)

theorem q123_5 : (List.range' 149214 373).all (C18.nodeOK G18) = true :=
  all_comb q123_4 p123_5 (by norm_num) (by norm_num)

theorem q123_6 : (List.range' 149214 428).all (C18.nodeOK G18) = true :=
  all_comb q123_5 p123_6 (by norm_num) (by norm_num)

theorem q123_7 : (List.range' 149214 491).all (C18.nodeOK G18) = true :=
  all_comb q123_6 p123_7 (by norm_num) (by norm_num)

theorem q123_8 : (List.range' 149214 560).all (C18.nodeOK G18) = true :=
  all_comb q123_7 p123_8 (by norm_num) (by norm_num)

theorem q123_9 : (List.range' 149214 616).all (C18.nodeOK G18) = true :=
  all_comb q123_8 p123_9 (by norm_num) (by norm_num)

theorem q123_10 : (List.range' 149214 643).all (C18.nodeOK G18) = true :=
  all_comb q123_9 p123_10 (by norm_num) (by norm_num)

theorem q123_11 : (List.range' 149214 716).all (C18.nodeOK G18) = true :=
  all_comb q123_10 p123_11 (by norm_num) (by norm_num)

theorem q123_12 : (List.range' 149214 761).all (C18.nodeOK G18) = true :=
  all_comb q123_11 p123_12 (by norm_num) (by norm_num)

theorem q123_13 : (List.range' 149214 806).all (C18.nodeOK G18) = true :=
  all_comb q123_12 p123_13 (by norm_num) (by norm_num)

theorem q123_14 : (List.range' 149214 844).all (C18.nodeOK G18) = true :=
  all_comb q123_13 p123_14 (by norm_num) (by norm_num)

theorem q123_15 : (List.range' 149214 903).all (C18.nodeOK G18) = true :=
  all_comb q123_14 p123_15 (by norm_num) (by norm_num)

theorem q123_16 : (List.range' 149214 959).all (C18.nodeOK G18) = true :=
  all_comb q123_15 p123_16 (by norm_num) (by norm_num)

theorem q123_17 : (List.range' 149214 1023).all (C18.nodeOK G18) = true :=
  all_comb q123_16 p123_17 (by norm_num) (by norm_num)

theorem q123_18 : (List.range' 149214 1071).all (C18.nodeOK G18) = true :=
  all_comb q123_17 p123_18 (by norm_num) (by norm_num)

theorem q123_19 : (List.range' 149214 1115).all (C18.nodeOK G18) = true :=
  all_comb q123_18 p123_19 (by norm_num) (by norm_num)

theorem q123_20 : (List.range' 149214 1189).all (C18.nodeOK G18) = true :=
  all_comb q123_19 p123_20 (by norm_num) (by norm_num)

theorem q123_21 : (List.range' 149214 1259).all (C18.nodeOK G18) = true :=
  all_comb q123_20 p123_21 (by norm_num) (by norm_num)

theorem q123_22 : (List.range' 149214 1307).all (C18.nodeOK G18) = true :=
  all_comb q123_21 p123_22 (by norm_num) (by norm_num)

theorem q123_23 : (List.range' 149214 1366).all (C18.nodeOK G18) = true :=
  all_comb q123_22 p123_23 (by norm_num) (by norm_num)

theorem q123_24 : (List.range' 149214 1435).all (C18.nodeOK G18) = true :=
  all_comb q123_23 p123_24 (by norm_num) (by norm_num)

theorem q123_25 : (List.range' 149214 1493).all (C18.nodeOK G18) = true :=
  all_comb q123_24 p123_25 (by norm_num) (by norm_num)

theorem q123_26 : (List.range' 149214 1548).all (C18.nodeOK G18) = true :=
  all_comb q123_25 p123_26 (by norm_num) (by norm_num)

theorem q123_27 : (List.range' 149214 1616).all (C18.nodeOK G18) = true :=
  all_comb q123_26 p123_27 (by norm_num) (by norm_num)

theorem q123_28 : (List.range' 149214 1666).all (C18.nodeOK G18) = true :=
  all_comb q123_27 p123_28 (by norm_num) (by norm_num)

theorem q123_29 : (List.range' 149214 1746).all (C18.nodeOK G18) = true :=
  all_comb q123_28 p123_29 (by norm_num) (by norm_num)

theorem q123_30 : (List.range' 149214 1799).all (C18.nodeOK G18) = true :=
  all_comb q123_29 p123_30 (by norm_num) (by norm_num)

theorem q123_31 : (List.range' 149214 1862).all (C18.nodeOK G18) = true :=
  all_comb q123_30 p123_31 (by norm_num) (by norm_num)

theorem q123_32 : (List.range' 149214 1924).all (C18.nodeOK G18) = true :=
  all_comb q123_31 p123_32 (by norm_num) (by norm_num)

theorem q123_33 : (List.range' 149214 1971).all (C18.nodeOK G18) = true :=
  all_comb q123_32 p123_33 (by norm_num) (by norm_num)

theorem q123_34 : (List.range' 149214 2062).all (C18.nodeOK G18) = true :=
  all_comb q123_33 p123_34 (by norm_num) (by norm_num)

theorem q123_35 : (List.range' 149214 2127).all (C18.nodeOK G18) = true :=
  all_comb q123_34 p123_35 (by norm_num) (by norm_num)

theorem q123_36 : (List.range' 149214 2184).all (C18.nodeOK G18) = true :=
  all_comb q123_35 p123_36 (by norm_num) (by norm_num)

theorem q123_37 : (List.range' 149214 2250).all (C18.nodeOK G18) = true :=
  all_comb q123_36 p123_37 (by norm_num) (by norm_num)

theorem q123_38 : (List.range' 149214 2304).all (C18.nodeOK G18) = true :=
  all_comb q123_37 p123_38 (by norm_num) (by norm_num)

theorem q123_39 : (List.range' 149214 2362).all (C18.nodeOK G18) = true :=
  all_comb q123_38 p123_39 (by norm_num) (by norm_num)

theorem q123_40 : (List.range' 149214 2429).all (C18.nodeOK G18) = true :=
  all_comb q123_39 p123_40 (by norm_num) (by norm_num)

theorem q123_41 : (List.range' 149214 2491).all (C18.nodeOK G18) = true :=
  all_comb q123_40 p123_41 (by norm_num) (by norm_num)

theorem q123_42 : (List.range' 149214 2573).all (C18.nodeOK G18) = true :=
  all_comb q123_41 p123_42 (by norm_num) (by norm_num)

theorem q123_43 : (List.range' 149214 2640).all (C18.nodeOK G18) = true :=
  all_comb q123_42 p123_43 (by norm_num) (by norm_num)

theorem q123_44 : (List.range' 149214 2708).all (C18.nodeOK G18) = true :=
  all_comb q123_43 p123_44 (by norm_num) (by norm_num)

theorem q123_45 : (List.range' 149214 2768).all (C18.nodeOK G18) = true :=
  all_comb q123_44 p123_45 (by norm_num) (by norm_num)

theorem q123_46 : (List.range' 149214 2818).all (C18.nodeOK G18) = true :=
  all_comb q123_45 p123_46 (by norm_num) (by norm_num)

theorem q123_47 : (List.range' 149214 2866).all (C18.nodeOK G18) = true :=
  all_comb q123_46 p123_47 (by norm_num) (by norm_num)

theorem q123_48 : (List.range' 149214 2900).all (C18.nodeOK G18) = true :=
  all_comb q123_47 p123_48 (by norm_num) (by norm_num)

theorem ok123 : (List.range' 149214 2900).all (C18.nodeOK G18) = true :=
  q123_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
