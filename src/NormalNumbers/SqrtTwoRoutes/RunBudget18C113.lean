/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 127120..129187. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p113_0 : (List.range' 127120 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_1 : (List.range' 127161 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_2 : (List.range' 127204 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_3 : (List.range' 127253 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_4 : (List.range' 127295 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_5 : (List.range' 127338 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_6 : (List.range' 127402 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_7 : (List.range' 127460 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_8 : (List.range' 127493 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_9 : (List.range' 127538 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_10 : (List.range' 127579 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_11 : (List.range' 127633 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_12 : (List.range' 127665 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_13 : (List.range' 127727 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_14 : (List.range' 127773 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_15 : (List.range' 127844 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_16 : (List.range' 127911 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_17 : (List.range' 127956 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_18 : (List.range' 128025 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_19 : (List.range' 128068 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_20 : (List.range' 128112 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_21 : (List.range' 128157 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_22 : (List.range' 128204 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_23 : (List.range' 128240 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_24 : (List.range' 128300 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_25 : (List.range' 128360 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_26 : (List.range' 128406 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_27 : (List.range' 128444 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_28 : (List.range' 128499 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_29 : (List.range' 128542 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_30 : (List.range' 128594 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_31 : (List.range' 128642 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_32 : (List.range' 128689 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_33 : (List.range' 128742 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_34 : (List.range' 128767 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_35 : (List.range' 128789 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_36 : (List.range' 128811 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_37 : (List.range' 128841 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_38 : (List.range' 128886 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_39 : (List.range' 128905 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_40 : (List.range' 128951 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_41 : (List.range' 128996 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_42 : (List.range' 129028 17).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_43 : (List.range' 129045 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_44 : (List.range' 129080 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_45 : (List.range' 129128 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_46 : (List.range' 129164 15).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p113_47 : (List.range' 129179 9).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q113_0 : (List.range' 127120 41).all (C18.nodeOK G18) = true :=
  p113_0

theorem q113_1 : (List.range' 127120 84).all (C18.nodeOK G18) = true :=
  all_comb q113_0 p113_1 (by norm_num) (by norm_num)

theorem q113_2 : (List.range' 127120 133).all (C18.nodeOK G18) = true :=
  all_comb q113_1 p113_2 (by norm_num) (by norm_num)

theorem q113_3 : (List.range' 127120 175).all (C18.nodeOK G18) = true :=
  all_comb q113_2 p113_3 (by norm_num) (by norm_num)

theorem q113_4 : (List.range' 127120 218).all (C18.nodeOK G18) = true :=
  all_comb q113_3 p113_4 (by norm_num) (by norm_num)

theorem q113_5 : (List.range' 127120 282).all (C18.nodeOK G18) = true :=
  all_comb q113_4 p113_5 (by norm_num) (by norm_num)

theorem q113_6 : (List.range' 127120 340).all (C18.nodeOK G18) = true :=
  all_comb q113_5 p113_6 (by norm_num) (by norm_num)

theorem q113_7 : (List.range' 127120 373).all (C18.nodeOK G18) = true :=
  all_comb q113_6 p113_7 (by norm_num) (by norm_num)

theorem q113_8 : (List.range' 127120 418).all (C18.nodeOK G18) = true :=
  all_comb q113_7 p113_8 (by norm_num) (by norm_num)

theorem q113_9 : (List.range' 127120 459).all (C18.nodeOK G18) = true :=
  all_comb q113_8 p113_9 (by norm_num) (by norm_num)

theorem q113_10 : (List.range' 127120 513).all (C18.nodeOK G18) = true :=
  all_comb q113_9 p113_10 (by norm_num) (by norm_num)

theorem q113_11 : (List.range' 127120 545).all (C18.nodeOK G18) = true :=
  all_comb q113_10 p113_11 (by norm_num) (by norm_num)

theorem q113_12 : (List.range' 127120 607).all (C18.nodeOK G18) = true :=
  all_comb q113_11 p113_12 (by norm_num) (by norm_num)

theorem q113_13 : (List.range' 127120 653).all (C18.nodeOK G18) = true :=
  all_comb q113_12 p113_13 (by norm_num) (by norm_num)

theorem q113_14 : (List.range' 127120 724).all (C18.nodeOK G18) = true :=
  all_comb q113_13 p113_14 (by norm_num) (by norm_num)

theorem q113_15 : (List.range' 127120 791).all (C18.nodeOK G18) = true :=
  all_comb q113_14 p113_15 (by norm_num) (by norm_num)

theorem q113_16 : (List.range' 127120 836).all (C18.nodeOK G18) = true :=
  all_comb q113_15 p113_16 (by norm_num) (by norm_num)

theorem q113_17 : (List.range' 127120 905).all (C18.nodeOK G18) = true :=
  all_comb q113_16 p113_17 (by norm_num) (by norm_num)

theorem q113_18 : (List.range' 127120 948).all (C18.nodeOK G18) = true :=
  all_comb q113_17 p113_18 (by norm_num) (by norm_num)

theorem q113_19 : (List.range' 127120 992).all (C18.nodeOK G18) = true :=
  all_comb q113_18 p113_19 (by norm_num) (by norm_num)

theorem q113_20 : (List.range' 127120 1037).all (C18.nodeOK G18) = true :=
  all_comb q113_19 p113_20 (by norm_num) (by norm_num)

theorem q113_21 : (List.range' 127120 1084).all (C18.nodeOK G18) = true :=
  all_comb q113_20 p113_21 (by norm_num) (by norm_num)

theorem q113_22 : (List.range' 127120 1120).all (C18.nodeOK G18) = true :=
  all_comb q113_21 p113_22 (by norm_num) (by norm_num)

theorem q113_23 : (List.range' 127120 1180).all (C18.nodeOK G18) = true :=
  all_comb q113_22 p113_23 (by norm_num) (by norm_num)

theorem q113_24 : (List.range' 127120 1240).all (C18.nodeOK G18) = true :=
  all_comb q113_23 p113_24 (by norm_num) (by norm_num)

theorem q113_25 : (List.range' 127120 1286).all (C18.nodeOK G18) = true :=
  all_comb q113_24 p113_25 (by norm_num) (by norm_num)

theorem q113_26 : (List.range' 127120 1324).all (C18.nodeOK G18) = true :=
  all_comb q113_25 p113_26 (by norm_num) (by norm_num)

theorem q113_27 : (List.range' 127120 1379).all (C18.nodeOK G18) = true :=
  all_comb q113_26 p113_27 (by norm_num) (by norm_num)

theorem q113_28 : (List.range' 127120 1422).all (C18.nodeOK G18) = true :=
  all_comb q113_27 p113_28 (by norm_num) (by norm_num)

theorem q113_29 : (List.range' 127120 1474).all (C18.nodeOK G18) = true :=
  all_comb q113_28 p113_29 (by norm_num) (by norm_num)

theorem q113_30 : (List.range' 127120 1522).all (C18.nodeOK G18) = true :=
  all_comb q113_29 p113_30 (by norm_num) (by norm_num)

theorem q113_31 : (List.range' 127120 1569).all (C18.nodeOK G18) = true :=
  all_comb q113_30 p113_31 (by norm_num) (by norm_num)

theorem q113_32 : (List.range' 127120 1622).all (C18.nodeOK G18) = true :=
  all_comb q113_31 p113_32 (by norm_num) (by norm_num)

theorem q113_33 : (List.range' 127120 1647).all (C18.nodeOK G18) = true :=
  all_comb q113_32 p113_33 (by norm_num) (by norm_num)

theorem q113_34 : (List.range' 127120 1669).all (C18.nodeOK G18) = true :=
  all_comb q113_33 p113_34 (by norm_num) (by norm_num)

theorem q113_35 : (List.range' 127120 1691).all (C18.nodeOK G18) = true :=
  all_comb q113_34 p113_35 (by norm_num) (by norm_num)

theorem q113_36 : (List.range' 127120 1721).all (C18.nodeOK G18) = true :=
  all_comb q113_35 p113_36 (by norm_num) (by norm_num)

theorem q113_37 : (List.range' 127120 1766).all (C18.nodeOK G18) = true :=
  all_comb q113_36 p113_37 (by norm_num) (by norm_num)

theorem q113_38 : (List.range' 127120 1785).all (C18.nodeOK G18) = true :=
  all_comb q113_37 p113_38 (by norm_num) (by norm_num)

theorem q113_39 : (List.range' 127120 1831).all (C18.nodeOK G18) = true :=
  all_comb q113_38 p113_39 (by norm_num) (by norm_num)

theorem q113_40 : (List.range' 127120 1876).all (C18.nodeOK G18) = true :=
  all_comb q113_39 p113_40 (by norm_num) (by norm_num)

theorem q113_41 : (List.range' 127120 1908).all (C18.nodeOK G18) = true :=
  all_comb q113_40 p113_41 (by norm_num) (by norm_num)

theorem q113_42 : (List.range' 127120 1925).all (C18.nodeOK G18) = true :=
  all_comb q113_41 p113_42 (by norm_num) (by norm_num)

theorem q113_43 : (List.range' 127120 1960).all (C18.nodeOK G18) = true :=
  all_comb q113_42 p113_43 (by norm_num) (by norm_num)

theorem q113_44 : (List.range' 127120 2008).all (C18.nodeOK G18) = true :=
  all_comb q113_43 p113_44 (by norm_num) (by norm_num)

theorem q113_45 : (List.range' 127120 2044).all (C18.nodeOK G18) = true :=
  all_comb q113_44 p113_45 (by norm_num) (by norm_num)

theorem q113_46 : (List.range' 127120 2059).all (C18.nodeOK G18) = true :=
  all_comb q113_45 p113_46 (by norm_num) (by norm_num)

theorem q113_47 : (List.range' 127120 2068).all (C18.nodeOK G18) = true :=
  all_comb q113_46 p113_47 (by norm_num) (by norm_num)

theorem ok113 : (List.range' 127120 2068).all (C18.nodeOK G18) = true :=
  q113_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
