/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 27051..29438. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p70_0 : (List.range' 27051 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_1 : (List.range' 27078 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_2 : (List.range' 27106 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_3 : (List.range' 27143 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_4 : (List.range' 27207 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_5 : (List.range' 27244 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_6 : (List.range' 27290 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_7 : (List.range' 27331 90).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_8 : (List.range' 27421 78).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_9 : (List.range' 27499 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_10 : (List.range' 27546 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_11 : (List.range' 27602 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_12 : (List.range' 27671 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_13 : (List.range' 27707 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_14 : (List.range' 27759 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_15 : (List.range' 27802 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_16 : (List.range' 27829 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_17 : (List.range' 27877 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_18 : (List.range' 27945 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_19 : (List.range' 28017 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_20 : (List.range' 28055 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_21 : (List.range' 28101 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_22 : (List.range' 28150 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_23 : (List.range' 28198 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_24 : (List.range' 28245 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_25 : (List.range' 28291 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_26 : (List.range' 28338 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_27 : (List.range' 28364 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_28 : (List.range' 28389 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_29 : (List.range' 28410 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_30 : (List.range' 28460 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_31 : (List.range' 28529 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_32 : (List.range' 28575 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_33 : (List.range' 28635 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_34 : (List.range' 28698 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_35 : (List.range' 28751 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_36 : (List.range' 28807 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_37 : (List.range' 28877 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_38 : (List.range' 28925 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_39 : (List.range' 28966 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_40 : (List.range' 29018 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_41 : (List.range' 29080 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_42 : (List.range' 29131 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_43 : (List.range' 29179 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_44 : (List.range' 29227 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_45 : (List.range' 29277 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_46 : (List.range' 29333 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_47 : (List.range' 29391 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p70_48 : (List.range' 29434 5).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q70_0 : (List.range' 27051 27).all (C18.nodeOK G18) = true :=
  p70_0

theorem q70_1 : (List.range' 27051 55).all (C18.nodeOK G18) = true :=
  all_comb q70_0 p70_1 (by norm_num) (by norm_num)

theorem q70_2 : (List.range' 27051 92).all (C18.nodeOK G18) = true :=
  all_comb q70_1 p70_2 (by norm_num) (by norm_num)

theorem q70_3 : (List.range' 27051 156).all (C18.nodeOK G18) = true :=
  all_comb q70_2 p70_3 (by norm_num) (by norm_num)

theorem q70_4 : (List.range' 27051 193).all (C18.nodeOK G18) = true :=
  all_comb q70_3 p70_4 (by norm_num) (by norm_num)

theorem q70_5 : (List.range' 27051 239).all (C18.nodeOK G18) = true :=
  all_comb q70_4 p70_5 (by norm_num) (by norm_num)

theorem q70_6 : (List.range' 27051 280).all (C18.nodeOK G18) = true :=
  all_comb q70_5 p70_6 (by norm_num) (by norm_num)

theorem q70_7 : (List.range' 27051 370).all (C18.nodeOK G18) = true :=
  all_comb q70_6 p70_7 (by norm_num) (by norm_num)

theorem q70_8 : (List.range' 27051 448).all (C18.nodeOK G18) = true :=
  all_comb q70_7 p70_8 (by norm_num) (by norm_num)

theorem q70_9 : (List.range' 27051 495).all (C18.nodeOK G18) = true :=
  all_comb q70_8 p70_9 (by norm_num) (by norm_num)

theorem q70_10 : (List.range' 27051 551).all (C18.nodeOK G18) = true :=
  all_comb q70_9 p70_10 (by norm_num) (by norm_num)

theorem q70_11 : (List.range' 27051 620).all (C18.nodeOK G18) = true :=
  all_comb q70_10 p70_11 (by norm_num) (by norm_num)

theorem q70_12 : (List.range' 27051 656).all (C18.nodeOK G18) = true :=
  all_comb q70_11 p70_12 (by norm_num) (by norm_num)

theorem q70_13 : (List.range' 27051 708).all (C18.nodeOK G18) = true :=
  all_comb q70_12 p70_13 (by norm_num) (by norm_num)

theorem q70_14 : (List.range' 27051 751).all (C18.nodeOK G18) = true :=
  all_comb q70_13 p70_14 (by norm_num) (by norm_num)

theorem q70_15 : (List.range' 27051 778).all (C18.nodeOK G18) = true :=
  all_comb q70_14 p70_15 (by norm_num) (by norm_num)

theorem q70_16 : (List.range' 27051 826).all (C18.nodeOK G18) = true :=
  all_comb q70_15 p70_16 (by norm_num) (by norm_num)

theorem q70_17 : (List.range' 27051 894).all (C18.nodeOK G18) = true :=
  all_comb q70_16 p70_17 (by norm_num) (by norm_num)

theorem q70_18 : (List.range' 27051 966).all (C18.nodeOK G18) = true :=
  all_comb q70_17 p70_18 (by norm_num) (by norm_num)

theorem q70_19 : (List.range' 27051 1004).all (C18.nodeOK G18) = true :=
  all_comb q70_18 p70_19 (by norm_num) (by norm_num)

theorem q70_20 : (List.range' 27051 1050).all (C18.nodeOK G18) = true :=
  all_comb q70_19 p70_20 (by norm_num) (by norm_num)

theorem q70_21 : (List.range' 27051 1099).all (C18.nodeOK G18) = true :=
  all_comb q70_20 p70_21 (by norm_num) (by norm_num)

theorem q70_22 : (List.range' 27051 1147).all (C18.nodeOK G18) = true :=
  all_comb q70_21 p70_22 (by norm_num) (by norm_num)

theorem q70_23 : (List.range' 27051 1194).all (C18.nodeOK G18) = true :=
  all_comb q70_22 p70_23 (by norm_num) (by norm_num)

theorem q70_24 : (List.range' 27051 1240).all (C18.nodeOK G18) = true :=
  all_comb q70_23 p70_24 (by norm_num) (by norm_num)

theorem q70_25 : (List.range' 27051 1287).all (C18.nodeOK G18) = true :=
  all_comb q70_24 p70_25 (by norm_num) (by norm_num)

theorem q70_26 : (List.range' 27051 1313).all (C18.nodeOK G18) = true :=
  all_comb q70_25 p70_26 (by norm_num) (by norm_num)

theorem q70_27 : (List.range' 27051 1338).all (C18.nodeOK G18) = true :=
  all_comb q70_26 p70_27 (by norm_num) (by norm_num)

theorem q70_28 : (List.range' 27051 1359).all (C18.nodeOK G18) = true :=
  all_comb q70_27 p70_28 (by norm_num) (by norm_num)

theorem q70_29 : (List.range' 27051 1409).all (C18.nodeOK G18) = true :=
  all_comb q70_28 p70_29 (by norm_num) (by norm_num)

theorem q70_30 : (List.range' 27051 1478).all (C18.nodeOK G18) = true :=
  all_comb q70_29 p70_30 (by norm_num) (by norm_num)

theorem q70_31 : (List.range' 27051 1524).all (C18.nodeOK G18) = true :=
  all_comb q70_30 p70_31 (by norm_num) (by norm_num)

theorem q70_32 : (List.range' 27051 1584).all (C18.nodeOK G18) = true :=
  all_comb q70_31 p70_32 (by norm_num) (by norm_num)

theorem q70_33 : (List.range' 27051 1647).all (C18.nodeOK G18) = true :=
  all_comb q70_32 p70_33 (by norm_num) (by norm_num)

theorem q70_34 : (List.range' 27051 1700).all (C18.nodeOK G18) = true :=
  all_comb q70_33 p70_34 (by norm_num) (by norm_num)

theorem q70_35 : (List.range' 27051 1756).all (C18.nodeOK G18) = true :=
  all_comb q70_34 p70_35 (by norm_num) (by norm_num)

theorem q70_36 : (List.range' 27051 1826).all (C18.nodeOK G18) = true :=
  all_comb q70_35 p70_36 (by norm_num) (by norm_num)

theorem q70_37 : (List.range' 27051 1874).all (C18.nodeOK G18) = true :=
  all_comb q70_36 p70_37 (by norm_num) (by norm_num)

theorem q70_38 : (List.range' 27051 1915).all (C18.nodeOK G18) = true :=
  all_comb q70_37 p70_38 (by norm_num) (by norm_num)

theorem q70_39 : (List.range' 27051 1967).all (C18.nodeOK G18) = true :=
  all_comb q70_38 p70_39 (by norm_num) (by norm_num)

theorem q70_40 : (List.range' 27051 2029).all (C18.nodeOK G18) = true :=
  all_comb q70_39 p70_40 (by norm_num) (by norm_num)

theorem q70_41 : (List.range' 27051 2080).all (C18.nodeOK G18) = true :=
  all_comb q70_40 p70_41 (by norm_num) (by norm_num)

theorem q70_42 : (List.range' 27051 2128).all (C18.nodeOK G18) = true :=
  all_comb q70_41 p70_42 (by norm_num) (by norm_num)

theorem q70_43 : (List.range' 27051 2176).all (C18.nodeOK G18) = true :=
  all_comb q70_42 p70_43 (by norm_num) (by norm_num)

theorem q70_44 : (List.range' 27051 2226).all (C18.nodeOK G18) = true :=
  all_comb q70_43 p70_44 (by norm_num) (by norm_num)

theorem q70_45 : (List.range' 27051 2282).all (C18.nodeOK G18) = true :=
  all_comb q70_44 p70_45 (by norm_num) (by norm_num)

theorem q70_46 : (List.range' 27051 2340).all (C18.nodeOK G18) = true :=
  all_comb q70_45 p70_46 (by norm_num) (by norm_num)

theorem q70_47 : (List.range' 27051 2383).all (C18.nodeOK G18) = true :=
  all_comb q70_46 p70_47 (by norm_num) (by norm_num)

theorem q70_48 : (List.range' 27051 2388).all (C18.nodeOK G18) = true :=
  all_comb q70_47 p70_48 (by norm_num) (by norm_num)

theorem ok70 : (List.range' 27051 2388).all (C18.nodeOK G18) = true :=
  q70_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
