/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 4962..7247. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p60_0 : (List.range' 4962 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_1 : (List.range' 5015 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_2 : (List.range' 5071 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_3 : (List.range' 5127 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_4 : (List.range' 5187 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_5 : (List.range' 5228 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_6 : (List.range' 5272 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_7 : (List.range' 5306 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_8 : (List.range' 5358 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_9 : (List.range' 5405 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_10 : (List.range' 5470 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_11 : (List.range' 5524 81).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_12 : (List.range' 5605 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_13 : (List.range' 5661 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_14 : (List.range' 5725 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_15 : (List.range' 5801 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_16 : (List.range' 5856 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_17 : (List.range' 5902 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_18 : (List.range' 5954 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_19 : (List.range' 6022 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_20 : (List.range' 6050 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_21 : (List.range' 6099 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_22 : (List.range' 6138 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_23 : (List.range' 6178 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_24 : (List.range' 6217 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_25 : (List.range' 6279 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_26 : (List.range' 6331 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_27 : (List.range' 6378 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_28 : (List.range' 6429 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_29 : (List.range' 6484 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_30 : (List.range' 6528 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_31 : (List.range' 6562 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_32 : (List.range' 6604 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_33 : (List.range' 6635 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_34 : (List.range' 6691 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_35 : (List.range' 6741 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_36 : (List.range' 6785 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_37 : (List.range' 6822 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_38 : (List.range' 6857 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_39 : (List.range' 6892 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_40 : (List.range' 6937 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_41 : (List.range' 6958 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_42 : (List.range' 7005 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_43 : (List.range' 7044 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_44 : (List.range' 7075 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_45 : (List.range' 7116 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_46 : (List.range' 7163 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p60_47 : (List.range' 7198 50).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q60_0 : (List.range' 4962 53).all (C18.nodeOK G18) = true :=
  p60_0

theorem q60_1 : (List.range' 4962 109).all (C18.nodeOK G18) = true :=
  all_comb q60_0 p60_1 (by norm_num) (by norm_num)

theorem q60_2 : (List.range' 4962 165).all (C18.nodeOK G18) = true :=
  all_comb q60_1 p60_2 (by norm_num) (by norm_num)

theorem q60_3 : (List.range' 4962 225).all (C18.nodeOK G18) = true :=
  all_comb q60_2 p60_3 (by norm_num) (by norm_num)

theorem q60_4 : (List.range' 4962 266).all (C18.nodeOK G18) = true :=
  all_comb q60_3 p60_4 (by norm_num) (by norm_num)

theorem q60_5 : (List.range' 4962 310).all (C18.nodeOK G18) = true :=
  all_comb q60_4 p60_5 (by norm_num) (by norm_num)

theorem q60_6 : (List.range' 4962 344).all (C18.nodeOK G18) = true :=
  all_comb q60_5 p60_6 (by norm_num) (by norm_num)

theorem q60_7 : (List.range' 4962 396).all (C18.nodeOK G18) = true :=
  all_comb q60_6 p60_7 (by norm_num) (by norm_num)

theorem q60_8 : (List.range' 4962 443).all (C18.nodeOK G18) = true :=
  all_comb q60_7 p60_8 (by norm_num) (by norm_num)

theorem q60_9 : (List.range' 4962 508).all (C18.nodeOK G18) = true :=
  all_comb q60_8 p60_9 (by norm_num) (by norm_num)

theorem q60_10 : (List.range' 4962 562).all (C18.nodeOK G18) = true :=
  all_comb q60_9 p60_10 (by norm_num) (by norm_num)

theorem q60_11 : (List.range' 4962 643).all (C18.nodeOK G18) = true :=
  all_comb q60_10 p60_11 (by norm_num) (by norm_num)

theorem q60_12 : (List.range' 4962 699).all (C18.nodeOK G18) = true :=
  all_comb q60_11 p60_12 (by norm_num) (by norm_num)

theorem q60_13 : (List.range' 4962 763).all (C18.nodeOK G18) = true :=
  all_comb q60_12 p60_13 (by norm_num) (by norm_num)

theorem q60_14 : (List.range' 4962 839).all (C18.nodeOK G18) = true :=
  all_comb q60_13 p60_14 (by norm_num) (by norm_num)

theorem q60_15 : (List.range' 4962 894).all (C18.nodeOK G18) = true :=
  all_comb q60_14 p60_15 (by norm_num) (by norm_num)

theorem q60_16 : (List.range' 4962 940).all (C18.nodeOK G18) = true :=
  all_comb q60_15 p60_16 (by norm_num) (by norm_num)

theorem q60_17 : (List.range' 4962 992).all (C18.nodeOK G18) = true :=
  all_comb q60_16 p60_17 (by norm_num) (by norm_num)

theorem q60_18 : (List.range' 4962 1060).all (C18.nodeOK G18) = true :=
  all_comb q60_17 p60_18 (by norm_num) (by norm_num)

theorem q60_19 : (List.range' 4962 1088).all (C18.nodeOK G18) = true :=
  all_comb q60_18 p60_19 (by norm_num) (by norm_num)

theorem q60_20 : (List.range' 4962 1137).all (C18.nodeOK G18) = true :=
  all_comb q60_19 p60_20 (by norm_num) (by norm_num)

theorem q60_21 : (List.range' 4962 1176).all (C18.nodeOK G18) = true :=
  all_comb q60_20 p60_21 (by norm_num) (by norm_num)

theorem q60_22 : (List.range' 4962 1216).all (C18.nodeOK G18) = true :=
  all_comb q60_21 p60_22 (by norm_num) (by norm_num)

theorem q60_23 : (List.range' 4962 1255).all (C18.nodeOK G18) = true :=
  all_comb q60_22 p60_23 (by norm_num) (by norm_num)

theorem q60_24 : (List.range' 4962 1317).all (C18.nodeOK G18) = true :=
  all_comb q60_23 p60_24 (by norm_num) (by norm_num)

theorem q60_25 : (List.range' 4962 1369).all (C18.nodeOK G18) = true :=
  all_comb q60_24 p60_25 (by norm_num) (by norm_num)

theorem q60_26 : (List.range' 4962 1416).all (C18.nodeOK G18) = true :=
  all_comb q60_25 p60_26 (by norm_num) (by norm_num)

theorem q60_27 : (List.range' 4962 1467).all (C18.nodeOK G18) = true :=
  all_comb q60_26 p60_27 (by norm_num) (by norm_num)

theorem q60_28 : (List.range' 4962 1522).all (C18.nodeOK G18) = true :=
  all_comb q60_27 p60_28 (by norm_num) (by norm_num)

theorem q60_29 : (List.range' 4962 1566).all (C18.nodeOK G18) = true :=
  all_comb q60_28 p60_29 (by norm_num) (by norm_num)

theorem q60_30 : (List.range' 4962 1600).all (C18.nodeOK G18) = true :=
  all_comb q60_29 p60_30 (by norm_num) (by norm_num)

theorem q60_31 : (List.range' 4962 1642).all (C18.nodeOK G18) = true :=
  all_comb q60_30 p60_31 (by norm_num) (by norm_num)

theorem q60_32 : (List.range' 4962 1673).all (C18.nodeOK G18) = true :=
  all_comb q60_31 p60_32 (by norm_num) (by norm_num)

theorem q60_33 : (List.range' 4962 1729).all (C18.nodeOK G18) = true :=
  all_comb q60_32 p60_33 (by norm_num) (by norm_num)

theorem q60_34 : (List.range' 4962 1779).all (C18.nodeOK G18) = true :=
  all_comb q60_33 p60_34 (by norm_num) (by norm_num)

theorem q60_35 : (List.range' 4962 1823).all (C18.nodeOK G18) = true :=
  all_comb q60_34 p60_35 (by norm_num) (by norm_num)

theorem q60_36 : (List.range' 4962 1860).all (C18.nodeOK G18) = true :=
  all_comb q60_35 p60_36 (by norm_num) (by norm_num)

theorem q60_37 : (List.range' 4962 1895).all (C18.nodeOK G18) = true :=
  all_comb q60_36 p60_37 (by norm_num) (by norm_num)

theorem q60_38 : (List.range' 4962 1930).all (C18.nodeOK G18) = true :=
  all_comb q60_37 p60_38 (by norm_num) (by norm_num)

theorem q60_39 : (List.range' 4962 1975).all (C18.nodeOK G18) = true :=
  all_comb q60_38 p60_39 (by norm_num) (by norm_num)

theorem q60_40 : (List.range' 4962 1996).all (C18.nodeOK G18) = true :=
  all_comb q60_39 p60_40 (by norm_num) (by norm_num)

theorem q60_41 : (List.range' 4962 2043).all (C18.nodeOK G18) = true :=
  all_comb q60_40 p60_41 (by norm_num) (by norm_num)

theorem q60_42 : (List.range' 4962 2082).all (C18.nodeOK G18) = true :=
  all_comb q60_41 p60_42 (by norm_num) (by norm_num)

theorem q60_43 : (List.range' 4962 2113).all (C18.nodeOK G18) = true :=
  all_comb q60_42 p60_43 (by norm_num) (by norm_num)

theorem q60_44 : (List.range' 4962 2154).all (C18.nodeOK G18) = true :=
  all_comb q60_43 p60_44 (by norm_num) (by norm_num)

theorem q60_45 : (List.range' 4962 2201).all (C18.nodeOK G18) = true :=
  all_comb q60_44 p60_45 (by norm_num) (by norm_num)

theorem q60_46 : (List.range' 4962 2236).all (C18.nodeOK G18) = true :=
  all_comb q60_45 p60_46 (by norm_num) (by norm_num)

theorem q60_47 : (List.range' 4962 2286).all (C18.nodeOK G18) = true :=
  all_comb q60_46 p60_47 (by norm_num) (by norm_num)

theorem ok60 : (List.range' 4962 2286).all (C18.nodeOK G18) = true :=
  q60_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
