/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1027..1090. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p20_0 : (List.range' 1027 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_1 : (List.range' 1029 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_2 : (List.range' 1031 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_3 : (List.range' 1033 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_4 : (List.range' 1036 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_5 : (List.range' 1038 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_6 : (List.range' 1040 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_7 : (List.range' 1042 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_8 : (List.range' 1044 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_9 : (List.range' 1046 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_10 : (List.range' 1048 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_11 : (List.range' 1050 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_12 : (List.range' 1052 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_13 : (List.range' 1054 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_14 : (List.range' 1056 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_15 : (List.range' 1058 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_16 : (List.range' 1060 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_17 : (List.range' 1063 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_18 : (List.range' 1064 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_19 : (List.range' 1065 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_20 : (List.range' 1067 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_21 : (List.range' 1069 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_22 : (List.range' 1071 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_23 : (List.range' 1073 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_24 : (List.range' 1075 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_25 : (List.range' 1078 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_26 : (List.range' 1080 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_27 : (List.range' 1082 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_28 : (List.range' 1085 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_29 : (List.range' 1087 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_30 : (List.range' 1088 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_31 : (List.range' 1089 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q20_0 : (List.range' 1027 2).all (C18.nodeOK G18) = true :=
  p20_0

theorem q20_1 : (List.range' 1027 4).all (C18.nodeOK G18) = true :=
  all_comb q20_0 p20_1 (by norm_num) (by norm_num)

theorem q20_2 : (List.range' 1027 6).all (C18.nodeOK G18) = true :=
  all_comb q20_1 p20_2 (by norm_num) (by norm_num)

theorem q20_3 : (List.range' 1027 9).all (C18.nodeOK G18) = true :=
  all_comb q20_2 p20_3 (by norm_num) (by norm_num)

theorem q20_4 : (List.range' 1027 11).all (C18.nodeOK G18) = true :=
  all_comb q20_3 p20_4 (by norm_num) (by norm_num)

theorem q20_5 : (List.range' 1027 13).all (C18.nodeOK G18) = true :=
  all_comb q20_4 p20_5 (by norm_num) (by norm_num)

theorem q20_6 : (List.range' 1027 15).all (C18.nodeOK G18) = true :=
  all_comb q20_5 p20_6 (by norm_num) (by norm_num)

theorem q20_7 : (List.range' 1027 17).all (C18.nodeOK G18) = true :=
  all_comb q20_6 p20_7 (by norm_num) (by norm_num)

theorem q20_8 : (List.range' 1027 19).all (C18.nodeOK G18) = true :=
  all_comb q20_7 p20_8 (by norm_num) (by norm_num)

theorem q20_9 : (List.range' 1027 21).all (C18.nodeOK G18) = true :=
  all_comb q20_8 p20_9 (by norm_num) (by norm_num)

theorem q20_10 : (List.range' 1027 23).all (C18.nodeOK G18) = true :=
  all_comb q20_9 p20_10 (by norm_num) (by norm_num)

theorem q20_11 : (List.range' 1027 25).all (C18.nodeOK G18) = true :=
  all_comb q20_10 p20_11 (by norm_num) (by norm_num)

theorem q20_12 : (List.range' 1027 27).all (C18.nodeOK G18) = true :=
  all_comb q20_11 p20_12 (by norm_num) (by norm_num)

theorem q20_13 : (List.range' 1027 29).all (C18.nodeOK G18) = true :=
  all_comb q20_12 p20_13 (by norm_num) (by norm_num)

theorem q20_14 : (List.range' 1027 31).all (C18.nodeOK G18) = true :=
  all_comb q20_13 p20_14 (by norm_num) (by norm_num)

theorem q20_15 : (List.range' 1027 33).all (C18.nodeOK G18) = true :=
  all_comb q20_14 p20_15 (by norm_num) (by norm_num)

theorem q20_16 : (List.range' 1027 36).all (C18.nodeOK G18) = true :=
  all_comb q20_15 p20_16 (by norm_num) (by norm_num)

theorem q20_17 : (List.range' 1027 37).all (C18.nodeOK G18) = true :=
  all_comb q20_16 p20_17 (by norm_num) (by norm_num)

theorem q20_18 : (List.range' 1027 38).all (C18.nodeOK G18) = true :=
  all_comb q20_17 p20_18 (by norm_num) (by norm_num)

theorem q20_19 : (List.range' 1027 40).all (C18.nodeOK G18) = true :=
  all_comb q20_18 p20_19 (by norm_num) (by norm_num)

theorem q20_20 : (List.range' 1027 42).all (C18.nodeOK G18) = true :=
  all_comb q20_19 p20_20 (by norm_num) (by norm_num)

theorem q20_21 : (List.range' 1027 44).all (C18.nodeOK G18) = true :=
  all_comb q20_20 p20_21 (by norm_num) (by norm_num)

theorem q20_22 : (List.range' 1027 46).all (C18.nodeOK G18) = true :=
  all_comb q20_21 p20_22 (by norm_num) (by norm_num)

theorem q20_23 : (List.range' 1027 48).all (C18.nodeOK G18) = true :=
  all_comb q20_22 p20_23 (by norm_num) (by norm_num)

theorem q20_24 : (List.range' 1027 51).all (C18.nodeOK G18) = true :=
  all_comb q20_23 p20_24 (by norm_num) (by norm_num)

theorem q20_25 : (List.range' 1027 53).all (C18.nodeOK G18) = true :=
  all_comb q20_24 p20_25 (by norm_num) (by norm_num)

theorem q20_26 : (List.range' 1027 55).all (C18.nodeOK G18) = true :=
  all_comb q20_25 p20_26 (by norm_num) (by norm_num)

theorem q20_27 : (List.range' 1027 58).all (C18.nodeOK G18) = true :=
  all_comb q20_26 p20_27 (by norm_num) (by norm_num)

theorem q20_28 : (List.range' 1027 60).all (C18.nodeOK G18) = true :=
  all_comb q20_27 p20_28 (by norm_num) (by norm_num)

theorem q20_29 : (List.range' 1027 61).all (C18.nodeOK G18) = true :=
  all_comb q20_28 p20_29 (by norm_num) (by norm_num)

theorem q20_30 : (List.range' 1027 62).all (C18.nodeOK G18) = true :=
  all_comb q20_29 p20_30 (by norm_num) (by norm_num)

theorem q20_31 : (List.range' 1027 64).all (C18.nodeOK G18) = true :=
  all_comb q20_30 p20_31 (by norm_num) (by norm_num)

theorem ok20 : (List.range' 1027 64).all (C18.nodeOK G18) = true :=
  q20_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
