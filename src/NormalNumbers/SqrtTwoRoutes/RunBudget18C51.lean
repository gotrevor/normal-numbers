/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2859..2903. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p51_0 : (List.range' 2859 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_1 : (List.range' 2861 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_2 : (List.range' 2863 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_3 : (List.range' 2865 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_4 : (List.range' 2867 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_5 : (List.range' 2868 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_6 : (List.range' 2869 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_7 : (List.range' 2870 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_8 : (List.range' 2873 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_9 : (List.range' 2874 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_10 : (List.range' 2876 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_11 : (List.range' 2877 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_12 : (List.range' 2879 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_13 : (List.range' 2882 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_14 : (List.range' 2884 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_15 : (List.range' 2886 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_16 : (List.range' 2887 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_17 : (List.range' 2889 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_18 : (List.range' 2891 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_19 : (List.range' 2893 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_20 : (List.range' 2895 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_21 : (List.range' 2896 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_22 : (List.range' 2897 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_23 : (List.range' 2898 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_24 : (List.range' 2900 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_25 : (List.range' 2901 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_26 : (List.range' 2902 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p51_27 : (List.range' 2903 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q51_0 : (List.range' 2859 2).all (C18.nodeOK G18) = true :=
  p51_0

theorem q51_1 : (List.range' 2859 4).all (C18.nodeOK G18) = true :=
  all_comb q51_0 p51_1 (by norm_num) (by norm_num)

theorem q51_2 : (List.range' 2859 6).all (C18.nodeOK G18) = true :=
  all_comb q51_1 p51_2 (by norm_num) (by norm_num)

theorem q51_3 : (List.range' 2859 8).all (C18.nodeOK G18) = true :=
  all_comb q51_2 p51_3 (by norm_num) (by norm_num)

theorem q51_4 : (List.range' 2859 9).all (C18.nodeOK G18) = true :=
  all_comb q51_3 p51_4 (by norm_num) (by norm_num)

theorem q51_5 : (List.range' 2859 10).all (C18.nodeOK G18) = true :=
  all_comb q51_4 p51_5 (by norm_num) (by norm_num)

theorem q51_6 : (List.range' 2859 11).all (C18.nodeOK G18) = true :=
  all_comb q51_5 p51_6 (by norm_num) (by norm_num)

theorem q51_7 : (List.range' 2859 14).all (C18.nodeOK G18) = true :=
  all_comb q51_6 p51_7 (by norm_num) (by norm_num)

theorem q51_8 : (List.range' 2859 15).all (C18.nodeOK G18) = true :=
  all_comb q51_7 p51_8 (by norm_num) (by norm_num)

theorem q51_9 : (List.range' 2859 17).all (C18.nodeOK G18) = true :=
  all_comb q51_8 p51_9 (by norm_num) (by norm_num)

theorem q51_10 : (List.range' 2859 18).all (C18.nodeOK G18) = true :=
  all_comb q51_9 p51_10 (by norm_num) (by norm_num)

theorem q51_11 : (List.range' 2859 20).all (C18.nodeOK G18) = true :=
  all_comb q51_10 p51_11 (by norm_num) (by norm_num)

theorem q51_12 : (List.range' 2859 23).all (C18.nodeOK G18) = true :=
  all_comb q51_11 p51_12 (by norm_num) (by norm_num)

theorem q51_13 : (List.range' 2859 25).all (C18.nodeOK G18) = true :=
  all_comb q51_12 p51_13 (by norm_num) (by norm_num)

theorem q51_14 : (List.range' 2859 27).all (C18.nodeOK G18) = true :=
  all_comb q51_13 p51_14 (by norm_num) (by norm_num)

theorem q51_15 : (List.range' 2859 28).all (C18.nodeOK G18) = true :=
  all_comb q51_14 p51_15 (by norm_num) (by norm_num)

theorem q51_16 : (List.range' 2859 30).all (C18.nodeOK G18) = true :=
  all_comb q51_15 p51_16 (by norm_num) (by norm_num)

theorem q51_17 : (List.range' 2859 32).all (C18.nodeOK G18) = true :=
  all_comb q51_16 p51_17 (by norm_num) (by norm_num)

theorem q51_18 : (List.range' 2859 34).all (C18.nodeOK G18) = true :=
  all_comb q51_17 p51_18 (by norm_num) (by norm_num)

theorem q51_19 : (List.range' 2859 36).all (C18.nodeOK G18) = true :=
  all_comb q51_18 p51_19 (by norm_num) (by norm_num)

theorem q51_20 : (List.range' 2859 37).all (C18.nodeOK G18) = true :=
  all_comb q51_19 p51_20 (by norm_num) (by norm_num)

theorem q51_21 : (List.range' 2859 38).all (C18.nodeOK G18) = true :=
  all_comb q51_20 p51_21 (by norm_num) (by norm_num)

theorem q51_22 : (List.range' 2859 39).all (C18.nodeOK G18) = true :=
  all_comb q51_21 p51_22 (by norm_num) (by norm_num)

theorem q51_23 : (List.range' 2859 41).all (C18.nodeOK G18) = true :=
  all_comb q51_22 p51_23 (by norm_num) (by norm_num)

theorem q51_24 : (List.range' 2859 42).all (C18.nodeOK G18) = true :=
  all_comb q51_23 p51_24 (by norm_num) (by norm_num)

theorem q51_25 : (List.range' 2859 43).all (C18.nodeOK G18) = true :=
  all_comb q51_24 p51_25 (by norm_num) (by norm_num)

theorem q51_26 : (List.range' 2859 44).all (C18.nodeOK G18) = true :=
  all_comb q51_25 p51_26 (by norm_num) (by norm_num)

theorem q51_27 : (List.range' 2859 45).all (C18.nodeOK G18) = true :=
  all_comb q51_26 p51_27 (by norm_num) (by norm_num)

theorem ok51 : (List.range' 2859 45).all (C18.nodeOK G18) = true :=
  q51_27

end NormalNumbers.SqrtTwoRoutes.RunBudget18
