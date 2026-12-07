/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 883..932. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p17_0 : (List.range' 883 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_1 : (List.range' 885 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_2 : (List.range' 887 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_3 : (List.range' 889 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_4 : (List.range' 891 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_5 : (List.range' 893 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_6 : (List.range' 895 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_7 : (List.range' 897 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_8 : (List.range' 899 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_9 : (List.range' 902 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_10 : (List.range' 904 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_11 : (List.range' 905 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_12 : (List.range' 906 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_13 : (List.range' 908 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_14 : (List.range' 909 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_15 : (List.range' 911 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_16 : (List.range' 913 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_17 : (List.range' 914 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_18 : (List.range' 916 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_19 : (List.range' 918 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_20 : (List.range' 920 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_21 : (List.range' 921 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_22 : (List.range' 922 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_23 : (List.range' 923 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_24 : (List.range' 925 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_25 : (List.range' 927 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_26 : (List.range' 929 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_27 : (List.range' 930 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_28 : (List.range' 932 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q17_0 : (List.range' 883 2).all (C18.nodeOK G18) = true :=
  p17_0

theorem q17_1 : (List.range' 883 4).all (C18.nodeOK G18) = true :=
  all_comb q17_0 p17_1 (by norm_num) (by norm_num)

theorem q17_2 : (List.range' 883 6).all (C18.nodeOK G18) = true :=
  all_comb q17_1 p17_2 (by norm_num) (by norm_num)

theorem q17_3 : (List.range' 883 8).all (C18.nodeOK G18) = true :=
  all_comb q17_2 p17_3 (by norm_num) (by norm_num)

theorem q17_4 : (List.range' 883 10).all (C18.nodeOK G18) = true :=
  all_comb q17_3 p17_4 (by norm_num) (by norm_num)

theorem q17_5 : (List.range' 883 12).all (C18.nodeOK G18) = true :=
  all_comb q17_4 p17_5 (by norm_num) (by norm_num)

theorem q17_6 : (List.range' 883 14).all (C18.nodeOK G18) = true :=
  all_comb q17_5 p17_6 (by norm_num) (by norm_num)

theorem q17_7 : (List.range' 883 16).all (C18.nodeOK G18) = true :=
  all_comb q17_6 p17_7 (by norm_num) (by norm_num)

theorem q17_8 : (List.range' 883 19).all (C18.nodeOK G18) = true :=
  all_comb q17_7 p17_8 (by norm_num) (by norm_num)

theorem q17_9 : (List.range' 883 21).all (C18.nodeOK G18) = true :=
  all_comb q17_8 p17_9 (by norm_num) (by norm_num)

theorem q17_10 : (List.range' 883 22).all (C18.nodeOK G18) = true :=
  all_comb q17_9 p17_10 (by norm_num) (by norm_num)

theorem q17_11 : (List.range' 883 23).all (C18.nodeOK G18) = true :=
  all_comb q17_10 p17_11 (by norm_num) (by norm_num)

theorem q17_12 : (List.range' 883 25).all (C18.nodeOK G18) = true :=
  all_comb q17_11 p17_12 (by norm_num) (by norm_num)

theorem q17_13 : (List.range' 883 26).all (C18.nodeOK G18) = true :=
  all_comb q17_12 p17_13 (by norm_num) (by norm_num)

theorem q17_14 : (List.range' 883 28).all (C18.nodeOK G18) = true :=
  all_comb q17_13 p17_14 (by norm_num) (by norm_num)

theorem q17_15 : (List.range' 883 30).all (C18.nodeOK G18) = true :=
  all_comb q17_14 p17_15 (by norm_num) (by norm_num)

theorem q17_16 : (List.range' 883 31).all (C18.nodeOK G18) = true :=
  all_comb q17_15 p17_16 (by norm_num) (by norm_num)

theorem q17_17 : (List.range' 883 33).all (C18.nodeOK G18) = true :=
  all_comb q17_16 p17_17 (by norm_num) (by norm_num)

theorem q17_18 : (List.range' 883 35).all (C18.nodeOK G18) = true :=
  all_comb q17_17 p17_18 (by norm_num) (by norm_num)

theorem q17_19 : (List.range' 883 37).all (C18.nodeOK G18) = true :=
  all_comb q17_18 p17_19 (by norm_num) (by norm_num)

theorem q17_20 : (List.range' 883 38).all (C18.nodeOK G18) = true :=
  all_comb q17_19 p17_20 (by norm_num) (by norm_num)

theorem q17_21 : (List.range' 883 39).all (C18.nodeOK G18) = true :=
  all_comb q17_20 p17_21 (by norm_num) (by norm_num)

theorem q17_22 : (List.range' 883 40).all (C18.nodeOK G18) = true :=
  all_comb q17_21 p17_22 (by norm_num) (by norm_num)

theorem q17_23 : (List.range' 883 42).all (C18.nodeOK G18) = true :=
  all_comb q17_22 p17_23 (by norm_num) (by norm_num)

theorem q17_24 : (List.range' 883 44).all (C18.nodeOK G18) = true :=
  all_comb q17_23 p17_24 (by norm_num) (by norm_num)

theorem q17_25 : (List.range' 883 46).all (C18.nodeOK G18) = true :=
  all_comb q17_24 p17_25 (by norm_num) (by norm_num)

theorem q17_26 : (List.range' 883 47).all (C18.nodeOK G18) = true :=
  all_comb q17_25 p17_26 (by norm_num) (by norm_num)

theorem q17_27 : (List.range' 883 49).all (C18.nodeOK G18) = true :=
  all_comb q17_26 p17_27 (by norm_num) (by norm_num)

theorem q17_28 : (List.range' 883 50).all (C18.nodeOK G18) = true :=
  all_comb q17_27 p17_28 (by norm_num) (by norm_num)

theorem ok17 : (List.range' 883 50).all (C18.nodeOK G18) = true :=
  q17_28

end NormalNumbers.SqrtTwoRoutes.RunBudget18
