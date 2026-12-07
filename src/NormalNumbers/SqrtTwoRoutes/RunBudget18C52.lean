/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2904..2953. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p52_0 : (List.range' 2904 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_1 : (List.range' 2906 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_2 : (List.range' 2907 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_3 : (List.range' 2908 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_4 : (List.range' 2910 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_5 : (List.range' 2912 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_6 : (List.range' 2913 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_7 : (List.range' 2914 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_8 : (List.range' 2916 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_9 : (List.range' 2917 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_10 : (List.range' 2919 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_11 : (List.range' 2921 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_12 : (List.range' 2922 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_13 : (List.range' 2924 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_14 : (List.range' 2925 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_15 : (List.range' 2927 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_16 : (List.range' 2928 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_17 : (List.range' 2930 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_18 : (List.range' 2932 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_19 : (List.range' 2935 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_20 : (List.range' 2936 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_21 : (List.range' 2938 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_22 : (List.range' 2939 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_23 : (List.range' 2940 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_24 : (List.range' 2942 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_25 : (List.range' 2944 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_26 : (List.range' 2946 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_27 : (List.range' 2948 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_28 : (List.range' 2949 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_29 : (List.range' 2951 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p52_30 : (List.range' 2953 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q52_0 : (List.range' 2904 2).all (C18.nodeOK G18) = true :=
  p52_0

theorem q52_1 : (List.range' 2904 3).all (C18.nodeOK G18) = true :=
  all_comb q52_0 p52_1 (by norm_num) (by norm_num)

theorem q52_2 : (List.range' 2904 4).all (C18.nodeOK G18) = true :=
  all_comb q52_1 p52_2 (by norm_num) (by norm_num)

theorem q52_3 : (List.range' 2904 6).all (C18.nodeOK G18) = true :=
  all_comb q52_2 p52_3 (by norm_num) (by norm_num)

theorem q52_4 : (List.range' 2904 8).all (C18.nodeOK G18) = true :=
  all_comb q52_3 p52_4 (by norm_num) (by norm_num)

theorem q52_5 : (List.range' 2904 9).all (C18.nodeOK G18) = true :=
  all_comb q52_4 p52_5 (by norm_num) (by norm_num)

theorem q52_6 : (List.range' 2904 10).all (C18.nodeOK G18) = true :=
  all_comb q52_5 p52_6 (by norm_num) (by norm_num)

theorem q52_7 : (List.range' 2904 12).all (C18.nodeOK G18) = true :=
  all_comb q52_6 p52_7 (by norm_num) (by norm_num)

theorem q52_8 : (List.range' 2904 13).all (C18.nodeOK G18) = true :=
  all_comb q52_7 p52_8 (by norm_num) (by norm_num)

theorem q52_9 : (List.range' 2904 15).all (C18.nodeOK G18) = true :=
  all_comb q52_8 p52_9 (by norm_num) (by norm_num)

theorem q52_10 : (List.range' 2904 17).all (C18.nodeOK G18) = true :=
  all_comb q52_9 p52_10 (by norm_num) (by norm_num)

theorem q52_11 : (List.range' 2904 18).all (C18.nodeOK G18) = true :=
  all_comb q52_10 p52_11 (by norm_num) (by norm_num)

theorem q52_12 : (List.range' 2904 20).all (C18.nodeOK G18) = true :=
  all_comb q52_11 p52_12 (by norm_num) (by norm_num)

theorem q52_13 : (List.range' 2904 21).all (C18.nodeOK G18) = true :=
  all_comb q52_12 p52_13 (by norm_num) (by norm_num)

theorem q52_14 : (List.range' 2904 23).all (C18.nodeOK G18) = true :=
  all_comb q52_13 p52_14 (by norm_num) (by norm_num)

theorem q52_15 : (List.range' 2904 24).all (C18.nodeOK G18) = true :=
  all_comb q52_14 p52_15 (by norm_num) (by norm_num)

theorem q52_16 : (List.range' 2904 26).all (C18.nodeOK G18) = true :=
  all_comb q52_15 p52_16 (by norm_num) (by norm_num)

theorem q52_17 : (List.range' 2904 28).all (C18.nodeOK G18) = true :=
  all_comb q52_16 p52_17 (by norm_num) (by norm_num)

theorem q52_18 : (List.range' 2904 31).all (C18.nodeOK G18) = true :=
  all_comb q52_17 p52_18 (by norm_num) (by norm_num)

theorem q52_19 : (List.range' 2904 32).all (C18.nodeOK G18) = true :=
  all_comb q52_18 p52_19 (by norm_num) (by norm_num)

theorem q52_20 : (List.range' 2904 34).all (C18.nodeOK G18) = true :=
  all_comb q52_19 p52_20 (by norm_num) (by norm_num)

theorem q52_21 : (List.range' 2904 35).all (C18.nodeOK G18) = true :=
  all_comb q52_20 p52_21 (by norm_num) (by norm_num)

theorem q52_22 : (List.range' 2904 36).all (C18.nodeOK G18) = true :=
  all_comb q52_21 p52_22 (by norm_num) (by norm_num)

theorem q52_23 : (List.range' 2904 38).all (C18.nodeOK G18) = true :=
  all_comb q52_22 p52_23 (by norm_num) (by norm_num)

theorem q52_24 : (List.range' 2904 40).all (C18.nodeOK G18) = true :=
  all_comb q52_23 p52_24 (by norm_num) (by norm_num)

theorem q52_25 : (List.range' 2904 42).all (C18.nodeOK G18) = true :=
  all_comb q52_24 p52_25 (by norm_num) (by norm_num)

theorem q52_26 : (List.range' 2904 44).all (C18.nodeOK G18) = true :=
  all_comb q52_25 p52_26 (by norm_num) (by norm_num)

theorem q52_27 : (List.range' 2904 45).all (C18.nodeOK G18) = true :=
  all_comb q52_26 p52_27 (by norm_num) (by norm_num)

theorem q52_28 : (List.range' 2904 47).all (C18.nodeOK G18) = true :=
  all_comb q52_27 p52_28 (by norm_num) (by norm_num)

theorem q52_29 : (List.range' 2904 49).all (C18.nodeOK G18) = true :=
  all_comb q52_28 p52_29 (by norm_num) (by norm_num)

theorem q52_30 : (List.range' 2904 50).all (C18.nodeOK G18) = true :=
  all_comb q52_29 p52_30 (by norm_num) (by norm_num)

theorem ok52 : (List.range' 2904 50).all (C18.nodeOK G18) = true :=
  q52_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
