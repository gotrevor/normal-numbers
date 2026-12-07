/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2954..3001. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p53_0 : (List.range' 2954 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_1 : (List.range' 2956 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_2 : (List.range' 2959 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_3 : (List.range' 2961 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_4 : (List.range' 2963 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_5 : (List.range' 2964 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_6 : (List.range' 2965 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_7 : (List.range' 2966 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_8 : (List.range' 2967 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_9 : (List.range' 2969 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_10 : (List.range' 2971 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_11 : (List.range' 2973 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_12 : (List.range' 2974 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_13 : (List.range' 2975 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_14 : (List.range' 2977 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_15 : (List.range' 2979 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_16 : (List.range' 2981 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_17 : (List.range' 2983 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_18 : (List.range' 2985 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_19 : (List.range' 2986 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_20 : (List.range' 2987 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_21 : (List.range' 2988 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_22 : (List.range' 2990 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_23 : (List.range' 2992 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_24 : (List.range' 2994 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_25 : (List.range' 2996 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_26 : (List.range' 2997 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_27 : (List.range' 2999 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_28 : (List.range' 3000 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p53_29 : (List.range' 3001 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q53_0 : (List.range' 2954 2).all (C18.nodeOK G18) = true :=
  p53_0

theorem q53_1 : (List.range' 2954 5).all (C18.nodeOK G18) = true :=
  all_comb q53_0 p53_1 (by norm_num) (by norm_num)

theorem q53_2 : (List.range' 2954 7).all (C18.nodeOK G18) = true :=
  all_comb q53_1 p53_2 (by norm_num) (by norm_num)

theorem q53_3 : (List.range' 2954 9).all (C18.nodeOK G18) = true :=
  all_comb q53_2 p53_3 (by norm_num) (by norm_num)

theorem q53_4 : (List.range' 2954 10).all (C18.nodeOK G18) = true :=
  all_comb q53_3 p53_4 (by norm_num) (by norm_num)

theorem q53_5 : (List.range' 2954 11).all (C18.nodeOK G18) = true :=
  all_comb q53_4 p53_5 (by norm_num) (by norm_num)

theorem q53_6 : (List.range' 2954 12).all (C18.nodeOK G18) = true :=
  all_comb q53_5 p53_6 (by norm_num) (by norm_num)

theorem q53_7 : (List.range' 2954 13).all (C18.nodeOK G18) = true :=
  all_comb q53_6 p53_7 (by norm_num) (by norm_num)

theorem q53_8 : (List.range' 2954 15).all (C18.nodeOK G18) = true :=
  all_comb q53_7 p53_8 (by norm_num) (by norm_num)

theorem q53_9 : (List.range' 2954 17).all (C18.nodeOK G18) = true :=
  all_comb q53_8 p53_9 (by norm_num) (by norm_num)

theorem q53_10 : (List.range' 2954 19).all (C18.nodeOK G18) = true :=
  all_comb q53_9 p53_10 (by norm_num) (by norm_num)

theorem q53_11 : (List.range' 2954 20).all (C18.nodeOK G18) = true :=
  all_comb q53_10 p53_11 (by norm_num) (by norm_num)

theorem q53_12 : (List.range' 2954 21).all (C18.nodeOK G18) = true :=
  all_comb q53_11 p53_12 (by norm_num) (by norm_num)

theorem q53_13 : (List.range' 2954 23).all (C18.nodeOK G18) = true :=
  all_comb q53_12 p53_13 (by norm_num) (by norm_num)

theorem q53_14 : (List.range' 2954 25).all (C18.nodeOK G18) = true :=
  all_comb q53_13 p53_14 (by norm_num) (by norm_num)

theorem q53_15 : (List.range' 2954 27).all (C18.nodeOK G18) = true :=
  all_comb q53_14 p53_15 (by norm_num) (by norm_num)

theorem q53_16 : (List.range' 2954 29).all (C18.nodeOK G18) = true :=
  all_comb q53_15 p53_16 (by norm_num) (by norm_num)

theorem q53_17 : (List.range' 2954 31).all (C18.nodeOK G18) = true :=
  all_comb q53_16 p53_17 (by norm_num) (by norm_num)

theorem q53_18 : (List.range' 2954 32).all (C18.nodeOK G18) = true :=
  all_comb q53_17 p53_18 (by norm_num) (by norm_num)

theorem q53_19 : (List.range' 2954 33).all (C18.nodeOK G18) = true :=
  all_comb q53_18 p53_19 (by norm_num) (by norm_num)

theorem q53_20 : (List.range' 2954 34).all (C18.nodeOK G18) = true :=
  all_comb q53_19 p53_20 (by norm_num) (by norm_num)

theorem q53_21 : (List.range' 2954 36).all (C18.nodeOK G18) = true :=
  all_comb q53_20 p53_21 (by norm_num) (by norm_num)

theorem q53_22 : (List.range' 2954 38).all (C18.nodeOK G18) = true :=
  all_comb q53_21 p53_22 (by norm_num) (by norm_num)

theorem q53_23 : (List.range' 2954 40).all (C18.nodeOK G18) = true :=
  all_comb q53_22 p53_23 (by norm_num) (by norm_num)

theorem q53_24 : (List.range' 2954 42).all (C18.nodeOK G18) = true :=
  all_comb q53_23 p53_24 (by norm_num) (by norm_num)

theorem q53_25 : (List.range' 2954 43).all (C18.nodeOK G18) = true :=
  all_comb q53_24 p53_25 (by norm_num) (by norm_num)

theorem q53_26 : (List.range' 2954 45).all (C18.nodeOK G18) = true :=
  all_comb q53_25 p53_26 (by norm_num) (by norm_num)

theorem q53_27 : (List.range' 2954 46).all (C18.nodeOK G18) = true :=
  all_comb q53_26 p53_27 (by norm_num) (by norm_num)

theorem q53_28 : (List.range' 2954 47).all (C18.nodeOK G18) = true :=
  all_comb q53_27 p53_28 (by norm_num) (by norm_num)

theorem q53_29 : (List.range' 2954 48).all (C18.nodeOK G18) = true :=
  all_comb q53_28 p53_29 (by norm_num) (by norm_num)

theorem ok53 : (List.range' 2954 48).all (C18.nodeOK G18) = true :=
  q53_29

end NormalNumbers.SqrtTwoRoutes.RunBudget18
