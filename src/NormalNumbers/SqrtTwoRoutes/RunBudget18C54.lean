/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 3002..3059. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p54_0 : (List.range' 3002 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_1 : (List.range' 3004 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_2 : (List.range' 3006 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_3 : (List.range' 3008 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_4 : (List.range' 3010 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_5 : (List.range' 3011 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_6 : (List.range' 3012 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_7 : (List.range' 3013 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_8 : (List.range' 3015 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_9 : (List.range' 3017 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_10 : (List.range' 3019 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_11 : (List.range' 3020 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_12 : (List.range' 3021 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_13 : (List.range' 3023 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_14 : (List.range' 3025 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_15 : (List.range' 3026 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_16 : (List.range' 3027 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_17 : (List.range' 3029 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_18 : (List.range' 3030 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_19 : (List.range' 3031 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_20 : (List.range' 3033 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_21 : (List.range' 3036 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_22 : (List.range' 3039 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_23 : (List.range' 3041 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_24 : (List.range' 3043 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_25 : (List.range' 3045 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_26 : (List.range' 3047 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_27 : (List.range' 3049 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_28 : (List.range' 3051 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_29 : (List.range' 3053 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_30 : (List.range' 3056 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p54_31 : (List.range' 3058 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q54_0 : (List.range' 3002 2).all (C18.nodeOK G18) = true :=
  p54_0

theorem q54_1 : (List.range' 3002 4).all (C18.nodeOK G18) = true :=
  all_comb q54_0 p54_1 (by norm_num) (by norm_num)

theorem q54_2 : (List.range' 3002 6).all (C18.nodeOK G18) = true :=
  all_comb q54_1 p54_2 (by norm_num) (by norm_num)

theorem q54_3 : (List.range' 3002 8).all (C18.nodeOK G18) = true :=
  all_comb q54_2 p54_3 (by norm_num) (by norm_num)

theorem q54_4 : (List.range' 3002 9).all (C18.nodeOK G18) = true :=
  all_comb q54_3 p54_4 (by norm_num) (by norm_num)

theorem q54_5 : (List.range' 3002 10).all (C18.nodeOK G18) = true :=
  all_comb q54_4 p54_5 (by norm_num) (by norm_num)

theorem q54_6 : (List.range' 3002 11).all (C18.nodeOK G18) = true :=
  all_comb q54_5 p54_6 (by norm_num) (by norm_num)

theorem q54_7 : (List.range' 3002 13).all (C18.nodeOK G18) = true :=
  all_comb q54_6 p54_7 (by norm_num) (by norm_num)

theorem q54_8 : (List.range' 3002 15).all (C18.nodeOK G18) = true :=
  all_comb q54_7 p54_8 (by norm_num) (by norm_num)

theorem q54_9 : (List.range' 3002 17).all (C18.nodeOK G18) = true :=
  all_comb q54_8 p54_9 (by norm_num) (by norm_num)

theorem q54_10 : (List.range' 3002 18).all (C18.nodeOK G18) = true :=
  all_comb q54_9 p54_10 (by norm_num) (by norm_num)

theorem q54_11 : (List.range' 3002 19).all (C18.nodeOK G18) = true :=
  all_comb q54_10 p54_11 (by norm_num) (by norm_num)

theorem q54_12 : (List.range' 3002 21).all (C18.nodeOK G18) = true :=
  all_comb q54_11 p54_12 (by norm_num) (by norm_num)

theorem q54_13 : (List.range' 3002 23).all (C18.nodeOK G18) = true :=
  all_comb q54_12 p54_13 (by norm_num) (by norm_num)

theorem q54_14 : (List.range' 3002 24).all (C18.nodeOK G18) = true :=
  all_comb q54_13 p54_14 (by norm_num) (by norm_num)

theorem q54_15 : (List.range' 3002 25).all (C18.nodeOK G18) = true :=
  all_comb q54_14 p54_15 (by norm_num) (by norm_num)

theorem q54_16 : (List.range' 3002 27).all (C18.nodeOK G18) = true :=
  all_comb q54_15 p54_16 (by norm_num) (by norm_num)

theorem q54_17 : (List.range' 3002 28).all (C18.nodeOK G18) = true :=
  all_comb q54_16 p54_17 (by norm_num) (by norm_num)

theorem q54_18 : (List.range' 3002 29).all (C18.nodeOK G18) = true :=
  all_comb q54_17 p54_18 (by norm_num) (by norm_num)

theorem q54_19 : (List.range' 3002 31).all (C18.nodeOK G18) = true :=
  all_comb q54_18 p54_19 (by norm_num) (by norm_num)

theorem q54_20 : (List.range' 3002 34).all (C18.nodeOK G18) = true :=
  all_comb q54_19 p54_20 (by norm_num) (by norm_num)

theorem q54_21 : (List.range' 3002 37).all (C18.nodeOK G18) = true :=
  all_comb q54_20 p54_21 (by norm_num) (by norm_num)

theorem q54_22 : (List.range' 3002 39).all (C18.nodeOK G18) = true :=
  all_comb q54_21 p54_22 (by norm_num) (by norm_num)

theorem q54_23 : (List.range' 3002 41).all (C18.nodeOK G18) = true :=
  all_comb q54_22 p54_23 (by norm_num) (by norm_num)

theorem q54_24 : (List.range' 3002 43).all (C18.nodeOK G18) = true :=
  all_comb q54_23 p54_24 (by norm_num) (by norm_num)

theorem q54_25 : (List.range' 3002 45).all (C18.nodeOK G18) = true :=
  all_comb q54_24 p54_25 (by norm_num) (by norm_num)

theorem q54_26 : (List.range' 3002 47).all (C18.nodeOK G18) = true :=
  all_comb q54_25 p54_26 (by norm_num) (by norm_num)

theorem q54_27 : (List.range' 3002 49).all (C18.nodeOK G18) = true :=
  all_comb q54_26 p54_27 (by norm_num) (by norm_num)

theorem q54_28 : (List.range' 3002 51).all (C18.nodeOK G18) = true :=
  all_comb q54_27 p54_28 (by norm_num) (by norm_num)

theorem q54_29 : (List.range' 3002 54).all (C18.nodeOK G18) = true :=
  all_comb q54_28 p54_29 (by norm_num) (by norm_num)

theorem q54_30 : (List.range' 3002 56).all (C18.nodeOK G18) = true :=
  all_comb q54_29 p54_30 (by norm_num) (by norm_num)

theorem q54_31 : (List.range' 3002 58).all (C18.nodeOK G18) = true :=
  all_comb q54_30 p54_31 (by norm_num) (by norm_num)

theorem ok54 : (List.range' 3002 58).all (C18.nodeOK G18) = true :=
  q54_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
