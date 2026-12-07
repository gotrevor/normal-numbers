/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2806..2858. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p50_0 : (List.range' 2806 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_1 : (List.range' 2808 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_2 : (List.range' 2810 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_3 : (List.range' 2812 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_4 : (List.range' 2814 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_5 : (List.range' 2815 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_6 : (List.range' 2817 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_7 : (List.range' 2819 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_8 : (List.range' 2821 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_9 : (List.range' 2823 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_10 : (List.range' 2824 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_11 : (List.range' 2825 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_12 : (List.range' 2826 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_13 : (List.range' 2828 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_14 : (List.range' 2830 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_15 : (List.range' 2832 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_16 : (List.range' 2834 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_17 : (List.range' 2835 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_18 : (List.range' 2837 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_19 : (List.range' 2840 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_20 : (List.range' 2842 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_21 : (List.range' 2844 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_22 : (List.range' 2845 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_23 : (List.range' 2846 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_24 : (List.range' 2848 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_25 : (List.range' 2849 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_26 : (List.range' 2850 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_27 : (List.range' 2852 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_28 : (List.range' 2854 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_29 : (List.range' 2856 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p50_30 : (List.range' 2857 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q50_0 : (List.range' 2806 2).all (C18.nodeOK G18) = true :=
  p50_0

theorem q50_1 : (List.range' 2806 4).all (C18.nodeOK G18) = true :=
  all_comb q50_0 p50_1 (by norm_num) (by norm_num)

theorem q50_2 : (List.range' 2806 6).all (C18.nodeOK G18) = true :=
  all_comb q50_1 p50_2 (by norm_num) (by norm_num)

theorem q50_3 : (List.range' 2806 8).all (C18.nodeOK G18) = true :=
  all_comb q50_2 p50_3 (by norm_num) (by norm_num)

theorem q50_4 : (List.range' 2806 9).all (C18.nodeOK G18) = true :=
  all_comb q50_3 p50_4 (by norm_num) (by norm_num)

theorem q50_5 : (List.range' 2806 11).all (C18.nodeOK G18) = true :=
  all_comb q50_4 p50_5 (by norm_num) (by norm_num)

theorem q50_6 : (List.range' 2806 13).all (C18.nodeOK G18) = true :=
  all_comb q50_5 p50_6 (by norm_num) (by norm_num)

theorem q50_7 : (List.range' 2806 15).all (C18.nodeOK G18) = true :=
  all_comb q50_6 p50_7 (by norm_num) (by norm_num)

theorem q50_8 : (List.range' 2806 17).all (C18.nodeOK G18) = true :=
  all_comb q50_7 p50_8 (by norm_num) (by norm_num)

theorem q50_9 : (List.range' 2806 18).all (C18.nodeOK G18) = true :=
  all_comb q50_8 p50_9 (by norm_num) (by norm_num)

theorem q50_10 : (List.range' 2806 19).all (C18.nodeOK G18) = true :=
  all_comb q50_9 p50_10 (by norm_num) (by norm_num)

theorem q50_11 : (List.range' 2806 20).all (C18.nodeOK G18) = true :=
  all_comb q50_10 p50_11 (by norm_num) (by norm_num)

theorem q50_12 : (List.range' 2806 22).all (C18.nodeOK G18) = true :=
  all_comb q50_11 p50_12 (by norm_num) (by norm_num)

theorem q50_13 : (List.range' 2806 24).all (C18.nodeOK G18) = true :=
  all_comb q50_12 p50_13 (by norm_num) (by norm_num)

theorem q50_14 : (List.range' 2806 26).all (C18.nodeOK G18) = true :=
  all_comb q50_13 p50_14 (by norm_num) (by norm_num)

theorem q50_15 : (List.range' 2806 28).all (C18.nodeOK G18) = true :=
  all_comb q50_14 p50_15 (by norm_num) (by norm_num)

theorem q50_16 : (List.range' 2806 29).all (C18.nodeOK G18) = true :=
  all_comb q50_15 p50_16 (by norm_num) (by norm_num)

theorem q50_17 : (List.range' 2806 31).all (C18.nodeOK G18) = true :=
  all_comb q50_16 p50_17 (by norm_num) (by norm_num)

theorem q50_18 : (List.range' 2806 34).all (C18.nodeOK G18) = true :=
  all_comb q50_17 p50_18 (by norm_num) (by norm_num)

theorem q50_19 : (List.range' 2806 36).all (C18.nodeOK G18) = true :=
  all_comb q50_18 p50_19 (by norm_num) (by norm_num)

theorem q50_20 : (List.range' 2806 38).all (C18.nodeOK G18) = true :=
  all_comb q50_19 p50_20 (by norm_num) (by norm_num)

theorem q50_21 : (List.range' 2806 39).all (C18.nodeOK G18) = true :=
  all_comb q50_20 p50_21 (by norm_num) (by norm_num)

theorem q50_22 : (List.range' 2806 40).all (C18.nodeOK G18) = true :=
  all_comb q50_21 p50_22 (by norm_num) (by norm_num)

theorem q50_23 : (List.range' 2806 42).all (C18.nodeOK G18) = true :=
  all_comb q50_22 p50_23 (by norm_num) (by norm_num)

theorem q50_24 : (List.range' 2806 43).all (C18.nodeOK G18) = true :=
  all_comb q50_23 p50_24 (by norm_num) (by norm_num)

theorem q50_25 : (List.range' 2806 44).all (C18.nodeOK G18) = true :=
  all_comb q50_24 p50_25 (by norm_num) (by norm_num)

theorem q50_26 : (List.range' 2806 46).all (C18.nodeOK G18) = true :=
  all_comb q50_25 p50_26 (by norm_num) (by norm_num)

theorem q50_27 : (List.range' 2806 48).all (C18.nodeOK G18) = true :=
  all_comb q50_26 p50_27 (by norm_num) (by norm_num)

theorem q50_28 : (List.range' 2806 50).all (C18.nodeOK G18) = true :=
  all_comb q50_27 p50_28 (by norm_num) (by norm_num)

theorem q50_29 : (List.range' 2806 51).all (C18.nodeOK G18) = true :=
  all_comb q50_28 p50_29 (by norm_num) (by norm_num)

theorem q50_30 : (List.range' 2806 53).all (C18.nodeOK G18) = true :=
  all_comb q50_29 p50_30 (by norm_num) (by norm_num)

theorem ok50 : (List.range' 2806 53).all (C18.nodeOK G18) = true :=
  q50_30

end NormalNumbers.SqrtTwoRoutes.RunBudget18
