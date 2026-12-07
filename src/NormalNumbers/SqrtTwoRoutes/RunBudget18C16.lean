/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 825..882. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p16_0 : (List.range' 825 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_1 : (List.range' 827 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_2 : (List.range' 829 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_3 : (List.range' 831 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_4 : (List.range' 832 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_5 : (List.range' 834 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_6 : (List.range' 836 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_7 : (List.range' 838 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_8 : (List.range' 840 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_9 : (List.range' 843 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_10 : (List.range' 844 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_11 : (List.range' 845 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_12 : (List.range' 846 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_13 : (List.range' 847 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_14 : (List.range' 849 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_15 : (List.range' 851 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_16 : (List.range' 853 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_17 : (List.range' 855 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_18 : (List.range' 857 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_19 : (List.range' 860 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_20 : (List.range' 862 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_21 : (List.range' 864 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_22 : (List.range' 866 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_23 : (List.range' 869 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_24 : (List.range' 871 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_25 : (List.range' 873 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_26 : (List.range' 875 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_27 : (List.range' 877 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_28 : (List.range' 879 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_29 : (List.range' 882 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q16_0 : (List.range' 825 2).all (C18.nodeOK G18) = true :=
  p16_0

theorem q16_1 : (List.range' 825 4).all (C18.nodeOK G18) = true :=
  all_comb q16_0 p16_1 (by norm_num) (by norm_num)

theorem q16_2 : (List.range' 825 6).all (C18.nodeOK G18) = true :=
  all_comb q16_1 p16_2 (by norm_num) (by norm_num)

theorem q16_3 : (List.range' 825 7).all (C18.nodeOK G18) = true :=
  all_comb q16_2 p16_3 (by norm_num) (by norm_num)

theorem q16_4 : (List.range' 825 9).all (C18.nodeOK G18) = true :=
  all_comb q16_3 p16_4 (by norm_num) (by norm_num)

theorem q16_5 : (List.range' 825 11).all (C18.nodeOK G18) = true :=
  all_comb q16_4 p16_5 (by norm_num) (by norm_num)

theorem q16_6 : (List.range' 825 13).all (C18.nodeOK G18) = true :=
  all_comb q16_5 p16_6 (by norm_num) (by norm_num)

theorem q16_7 : (List.range' 825 15).all (C18.nodeOK G18) = true :=
  all_comb q16_6 p16_7 (by norm_num) (by norm_num)

theorem q16_8 : (List.range' 825 18).all (C18.nodeOK G18) = true :=
  all_comb q16_7 p16_8 (by norm_num) (by norm_num)

theorem q16_9 : (List.range' 825 19).all (C18.nodeOK G18) = true :=
  all_comb q16_8 p16_9 (by norm_num) (by norm_num)

theorem q16_10 : (List.range' 825 20).all (C18.nodeOK G18) = true :=
  all_comb q16_9 p16_10 (by norm_num) (by norm_num)

theorem q16_11 : (List.range' 825 21).all (C18.nodeOK G18) = true :=
  all_comb q16_10 p16_11 (by norm_num) (by norm_num)

theorem q16_12 : (List.range' 825 22).all (C18.nodeOK G18) = true :=
  all_comb q16_11 p16_12 (by norm_num) (by norm_num)

theorem q16_13 : (List.range' 825 24).all (C18.nodeOK G18) = true :=
  all_comb q16_12 p16_13 (by norm_num) (by norm_num)

theorem q16_14 : (List.range' 825 26).all (C18.nodeOK G18) = true :=
  all_comb q16_13 p16_14 (by norm_num) (by norm_num)

theorem q16_15 : (List.range' 825 28).all (C18.nodeOK G18) = true :=
  all_comb q16_14 p16_15 (by norm_num) (by norm_num)

theorem q16_16 : (List.range' 825 30).all (C18.nodeOK G18) = true :=
  all_comb q16_15 p16_16 (by norm_num) (by norm_num)

theorem q16_17 : (List.range' 825 32).all (C18.nodeOK G18) = true :=
  all_comb q16_16 p16_17 (by norm_num) (by norm_num)

theorem q16_18 : (List.range' 825 35).all (C18.nodeOK G18) = true :=
  all_comb q16_17 p16_18 (by norm_num) (by norm_num)

theorem q16_19 : (List.range' 825 37).all (C18.nodeOK G18) = true :=
  all_comb q16_18 p16_19 (by norm_num) (by norm_num)

theorem q16_20 : (List.range' 825 39).all (C18.nodeOK G18) = true :=
  all_comb q16_19 p16_20 (by norm_num) (by norm_num)

theorem q16_21 : (List.range' 825 41).all (C18.nodeOK G18) = true :=
  all_comb q16_20 p16_21 (by norm_num) (by norm_num)

theorem q16_22 : (List.range' 825 44).all (C18.nodeOK G18) = true :=
  all_comb q16_21 p16_22 (by norm_num) (by norm_num)

theorem q16_23 : (List.range' 825 46).all (C18.nodeOK G18) = true :=
  all_comb q16_22 p16_23 (by norm_num) (by norm_num)

theorem q16_24 : (List.range' 825 48).all (C18.nodeOK G18) = true :=
  all_comb q16_23 p16_24 (by norm_num) (by norm_num)

theorem q16_25 : (List.range' 825 50).all (C18.nodeOK G18) = true :=
  all_comb q16_24 p16_25 (by norm_num) (by norm_num)

theorem q16_26 : (List.range' 825 52).all (C18.nodeOK G18) = true :=
  all_comb q16_25 p16_26 (by norm_num) (by norm_num)

theorem q16_27 : (List.range' 825 54).all (C18.nodeOK G18) = true :=
  all_comb q16_26 p16_27 (by norm_num) (by norm_num)

theorem q16_28 : (List.range' 825 57).all (C18.nodeOK G18) = true :=
  all_comb q16_27 p16_28 (by norm_num) (by norm_num)

theorem q16_29 : (List.range' 825 58).all (C18.nodeOK G18) = true :=
  all_comb q16_28 p16_29 (by norm_num) (by norm_num)

theorem ok16 : (List.range' 825 58).all (C18.nodeOK G18) = true :=
  q16_29

end NormalNumbers.SqrtTwoRoutes.RunBudget18
