/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 968..1026. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p19_0 : (List.range' 968 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_1 : (List.range' 969 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_2 : (List.range' 971 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_3 : (List.range' 972 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_4 : (List.range' 974 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_5 : (List.range' 975 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_6 : (List.range' 977 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_7 : (List.range' 978 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_8 : (List.range' 981 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_9 : (List.range' 982 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_10 : (List.range' 983 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_11 : (List.range' 985 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_12 : (List.range' 986 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_13 : (List.range' 988 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_14 : (List.range' 989 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_15 : (List.range' 991 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_16 : (List.range' 992 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_17 : (List.range' 994 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_18 : (List.range' 995 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_19 : (List.range' 997 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_20 : (List.range' 999 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_21 : (List.range' 1001 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_22 : (List.range' 1003 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_23 : (List.range' 1005 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_24 : (List.range' 1007 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_25 : (List.range' 1009 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_26 : (List.range' 1011 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_27 : (List.range' 1013 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_28 : (List.range' 1014 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_29 : (List.range' 1016 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_30 : (List.range' 1018 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_31 : (List.range' 1020 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_32 : (List.range' 1022 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_33 : (List.range' 1023 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_34 : (List.range' 1026 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q19_0 : (List.range' 968 1).all (C18.nodeOK G18) = true :=
  p19_0

theorem q19_1 : (List.range' 968 3).all (C18.nodeOK G18) = true :=
  all_comb q19_0 p19_1 (by norm_num) (by norm_num)

theorem q19_2 : (List.range' 968 4).all (C18.nodeOK G18) = true :=
  all_comb q19_1 p19_2 (by norm_num) (by norm_num)

theorem q19_3 : (List.range' 968 6).all (C18.nodeOK G18) = true :=
  all_comb q19_2 p19_3 (by norm_num) (by norm_num)

theorem q19_4 : (List.range' 968 7).all (C18.nodeOK G18) = true :=
  all_comb q19_3 p19_4 (by norm_num) (by norm_num)

theorem q19_5 : (List.range' 968 9).all (C18.nodeOK G18) = true :=
  all_comb q19_4 p19_5 (by norm_num) (by norm_num)

theorem q19_6 : (List.range' 968 10).all (C18.nodeOK G18) = true :=
  all_comb q19_5 p19_6 (by norm_num) (by norm_num)

theorem q19_7 : (List.range' 968 13).all (C18.nodeOK G18) = true :=
  all_comb q19_6 p19_7 (by norm_num) (by norm_num)

theorem q19_8 : (List.range' 968 14).all (C18.nodeOK G18) = true :=
  all_comb q19_7 p19_8 (by norm_num) (by norm_num)

theorem q19_9 : (List.range' 968 15).all (C18.nodeOK G18) = true :=
  all_comb q19_8 p19_9 (by norm_num) (by norm_num)

theorem q19_10 : (List.range' 968 17).all (C18.nodeOK G18) = true :=
  all_comb q19_9 p19_10 (by norm_num) (by norm_num)

theorem q19_11 : (List.range' 968 18).all (C18.nodeOK G18) = true :=
  all_comb q19_10 p19_11 (by norm_num) (by norm_num)

theorem q19_12 : (List.range' 968 20).all (C18.nodeOK G18) = true :=
  all_comb q19_11 p19_12 (by norm_num) (by norm_num)

theorem q19_13 : (List.range' 968 21).all (C18.nodeOK G18) = true :=
  all_comb q19_12 p19_13 (by norm_num) (by norm_num)

theorem q19_14 : (List.range' 968 23).all (C18.nodeOK G18) = true :=
  all_comb q19_13 p19_14 (by norm_num) (by norm_num)

theorem q19_15 : (List.range' 968 24).all (C18.nodeOK G18) = true :=
  all_comb q19_14 p19_15 (by norm_num) (by norm_num)

theorem q19_16 : (List.range' 968 26).all (C18.nodeOK G18) = true :=
  all_comb q19_15 p19_16 (by norm_num) (by norm_num)

theorem q19_17 : (List.range' 968 27).all (C18.nodeOK G18) = true :=
  all_comb q19_16 p19_17 (by norm_num) (by norm_num)

theorem q19_18 : (List.range' 968 29).all (C18.nodeOK G18) = true :=
  all_comb q19_17 p19_18 (by norm_num) (by norm_num)

theorem q19_19 : (List.range' 968 31).all (C18.nodeOK G18) = true :=
  all_comb q19_18 p19_19 (by norm_num) (by norm_num)

theorem q19_20 : (List.range' 968 33).all (C18.nodeOK G18) = true :=
  all_comb q19_19 p19_20 (by norm_num) (by norm_num)

theorem q19_21 : (List.range' 968 35).all (C18.nodeOK G18) = true :=
  all_comb q19_20 p19_21 (by norm_num) (by norm_num)

theorem q19_22 : (List.range' 968 37).all (C18.nodeOK G18) = true :=
  all_comb q19_21 p19_22 (by norm_num) (by norm_num)

theorem q19_23 : (List.range' 968 39).all (C18.nodeOK G18) = true :=
  all_comb q19_22 p19_23 (by norm_num) (by norm_num)

theorem q19_24 : (List.range' 968 41).all (C18.nodeOK G18) = true :=
  all_comb q19_23 p19_24 (by norm_num) (by norm_num)

theorem q19_25 : (List.range' 968 43).all (C18.nodeOK G18) = true :=
  all_comb q19_24 p19_25 (by norm_num) (by norm_num)

theorem q19_26 : (List.range' 968 45).all (C18.nodeOK G18) = true :=
  all_comb q19_25 p19_26 (by norm_num) (by norm_num)

theorem q19_27 : (List.range' 968 46).all (C18.nodeOK G18) = true :=
  all_comb q19_26 p19_27 (by norm_num) (by norm_num)

theorem q19_28 : (List.range' 968 48).all (C18.nodeOK G18) = true :=
  all_comb q19_27 p19_28 (by norm_num) (by norm_num)

theorem q19_29 : (List.range' 968 50).all (C18.nodeOK G18) = true :=
  all_comb q19_28 p19_29 (by norm_num) (by norm_num)

theorem q19_30 : (List.range' 968 52).all (C18.nodeOK G18) = true :=
  all_comb q19_29 p19_30 (by norm_num) (by norm_num)

theorem q19_31 : (List.range' 968 54).all (C18.nodeOK G18) = true :=
  all_comb q19_30 p19_31 (by norm_num) (by norm_num)

theorem q19_32 : (List.range' 968 55).all (C18.nodeOK G18) = true :=
  all_comb q19_31 p19_32 (by norm_num) (by norm_num)

theorem q19_33 : (List.range' 968 58).all (C18.nodeOK G18) = true :=
  all_comb q19_32 p19_33 (by norm_num) (by norm_num)

theorem q19_34 : (List.range' 968 59).all (C18.nodeOK G18) = true :=
  all_comb q19_33 p19_34 (by norm_num) (by norm_num)

theorem ok19 : (List.range' 968 59).all (C18.nodeOK G18) = true :=
  q19_34

end NormalNumbers.SqrtTwoRoutes.RunBudget18
