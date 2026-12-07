/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2035..2102. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p37_0 : (List.range' 2035 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_1 : (List.range' 2037 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_2 : (List.range' 2040 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_3 : (List.range' 2043 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_4 : (List.range' 2045 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_5 : (List.range' 2046 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_6 : (List.range' 2047 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_7 : (List.range' 2049 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_8 : (List.range' 2051 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_9 : (List.range' 2053 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_10 : (List.range' 2055 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_11 : (List.range' 2057 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_12 : (List.range' 2058 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_13 : (List.range' 2060 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_14 : (List.range' 2062 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_15 : (List.range' 2065 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_16 : (List.range' 2067 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_17 : (List.range' 2068 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_18 : (List.range' 2069 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_19 : (List.range' 2071 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_20 : (List.range' 2074 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_21 : (List.range' 2076 4).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_22 : (List.range' 2080 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_23 : (List.range' 2083 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_24 : (List.range' 2084 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_25 : (List.range' 2086 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_26 : (List.range' 2087 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_27 : (List.range' 2089 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_28 : (List.range' 2091 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_29 : (List.range' 2093 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_30 : (List.range' 2095 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_31 : (List.range' 2096 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_32 : (List.range' 2098 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_33 : (List.range' 2100 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p37_34 : (List.range' 2102 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q37_0 : (List.range' 2035 2).all (C18.nodeOK G18) = true :=
  p37_0

theorem q37_1 : (List.range' 2035 5).all (C18.nodeOK G18) = true :=
  all_comb q37_0 p37_1 (by norm_num) (by norm_num)

theorem q37_2 : (List.range' 2035 8).all (C18.nodeOK G18) = true :=
  all_comb q37_1 p37_2 (by norm_num) (by norm_num)

theorem q37_3 : (List.range' 2035 10).all (C18.nodeOK G18) = true :=
  all_comb q37_2 p37_3 (by norm_num) (by norm_num)

theorem q37_4 : (List.range' 2035 11).all (C18.nodeOK G18) = true :=
  all_comb q37_3 p37_4 (by norm_num) (by norm_num)

theorem q37_5 : (List.range' 2035 12).all (C18.nodeOK G18) = true :=
  all_comb q37_4 p37_5 (by norm_num) (by norm_num)

theorem q37_6 : (List.range' 2035 14).all (C18.nodeOK G18) = true :=
  all_comb q37_5 p37_6 (by norm_num) (by norm_num)

theorem q37_7 : (List.range' 2035 16).all (C18.nodeOK G18) = true :=
  all_comb q37_6 p37_7 (by norm_num) (by norm_num)

theorem q37_8 : (List.range' 2035 18).all (C18.nodeOK G18) = true :=
  all_comb q37_7 p37_8 (by norm_num) (by norm_num)

theorem q37_9 : (List.range' 2035 20).all (C18.nodeOK G18) = true :=
  all_comb q37_8 p37_9 (by norm_num) (by norm_num)

theorem q37_10 : (List.range' 2035 22).all (C18.nodeOK G18) = true :=
  all_comb q37_9 p37_10 (by norm_num) (by norm_num)

theorem q37_11 : (List.range' 2035 23).all (C18.nodeOK G18) = true :=
  all_comb q37_10 p37_11 (by norm_num) (by norm_num)

theorem q37_12 : (List.range' 2035 25).all (C18.nodeOK G18) = true :=
  all_comb q37_11 p37_12 (by norm_num) (by norm_num)

theorem q37_13 : (List.range' 2035 27).all (C18.nodeOK G18) = true :=
  all_comb q37_12 p37_13 (by norm_num) (by norm_num)

theorem q37_14 : (List.range' 2035 30).all (C18.nodeOK G18) = true :=
  all_comb q37_13 p37_14 (by norm_num) (by norm_num)

theorem q37_15 : (List.range' 2035 32).all (C18.nodeOK G18) = true :=
  all_comb q37_14 p37_15 (by norm_num) (by norm_num)

theorem q37_16 : (List.range' 2035 33).all (C18.nodeOK G18) = true :=
  all_comb q37_15 p37_16 (by norm_num) (by norm_num)

theorem q37_17 : (List.range' 2035 34).all (C18.nodeOK G18) = true :=
  all_comb q37_16 p37_17 (by norm_num) (by norm_num)

theorem q37_18 : (List.range' 2035 36).all (C18.nodeOK G18) = true :=
  all_comb q37_17 p37_18 (by norm_num) (by norm_num)

theorem q37_19 : (List.range' 2035 39).all (C18.nodeOK G18) = true :=
  all_comb q37_18 p37_19 (by norm_num) (by norm_num)

theorem q37_20 : (List.range' 2035 41).all (C18.nodeOK G18) = true :=
  all_comb q37_19 p37_20 (by norm_num) (by norm_num)

theorem q37_21 : (List.range' 2035 45).all (C18.nodeOK G18) = true :=
  all_comb q37_20 p37_21 (by norm_num) (by norm_num)

theorem q37_22 : (List.range' 2035 48).all (C18.nodeOK G18) = true :=
  all_comb q37_21 p37_22 (by norm_num) (by norm_num)

theorem q37_23 : (List.range' 2035 49).all (C18.nodeOK G18) = true :=
  all_comb q37_22 p37_23 (by norm_num) (by norm_num)

theorem q37_24 : (List.range' 2035 51).all (C18.nodeOK G18) = true :=
  all_comb q37_23 p37_24 (by norm_num) (by norm_num)

theorem q37_25 : (List.range' 2035 52).all (C18.nodeOK G18) = true :=
  all_comb q37_24 p37_25 (by norm_num) (by norm_num)

theorem q37_26 : (List.range' 2035 54).all (C18.nodeOK G18) = true :=
  all_comb q37_25 p37_26 (by norm_num) (by norm_num)

theorem q37_27 : (List.range' 2035 56).all (C18.nodeOK G18) = true :=
  all_comb q37_26 p37_27 (by norm_num) (by norm_num)

theorem q37_28 : (List.range' 2035 58).all (C18.nodeOK G18) = true :=
  all_comb q37_27 p37_28 (by norm_num) (by norm_num)

theorem q37_29 : (List.range' 2035 60).all (C18.nodeOK G18) = true :=
  all_comb q37_28 p37_29 (by norm_num) (by norm_num)

theorem q37_30 : (List.range' 2035 61).all (C18.nodeOK G18) = true :=
  all_comb q37_29 p37_30 (by norm_num) (by norm_num)

theorem q37_31 : (List.range' 2035 63).all (C18.nodeOK G18) = true :=
  all_comb q37_30 p37_31 (by norm_num) (by norm_num)

theorem q37_32 : (List.range' 2035 65).all (C18.nodeOK G18) = true :=
  all_comb q37_31 p37_32 (by norm_num) (by norm_num)

theorem q37_33 : (List.range' 2035 67).all (C18.nodeOK G18) = true :=
  all_comb q37_32 p37_33 (by norm_num) (by norm_num)

theorem q37_34 : (List.range' 2035 68).all (C18.nodeOK G18) = true :=
  all_comb q37_33 p37_34 (by norm_num) (by norm_num)

theorem ok37 : (List.range' 2035 68).all (C18.nodeOK G18) = true :=
  q37_34

end NormalNumbers.SqrtTwoRoutes.RunBudget18
