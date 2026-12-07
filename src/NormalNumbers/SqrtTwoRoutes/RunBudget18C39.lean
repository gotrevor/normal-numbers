/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 2166..2218. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p39_0 : (List.range' 2166 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_1 : (List.range' 2167 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_2 : (List.range' 2169 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_3 : (List.range' 2171 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_4 : (List.range' 2172 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_5 : (List.range' 2173 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_6 : (List.range' 2175 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_7 : (List.range' 2178 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_8 : (List.range' 2179 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_9 : (List.range' 2180 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_10 : (List.range' 2182 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_11 : (List.range' 2184 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_12 : (List.range' 2185 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_13 : (List.range' 2186 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_14 : (List.range' 2188 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_15 : (List.range' 2190 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_16 : (List.range' 2192 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_17 : (List.range' 2193 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_18 : (List.range' 2194 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_19 : (List.range' 2195 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_20 : (List.range' 2197 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_21 : (List.range' 2199 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_22 : (List.range' 2200 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_23 : (List.range' 2202 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_24 : (List.range' 2204 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_25 : (List.range' 2206 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_26 : (List.range' 2207 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_27 : (List.range' 2209 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_28 : (List.range' 2210 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_29 : (List.range' 2211 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_30 : (List.range' 2212 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_31 : (List.range' 2214 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p39_32 : (List.range' 2217 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q39_0 : (List.range' 2166 1).all (C18.nodeOK G18) = true :=
  p39_0

theorem q39_1 : (List.range' 2166 3).all (C18.nodeOK G18) = true :=
  all_comb q39_0 p39_1 (by norm_num) (by norm_num)

theorem q39_2 : (List.range' 2166 5).all (C18.nodeOK G18) = true :=
  all_comb q39_1 p39_2 (by norm_num) (by norm_num)

theorem q39_3 : (List.range' 2166 6).all (C18.nodeOK G18) = true :=
  all_comb q39_2 p39_3 (by norm_num) (by norm_num)

theorem q39_4 : (List.range' 2166 7).all (C18.nodeOK G18) = true :=
  all_comb q39_3 p39_4 (by norm_num) (by norm_num)

theorem q39_5 : (List.range' 2166 9).all (C18.nodeOK G18) = true :=
  all_comb q39_4 p39_5 (by norm_num) (by norm_num)

theorem q39_6 : (List.range' 2166 12).all (C18.nodeOK G18) = true :=
  all_comb q39_5 p39_6 (by norm_num) (by norm_num)

theorem q39_7 : (List.range' 2166 13).all (C18.nodeOK G18) = true :=
  all_comb q39_6 p39_7 (by norm_num) (by norm_num)

theorem q39_8 : (List.range' 2166 14).all (C18.nodeOK G18) = true :=
  all_comb q39_7 p39_8 (by norm_num) (by norm_num)

theorem q39_9 : (List.range' 2166 16).all (C18.nodeOK G18) = true :=
  all_comb q39_8 p39_9 (by norm_num) (by norm_num)

theorem q39_10 : (List.range' 2166 18).all (C18.nodeOK G18) = true :=
  all_comb q39_9 p39_10 (by norm_num) (by norm_num)

theorem q39_11 : (List.range' 2166 19).all (C18.nodeOK G18) = true :=
  all_comb q39_10 p39_11 (by norm_num) (by norm_num)

theorem q39_12 : (List.range' 2166 20).all (C18.nodeOK G18) = true :=
  all_comb q39_11 p39_12 (by norm_num) (by norm_num)

theorem q39_13 : (List.range' 2166 22).all (C18.nodeOK G18) = true :=
  all_comb q39_12 p39_13 (by norm_num) (by norm_num)

theorem q39_14 : (List.range' 2166 24).all (C18.nodeOK G18) = true :=
  all_comb q39_13 p39_14 (by norm_num) (by norm_num)

theorem q39_15 : (List.range' 2166 26).all (C18.nodeOK G18) = true :=
  all_comb q39_14 p39_15 (by norm_num) (by norm_num)

theorem q39_16 : (List.range' 2166 27).all (C18.nodeOK G18) = true :=
  all_comb q39_15 p39_16 (by norm_num) (by norm_num)

theorem q39_17 : (List.range' 2166 28).all (C18.nodeOK G18) = true :=
  all_comb q39_16 p39_17 (by norm_num) (by norm_num)

theorem q39_18 : (List.range' 2166 29).all (C18.nodeOK G18) = true :=
  all_comb q39_17 p39_18 (by norm_num) (by norm_num)

theorem q39_19 : (List.range' 2166 31).all (C18.nodeOK G18) = true :=
  all_comb q39_18 p39_19 (by norm_num) (by norm_num)

theorem q39_20 : (List.range' 2166 33).all (C18.nodeOK G18) = true :=
  all_comb q39_19 p39_20 (by norm_num) (by norm_num)

theorem q39_21 : (List.range' 2166 34).all (C18.nodeOK G18) = true :=
  all_comb q39_20 p39_21 (by norm_num) (by norm_num)

theorem q39_22 : (List.range' 2166 36).all (C18.nodeOK G18) = true :=
  all_comb q39_21 p39_22 (by norm_num) (by norm_num)

theorem q39_23 : (List.range' 2166 38).all (C18.nodeOK G18) = true :=
  all_comb q39_22 p39_23 (by norm_num) (by norm_num)

theorem q39_24 : (List.range' 2166 40).all (C18.nodeOK G18) = true :=
  all_comb q39_23 p39_24 (by norm_num) (by norm_num)

theorem q39_25 : (List.range' 2166 41).all (C18.nodeOK G18) = true :=
  all_comb q39_24 p39_25 (by norm_num) (by norm_num)

theorem q39_26 : (List.range' 2166 43).all (C18.nodeOK G18) = true :=
  all_comb q39_25 p39_26 (by norm_num) (by norm_num)

theorem q39_27 : (List.range' 2166 44).all (C18.nodeOK G18) = true :=
  all_comb q39_26 p39_27 (by norm_num) (by norm_num)

theorem q39_28 : (List.range' 2166 45).all (C18.nodeOK G18) = true :=
  all_comb q39_27 p39_28 (by norm_num) (by norm_num)

theorem q39_29 : (List.range' 2166 46).all (C18.nodeOK G18) = true :=
  all_comb q39_28 p39_29 (by norm_num) (by norm_num)

theorem q39_30 : (List.range' 2166 48).all (C18.nodeOK G18) = true :=
  all_comb q39_29 p39_30 (by norm_num) (by norm_num)

theorem q39_31 : (List.range' 2166 51).all (C18.nodeOK G18) = true :=
  all_comb q39_30 p39_31 (by norm_num) (by norm_num)

theorem q39_32 : (List.range' 2166 53).all (C18.nodeOK G18) = true :=
  all_comb q39_31 p39_32 (by norm_num) (by norm_num)

theorem ok39 : (List.range' 2166 53).all (C18.nodeOK G18) = true :=
  q39_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
