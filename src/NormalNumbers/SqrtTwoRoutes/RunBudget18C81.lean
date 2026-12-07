/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 53072..55481. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p81_0 : (List.range' 53072 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_1 : (List.range' 53116 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_2 : (List.range' 53152 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_3 : (List.range' 53197 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_4 : (List.range' 53263 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_5 : (List.range' 53304 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_6 : (List.range' 53359 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_7 : (List.range' 53417 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_8 : (List.range' 53459 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_9 : (List.range' 53518 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_10 : (List.range' 53570 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_11 : (List.range' 53625 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_12 : (List.range' 53695 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_13 : (List.range' 53726 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_14 : (List.range' 53780 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_15 : (List.range' 53832 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_16 : (List.range' 53870 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_17 : (List.range' 53928 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_18 : (List.range' 53968 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_19 : (List.range' 54025 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_20 : (List.range' 54068 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_21 : (List.range' 54110 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_22 : (List.range' 54154 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_23 : (List.range' 54193 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_24 : (List.range' 54241 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_25 : (List.range' 54290 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_26 : (List.range' 54326 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_27 : (List.range' 54375 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_28 : (List.range' 54424 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_29 : (List.range' 54469 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_30 : (List.range' 54525 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_31 : (List.range' 54578 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_32 : (List.range' 54647 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_33 : (List.range' 54701 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_34 : (List.range' 54749 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_35 : (List.range' 54813 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_36 : (List.range' 54858 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_37 : (List.range' 54907 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_38 : (List.range' 54945 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_39 : (List.range' 54989 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_40 : (List.range' 55045 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_41 : (List.range' 55091 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_42 : (List.range' 55132 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_43 : (List.range' 55186 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_44 : (List.range' 55244 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_45 : (List.range' 55302 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_46 : (List.range' 55349 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_47 : (List.range' 55411 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p81_48 : (List.range' 55466 16).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q81_0 : (List.range' 53072 44).all (C18.nodeOK G18) = true :=
  p81_0

theorem q81_1 : (List.range' 53072 80).all (C18.nodeOK G18) = true :=
  all_comb q81_0 p81_1 (by norm_num) (by norm_num)

theorem q81_2 : (List.range' 53072 125).all (C18.nodeOK G18) = true :=
  all_comb q81_1 p81_2 (by norm_num) (by norm_num)

theorem q81_3 : (List.range' 53072 191).all (C18.nodeOK G18) = true :=
  all_comb q81_2 p81_3 (by norm_num) (by norm_num)

theorem q81_4 : (List.range' 53072 232).all (C18.nodeOK G18) = true :=
  all_comb q81_3 p81_4 (by norm_num) (by norm_num)

theorem q81_5 : (List.range' 53072 287).all (C18.nodeOK G18) = true :=
  all_comb q81_4 p81_5 (by norm_num) (by norm_num)

theorem q81_6 : (List.range' 53072 345).all (C18.nodeOK G18) = true :=
  all_comb q81_5 p81_6 (by norm_num) (by norm_num)

theorem q81_7 : (List.range' 53072 387).all (C18.nodeOK G18) = true :=
  all_comb q81_6 p81_7 (by norm_num) (by norm_num)

theorem q81_8 : (List.range' 53072 446).all (C18.nodeOK G18) = true :=
  all_comb q81_7 p81_8 (by norm_num) (by norm_num)

theorem q81_9 : (List.range' 53072 498).all (C18.nodeOK G18) = true :=
  all_comb q81_8 p81_9 (by norm_num) (by norm_num)

theorem q81_10 : (List.range' 53072 553).all (C18.nodeOK G18) = true :=
  all_comb q81_9 p81_10 (by norm_num) (by norm_num)

theorem q81_11 : (List.range' 53072 623).all (C18.nodeOK G18) = true :=
  all_comb q81_10 p81_11 (by norm_num) (by norm_num)

theorem q81_12 : (List.range' 53072 654).all (C18.nodeOK G18) = true :=
  all_comb q81_11 p81_12 (by norm_num) (by norm_num)

theorem q81_13 : (List.range' 53072 708).all (C18.nodeOK G18) = true :=
  all_comb q81_12 p81_13 (by norm_num) (by norm_num)

theorem q81_14 : (List.range' 53072 760).all (C18.nodeOK G18) = true :=
  all_comb q81_13 p81_14 (by norm_num) (by norm_num)

theorem q81_15 : (List.range' 53072 798).all (C18.nodeOK G18) = true :=
  all_comb q81_14 p81_15 (by norm_num) (by norm_num)

theorem q81_16 : (List.range' 53072 856).all (C18.nodeOK G18) = true :=
  all_comb q81_15 p81_16 (by norm_num) (by norm_num)

theorem q81_17 : (List.range' 53072 896).all (C18.nodeOK G18) = true :=
  all_comb q81_16 p81_17 (by norm_num) (by norm_num)

theorem q81_18 : (List.range' 53072 953).all (C18.nodeOK G18) = true :=
  all_comb q81_17 p81_18 (by norm_num) (by norm_num)

theorem q81_19 : (List.range' 53072 996).all (C18.nodeOK G18) = true :=
  all_comb q81_18 p81_19 (by norm_num) (by norm_num)

theorem q81_20 : (List.range' 53072 1038).all (C18.nodeOK G18) = true :=
  all_comb q81_19 p81_20 (by norm_num) (by norm_num)

theorem q81_21 : (List.range' 53072 1082).all (C18.nodeOK G18) = true :=
  all_comb q81_20 p81_21 (by norm_num) (by norm_num)

theorem q81_22 : (List.range' 53072 1121).all (C18.nodeOK G18) = true :=
  all_comb q81_21 p81_22 (by norm_num) (by norm_num)

theorem q81_23 : (List.range' 53072 1169).all (C18.nodeOK G18) = true :=
  all_comb q81_22 p81_23 (by norm_num) (by norm_num)

theorem q81_24 : (List.range' 53072 1218).all (C18.nodeOK G18) = true :=
  all_comb q81_23 p81_24 (by norm_num) (by norm_num)

theorem q81_25 : (List.range' 53072 1254).all (C18.nodeOK G18) = true :=
  all_comb q81_24 p81_25 (by norm_num) (by norm_num)

theorem q81_26 : (List.range' 53072 1303).all (C18.nodeOK G18) = true :=
  all_comb q81_25 p81_26 (by norm_num) (by norm_num)

theorem q81_27 : (List.range' 53072 1352).all (C18.nodeOK G18) = true :=
  all_comb q81_26 p81_27 (by norm_num) (by norm_num)

theorem q81_28 : (List.range' 53072 1397).all (C18.nodeOK G18) = true :=
  all_comb q81_27 p81_28 (by norm_num) (by norm_num)

theorem q81_29 : (List.range' 53072 1453).all (C18.nodeOK G18) = true :=
  all_comb q81_28 p81_29 (by norm_num) (by norm_num)

theorem q81_30 : (List.range' 53072 1506).all (C18.nodeOK G18) = true :=
  all_comb q81_29 p81_30 (by norm_num) (by norm_num)

theorem q81_31 : (List.range' 53072 1575).all (C18.nodeOK G18) = true :=
  all_comb q81_30 p81_31 (by norm_num) (by norm_num)

theorem q81_32 : (List.range' 53072 1629).all (C18.nodeOK G18) = true :=
  all_comb q81_31 p81_32 (by norm_num) (by norm_num)

theorem q81_33 : (List.range' 53072 1677).all (C18.nodeOK G18) = true :=
  all_comb q81_32 p81_33 (by norm_num) (by norm_num)

theorem q81_34 : (List.range' 53072 1741).all (C18.nodeOK G18) = true :=
  all_comb q81_33 p81_34 (by norm_num) (by norm_num)

theorem q81_35 : (List.range' 53072 1786).all (C18.nodeOK G18) = true :=
  all_comb q81_34 p81_35 (by norm_num) (by norm_num)

theorem q81_36 : (List.range' 53072 1835).all (C18.nodeOK G18) = true :=
  all_comb q81_35 p81_36 (by norm_num) (by norm_num)

theorem q81_37 : (List.range' 53072 1873).all (C18.nodeOK G18) = true :=
  all_comb q81_36 p81_37 (by norm_num) (by norm_num)

theorem q81_38 : (List.range' 53072 1917).all (C18.nodeOK G18) = true :=
  all_comb q81_37 p81_38 (by norm_num) (by norm_num)

theorem q81_39 : (List.range' 53072 1973).all (C18.nodeOK G18) = true :=
  all_comb q81_38 p81_39 (by norm_num) (by norm_num)

theorem q81_40 : (List.range' 53072 2019).all (C18.nodeOK G18) = true :=
  all_comb q81_39 p81_40 (by norm_num) (by norm_num)

theorem q81_41 : (List.range' 53072 2060).all (C18.nodeOK G18) = true :=
  all_comb q81_40 p81_41 (by norm_num) (by norm_num)

theorem q81_42 : (List.range' 53072 2114).all (C18.nodeOK G18) = true :=
  all_comb q81_41 p81_42 (by norm_num) (by norm_num)

theorem q81_43 : (List.range' 53072 2172).all (C18.nodeOK G18) = true :=
  all_comb q81_42 p81_43 (by norm_num) (by norm_num)

theorem q81_44 : (List.range' 53072 2230).all (C18.nodeOK G18) = true :=
  all_comb q81_43 p81_44 (by norm_num) (by norm_num)

theorem q81_45 : (List.range' 53072 2277).all (C18.nodeOK G18) = true :=
  all_comb q81_44 p81_45 (by norm_num) (by norm_num)

theorem q81_46 : (List.range' 53072 2339).all (C18.nodeOK G18) = true :=
  all_comb q81_45 p81_46 (by norm_num) (by norm_num)

theorem q81_47 : (List.range' 53072 2394).all (C18.nodeOK G18) = true :=
  all_comb q81_46 p81_47 (by norm_num) (by norm_num)

theorem q81_48 : (List.range' 53072 2410).all (C18.nodeOK G18) = true :=
  all_comb q81_47 p81_48 (by norm_num) (by norm_num)

theorem ok81 : (List.range' 53072 2410).all (C18.nodeOK G18) = true :=
  q81_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
