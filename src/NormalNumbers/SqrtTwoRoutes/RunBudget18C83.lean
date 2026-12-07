/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 57868..60355. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p83_0 : (List.range' 57868 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_1 : (List.range' 57922 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_2 : (List.range' 57959 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_3 : (List.range' 58014 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_4 : (List.range' 58069 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_5 : (List.range' 58102 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_6 : (List.range' 58147 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_7 : (List.range' 58199 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_8 : (List.range' 58245 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_9 : (List.range' 58315 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_10 : (List.range' 58375 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_11 : (List.range' 58435 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_12 : (List.range' 58505 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_13 : (List.range' 58549 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_14 : (List.range' 58614 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_15 : (List.range' 58656 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_16 : (List.range' 58707 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_17 : (List.range' 58740 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_18 : (List.range' 58795 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_19 : (List.range' 58842 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_20 : (List.range' 58916 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_21 : (List.range' 58993 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_22 : (List.range' 59061 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_23 : (List.range' 59118 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_24 : (List.range' 59162 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_25 : (List.range' 59222 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_26 : (List.range' 59278 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_27 : (List.range' 59342 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_28 : (List.range' 59409 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_29 : (List.range' 59466 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_30 : (List.range' 59520 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_31 : (List.range' 59580 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_32 : (List.range' 59637 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_33 : (List.range' 59690 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_34 : (List.range' 59742 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_35 : (List.range' 59776 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_36 : (List.range' 59821 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_37 : (List.range' 59868 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_38 : (List.range' 59910 81).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_39 : (List.range' 59991 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_40 : (List.range' 60016 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_41 : (List.range' 60054 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_42 : (List.range' 60090 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_43 : (List.range' 60147 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_44 : (List.range' 60169 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_45 : (List.range' 60200 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_46 : (List.range' 60241 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_47 : (List.range' 60286 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p83_48 : (List.range' 60336 20).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q83_0 : (List.range' 57868 54).all (C18.nodeOK G18) = true :=
  p83_0

theorem q83_1 : (List.range' 57868 91).all (C18.nodeOK G18) = true :=
  all_comb q83_0 p83_1 (by norm_num) (by norm_num)

theorem q83_2 : (List.range' 57868 146).all (C18.nodeOK G18) = true :=
  all_comb q83_1 p83_2 (by norm_num) (by norm_num)

theorem q83_3 : (List.range' 57868 201).all (C18.nodeOK G18) = true :=
  all_comb q83_2 p83_3 (by norm_num) (by norm_num)

theorem q83_4 : (List.range' 57868 234).all (C18.nodeOK G18) = true :=
  all_comb q83_3 p83_4 (by norm_num) (by norm_num)

theorem q83_5 : (List.range' 57868 279).all (C18.nodeOK G18) = true :=
  all_comb q83_4 p83_5 (by norm_num) (by norm_num)

theorem q83_6 : (List.range' 57868 331).all (C18.nodeOK G18) = true :=
  all_comb q83_5 p83_6 (by norm_num) (by norm_num)

theorem q83_7 : (List.range' 57868 377).all (C18.nodeOK G18) = true :=
  all_comb q83_6 p83_7 (by norm_num) (by norm_num)

theorem q83_8 : (List.range' 57868 447).all (C18.nodeOK G18) = true :=
  all_comb q83_7 p83_8 (by norm_num) (by norm_num)

theorem q83_9 : (List.range' 57868 507).all (C18.nodeOK G18) = true :=
  all_comb q83_8 p83_9 (by norm_num) (by norm_num)

theorem q83_10 : (List.range' 57868 567).all (C18.nodeOK G18) = true :=
  all_comb q83_9 p83_10 (by norm_num) (by norm_num)

theorem q83_11 : (List.range' 57868 637).all (C18.nodeOK G18) = true :=
  all_comb q83_10 p83_11 (by norm_num) (by norm_num)

theorem q83_12 : (List.range' 57868 681).all (C18.nodeOK G18) = true :=
  all_comb q83_11 p83_12 (by norm_num) (by norm_num)

theorem q83_13 : (List.range' 57868 746).all (C18.nodeOK G18) = true :=
  all_comb q83_12 p83_13 (by norm_num) (by norm_num)

theorem q83_14 : (List.range' 57868 788).all (C18.nodeOK G18) = true :=
  all_comb q83_13 p83_14 (by norm_num) (by norm_num)

theorem q83_15 : (List.range' 57868 839).all (C18.nodeOK G18) = true :=
  all_comb q83_14 p83_15 (by norm_num) (by norm_num)

theorem q83_16 : (List.range' 57868 872).all (C18.nodeOK G18) = true :=
  all_comb q83_15 p83_16 (by norm_num) (by norm_num)

theorem q83_17 : (List.range' 57868 927).all (C18.nodeOK G18) = true :=
  all_comb q83_16 p83_17 (by norm_num) (by norm_num)

theorem q83_18 : (List.range' 57868 974).all (C18.nodeOK G18) = true :=
  all_comb q83_17 p83_18 (by norm_num) (by norm_num)

theorem q83_19 : (List.range' 57868 1048).all (C18.nodeOK G18) = true :=
  all_comb q83_18 p83_19 (by norm_num) (by norm_num)

theorem q83_20 : (List.range' 57868 1125).all (C18.nodeOK G18) = true :=
  all_comb q83_19 p83_20 (by norm_num) (by norm_num)

theorem q83_21 : (List.range' 57868 1193).all (C18.nodeOK G18) = true :=
  all_comb q83_20 p83_21 (by norm_num) (by norm_num)

theorem q83_22 : (List.range' 57868 1250).all (C18.nodeOK G18) = true :=
  all_comb q83_21 p83_22 (by norm_num) (by norm_num)

theorem q83_23 : (List.range' 57868 1294).all (C18.nodeOK G18) = true :=
  all_comb q83_22 p83_23 (by norm_num) (by norm_num)

theorem q83_24 : (List.range' 57868 1354).all (C18.nodeOK G18) = true :=
  all_comb q83_23 p83_24 (by norm_num) (by norm_num)

theorem q83_25 : (List.range' 57868 1410).all (C18.nodeOK G18) = true :=
  all_comb q83_24 p83_25 (by norm_num) (by norm_num)

theorem q83_26 : (List.range' 57868 1474).all (C18.nodeOK G18) = true :=
  all_comb q83_25 p83_26 (by norm_num) (by norm_num)

theorem q83_27 : (List.range' 57868 1541).all (C18.nodeOK G18) = true :=
  all_comb q83_26 p83_27 (by norm_num) (by norm_num)

theorem q83_28 : (List.range' 57868 1598).all (C18.nodeOK G18) = true :=
  all_comb q83_27 p83_28 (by norm_num) (by norm_num)

theorem q83_29 : (List.range' 57868 1652).all (C18.nodeOK G18) = true :=
  all_comb q83_28 p83_29 (by norm_num) (by norm_num)

theorem q83_30 : (List.range' 57868 1712).all (C18.nodeOK G18) = true :=
  all_comb q83_29 p83_30 (by norm_num) (by norm_num)

theorem q83_31 : (List.range' 57868 1769).all (C18.nodeOK G18) = true :=
  all_comb q83_30 p83_31 (by norm_num) (by norm_num)

theorem q83_32 : (List.range' 57868 1822).all (C18.nodeOK G18) = true :=
  all_comb q83_31 p83_32 (by norm_num) (by norm_num)

theorem q83_33 : (List.range' 57868 1874).all (C18.nodeOK G18) = true :=
  all_comb q83_32 p83_33 (by norm_num) (by norm_num)

theorem q83_34 : (List.range' 57868 1908).all (C18.nodeOK G18) = true :=
  all_comb q83_33 p83_34 (by norm_num) (by norm_num)

theorem q83_35 : (List.range' 57868 1953).all (C18.nodeOK G18) = true :=
  all_comb q83_34 p83_35 (by norm_num) (by norm_num)

theorem q83_36 : (List.range' 57868 2000).all (C18.nodeOK G18) = true :=
  all_comb q83_35 p83_36 (by norm_num) (by norm_num)

theorem q83_37 : (List.range' 57868 2042).all (C18.nodeOK G18) = true :=
  all_comb q83_36 p83_37 (by norm_num) (by norm_num)

theorem q83_38 : (List.range' 57868 2123).all (C18.nodeOK G18) = true :=
  all_comb q83_37 p83_38 (by norm_num) (by norm_num)

theorem q83_39 : (List.range' 57868 2148).all (C18.nodeOK G18) = true :=
  all_comb q83_38 p83_39 (by norm_num) (by norm_num)

theorem q83_40 : (List.range' 57868 2186).all (C18.nodeOK G18) = true :=
  all_comb q83_39 p83_40 (by norm_num) (by norm_num)

theorem q83_41 : (List.range' 57868 2222).all (C18.nodeOK G18) = true :=
  all_comb q83_40 p83_41 (by norm_num) (by norm_num)

theorem q83_42 : (List.range' 57868 2279).all (C18.nodeOK G18) = true :=
  all_comb q83_41 p83_42 (by norm_num) (by norm_num)

theorem q83_43 : (List.range' 57868 2301).all (C18.nodeOK G18) = true :=
  all_comb q83_42 p83_43 (by norm_num) (by norm_num)

theorem q83_44 : (List.range' 57868 2332).all (C18.nodeOK G18) = true :=
  all_comb q83_43 p83_44 (by norm_num) (by norm_num)

theorem q83_45 : (List.range' 57868 2373).all (C18.nodeOK G18) = true :=
  all_comb q83_44 p83_45 (by norm_num) (by norm_num)

theorem q83_46 : (List.range' 57868 2418).all (C18.nodeOK G18) = true :=
  all_comb q83_45 p83_46 (by norm_num) (by norm_num)

theorem q83_47 : (List.range' 57868 2468).all (C18.nodeOK G18) = true :=
  all_comb q83_46 p83_47 (by norm_num) (by norm_num)

theorem q83_48 : (List.range' 57868 2488).all (C18.nodeOK G18) = true :=
  all_comb q83_47 p83_48 (by norm_num) (by norm_num)

theorem ok83 : (List.range' 57868 2488).all (C18.nodeOK G18) = true :=
  q83_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
