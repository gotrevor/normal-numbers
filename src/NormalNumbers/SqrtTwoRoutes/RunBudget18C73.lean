/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 34157..36871. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p73_0 : (List.range' 34157 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_1 : (List.range' 34197 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_2 : (List.range' 34254 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_3 : (List.range' 34317 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_4 : (List.range' 34373 86).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_5 : (List.range' 34459 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_6 : (List.range' 34501 86).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_7 : (List.range' 34587 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_8 : (List.range' 34649 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_9 : (List.range' 34707 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_10 : (List.range' 34773 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_11 : (List.range' 34811 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_12 : (List.range' 34873 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_13 : (List.range' 34917 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_14 : (List.range' 34966 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_15 : (List.range' 35019 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_16 : (List.range' 35060 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_17 : (List.range' 35136 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_18 : (List.range' 35186 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_19 : (List.range' 35261 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_20 : (List.range' 35326 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_21 : (List.range' 35382 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_22 : (List.range' 35432 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_23 : (List.range' 35505 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_24 : (List.range' 35558 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_25 : (List.range' 35627 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_26 : (List.range' 35689 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_27 : (List.range' 35732 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_28 : (List.range' 35777 88).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_29 : (List.range' 35865 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_30 : (List.range' 35887 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_31 : (List.range' 35944 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_32 : (List.range' 35997 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_33 : (List.range' 36038 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_34 : (List.range' 36074 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_35 : (List.range' 36120 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_36 : (List.range' 36173 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_37 : (List.range' 36215 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_38 : (List.range' 36282 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_39 : (List.range' 36336 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_40 : (List.range' 36394 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_41 : (List.range' 36449 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_42 : (List.range' 36506 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_43 : (List.range' 36543 89).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_44 : (List.range' 36632 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_45 : (List.range' 36693 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_46 : (List.range' 36747 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_47 : (List.range' 36807 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p73_48 : (List.range' 36848 24).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q73_0 : (List.range' 34157 40).all (C18.nodeOK G18) = true :=
  p73_0

theorem q73_1 : (List.range' 34157 97).all (C18.nodeOK G18) = true :=
  all_comb q73_0 p73_1 (by norm_num) (by norm_num)

theorem q73_2 : (List.range' 34157 160).all (C18.nodeOK G18) = true :=
  all_comb q73_1 p73_2 (by norm_num) (by norm_num)

theorem q73_3 : (List.range' 34157 216).all (C18.nodeOK G18) = true :=
  all_comb q73_2 p73_3 (by norm_num) (by norm_num)

theorem q73_4 : (List.range' 34157 302).all (C18.nodeOK G18) = true :=
  all_comb q73_3 p73_4 (by norm_num) (by norm_num)

theorem q73_5 : (List.range' 34157 344).all (C18.nodeOK G18) = true :=
  all_comb q73_4 p73_5 (by norm_num) (by norm_num)

theorem q73_6 : (List.range' 34157 430).all (C18.nodeOK G18) = true :=
  all_comb q73_5 p73_6 (by norm_num) (by norm_num)

theorem q73_7 : (List.range' 34157 492).all (C18.nodeOK G18) = true :=
  all_comb q73_6 p73_7 (by norm_num) (by norm_num)

theorem q73_8 : (List.range' 34157 550).all (C18.nodeOK G18) = true :=
  all_comb q73_7 p73_8 (by norm_num) (by norm_num)

theorem q73_9 : (List.range' 34157 616).all (C18.nodeOK G18) = true :=
  all_comb q73_8 p73_9 (by norm_num) (by norm_num)

theorem q73_10 : (List.range' 34157 654).all (C18.nodeOK G18) = true :=
  all_comb q73_9 p73_10 (by norm_num) (by norm_num)

theorem q73_11 : (List.range' 34157 716).all (C18.nodeOK G18) = true :=
  all_comb q73_10 p73_11 (by norm_num) (by norm_num)

theorem q73_12 : (List.range' 34157 760).all (C18.nodeOK G18) = true :=
  all_comb q73_11 p73_12 (by norm_num) (by norm_num)

theorem q73_13 : (List.range' 34157 809).all (C18.nodeOK G18) = true :=
  all_comb q73_12 p73_13 (by norm_num) (by norm_num)

theorem q73_14 : (List.range' 34157 862).all (C18.nodeOK G18) = true :=
  all_comb q73_13 p73_14 (by norm_num) (by norm_num)

theorem q73_15 : (List.range' 34157 903).all (C18.nodeOK G18) = true :=
  all_comb q73_14 p73_15 (by norm_num) (by norm_num)

theorem q73_16 : (List.range' 34157 979).all (C18.nodeOK G18) = true :=
  all_comb q73_15 p73_16 (by norm_num) (by norm_num)

theorem q73_17 : (List.range' 34157 1029).all (C18.nodeOK G18) = true :=
  all_comb q73_16 p73_17 (by norm_num) (by norm_num)

theorem q73_18 : (List.range' 34157 1104).all (C18.nodeOK G18) = true :=
  all_comb q73_17 p73_18 (by norm_num) (by norm_num)

theorem q73_19 : (List.range' 34157 1169).all (C18.nodeOK G18) = true :=
  all_comb q73_18 p73_19 (by norm_num) (by norm_num)

theorem q73_20 : (List.range' 34157 1225).all (C18.nodeOK G18) = true :=
  all_comb q73_19 p73_20 (by norm_num) (by norm_num)

theorem q73_21 : (List.range' 34157 1275).all (C18.nodeOK G18) = true :=
  all_comb q73_20 p73_21 (by norm_num) (by norm_num)

theorem q73_22 : (List.range' 34157 1348).all (C18.nodeOK G18) = true :=
  all_comb q73_21 p73_22 (by norm_num) (by norm_num)

theorem q73_23 : (List.range' 34157 1401).all (C18.nodeOK G18) = true :=
  all_comb q73_22 p73_23 (by norm_num) (by norm_num)

theorem q73_24 : (List.range' 34157 1470).all (C18.nodeOK G18) = true :=
  all_comb q73_23 p73_24 (by norm_num) (by norm_num)

theorem q73_25 : (List.range' 34157 1532).all (C18.nodeOK G18) = true :=
  all_comb q73_24 p73_25 (by norm_num) (by norm_num)

theorem q73_26 : (List.range' 34157 1575).all (C18.nodeOK G18) = true :=
  all_comb q73_25 p73_26 (by norm_num) (by norm_num)

theorem q73_27 : (List.range' 34157 1620).all (C18.nodeOK G18) = true :=
  all_comb q73_26 p73_27 (by norm_num) (by norm_num)

theorem q73_28 : (List.range' 34157 1708).all (C18.nodeOK G18) = true :=
  all_comb q73_27 p73_28 (by norm_num) (by norm_num)

theorem q73_29 : (List.range' 34157 1730).all (C18.nodeOK G18) = true :=
  all_comb q73_28 p73_29 (by norm_num) (by norm_num)

theorem q73_30 : (List.range' 34157 1787).all (C18.nodeOK G18) = true :=
  all_comb q73_29 p73_30 (by norm_num) (by norm_num)

theorem q73_31 : (List.range' 34157 1840).all (C18.nodeOK G18) = true :=
  all_comb q73_30 p73_31 (by norm_num) (by norm_num)

theorem q73_32 : (List.range' 34157 1881).all (C18.nodeOK G18) = true :=
  all_comb q73_31 p73_32 (by norm_num) (by norm_num)

theorem q73_33 : (List.range' 34157 1917).all (C18.nodeOK G18) = true :=
  all_comb q73_32 p73_33 (by norm_num) (by norm_num)

theorem q73_34 : (List.range' 34157 1963).all (C18.nodeOK G18) = true :=
  all_comb q73_33 p73_34 (by norm_num) (by norm_num)

theorem q73_35 : (List.range' 34157 2016).all (C18.nodeOK G18) = true :=
  all_comb q73_34 p73_35 (by norm_num) (by norm_num)

theorem q73_36 : (List.range' 34157 2058).all (C18.nodeOK G18) = true :=
  all_comb q73_35 p73_36 (by norm_num) (by norm_num)

theorem q73_37 : (List.range' 34157 2125).all (C18.nodeOK G18) = true :=
  all_comb q73_36 p73_37 (by norm_num) (by norm_num)

theorem q73_38 : (List.range' 34157 2179).all (C18.nodeOK G18) = true :=
  all_comb q73_37 p73_38 (by norm_num) (by norm_num)

theorem q73_39 : (List.range' 34157 2237).all (C18.nodeOK G18) = true :=
  all_comb q73_38 p73_39 (by norm_num) (by norm_num)

theorem q73_40 : (List.range' 34157 2292).all (C18.nodeOK G18) = true :=
  all_comb q73_39 p73_40 (by norm_num) (by norm_num)

theorem q73_41 : (List.range' 34157 2349).all (C18.nodeOK G18) = true :=
  all_comb q73_40 p73_41 (by norm_num) (by norm_num)

theorem q73_42 : (List.range' 34157 2386).all (C18.nodeOK G18) = true :=
  all_comb q73_41 p73_42 (by norm_num) (by norm_num)

theorem q73_43 : (List.range' 34157 2475).all (C18.nodeOK G18) = true :=
  all_comb q73_42 p73_43 (by norm_num) (by norm_num)

theorem q73_44 : (List.range' 34157 2536).all (C18.nodeOK G18) = true :=
  all_comb q73_43 p73_44 (by norm_num) (by norm_num)

theorem q73_45 : (List.range' 34157 2590).all (C18.nodeOK G18) = true :=
  all_comb q73_44 p73_45 (by norm_num) (by norm_num)

theorem q73_46 : (List.range' 34157 2650).all (C18.nodeOK G18) = true :=
  all_comb q73_45 p73_46 (by norm_num) (by norm_num)

theorem q73_47 : (List.range' 34157 2691).all (C18.nodeOK G18) = true :=
  all_comb q73_46 p73_47 (by norm_num) (by norm_num)

theorem q73_48 : (List.range' 34157 2715).all (C18.nodeOK G18) = true :=
  all_comb q73_47 p73_48 (by norm_num) (by norm_num)

theorem ok73 : (List.range' 34157 2715).all (C18.nodeOK G18) = true :=
  q73_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
