/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 19097..21106. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p66_0 : (List.range' 19097 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_1 : (List.range' 19170 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_2 : (List.range' 19247 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_3 : (List.range' 19290 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_4 : (List.range' 19334 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_5 : (List.range' 19386 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_6 : (List.range' 19437 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_7 : (List.range' 19471 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_8 : (List.range' 19508 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_9 : (List.range' 19561 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_10 : (List.range' 19616 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_11 : (List.range' 19667 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_12 : (List.range' 19720 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_13 : (List.range' 19778 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_14 : (List.range' 19798 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_15 : (List.range' 19828 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_16 : (List.range' 19879 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_17 : (List.range' 19903 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_18 : (List.range' 19945 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_19 : (List.range' 19990 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_20 : (List.range' 20027 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_21 : (List.range' 20076 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_22 : (List.range' 20125 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_23 : (List.range' 20167 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_24 : (List.range' 20209 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_25 : (List.range' 20271 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_26 : (List.range' 20322 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_27 : (List.range' 20367 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_28 : (List.range' 20426 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_29 : (List.range' 20467 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_30 : (List.range' 20493 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_31 : (List.range' 20513 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_32 : (List.range' 20553 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_33 : (List.range' 20591 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_34 : (List.range' 20632 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_35 : (List.range' 20658 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_36 : (List.range' 20703 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_37 : (List.range' 20733 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_38 : (List.range' 20770 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_39 : (List.range' 20823 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_40 : (List.range' 20850 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_41 : (List.range' 20876 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_42 : (List.range' 20918 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_43 : (List.range' 20960 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_44 : (List.range' 20991 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_45 : (List.range' 21021 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_46 : (List.range' 21076 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p66_47 : (List.range' 21097 10).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q66_0 : (List.range' 19097 73).all (C18.nodeOK G18) = true :=
  p66_0

theorem q66_1 : (List.range' 19097 150).all (C18.nodeOK G18) = true :=
  all_comb q66_0 p66_1 (by norm_num) (by norm_num)

theorem q66_2 : (List.range' 19097 193).all (C18.nodeOK G18) = true :=
  all_comb q66_1 p66_2 (by norm_num) (by norm_num)

theorem q66_3 : (List.range' 19097 237).all (C18.nodeOK G18) = true :=
  all_comb q66_2 p66_3 (by norm_num) (by norm_num)

theorem q66_4 : (List.range' 19097 289).all (C18.nodeOK G18) = true :=
  all_comb q66_3 p66_4 (by norm_num) (by norm_num)

theorem q66_5 : (List.range' 19097 340).all (C18.nodeOK G18) = true :=
  all_comb q66_4 p66_5 (by norm_num) (by norm_num)

theorem q66_6 : (List.range' 19097 374).all (C18.nodeOK G18) = true :=
  all_comb q66_5 p66_6 (by norm_num) (by norm_num)

theorem q66_7 : (List.range' 19097 411).all (C18.nodeOK G18) = true :=
  all_comb q66_6 p66_7 (by norm_num) (by norm_num)

theorem q66_8 : (List.range' 19097 464).all (C18.nodeOK G18) = true :=
  all_comb q66_7 p66_8 (by norm_num) (by norm_num)

theorem q66_9 : (List.range' 19097 519).all (C18.nodeOK G18) = true :=
  all_comb q66_8 p66_9 (by norm_num) (by norm_num)

theorem q66_10 : (List.range' 19097 570).all (C18.nodeOK G18) = true :=
  all_comb q66_9 p66_10 (by norm_num) (by norm_num)

theorem q66_11 : (List.range' 19097 623).all (C18.nodeOK G18) = true :=
  all_comb q66_10 p66_11 (by norm_num) (by norm_num)

theorem q66_12 : (List.range' 19097 681).all (C18.nodeOK G18) = true :=
  all_comb q66_11 p66_12 (by norm_num) (by norm_num)

theorem q66_13 : (List.range' 19097 701).all (C18.nodeOK G18) = true :=
  all_comb q66_12 p66_13 (by norm_num) (by norm_num)

theorem q66_14 : (List.range' 19097 731).all (C18.nodeOK G18) = true :=
  all_comb q66_13 p66_14 (by norm_num) (by norm_num)

theorem q66_15 : (List.range' 19097 782).all (C18.nodeOK G18) = true :=
  all_comb q66_14 p66_15 (by norm_num) (by norm_num)

theorem q66_16 : (List.range' 19097 806).all (C18.nodeOK G18) = true :=
  all_comb q66_15 p66_16 (by norm_num) (by norm_num)

theorem q66_17 : (List.range' 19097 848).all (C18.nodeOK G18) = true :=
  all_comb q66_16 p66_17 (by norm_num) (by norm_num)

theorem q66_18 : (List.range' 19097 893).all (C18.nodeOK G18) = true :=
  all_comb q66_17 p66_18 (by norm_num) (by norm_num)

theorem q66_19 : (List.range' 19097 930).all (C18.nodeOK G18) = true :=
  all_comb q66_18 p66_19 (by norm_num) (by norm_num)

theorem q66_20 : (List.range' 19097 979).all (C18.nodeOK G18) = true :=
  all_comb q66_19 p66_20 (by norm_num) (by norm_num)

theorem q66_21 : (List.range' 19097 1028).all (C18.nodeOK G18) = true :=
  all_comb q66_20 p66_21 (by norm_num) (by norm_num)

theorem q66_22 : (List.range' 19097 1070).all (C18.nodeOK G18) = true :=
  all_comb q66_21 p66_22 (by norm_num) (by norm_num)

theorem q66_23 : (List.range' 19097 1112).all (C18.nodeOK G18) = true :=
  all_comb q66_22 p66_23 (by norm_num) (by norm_num)

theorem q66_24 : (List.range' 19097 1174).all (C18.nodeOK G18) = true :=
  all_comb q66_23 p66_24 (by norm_num) (by norm_num)

theorem q66_25 : (List.range' 19097 1225).all (C18.nodeOK G18) = true :=
  all_comb q66_24 p66_25 (by norm_num) (by norm_num)

theorem q66_26 : (List.range' 19097 1270).all (C18.nodeOK G18) = true :=
  all_comb q66_25 p66_26 (by norm_num) (by norm_num)

theorem q66_27 : (List.range' 19097 1329).all (C18.nodeOK G18) = true :=
  all_comb q66_26 p66_27 (by norm_num) (by norm_num)

theorem q66_28 : (List.range' 19097 1370).all (C18.nodeOK G18) = true :=
  all_comb q66_27 p66_28 (by norm_num) (by norm_num)

theorem q66_29 : (List.range' 19097 1396).all (C18.nodeOK G18) = true :=
  all_comb q66_28 p66_29 (by norm_num) (by norm_num)

theorem q66_30 : (List.range' 19097 1416).all (C18.nodeOK G18) = true :=
  all_comb q66_29 p66_30 (by norm_num) (by norm_num)

theorem q66_31 : (List.range' 19097 1456).all (C18.nodeOK G18) = true :=
  all_comb q66_30 p66_31 (by norm_num) (by norm_num)

theorem q66_32 : (List.range' 19097 1494).all (C18.nodeOK G18) = true :=
  all_comb q66_31 p66_32 (by norm_num) (by norm_num)

theorem q66_33 : (List.range' 19097 1535).all (C18.nodeOK G18) = true :=
  all_comb q66_32 p66_33 (by norm_num) (by norm_num)

theorem q66_34 : (List.range' 19097 1561).all (C18.nodeOK G18) = true :=
  all_comb q66_33 p66_34 (by norm_num) (by norm_num)

theorem q66_35 : (List.range' 19097 1606).all (C18.nodeOK G18) = true :=
  all_comb q66_34 p66_35 (by norm_num) (by norm_num)

theorem q66_36 : (List.range' 19097 1636).all (C18.nodeOK G18) = true :=
  all_comb q66_35 p66_36 (by norm_num) (by norm_num)

theorem q66_37 : (List.range' 19097 1673).all (C18.nodeOK G18) = true :=
  all_comb q66_36 p66_37 (by norm_num) (by norm_num)

theorem q66_38 : (List.range' 19097 1726).all (C18.nodeOK G18) = true :=
  all_comb q66_37 p66_38 (by norm_num) (by norm_num)

theorem q66_39 : (List.range' 19097 1753).all (C18.nodeOK G18) = true :=
  all_comb q66_38 p66_39 (by norm_num) (by norm_num)

theorem q66_40 : (List.range' 19097 1779).all (C18.nodeOK G18) = true :=
  all_comb q66_39 p66_40 (by norm_num) (by norm_num)

theorem q66_41 : (List.range' 19097 1821).all (C18.nodeOK G18) = true :=
  all_comb q66_40 p66_41 (by norm_num) (by norm_num)

theorem q66_42 : (List.range' 19097 1863).all (C18.nodeOK G18) = true :=
  all_comb q66_41 p66_42 (by norm_num) (by norm_num)

theorem q66_43 : (List.range' 19097 1894).all (C18.nodeOK G18) = true :=
  all_comb q66_42 p66_43 (by norm_num) (by norm_num)

theorem q66_44 : (List.range' 19097 1924).all (C18.nodeOK G18) = true :=
  all_comb q66_43 p66_44 (by norm_num) (by norm_num)

theorem q66_45 : (List.range' 19097 1979).all (C18.nodeOK G18) = true :=
  all_comb q66_44 p66_45 (by norm_num) (by norm_num)

theorem q66_46 : (List.range' 19097 2000).all (C18.nodeOK G18) = true :=
  all_comb q66_45 p66_46 (by norm_num) (by norm_num)

theorem q66_47 : (List.range' 19097 2010).all (C18.nodeOK G18) = true :=
  all_comb q66_46 p66_47 (by norm_num) (by norm_num)

theorem ok66 : (List.range' 19097 2010).all (C18.nodeOK G18) = true :=
  q66_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
