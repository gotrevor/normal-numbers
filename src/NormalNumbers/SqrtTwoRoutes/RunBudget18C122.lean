/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 146958..149213. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p122_0 : (List.range' 146958 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_1 : (List.range' 147000 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_2 : (List.range' 147059 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_3 : (List.range' 147120 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_4 : (List.range' 147177 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_5 : (List.range' 147236 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_6 : (List.range' 147278 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_7 : (List.range' 147348 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_8 : (List.range' 147403 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_9 : (List.range' 147459 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_10 : (List.range' 147524 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_11 : (List.range' 147575 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_12 : (List.range' 147625 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_13 : (List.range' 147653 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_14 : (List.range' 147705 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_15 : (List.range' 147754 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_16 : (List.range' 147797 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_17 : (List.range' 147844 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_18 : (List.range' 147877 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_19 : (List.range' 147917 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_20 : (List.range' 147961 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_21 : (List.range' 147998 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_22 : (List.range' 148029 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_23 : (List.range' 148070 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_24 : (List.range' 148109 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_25 : (List.range' 148144 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_26 : (List.range' 148184 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_27 : (List.range' 148219 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_28 : (List.range' 148280 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_29 : (List.range' 148327 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_30 : (List.range' 148368 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_31 : (List.range' 148420 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_32 : (List.range' 148452 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_33 : (List.range' 148486 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_34 : (List.range' 148539 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_35 : (List.range' 148574 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_36 : (List.range' 148615 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_37 : (List.range' 148665 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_38 : (List.range' 148711 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_39 : (List.range' 148760 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_40 : (List.range' 148810 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_41 : (List.range' 148846 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_42 : (List.range' 148901 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_43 : (List.range' 148955 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_44 : (List.range' 148991 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_45 : (List.range' 149043 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_46 : (List.range' 149096 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_47 : (List.range' 149152 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p122_48 : (List.range' 149197 17).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q122_0 : (List.range' 146958 42).all (C18.nodeOK G18) = true :=
  p122_0

theorem q122_1 : (List.range' 146958 101).all (C18.nodeOK G18) = true :=
  all_comb q122_0 p122_1 (by norm_num) (by norm_num)

theorem q122_2 : (List.range' 146958 162).all (C18.nodeOK G18) = true :=
  all_comb q122_1 p122_2 (by norm_num) (by norm_num)

theorem q122_3 : (List.range' 146958 219).all (C18.nodeOK G18) = true :=
  all_comb q122_2 p122_3 (by norm_num) (by norm_num)

theorem q122_4 : (List.range' 146958 278).all (C18.nodeOK G18) = true :=
  all_comb q122_3 p122_4 (by norm_num) (by norm_num)

theorem q122_5 : (List.range' 146958 320).all (C18.nodeOK G18) = true :=
  all_comb q122_4 p122_5 (by norm_num) (by norm_num)

theorem q122_6 : (List.range' 146958 390).all (C18.nodeOK G18) = true :=
  all_comb q122_5 p122_6 (by norm_num) (by norm_num)

theorem q122_7 : (List.range' 146958 445).all (C18.nodeOK G18) = true :=
  all_comb q122_6 p122_7 (by norm_num) (by norm_num)

theorem q122_8 : (List.range' 146958 501).all (C18.nodeOK G18) = true :=
  all_comb q122_7 p122_8 (by norm_num) (by norm_num)

theorem q122_9 : (List.range' 146958 566).all (C18.nodeOK G18) = true :=
  all_comb q122_8 p122_9 (by norm_num) (by norm_num)

theorem q122_10 : (List.range' 146958 617).all (C18.nodeOK G18) = true :=
  all_comb q122_9 p122_10 (by norm_num) (by norm_num)

theorem q122_11 : (List.range' 146958 667).all (C18.nodeOK G18) = true :=
  all_comb q122_10 p122_11 (by norm_num) (by norm_num)

theorem q122_12 : (List.range' 146958 695).all (C18.nodeOK G18) = true :=
  all_comb q122_11 p122_12 (by norm_num) (by norm_num)

theorem q122_13 : (List.range' 146958 747).all (C18.nodeOK G18) = true :=
  all_comb q122_12 p122_13 (by norm_num) (by norm_num)

theorem q122_14 : (List.range' 146958 796).all (C18.nodeOK G18) = true :=
  all_comb q122_13 p122_14 (by norm_num) (by norm_num)

theorem q122_15 : (List.range' 146958 839).all (C18.nodeOK G18) = true :=
  all_comb q122_14 p122_15 (by norm_num) (by norm_num)

theorem q122_16 : (List.range' 146958 886).all (C18.nodeOK G18) = true :=
  all_comb q122_15 p122_16 (by norm_num) (by norm_num)

theorem q122_17 : (List.range' 146958 919).all (C18.nodeOK G18) = true :=
  all_comb q122_16 p122_17 (by norm_num) (by norm_num)

theorem q122_18 : (List.range' 146958 959).all (C18.nodeOK G18) = true :=
  all_comb q122_17 p122_18 (by norm_num) (by norm_num)

theorem q122_19 : (List.range' 146958 1003).all (C18.nodeOK G18) = true :=
  all_comb q122_18 p122_19 (by norm_num) (by norm_num)

theorem q122_20 : (List.range' 146958 1040).all (C18.nodeOK G18) = true :=
  all_comb q122_19 p122_20 (by norm_num) (by norm_num)

theorem q122_21 : (List.range' 146958 1071).all (C18.nodeOK G18) = true :=
  all_comb q122_20 p122_21 (by norm_num) (by norm_num)

theorem q122_22 : (List.range' 146958 1112).all (C18.nodeOK G18) = true :=
  all_comb q122_21 p122_22 (by norm_num) (by norm_num)

theorem q122_23 : (List.range' 146958 1151).all (C18.nodeOK G18) = true :=
  all_comb q122_22 p122_23 (by norm_num) (by norm_num)

theorem q122_24 : (List.range' 146958 1186).all (C18.nodeOK G18) = true :=
  all_comb q122_23 p122_24 (by norm_num) (by norm_num)

theorem q122_25 : (List.range' 146958 1226).all (C18.nodeOK G18) = true :=
  all_comb q122_24 p122_25 (by norm_num) (by norm_num)

theorem q122_26 : (List.range' 146958 1261).all (C18.nodeOK G18) = true :=
  all_comb q122_25 p122_26 (by norm_num) (by norm_num)

theorem q122_27 : (List.range' 146958 1322).all (C18.nodeOK G18) = true :=
  all_comb q122_26 p122_27 (by norm_num) (by norm_num)

theorem q122_28 : (List.range' 146958 1369).all (C18.nodeOK G18) = true :=
  all_comb q122_27 p122_28 (by norm_num) (by norm_num)

theorem q122_29 : (List.range' 146958 1410).all (C18.nodeOK G18) = true :=
  all_comb q122_28 p122_29 (by norm_num) (by norm_num)

theorem q122_30 : (List.range' 146958 1462).all (C18.nodeOK G18) = true :=
  all_comb q122_29 p122_30 (by norm_num) (by norm_num)

theorem q122_31 : (List.range' 146958 1494).all (C18.nodeOK G18) = true :=
  all_comb q122_30 p122_31 (by norm_num) (by norm_num)

theorem q122_32 : (List.range' 146958 1528).all (C18.nodeOK G18) = true :=
  all_comb q122_31 p122_32 (by norm_num) (by norm_num)

theorem q122_33 : (List.range' 146958 1581).all (C18.nodeOK G18) = true :=
  all_comb q122_32 p122_33 (by norm_num) (by norm_num)

theorem q122_34 : (List.range' 146958 1616).all (C18.nodeOK G18) = true :=
  all_comb q122_33 p122_34 (by norm_num) (by norm_num)

theorem q122_35 : (List.range' 146958 1657).all (C18.nodeOK G18) = true :=
  all_comb q122_34 p122_35 (by norm_num) (by norm_num)

theorem q122_36 : (List.range' 146958 1707).all (C18.nodeOK G18) = true :=
  all_comb q122_35 p122_36 (by norm_num) (by norm_num)

theorem q122_37 : (List.range' 146958 1753).all (C18.nodeOK G18) = true :=
  all_comb q122_36 p122_37 (by norm_num) (by norm_num)

theorem q122_38 : (List.range' 146958 1802).all (C18.nodeOK G18) = true :=
  all_comb q122_37 p122_38 (by norm_num) (by norm_num)

theorem q122_39 : (List.range' 146958 1852).all (C18.nodeOK G18) = true :=
  all_comb q122_38 p122_39 (by norm_num) (by norm_num)

theorem q122_40 : (List.range' 146958 1888).all (C18.nodeOK G18) = true :=
  all_comb q122_39 p122_40 (by norm_num) (by norm_num)

theorem q122_41 : (List.range' 146958 1943).all (C18.nodeOK G18) = true :=
  all_comb q122_40 p122_41 (by norm_num) (by norm_num)

theorem q122_42 : (List.range' 146958 1997).all (C18.nodeOK G18) = true :=
  all_comb q122_41 p122_42 (by norm_num) (by norm_num)

theorem q122_43 : (List.range' 146958 2033).all (C18.nodeOK G18) = true :=
  all_comb q122_42 p122_43 (by norm_num) (by norm_num)

theorem q122_44 : (List.range' 146958 2085).all (C18.nodeOK G18) = true :=
  all_comb q122_43 p122_44 (by norm_num) (by norm_num)

theorem q122_45 : (List.range' 146958 2138).all (C18.nodeOK G18) = true :=
  all_comb q122_44 p122_45 (by norm_num) (by norm_num)

theorem q122_46 : (List.range' 146958 2194).all (C18.nodeOK G18) = true :=
  all_comb q122_45 p122_46 (by norm_num) (by norm_num)

theorem q122_47 : (List.range' 146958 2239).all (C18.nodeOK G18) = true :=
  all_comb q122_46 p122_47 (by norm_num) (by norm_num)

theorem q122_48 : (List.range' 146958 2256).all (C18.nodeOK G18) = true :=
  all_comb q122_47 p122_48 (by norm_num) (by norm_num)

theorem ok122 : (List.range' 146958 2256).all (C18.nodeOK G18) = true :=
  q122_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
