/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 129188..131179. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p114_0 : (List.range' 129188 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_1 : (List.range' 129226 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_2 : (List.range' 129255 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_3 : (List.range' 129279 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_4 : (List.range' 129312 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_5 : (List.range' 129341 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_6 : (List.range' 129375 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_7 : (List.range' 129413 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_8 : (List.range' 129449 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_9 : (List.range' 129495 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_10 : (List.range' 129532 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_11 : (List.range' 129570 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_12 : (List.range' 129608 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_13 : (List.range' 129640 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_14 : (List.range' 129680 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_15 : (List.range' 129730 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_16 : (List.range' 129762 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_17 : (List.range' 129810 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_18 : (List.range' 129852 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_19 : (List.range' 129921 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_20 : (List.range' 129967 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_21 : (List.range' 130000 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_22 : (List.range' 130042 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_23 : (List.range' 130095 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_24 : (List.range' 130145 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_25 : (List.range' 130196 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_26 : (List.range' 130244 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_27 : (List.range' 130306 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_28 : (List.range' 130371 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_29 : (List.range' 130433 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_30 : (List.range' 130486 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_31 : (List.range' 130545 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_32 : (List.range' 130581 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_33 : (List.range' 130631 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_34 : (List.range' 130672 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_35 : (List.range' 130707 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_36 : (List.range' 130742 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_37 : (List.range' 130795 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_38 : (List.range' 130852 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_39 : (List.range' 130902 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_40 : (List.range' 130948 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_41 : (List.range' 130976 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_42 : (List.range' 131014 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_43 : (List.range' 131040 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_44 : (List.range' 131077 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_45 : (List.range' 131100 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_46 : (List.range' 131147 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p114_47 : (List.range' 131178 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q114_0 : (List.range' 129188 38).all (C18.nodeOK G18) = true :=
  p114_0

theorem q114_1 : (List.range' 129188 67).all (C18.nodeOK G18) = true :=
  all_comb q114_0 p114_1 (by norm_num) (by norm_num)

theorem q114_2 : (List.range' 129188 91).all (C18.nodeOK G18) = true :=
  all_comb q114_1 p114_2 (by norm_num) (by norm_num)

theorem q114_3 : (List.range' 129188 124).all (C18.nodeOK G18) = true :=
  all_comb q114_2 p114_3 (by norm_num) (by norm_num)

theorem q114_4 : (List.range' 129188 153).all (C18.nodeOK G18) = true :=
  all_comb q114_3 p114_4 (by norm_num) (by norm_num)

theorem q114_5 : (List.range' 129188 187).all (C18.nodeOK G18) = true :=
  all_comb q114_4 p114_5 (by norm_num) (by norm_num)

theorem q114_6 : (List.range' 129188 225).all (C18.nodeOK G18) = true :=
  all_comb q114_5 p114_6 (by norm_num) (by norm_num)

theorem q114_7 : (List.range' 129188 261).all (C18.nodeOK G18) = true :=
  all_comb q114_6 p114_7 (by norm_num) (by norm_num)

theorem q114_8 : (List.range' 129188 307).all (C18.nodeOK G18) = true :=
  all_comb q114_7 p114_8 (by norm_num) (by norm_num)

theorem q114_9 : (List.range' 129188 344).all (C18.nodeOK G18) = true :=
  all_comb q114_8 p114_9 (by norm_num) (by norm_num)

theorem q114_10 : (List.range' 129188 382).all (C18.nodeOK G18) = true :=
  all_comb q114_9 p114_10 (by norm_num) (by norm_num)

theorem q114_11 : (List.range' 129188 420).all (C18.nodeOK G18) = true :=
  all_comb q114_10 p114_11 (by norm_num) (by norm_num)

theorem q114_12 : (List.range' 129188 452).all (C18.nodeOK G18) = true :=
  all_comb q114_11 p114_12 (by norm_num) (by norm_num)

theorem q114_13 : (List.range' 129188 492).all (C18.nodeOK G18) = true :=
  all_comb q114_12 p114_13 (by norm_num) (by norm_num)

theorem q114_14 : (List.range' 129188 542).all (C18.nodeOK G18) = true :=
  all_comb q114_13 p114_14 (by norm_num) (by norm_num)

theorem q114_15 : (List.range' 129188 574).all (C18.nodeOK G18) = true :=
  all_comb q114_14 p114_15 (by norm_num) (by norm_num)

theorem q114_16 : (List.range' 129188 622).all (C18.nodeOK G18) = true :=
  all_comb q114_15 p114_16 (by norm_num) (by norm_num)

theorem q114_17 : (List.range' 129188 664).all (C18.nodeOK G18) = true :=
  all_comb q114_16 p114_17 (by norm_num) (by norm_num)

theorem q114_18 : (List.range' 129188 733).all (C18.nodeOK G18) = true :=
  all_comb q114_17 p114_18 (by norm_num) (by norm_num)

theorem q114_19 : (List.range' 129188 779).all (C18.nodeOK G18) = true :=
  all_comb q114_18 p114_19 (by norm_num) (by norm_num)

theorem q114_20 : (List.range' 129188 812).all (C18.nodeOK G18) = true :=
  all_comb q114_19 p114_20 (by norm_num) (by norm_num)

theorem q114_21 : (List.range' 129188 854).all (C18.nodeOK G18) = true :=
  all_comb q114_20 p114_21 (by norm_num) (by norm_num)

theorem q114_22 : (List.range' 129188 907).all (C18.nodeOK G18) = true :=
  all_comb q114_21 p114_22 (by norm_num) (by norm_num)

theorem q114_23 : (List.range' 129188 957).all (C18.nodeOK G18) = true :=
  all_comb q114_22 p114_23 (by norm_num) (by norm_num)

theorem q114_24 : (List.range' 129188 1008).all (C18.nodeOK G18) = true :=
  all_comb q114_23 p114_24 (by norm_num) (by norm_num)

theorem q114_25 : (List.range' 129188 1056).all (C18.nodeOK G18) = true :=
  all_comb q114_24 p114_25 (by norm_num) (by norm_num)

theorem q114_26 : (List.range' 129188 1118).all (C18.nodeOK G18) = true :=
  all_comb q114_25 p114_26 (by norm_num) (by norm_num)

theorem q114_27 : (List.range' 129188 1183).all (C18.nodeOK G18) = true :=
  all_comb q114_26 p114_27 (by norm_num) (by norm_num)

theorem q114_28 : (List.range' 129188 1245).all (C18.nodeOK G18) = true :=
  all_comb q114_27 p114_28 (by norm_num) (by norm_num)

theorem q114_29 : (List.range' 129188 1298).all (C18.nodeOK G18) = true :=
  all_comb q114_28 p114_29 (by norm_num) (by norm_num)

theorem q114_30 : (List.range' 129188 1357).all (C18.nodeOK G18) = true :=
  all_comb q114_29 p114_30 (by norm_num) (by norm_num)

theorem q114_31 : (List.range' 129188 1393).all (C18.nodeOK G18) = true :=
  all_comb q114_30 p114_31 (by norm_num) (by norm_num)

theorem q114_32 : (List.range' 129188 1443).all (C18.nodeOK G18) = true :=
  all_comb q114_31 p114_32 (by norm_num) (by norm_num)

theorem q114_33 : (List.range' 129188 1484).all (C18.nodeOK G18) = true :=
  all_comb q114_32 p114_33 (by norm_num) (by norm_num)

theorem q114_34 : (List.range' 129188 1519).all (C18.nodeOK G18) = true :=
  all_comb q114_33 p114_34 (by norm_num) (by norm_num)

theorem q114_35 : (List.range' 129188 1554).all (C18.nodeOK G18) = true :=
  all_comb q114_34 p114_35 (by norm_num) (by norm_num)

theorem q114_36 : (List.range' 129188 1607).all (C18.nodeOK G18) = true :=
  all_comb q114_35 p114_36 (by norm_num) (by norm_num)

theorem q114_37 : (List.range' 129188 1664).all (C18.nodeOK G18) = true :=
  all_comb q114_36 p114_37 (by norm_num) (by norm_num)

theorem q114_38 : (List.range' 129188 1714).all (C18.nodeOK G18) = true :=
  all_comb q114_37 p114_38 (by norm_num) (by norm_num)

theorem q114_39 : (List.range' 129188 1760).all (C18.nodeOK G18) = true :=
  all_comb q114_38 p114_39 (by norm_num) (by norm_num)

theorem q114_40 : (List.range' 129188 1788).all (C18.nodeOK G18) = true :=
  all_comb q114_39 p114_40 (by norm_num) (by norm_num)

theorem q114_41 : (List.range' 129188 1826).all (C18.nodeOK G18) = true :=
  all_comb q114_40 p114_41 (by norm_num) (by norm_num)

theorem q114_42 : (List.range' 129188 1852).all (C18.nodeOK G18) = true :=
  all_comb q114_41 p114_42 (by norm_num) (by norm_num)

theorem q114_43 : (List.range' 129188 1889).all (C18.nodeOK G18) = true :=
  all_comb q114_42 p114_43 (by norm_num) (by norm_num)

theorem q114_44 : (List.range' 129188 1912).all (C18.nodeOK G18) = true :=
  all_comb q114_43 p114_44 (by norm_num) (by norm_num)

theorem q114_45 : (List.range' 129188 1959).all (C18.nodeOK G18) = true :=
  all_comb q114_44 p114_45 (by norm_num) (by norm_num)

theorem q114_46 : (List.range' 129188 1990).all (C18.nodeOK G18) = true :=
  all_comb q114_45 p114_46 (by norm_num) (by norm_num)

theorem q114_47 : (List.range' 129188 1992).all (C18.nodeOK G18) = true :=
  all_comb q114_46 p114_47 (by norm_num) (by norm_num)

theorem ok114 : (List.range' 129188 1992).all (C18.nodeOK G18) = true :=
  q114_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
