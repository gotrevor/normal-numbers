/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 64268..66529. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p86_0 : (List.range' 64268 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_1 : (List.range' 64313 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_2 : (List.range' 64352 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_3 : (List.range' 64395 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_4 : (List.range' 64446 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_5 : (List.range' 64502 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_6 : (List.range' 64565 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_7 : (List.range' 64631 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_8 : (List.range' 64687 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_9 : (List.range' 64739 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_10 : (List.range' 64784 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_11 : (List.range' 64845 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_12 : (List.range' 64890 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_13 : (List.range' 64940 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_14 : (List.range' 65001 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_15 : (List.range' 65037 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_16 : (List.range' 65091 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_17 : (List.range' 65156 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_18 : (List.range' 65216 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_19 : (List.range' 65230 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_20 : (List.range' 65274 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_21 : (List.range' 65306 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_22 : (List.range' 65342 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_23 : (List.range' 65376 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_24 : (List.range' 65433 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_25 : (List.range' 65489 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_26 : (List.range' 65543 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_27 : (List.range' 65583 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_28 : (List.range' 65641 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_29 : (List.range' 65702 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_30 : (List.range' 65737 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_31 : (List.range' 65788 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_32 : (List.range' 65843 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_33 : (List.range' 65911 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_34 : (List.range' 65960 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_35 : (List.range' 66009 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_36 : (List.range' 66066 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_37 : (List.range' 66117 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_38 : (List.range' 66160 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_39 : (List.range' 66201 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_40 : (List.range' 66225 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_41 : (List.range' 66252 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_42 : (List.range' 66290 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_43 : (List.range' 66321 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_44 : (List.range' 66354 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_45 : (List.range' 66408 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_46 : (List.range' 66458 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p86_47 : (List.range' 66503 27).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q86_0 : (List.range' 64268 45).all (C18.nodeOK G18) = true :=
  p86_0

theorem q86_1 : (List.range' 64268 84).all (C18.nodeOK G18) = true :=
  all_comb q86_0 p86_1 (by norm_num) (by norm_num)

theorem q86_2 : (List.range' 64268 127).all (C18.nodeOK G18) = true :=
  all_comb q86_1 p86_2 (by norm_num) (by norm_num)

theorem q86_3 : (List.range' 64268 178).all (C18.nodeOK G18) = true :=
  all_comb q86_2 p86_3 (by norm_num) (by norm_num)

theorem q86_4 : (List.range' 64268 234).all (C18.nodeOK G18) = true :=
  all_comb q86_3 p86_4 (by norm_num) (by norm_num)

theorem q86_5 : (List.range' 64268 297).all (C18.nodeOK G18) = true :=
  all_comb q86_4 p86_5 (by norm_num) (by norm_num)

theorem q86_6 : (List.range' 64268 363).all (C18.nodeOK G18) = true :=
  all_comb q86_5 p86_6 (by norm_num) (by norm_num)

theorem q86_7 : (List.range' 64268 419).all (C18.nodeOK G18) = true :=
  all_comb q86_6 p86_7 (by norm_num) (by norm_num)

theorem q86_8 : (List.range' 64268 471).all (C18.nodeOK G18) = true :=
  all_comb q86_7 p86_8 (by norm_num) (by norm_num)

theorem q86_9 : (List.range' 64268 516).all (C18.nodeOK G18) = true :=
  all_comb q86_8 p86_9 (by norm_num) (by norm_num)

theorem q86_10 : (List.range' 64268 577).all (C18.nodeOK G18) = true :=
  all_comb q86_9 p86_10 (by norm_num) (by norm_num)

theorem q86_11 : (List.range' 64268 622).all (C18.nodeOK G18) = true :=
  all_comb q86_10 p86_11 (by norm_num) (by norm_num)

theorem q86_12 : (List.range' 64268 672).all (C18.nodeOK G18) = true :=
  all_comb q86_11 p86_12 (by norm_num) (by norm_num)

theorem q86_13 : (List.range' 64268 733).all (C18.nodeOK G18) = true :=
  all_comb q86_12 p86_13 (by norm_num) (by norm_num)

theorem q86_14 : (List.range' 64268 769).all (C18.nodeOK G18) = true :=
  all_comb q86_13 p86_14 (by norm_num) (by norm_num)

theorem q86_15 : (List.range' 64268 823).all (C18.nodeOK G18) = true :=
  all_comb q86_14 p86_15 (by norm_num) (by norm_num)

theorem q86_16 : (List.range' 64268 888).all (C18.nodeOK G18) = true :=
  all_comb q86_15 p86_16 (by norm_num) (by norm_num)

theorem q86_17 : (List.range' 64268 948).all (C18.nodeOK G18) = true :=
  all_comb q86_16 p86_17 (by norm_num) (by norm_num)

theorem q86_18 : (List.range' 64268 962).all (C18.nodeOK G18) = true :=
  all_comb q86_17 p86_18 (by norm_num) (by norm_num)

theorem q86_19 : (List.range' 64268 1006).all (C18.nodeOK G18) = true :=
  all_comb q86_18 p86_19 (by norm_num) (by norm_num)

theorem q86_20 : (List.range' 64268 1038).all (C18.nodeOK G18) = true :=
  all_comb q86_19 p86_20 (by norm_num) (by norm_num)

theorem q86_21 : (List.range' 64268 1074).all (C18.nodeOK G18) = true :=
  all_comb q86_20 p86_21 (by norm_num) (by norm_num)

theorem q86_22 : (List.range' 64268 1108).all (C18.nodeOK G18) = true :=
  all_comb q86_21 p86_22 (by norm_num) (by norm_num)

theorem q86_23 : (List.range' 64268 1165).all (C18.nodeOK G18) = true :=
  all_comb q86_22 p86_23 (by norm_num) (by norm_num)

theorem q86_24 : (List.range' 64268 1221).all (C18.nodeOK G18) = true :=
  all_comb q86_23 p86_24 (by norm_num) (by norm_num)

theorem q86_25 : (List.range' 64268 1275).all (C18.nodeOK G18) = true :=
  all_comb q86_24 p86_25 (by norm_num) (by norm_num)

theorem q86_26 : (List.range' 64268 1315).all (C18.nodeOK G18) = true :=
  all_comb q86_25 p86_26 (by norm_num) (by norm_num)

theorem q86_27 : (List.range' 64268 1373).all (C18.nodeOK G18) = true :=
  all_comb q86_26 p86_27 (by norm_num) (by norm_num)

theorem q86_28 : (List.range' 64268 1434).all (C18.nodeOK G18) = true :=
  all_comb q86_27 p86_28 (by norm_num) (by norm_num)

theorem q86_29 : (List.range' 64268 1469).all (C18.nodeOK G18) = true :=
  all_comb q86_28 p86_29 (by norm_num) (by norm_num)

theorem q86_30 : (List.range' 64268 1520).all (C18.nodeOK G18) = true :=
  all_comb q86_29 p86_30 (by norm_num) (by norm_num)

theorem q86_31 : (List.range' 64268 1575).all (C18.nodeOK G18) = true :=
  all_comb q86_30 p86_31 (by norm_num) (by norm_num)

theorem q86_32 : (List.range' 64268 1643).all (C18.nodeOK G18) = true :=
  all_comb q86_31 p86_32 (by norm_num) (by norm_num)

theorem q86_33 : (List.range' 64268 1692).all (C18.nodeOK G18) = true :=
  all_comb q86_32 p86_33 (by norm_num) (by norm_num)

theorem q86_34 : (List.range' 64268 1741).all (C18.nodeOK G18) = true :=
  all_comb q86_33 p86_34 (by norm_num) (by norm_num)

theorem q86_35 : (List.range' 64268 1798).all (C18.nodeOK G18) = true :=
  all_comb q86_34 p86_35 (by norm_num) (by norm_num)

theorem q86_36 : (List.range' 64268 1849).all (C18.nodeOK G18) = true :=
  all_comb q86_35 p86_36 (by norm_num) (by norm_num)

theorem q86_37 : (List.range' 64268 1892).all (C18.nodeOK G18) = true :=
  all_comb q86_36 p86_37 (by norm_num) (by norm_num)

theorem q86_38 : (List.range' 64268 1933).all (C18.nodeOK G18) = true :=
  all_comb q86_37 p86_38 (by norm_num) (by norm_num)

theorem q86_39 : (List.range' 64268 1957).all (C18.nodeOK G18) = true :=
  all_comb q86_38 p86_39 (by norm_num) (by norm_num)

theorem q86_40 : (List.range' 64268 1984).all (C18.nodeOK G18) = true :=
  all_comb q86_39 p86_40 (by norm_num) (by norm_num)

theorem q86_41 : (List.range' 64268 2022).all (C18.nodeOK G18) = true :=
  all_comb q86_40 p86_41 (by norm_num) (by norm_num)

theorem q86_42 : (List.range' 64268 2053).all (C18.nodeOK G18) = true :=
  all_comb q86_41 p86_42 (by norm_num) (by norm_num)

theorem q86_43 : (List.range' 64268 2086).all (C18.nodeOK G18) = true :=
  all_comb q86_42 p86_43 (by norm_num) (by norm_num)

theorem q86_44 : (List.range' 64268 2140).all (C18.nodeOK G18) = true :=
  all_comb q86_43 p86_44 (by norm_num) (by norm_num)

theorem q86_45 : (List.range' 64268 2190).all (C18.nodeOK G18) = true :=
  all_comb q86_44 p86_45 (by norm_num) (by norm_num)

theorem q86_46 : (List.range' 64268 2235).all (C18.nodeOK G18) = true :=
  all_comb q86_45 p86_46 (by norm_num) (by norm_num)

theorem q86_47 : (List.range' 64268 2262).all (C18.nodeOK G18) = true :=
  all_comb q86_46 p86_47 (by norm_num) (by norm_num)

theorem ok86 : (List.range' 64268 2262).all (C18.nodeOK G18) = true :=
  q86_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
