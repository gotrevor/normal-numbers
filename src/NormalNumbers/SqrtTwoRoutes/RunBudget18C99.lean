/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 94089..96473. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p99_0 : (List.range' 94089 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_1 : (List.range' 94116 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_2 : (List.range' 94184 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_3 : (List.range' 94239 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_4 : (List.range' 94294 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_5 : (List.range' 94337 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_6 : (List.range' 94387 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_7 : (List.range' 94456 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_8 : (List.range' 94512 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_9 : (List.range' 94580 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_10 : (List.range' 94627 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_11 : (List.range' 94680 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_12 : (List.range' 94727 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_13 : (List.range' 94765 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_14 : (List.range' 94811 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_15 : (List.range' 94860 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_16 : (List.range' 94916 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_17 : (List.range' 94957 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_18 : (List.range' 95002 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_19 : (List.range' 95035 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_20 : (List.range' 95088 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_21 : (List.range' 95141 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_22 : (List.range' 95195 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_23 : (List.range' 95251 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_24 : (List.range' 95311 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_25 : (List.range' 95362 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_26 : (List.range' 95409 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_27 : (List.range' 95463 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_28 : (List.range' 95501 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_29 : (List.range' 95538 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_30 : (List.range' 95572 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_31 : (List.range' 95615 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_32 : (List.range' 95645 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_33 : (List.range' 95679 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_34 : (List.range' 95731 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_35 : (List.range' 95785 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_36 : (List.range' 95852 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_37 : (List.range' 95905 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_38 : (List.range' 95946 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_39 : (List.range' 95987 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_40 : (List.range' 96048 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_41 : (List.range' 96099 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_42 : (List.range' 96160 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_43 : (List.range' 96221 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_44 : (List.range' 96289 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_45 : (List.range' 96338 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_46 : (List.range' 96383 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_47 : (List.range' 96425 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p99_48 : (List.range' 96471 3).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q99_0 : (List.range' 94089 27).all (C18.nodeOK G18) = true :=
  p99_0

theorem q99_1 : (List.range' 94089 95).all (C18.nodeOK G18) = true :=
  all_comb q99_0 p99_1 (by norm_num) (by norm_num)

theorem q99_2 : (List.range' 94089 150).all (C18.nodeOK G18) = true :=
  all_comb q99_1 p99_2 (by norm_num) (by norm_num)

theorem q99_3 : (List.range' 94089 205).all (C18.nodeOK G18) = true :=
  all_comb q99_2 p99_3 (by norm_num) (by norm_num)

theorem q99_4 : (List.range' 94089 248).all (C18.nodeOK G18) = true :=
  all_comb q99_3 p99_4 (by norm_num) (by norm_num)

theorem q99_5 : (List.range' 94089 298).all (C18.nodeOK G18) = true :=
  all_comb q99_4 p99_5 (by norm_num) (by norm_num)

theorem q99_6 : (List.range' 94089 367).all (C18.nodeOK G18) = true :=
  all_comb q99_5 p99_6 (by norm_num) (by norm_num)

theorem q99_7 : (List.range' 94089 423).all (C18.nodeOK G18) = true :=
  all_comb q99_6 p99_7 (by norm_num) (by norm_num)

theorem q99_8 : (List.range' 94089 491).all (C18.nodeOK G18) = true :=
  all_comb q99_7 p99_8 (by norm_num) (by norm_num)

theorem q99_9 : (List.range' 94089 538).all (C18.nodeOK G18) = true :=
  all_comb q99_8 p99_9 (by norm_num) (by norm_num)

theorem q99_10 : (List.range' 94089 591).all (C18.nodeOK G18) = true :=
  all_comb q99_9 p99_10 (by norm_num) (by norm_num)

theorem q99_11 : (List.range' 94089 638).all (C18.nodeOK G18) = true :=
  all_comb q99_10 p99_11 (by norm_num) (by norm_num)

theorem q99_12 : (List.range' 94089 676).all (C18.nodeOK G18) = true :=
  all_comb q99_11 p99_12 (by norm_num) (by norm_num)

theorem q99_13 : (List.range' 94089 722).all (C18.nodeOK G18) = true :=
  all_comb q99_12 p99_13 (by norm_num) (by norm_num)

theorem q99_14 : (List.range' 94089 771).all (C18.nodeOK G18) = true :=
  all_comb q99_13 p99_14 (by norm_num) (by norm_num)

theorem q99_15 : (List.range' 94089 827).all (C18.nodeOK G18) = true :=
  all_comb q99_14 p99_15 (by norm_num) (by norm_num)

theorem q99_16 : (List.range' 94089 868).all (C18.nodeOK G18) = true :=
  all_comb q99_15 p99_16 (by norm_num) (by norm_num)

theorem q99_17 : (List.range' 94089 913).all (C18.nodeOK G18) = true :=
  all_comb q99_16 p99_17 (by norm_num) (by norm_num)

theorem q99_18 : (List.range' 94089 946).all (C18.nodeOK G18) = true :=
  all_comb q99_17 p99_18 (by norm_num) (by norm_num)

theorem q99_19 : (List.range' 94089 999).all (C18.nodeOK G18) = true :=
  all_comb q99_18 p99_19 (by norm_num) (by norm_num)

theorem q99_20 : (List.range' 94089 1052).all (C18.nodeOK G18) = true :=
  all_comb q99_19 p99_20 (by norm_num) (by norm_num)

theorem q99_21 : (List.range' 94089 1106).all (C18.nodeOK G18) = true :=
  all_comb q99_20 p99_21 (by norm_num) (by norm_num)

theorem q99_22 : (List.range' 94089 1162).all (C18.nodeOK G18) = true :=
  all_comb q99_21 p99_22 (by norm_num) (by norm_num)

theorem q99_23 : (List.range' 94089 1222).all (C18.nodeOK G18) = true :=
  all_comb q99_22 p99_23 (by norm_num) (by norm_num)

theorem q99_24 : (List.range' 94089 1273).all (C18.nodeOK G18) = true :=
  all_comb q99_23 p99_24 (by norm_num) (by norm_num)

theorem q99_25 : (List.range' 94089 1320).all (C18.nodeOK G18) = true :=
  all_comb q99_24 p99_25 (by norm_num) (by norm_num)

theorem q99_26 : (List.range' 94089 1374).all (C18.nodeOK G18) = true :=
  all_comb q99_25 p99_26 (by norm_num) (by norm_num)

theorem q99_27 : (List.range' 94089 1412).all (C18.nodeOK G18) = true :=
  all_comb q99_26 p99_27 (by norm_num) (by norm_num)

theorem q99_28 : (List.range' 94089 1449).all (C18.nodeOK G18) = true :=
  all_comb q99_27 p99_28 (by norm_num) (by norm_num)

theorem q99_29 : (List.range' 94089 1483).all (C18.nodeOK G18) = true :=
  all_comb q99_28 p99_29 (by norm_num) (by norm_num)

theorem q99_30 : (List.range' 94089 1526).all (C18.nodeOK G18) = true :=
  all_comb q99_29 p99_30 (by norm_num) (by norm_num)

theorem q99_31 : (List.range' 94089 1556).all (C18.nodeOK G18) = true :=
  all_comb q99_30 p99_31 (by norm_num) (by norm_num)

theorem q99_32 : (List.range' 94089 1590).all (C18.nodeOK G18) = true :=
  all_comb q99_31 p99_32 (by norm_num) (by norm_num)

theorem q99_33 : (List.range' 94089 1642).all (C18.nodeOK G18) = true :=
  all_comb q99_32 p99_33 (by norm_num) (by norm_num)

theorem q99_34 : (List.range' 94089 1696).all (C18.nodeOK G18) = true :=
  all_comb q99_33 p99_34 (by norm_num) (by norm_num)

theorem q99_35 : (List.range' 94089 1763).all (C18.nodeOK G18) = true :=
  all_comb q99_34 p99_35 (by norm_num) (by norm_num)

theorem q99_36 : (List.range' 94089 1816).all (C18.nodeOK G18) = true :=
  all_comb q99_35 p99_36 (by norm_num) (by norm_num)

theorem q99_37 : (List.range' 94089 1857).all (C18.nodeOK G18) = true :=
  all_comb q99_36 p99_37 (by norm_num) (by norm_num)

theorem q99_38 : (List.range' 94089 1898).all (C18.nodeOK G18) = true :=
  all_comb q99_37 p99_38 (by norm_num) (by norm_num)

theorem q99_39 : (List.range' 94089 1959).all (C18.nodeOK G18) = true :=
  all_comb q99_38 p99_39 (by norm_num) (by norm_num)

theorem q99_40 : (List.range' 94089 2010).all (C18.nodeOK G18) = true :=
  all_comb q99_39 p99_40 (by norm_num) (by norm_num)

theorem q99_41 : (List.range' 94089 2071).all (C18.nodeOK G18) = true :=
  all_comb q99_40 p99_41 (by norm_num) (by norm_num)

theorem q99_42 : (List.range' 94089 2132).all (C18.nodeOK G18) = true :=
  all_comb q99_41 p99_42 (by norm_num) (by norm_num)

theorem q99_43 : (List.range' 94089 2200).all (C18.nodeOK G18) = true :=
  all_comb q99_42 p99_43 (by norm_num) (by norm_num)

theorem q99_44 : (List.range' 94089 2249).all (C18.nodeOK G18) = true :=
  all_comb q99_43 p99_44 (by norm_num) (by norm_num)

theorem q99_45 : (List.range' 94089 2294).all (C18.nodeOK G18) = true :=
  all_comb q99_44 p99_45 (by norm_num) (by norm_num)

theorem q99_46 : (List.range' 94089 2336).all (C18.nodeOK G18) = true :=
  all_comb q99_45 p99_46 (by norm_num) (by norm_num)

theorem q99_47 : (List.range' 94089 2382).all (C18.nodeOK G18) = true :=
  all_comb q99_46 p99_47 (by norm_num) (by norm_num)

theorem q99_48 : (List.range' 94089 2385).all (C18.nodeOK G18) = true :=
  all_comb q99_47 p99_48 (by norm_num) (by norm_num)

theorem ok99 : (List.range' 94089 2385).all (C18.nodeOK G18) = true :=
  q99_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
