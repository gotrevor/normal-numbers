/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 103217..105569. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p103_0 : (List.range' 103217 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_1 : (List.range' 103256 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_2 : (List.range' 103275 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_3 : (List.range' 103299 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_4 : (List.range' 103342 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_5 : (List.range' 103370 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_6 : (List.range' 103425 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_7 : (List.range' 103473 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_8 : (List.range' 103528 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_9 : (List.range' 103565 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_10 : (List.range' 103607 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_11 : (List.range' 103676 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_12 : (List.range' 103729 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_13 : (List.range' 103773 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_14 : (List.range' 103829 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_15 : (List.range' 103863 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_16 : (List.range' 103888 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_17 : (List.range' 103948 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_18 : (List.range' 104006 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_19 : (List.range' 104054 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_20 : (List.range' 104083 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_21 : (List.range' 104118 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_22 : (List.range' 104155 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_23 : (List.range' 104198 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_24 : (List.range' 104247 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_25 : (List.range' 104308 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_26 : (List.range' 104336 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_27 : (List.range' 104363 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_28 : (List.range' 104420 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_29 : (List.range' 104475 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_30 : (List.range' 104540 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_31 : (List.range' 104606 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_32 : (List.range' 104666 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_33 : (List.range' 104735 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_34 : (List.range' 104792 93).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_35 : (List.range' 104885 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_36 : (List.range' 104944 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_37 : (List.range' 105001 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_38 : (List.range' 105062 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_39 : (List.range' 105114 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_40 : (List.range' 105155 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_41 : (List.range' 105198 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_42 : (List.range' 105239 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_43 : (List.range' 105271 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_44 : (List.range' 105335 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_45 : (List.range' 105400 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_46 : (List.range' 105432 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_47 : (List.range' 105499 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p103_48 : (List.range' 105549 21).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q103_0 : (List.range' 103217 39).all (C18.nodeOK G18) = true :=
  p103_0

theorem q103_1 : (List.range' 103217 58).all (C18.nodeOK G18) = true :=
  all_comb q103_0 p103_1 (by norm_num) (by norm_num)

theorem q103_2 : (List.range' 103217 82).all (C18.nodeOK G18) = true :=
  all_comb q103_1 p103_2 (by norm_num) (by norm_num)

theorem q103_3 : (List.range' 103217 125).all (C18.nodeOK G18) = true :=
  all_comb q103_2 p103_3 (by norm_num) (by norm_num)

theorem q103_4 : (List.range' 103217 153).all (C18.nodeOK G18) = true :=
  all_comb q103_3 p103_4 (by norm_num) (by norm_num)

theorem q103_5 : (List.range' 103217 208).all (C18.nodeOK G18) = true :=
  all_comb q103_4 p103_5 (by norm_num) (by norm_num)

theorem q103_6 : (List.range' 103217 256).all (C18.nodeOK G18) = true :=
  all_comb q103_5 p103_6 (by norm_num) (by norm_num)

theorem q103_7 : (List.range' 103217 311).all (C18.nodeOK G18) = true :=
  all_comb q103_6 p103_7 (by norm_num) (by norm_num)

theorem q103_8 : (List.range' 103217 348).all (C18.nodeOK G18) = true :=
  all_comb q103_7 p103_8 (by norm_num) (by norm_num)

theorem q103_9 : (List.range' 103217 390).all (C18.nodeOK G18) = true :=
  all_comb q103_8 p103_9 (by norm_num) (by norm_num)

theorem q103_10 : (List.range' 103217 459).all (C18.nodeOK G18) = true :=
  all_comb q103_9 p103_10 (by norm_num) (by norm_num)

theorem q103_11 : (List.range' 103217 512).all (C18.nodeOK G18) = true :=
  all_comb q103_10 p103_11 (by norm_num) (by norm_num)

theorem q103_12 : (List.range' 103217 556).all (C18.nodeOK G18) = true :=
  all_comb q103_11 p103_12 (by norm_num) (by norm_num)

theorem q103_13 : (List.range' 103217 612).all (C18.nodeOK G18) = true :=
  all_comb q103_12 p103_13 (by norm_num) (by norm_num)

theorem q103_14 : (List.range' 103217 646).all (C18.nodeOK G18) = true :=
  all_comb q103_13 p103_14 (by norm_num) (by norm_num)

theorem q103_15 : (List.range' 103217 671).all (C18.nodeOK G18) = true :=
  all_comb q103_14 p103_15 (by norm_num) (by norm_num)

theorem q103_16 : (List.range' 103217 731).all (C18.nodeOK G18) = true :=
  all_comb q103_15 p103_16 (by norm_num) (by norm_num)

theorem q103_17 : (List.range' 103217 789).all (C18.nodeOK G18) = true :=
  all_comb q103_16 p103_17 (by norm_num) (by norm_num)

theorem q103_18 : (List.range' 103217 837).all (C18.nodeOK G18) = true :=
  all_comb q103_17 p103_18 (by norm_num) (by norm_num)

theorem q103_19 : (List.range' 103217 866).all (C18.nodeOK G18) = true :=
  all_comb q103_18 p103_19 (by norm_num) (by norm_num)

theorem q103_20 : (List.range' 103217 901).all (C18.nodeOK G18) = true :=
  all_comb q103_19 p103_20 (by norm_num) (by norm_num)

theorem q103_21 : (List.range' 103217 938).all (C18.nodeOK G18) = true :=
  all_comb q103_20 p103_21 (by norm_num) (by norm_num)

theorem q103_22 : (List.range' 103217 981).all (C18.nodeOK G18) = true :=
  all_comb q103_21 p103_22 (by norm_num) (by norm_num)

theorem q103_23 : (List.range' 103217 1030).all (C18.nodeOK G18) = true :=
  all_comb q103_22 p103_23 (by norm_num) (by norm_num)

theorem q103_24 : (List.range' 103217 1091).all (C18.nodeOK G18) = true :=
  all_comb q103_23 p103_24 (by norm_num) (by norm_num)

theorem q103_25 : (List.range' 103217 1119).all (C18.nodeOK G18) = true :=
  all_comb q103_24 p103_25 (by norm_num) (by norm_num)

theorem q103_26 : (List.range' 103217 1146).all (C18.nodeOK G18) = true :=
  all_comb q103_25 p103_26 (by norm_num) (by norm_num)

theorem q103_27 : (List.range' 103217 1203).all (C18.nodeOK G18) = true :=
  all_comb q103_26 p103_27 (by norm_num) (by norm_num)

theorem q103_28 : (List.range' 103217 1258).all (C18.nodeOK G18) = true :=
  all_comb q103_27 p103_28 (by norm_num) (by norm_num)

theorem q103_29 : (List.range' 103217 1323).all (C18.nodeOK G18) = true :=
  all_comb q103_28 p103_29 (by norm_num) (by norm_num)

theorem q103_30 : (List.range' 103217 1389).all (C18.nodeOK G18) = true :=
  all_comb q103_29 p103_30 (by norm_num) (by norm_num)

theorem q103_31 : (List.range' 103217 1449).all (C18.nodeOK G18) = true :=
  all_comb q103_30 p103_31 (by norm_num) (by norm_num)

theorem q103_32 : (List.range' 103217 1518).all (C18.nodeOK G18) = true :=
  all_comb q103_31 p103_32 (by norm_num) (by norm_num)

theorem q103_33 : (List.range' 103217 1575).all (C18.nodeOK G18) = true :=
  all_comb q103_32 p103_33 (by norm_num) (by norm_num)

theorem q103_34 : (List.range' 103217 1668).all (C18.nodeOK G18) = true :=
  all_comb q103_33 p103_34 (by norm_num) (by norm_num)

theorem q103_35 : (List.range' 103217 1727).all (C18.nodeOK G18) = true :=
  all_comb q103_34 p103_35 (by norm_num) (by norm_num)

theorem q103_36 : (List.range' 103217 1784).all (C18.nodeOK G18) = true :=
  all_comb q103_35 p103_36 (by norm_num) (by norm_num)

theorem q103_37 : (List.range' 103217 1845).all (C18.nodeOK G18) = true :=
  all_comb q103_36 p103_37 (by norm_num) (by norm_num)

theorem q103_38 : (List.range' 103217 1897).all (C18.nodeOK G18) = true :=
  all_comb q103_37 p103_38 (by norm_num) (by norm_num)

theorem q103_39 : (List.range' 103217 1938).all (C18.nodeOK G18) = true :=
  all_comb q103_38 p103_39 (by norm_num) (by norm_num)

theorem q103_40 : (List.range' 103217 1981).all (C18.nodeOK G18) = true :=
  all_comb q103_39 p103_40 (by norm_num) (by norm_num)

theorem q103_41 : (List.range' 103217 2022).all (C18.nodeOK G18) = true :=
  all_comb q103_40 p103_41 (by norm_num) (by norm_num)

theorem q103_42 : (List.range' 103217 2054).all (C18.nodeOK G18) = true :=
  all_comb q103_41 p103_42 (by norm_num) (by norm_num)

theorem q103_43 : (List.range' 103217 2118).all (C18.nodeOK G18) = true :=
  all_comb q103_42 p103_43 (by norm_num) (by norm_num)

theorem q103_44 : (List.range' 103217 2183).all (C18.nodeOK G18) = true :=
  all_comb q103_43 p103_44 (by norm_num) (by norm_num)

theorem q103_45 : (List.range' 103217 2215).all (C18.nodeOK G18) = true :=
  all_comb q103_44 p103_45 (by norm_num) (by norm_num)

theorem q103_46 : (List.range' 103217 2282).all (C18.nodeOK G18) = true :=
  all_comb q103_45 p103_46 (by norm_num) (by norm_num)

theorem q103_47 : (List.range' 103217 2332).all (C18.nodeOK G18) = true :=
  all_comb q103_46 p103_47 (by norm_num) (by norm_num)

theorem q103_48 : (List.range' 103217 2353).all (C18.nodeOK G18) = true :=
  all_comb q103_47 p103_48 (by norm_num) (by norm_num)

theorem ok103 : (List.range' 103217 2353).all (C18.nodeOK G18) = true :=
  q103_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
