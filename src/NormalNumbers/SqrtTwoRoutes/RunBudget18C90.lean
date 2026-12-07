/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 73524..75824. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p90_0 : (List.range' 73524 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_1 : (List.range' 73584 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_2 : (List.range' 73620 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_3 : (List.range' 73662 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_4 : (List.range' 73723 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_5 : (List.range' 73790 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_6 : (List.range' 73830 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_7 : (List.range' 73882 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_8 : (List.range' 73938 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_9 : (List.range' 73995 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_10 : (List.range' 74047 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_11 : (List.range' 74093 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_12 : (List.range' 74146 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_13 : (List.range' 74170 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_14 : (List.range' 74227 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_15 : (List.range' 74295 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_16 : (List.range' 74349 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_17 : (List.range' 74408 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_18 : (List.range' 74450 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_19 : (List.range' 74508 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_20 : (List.range' 74572 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_21 : (List.range' 74625 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_22 : (List.range' 74655 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_23 : (List.range' 74685 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_24 : (List.range' 74725 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_25 : (List.range' 74749 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_26 : (List.range' 74785 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_27 : (List.range' 74846 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_28 : (List.range' 74864 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_29 : (List.range' 74902 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_30 : (List.range' 74937 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_31 : (List.range' 74971 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_32 : (List.range' 75011 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_33 : (List.range' 75063 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_34 : (List.range' 75107 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_35 : (List.range' 75153 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_36 : (List.range' 75195 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_37 : (List.range' 75227 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_38 : (List.range' 75290 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_39 : (List.range' 75360 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_40 : (List.range' 75411 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_41 : (List.range' 75435 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_42 : (List.range' 75468 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_43 : (List.range' 75499 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_44 : (List.range' 75539 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_45 : (List.range' 75596 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_46 : (List.range' 75665 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_47 : (List.range' 75730 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p90_48 : (List.range' 75798 27).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q90_0 : (List.range' 73524 60).all (C18.nodeOK G18) = true :=
  p90_0

theorem q90_1 : (List.range' 73524 96).all (C18.nodeOK G18) = true :=
  all_comb q90_0 p90_1 (by norm_num) (by norm_num)

theorem q90_2 : (List.range' 73524 138).all (C18.nodeOK G18) = true :=
  all_comb q90_1 p90_2 (by norm_num) (by norm_num)

theorem q90_3 : (List.range' 73524 199).all (C18.nodeOK G18) = true :=
  all_comb q90_2 p90_3 (by norm_num) (by norm_num)

theorem q90_4 : (List.range' 73524 266).all (C18.nodeOK G18) = true :=
  all_comb q90_3 p90_4 (by norm_num) (by norm_num)

theorem q90_5 : (List.range' 73524 306).all (C18.nodeOK G18) = true :=
  all_comb q90_4 p90_5 (by norm_num) (by norm_num)

theorem q90_6 : (List.range' 73524 358).all (C18.nodeOK G18) = true :=
  all_comb q90_5 p90_6 (by norm_num) (by norm_num)

theorem q90_7 : (List.range' 73524 414).all (C18.nodeOK G18) = true :=
  all_comb q90_6 p90_7 (by norm_num) (by norm_num)

theorem q90_8 : (List.range' 73524 471).all (C18.nodeOK G18) = true :=
  all_comb q90_7 p90_8 (by norm_num) (by norm_num)

theorem q90_9 : (List.range' 73524 523).all (C18.nodeOK G18) = true :=
  all_comb q90_8 p90_9 (by norm_num) (by norm_num)

theorem q90_10 : (List.range' 73524 569).all (C18.nodeOK G18) = true :=
  all_comb q90_9 p90_10 (by norm_num) (by norm_num)

theorem q90_11 : (List.range' 73524 622).all (C18.nodeOK G18) = true :=
  all_comb q90_10 p90_11 (by norm_num) (by norm_num)

theorem q90_12 : (List.range' 73524 646).all (C18.nodeOK G18) = true :=
  all_comb q90_11 p90_12 (by norm_num) (by norm_num)

theorem q90_13 : (List.range' 73524 703).all (C18.nodeOK G18) = true :=
  all_comb q90_12 p90_13 (by norm_num) (by norm_num)

theorem q90_14 : (List.range' 73524 771).all (C18.nodeOK G18) = true :=
  all_comb q90_13 p90_14 (by norm_num) (by norm_num)

theorem q90_15 : (List.range' 73524 825).all (C18.nodeOK G18) = true :=
  all_comb q90_14 p90_15 (by norm_num) (by norm_num)

theorem q90_16 : (List.range' 73524 884).all (C18.nodeOK G18) = true :=
  all_comb q90_15 p90_16 (by norm_num) (by norm_num)

theorem q90_17 : (List.range' 73524 926).all (C18.nodeOK G18) = true :=
  all_comb q90_16 p90_17 (by norm_num) (by norm_num)

theorem q90_18 : (List.range' 73524 984).all (C18.nodeOK G18) = true :=
  all_comb q90_17 p90_18 (by norm_num) (by norm_num)

theorem q90_19 : (List.range' 73524 1048).all (C18.nodeOK G18) = true :=
  all_comb q90_18 p90_19 (by norm_num) (by norm_num)

theorem q90_20 : (List.range' 73524 1101).all (C18.nodeOK G18) = true :=
  all_comb q90_19 p90_20 (by norm_num) (by norm_num)

theorem q90_21 : (List.range' 73524 1131).all (C18.nodeOK G18) = true :=
  all_comb q90_20 p90_21 (by norm_num) (by norm_num)

theorem q90_22 : (List.range' 73524 1161).all (C18.nodeOK G18) = true :=
  all_comb q90_21 p90_22 (by norm_num) (by norm_num)

theorem q90_23 : (List.range' 73524 1201).all (C18.nodeOK G18) = true :=
  all_comb q90_22 p90_23 (by norm_num) (by norm_num)

theorem q90_24 : (List.range' 73524 1225).all (C18.nodeOK G18) = true :=
  all_comb q90_23 p90_24 (by norm_num) (by norm_num)

theorem q90_25 : (List.range' 73524 1261).all (C18.nodeOK G18) = true :=
  all_comb q90_24 p90_25 (by norm_num) (by norm_num)

theorem q90_26 : (List.range' 73524 1322).all (C18.nodeOK G18) = true :=
  all_comb q90_25 p90_26 (by norm_num) (by norm_num)

theorem q90_27 : (List.range' 73524 1340).all (C18.nodeOK G18) = true :=
  all_comb q90_26 p90_27 (by norm_num) (by norm_num)

theorem q90_28 : (List.range' 73524 1378).all (C18.nodeOK G18) = true :=
  all_comb q90_27 p90_28 (by norm_num) (by norm_num)

theorem q90_29 : (List.range' 73524 1413).all (C18.nodeOK G18) = true :=
  all_comb q90_28 p90_29 (by norm_num) (by norm_num)

theorem q90_30 : (List.range' 73524 1447).all (C18.nodeOK G18) = true :=
  all_comb q90_29 p90_30 (by norm_num) (by norm_num)

theorem q90_31 : (List.range' 73524 1487).all (C18.nodeOK G18) = true :=
  all_comb q90_30 p90_31 (by norm_num) (by norm_num)

theorem q90_32 : (List.range' 73524 1539).all (C18.nodeOK G18) = true :=
  all_comb q90_31 p90_32 (by norm_num) (by norm_num)

theorem q90_33 : (List.range' 73524 1583).all (C18.nodeOK G18) = true :=
  all_comb q90_32 p90_33 (by norm_num) (by norm_num)

theorem q90_34 : (List.range' 73524 1629).all (C18.nodeOK G18) = true :=
  all_comb q90_33 p90_34 (by norm_num) (by norm_num)

theorem q90_35 : (List.range' 73524 1671).all (C18.nodeOK G18) = true :=
  all_comb q90_34 p90_35 (by norm_num) (by norm_num)

theorem q90_36 : (List.range' 73524 1703).all (C18.nodeOK G18) = true :=
  all_comb q90_35 p90_36 (by norm_num) (by norm_num)

theorem q90_37 : (List.range' 73524 1766).all (C18.nodeOK G18) = true :=
  all_comb q90_36 p90_37 (by norm_num) (by norm_num)

theorem q90_38 : (List.range' 73524 1836).all (C18.nodeOK G18) = true :=
  all_comb q90_37 p90_38 (by norm_num) (by norm_num)

theorem q90_39 : (List.range' 73524 1887).all (C18.nodeOK G18) = true :=
  all_comb q90_38 p90_39 (by norm_num) (by norm_num)

theorem q90_40 : (List.range' 73524 1911).all (C18.nodeOK G18) = true :=
  all_comb q90_39 p90_40 (by norm_num) (by norm_num)

theorem q90_41 : (List.range' 73524 1944).all (C18.nodeOK G18) = true :=
  all_comb q90_40 p90_41 (by norm_num) (by norm_num)

theorem q90_42 : (List.range' 73524 1975).all (C18.nodeOK G18) = true :=
  all_comb q90_41 p90_42 (by norm_num) (by norm_num)

theorem q90_43 : (List.range' 73524 2015).all (C18.nodeOK G18) = true :=
  all_comb q90_42 p90_43 (by norm_num) (by norm_num)

theorem q90_44 : (List.range' 73524 2072).all (C18.nodeOK G18) = true :=
  all_comb q90_43 p90_44 (by norm_num) (by norm_num)

theorem q90_45 : (List.range' 73524 2141).all (C18.nodeOK G18) = true :=
  all_comb q90_44 p90_45 (by norm_num) (by norm_num)

theorem q90_46 : (List.range' 73524 2206).all (C18.nodeOK G18) = true :=
  all_comb q90_45 p90_46 (by norm_num) (by norm_num)

theorem q90_47 : (List.range' 73524 2274).all (C18.nodeOK G18) = true :=
  all_comb q90_46 p90_47 (by norm_num) (by norm_num)

theorem q90_48 : (List.range' 73524 2301).all (C18.nodeOK G18) = true :=
  all_comb q90_47 p90_48 (by norm_num) (by norm_num)

theorem ok90 : (List.range' 73524 2301).all (C18.nodeOK G18) = true :=
  q90_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
