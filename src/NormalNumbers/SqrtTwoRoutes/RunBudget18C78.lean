/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 46379..48759. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p78_0 : (List.range' 46379 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_1 : (List.range' 46428 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_2 : (List.range' 46453 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_3 : (List.range' 46482 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_4 : (List.range' 46508 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_5 : (List.range' 46539 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_6 : (List.range' 46597 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_7 : (List.range' 46658 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_8 : (List.range' 46713 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_9 : (List.range' 46778 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_10 : (List.range' 46838 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_11 : (List.range' 46892 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_12 : (List.range' 46944 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_13 : (List.range' 47004 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_14 : (List.range' 47063 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_15 : (List.range' 47120 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_16 : (List.range' 47197 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_17 : (List.range' 47266 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_18 : (List.range' 47310 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_19 : (List.range' 47386 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_20 : (List.range' 47434 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_21 : (List.range' 47480 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_22 : (List.range' 47532 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_23 : (List.range' 47570 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_24 : (List.range' 47642 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_25 : (List.range' 47678 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_26 : (List.range' 47733 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_27 : (List.range' 47770 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_28 : (List.range' 47811 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_29 : (List.range' 47873 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_30 : (List.range' 47896 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_31 : (List.range' 47933 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_32 : (List.range' 47988 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_33 : (List.range' 48044 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_34 : (List.range' 48089 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_35 : (List.range' 48132 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_36 : (List.range' 48174 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_37 : (List.range' 48204 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_38 : (List.range' 48236 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_39 : (List.range' 48288 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_40 : (List.range' 48340 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_41 : (List.range' 48395 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_42 : (List.range' 48445 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_43 : (List.range' 48513 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_44 : (List.range' 48552 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_45 : (List.range' 48608 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_46 : (List.range' 48670 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_47 : (List.range' 48724 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p78_48 : (List.range' 48758 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q78_0 : (List.range' 46379 49).all (C18.nodeOK G18) = true :=
  p78_0

theorem q78_1 : (List.range' 46379 74).all (C18.nodeOK G18) = true :=
  all_comb q78_0 p78_1 (by norm_num) (by norm_num)

theorem q78_2 : (List.range' 46379 103).all (C18.nodeOK G18) = true :=
  all_comb q78_1 p78_2 (by norm_num) (by norm_num)

theorem q78_3 : (List.range' 46379 129).all (C18.nodeOK G18) = true :=
  all_comb q78_2 p78_3 (by norm_num) (by norm_num)

theorem q78_4 : (List.range' 46379 160).all (C18.nodeOK G18) = true :=
  all_comb q78_3 p78_4 (by norm_num) (by norm_num)

theorem q78_5 : (List.range' 46379 218).all (C18.nodeOK G18) = true :=
  all_comb q78_4 p78_5 (by norm_num) (by norm_num)

theorem q78_6 : (List.range' 46379 279).all (C18.nodeOK G18) = true :=
  all_comb q78_5 p78_6 (by norm_num) (by norm_num)

theorem q78_7 : (List.range' 46379 334).all (C18.nodeOK G18) = true :=
  all_comb q78_6 p78_7 (by norm_num) (by norm_num)

theorem q78_8 : (List.range' 46379 399).all (C18.nodeOK G18) = true :=
  all_comb q78_7 p78_8 (by norm_num) (by norm_num)

theorem q78_9 : (List.range' 46379 459).all (C18.nodeOK G18) = true :=
  all_comb q78_8 p78_9 (by norm_num) (by norm_num)

theorem q78_10 : (List.range' 46379 513).all (C18.nodeOK G18) = true :=
  all_comb q78_9 p78_10 (by norm_num) (by norm_num)

theorem q78_11 : (List.range' 46379 565).all (C18.nodeOK G18) = true :=
  all_comb q78_10 p78_11 (by norm_num) (by norm_num)

theorem q78_12 : (List.range' 46379 625).all (C18.nodeOK G18) = true :=
  all_comb q78_11 p78_12 (by norm_num) (by norm_num)

theorem q78_13 : (List.range' 46379 684).all (C18.nodeOK G18) = true :=
  all_comb q78_12 p78_13 (by norm_num) (by norm_num)

theorem q78_14 : (List.range' 46379 741).all (C18.nodeOK G18) = true :=
  all_comb q78_13 p78_14 (by norm_num) (by norm_num)

theorem q78_15 : (List.range' 46379 818).all (C18.nodeOK G18) = true :=
  all_comb q78_14 p78_15 (by norm_num) (by norm_num)

theorem q78_16 : (List.range' 46379 887).all (C18.nodeOK G18) = true :=
  all_comb q78_15 p78_16 (by norm_num) (by norm_num)

theorem q78_17 : (List.range' 46379 931).all (C18.nodeOK G18) = true :=
  all_comb q78_16 p78_17 (by norm_num) (by norm_num)

theorem q78_18 : (List.range' 46379 1007).all (C18.nodeOK G18) = true :=
  all_comb q78_17 p78_18 (by norm_num) (by norm_num)

theorem q78_19 : (List.range' 46379 1055).all (C18.nodeOK G18) = true :=
  all_comb q78_18 p78_19 (by norm_num) (by norm_num)

theorem q78_20 : (List.range' 46379 1101).all (C18.nodeOK G18) = true :=
  all_comb q78_19 p78_20 (by norm_num) (by norm_num)

theorem q78_21 : (List.range' 46379 1153).all (C18.nodeOK G18) = true :=
  all_comb q78_20 p78_21 (by norm_num) (by norm_num)

theorem q78_22 : (List.range' 46379 1191).all (C18.nodeOK G18) = true :=
  all_comb q78_21 p78_22 (by norm_num) (by norm_num)

theorem q78_23 : (List.range' 46379 1263).all (C18.nodeOK G18) = true :=
  all_comb q78_22 p78_23 (by norm_num) (by norm_num)

theorem q78_24 : (List.range' 46379 1299).all (C18.nodeOK G18) = true :=
  all_comb q78_23 p78_24 (by norm_num) (by norm_num)

theorem q78_25 : (List.range' 46379 1354).all (C18.nodeOK G18) = true :=
  all_comb q78_24 p78_25 (by norm_num) (by norm_num)

theorem q78_26 : (List.range' 46379 1391).all (C18.nodeOK G18) = true :=
  all_comb q78_25 p78_26 (by norm_num) (by norm_num)

theorem q78_27 : (List.range' 46379 1432).all (C18.nodeOK G18) = true :=
  all_comb q78_26 p78_27 (by norm_num) (by norm_num)

theorem q78_28 : (List.range' 46379 1494).all (C18.nodeOK G18) = true :=
  all_comb q78_27 p78_28 (by norm_num) (by norm_num)

theorem q78_29 : (List.range' 46379 1517).all (C18.nodeOK G18) = true :=
  all_comb q78_28 p78_29 (by norm_num) (by norm_num)

theorem q78_30 : (List.range' 46379 1554).all (C18.nodeOK G18) = true :=
  all_comb q78_29 p78_30 (by norm_num) (by norm_num)

theorem q78_31 : (List.range' 46379 1609).all (C18.nodeOK G18) = true :=
  all_comb q78_30 p78_31 (by norm_num) (by norm_num)

theorem q78_32 : (List.range' 46379 1665).all (C18.nodeOK G18) = true :=
  all_comb q78_31 p78_32 (by norm_num) (by norm_num)

theorem q78_33 : (List.range' 46379 1710).all (C18.nodeOK G18) = true :=
  all_comb q78_32 p78_33 (by norm_num) (by norm_num)

theorem q78_34 : (List.range' 46379 1753).all (C18.nodeOK G18) = true :=
  all_comb q78_33 p78_34 (by norm_num) (by norm_num)

theorem q78_35 : (List.range' 46379 1795).all (C18.nodeOK G18) = true :=
  all_comb q78_34 p78_35 (by norm_num) (by norm_num)

theorem q78_36 : (List.range' 46379 1825).all (C18.nodeOK G18) = true :=
  all_comb q78_35 p78_36 (by norm_num) (by norm_num)

theorem q78_37 : (List.range' 46379 1857).all (C18.nodeOK G18) = true :=
  all_comb q78_36 p78_37 (by norm_num) (by norm_num)

theorem q78_38 : (List.range' 46379 1909).all (C18.nodeOK G18) = true :=
  all_comb q78_37 p78_38 (by norm_num) (by norm_num)

theorem q78_39 : (List.range' 46379 1961).all (C18.nodeOK G18) = true :=
  all_comb q78_38 p78_39 (by norm_num) (by norm_num)

theorem q78_40 : (List.range' 46379 2016).all (C18.nodeOK G18) = true :=
  all_comb q78_39 p78_40 (by norm_num) (by norm_num)

theorem q78_41 : (List.range' 46379 2066).all (C18.nodeOK G18) = true :=
  all_comb q78_40 p78_41 (by norm_num) (by norm_num)

theorem q78_42 : (List.range' 46379 2134).all (C18.nodeOK G18) = true :=
  all_comb q78_41 p78_42 (by norm_num) (by norm_num)

theorem q78_43 : (List.range' 46379 2173).all (C18.nodeOK G18) = true :=
  all_comb q78_42 p78_43 (by norm_num) (by norm_num)

theorem q78_44 : (List.range' 46379 2229).all (C18.nodeOK G18) = true :=
  all_comb q78_43 p78_44 (by norm_num) (by norm_num)

theorem q78_45 : (List.range' 46379 2291).all (C18.nodeOK G18) = true :=
  all_comb q78_44 p78_45 (by norm_num) (by norm_num)

theorem q78_46 : (List.range' 46379 2345).all (C18.nodeOK G18) = true :=
  all_comb q78_45 p78_46 (by norm_num) (by norm_num)

theorem q78_47 : (List.range' 46379 2379).all (C18.nodeOK G18) = true :=
  all_comb q78_46 p78_47 (by norm_num) (by norm_num)

theorem q78_48 : (List.range' 46379 2381).all (C18.nodeOK G18) = true :=
  all_comb q78_47 p78_48 (by norm_num) (by norm_num)

theorem ok78 : (List.range' 46379 2381).all (C18.nodeOK G18) = true :=
  q78_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
