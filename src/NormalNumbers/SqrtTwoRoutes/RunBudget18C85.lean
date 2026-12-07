/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 62360..64267. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p85_0 : (List.range' 62360 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_1 : (List.range' 62387 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_2 : (List.range' 62428 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_3 : (List.range' 62469 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_4 : (List.range' 62504 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_5 : (List.range' 62546 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_6 : (List.range' 62597 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_7 : (List.range' 62640 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_8 : (List.range' 62684 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_9 : (List.range' 62730 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_10 : (List.range' 62774 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_11 : (List.range' 62816 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_12 : (List.range' 62881 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_13 : (List.range' 62921 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_14 : (List.range' 62960 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_15 : (List.range' 63013 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_16 : (List.range' 63031 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_17 : (List.range' 63065 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_18 : (List.range' 63081 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_19 : (List.range' 63104 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_20 : (List.range' 63132 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_21 : (List.range' 63168 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_22 : (List.range' 63201 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_23 : (List.range' 63239 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_24 : (List.range' 63276 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_25 : (List.range' 63303 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_26 : (List.range' 63340 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_27 : (List.range' 63380 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_28 : (List.range' 63424 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_29 : (List.range' 63469 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_30 : (List.range' 63503 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_31 : (List.range' 63537 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_32 : (List.range' 63584 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_33 : (List.range' 63617 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_34 : (List.range' 63663 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_35 : (List.range' 63691 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_36 : (List.range' 63724 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_37 : (List.range' 63767 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_38 : (List.range' 63814 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_39 : (List.range' 63845 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_40 : (List.range' 63887 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_41 : (List.range' 63946 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_42 : (List.range' 63993 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_43 : (List.range' 64051 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_44 : (List.range' 64081 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_45 : (List.range' 64111 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_46 : (List.range' 64157 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p85_47 : (List.range' 64219 49).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q85_0 : (List.range' 62360 27).all (C18.nodeOK G18) = true :=
  p85_0

theorem q85_1 : (List.range' 62360 68).all (C18.nodeOK G18) = true :=
  all_comb q85_0 p85_1 (by norm_num) (by norm_num)

theorem q85_2 : (List.range' 62360 109).all (C18.nodeOK G18) = true :=
  all_comb q85_1 p85_2 (by norm_num) (by norm_num)

theorem q85_3 : (List.range' 62360 144).all (C18.nodeOK G18) = true :=
  all_comb q85_2 p85_3 (by norm_num) (by norm_num)

theorem q85_4 : (List.range' 62360 186).all (C18.nodeOK G18) = true :=
  all_comb q85_3 p85_4 (by norm_num) (by norm_num)

theorem q85_5 : (List.range' 62360 237).all (C18.nodeOK G18) = true :=
  all_comb q85_4 p85_5 (by norm_num) (by norm_num)

theorem q85_6 : (List.range' 62360 280).all (C18.nodeOK G18) = true :=
  all_comb q85_5 p85_6 (by norm_num) (by norm_num)

theorem q85_7 : (List.range' 62360 324).all (C18.nodeOK G18) = true :=
  all_comb q85_6 p85_7 (by norm_num) (by norm_num)

theorem q85_8 : (List.range' 62360 370).all (C18.nodeOK G18) = true :=
  all_comb q85_7 p85_8 (by norm_num) (by norm_num)

theorem q85_9 : (List.range' 62360 414).all (C18.nodeOK G18) = true :=
  all_comb q85_8 p85_9 (by norm_num) (by norm_num)

theorem q85_10 : (List.range' 62360 456).all (C18.nodeOK G18) = true :=
  all_comb q85_9 p85_10 (by norm_num) (by norm_num)

theorem q85_11 : (List.range' 62360 521).all (C18.nodeOK G18) = true :=
  all_comb q85_10 p85_11 (by norm_num) (by norm_num)

theorem q85_12 : (List.range' 62360 561).all (C18.nodeOK G18) = true :=
  all_comb q85_11 p85_12 (by norm_num) (by norm_num)

theorem q85_13 : (List.range' 62360 600).all (C18.nodeOK G18) = true :=
  all_comb q85_12 p85_13 (by norm_num) (by norm_num)

theorem q85_14 : (List.range' 62360 653).all (C18.nodeOK G18) = true :=
  all_comb q85_13 p85_14 (by norm_num) (by norm_num)

theorem q85_15 : (List.range' 62360 671).all (C18.nodeOK G18) = true :=
  all_comb q85_14 p85_15 (by norm_num) (by norm_num)

theorem q85_16 : (List.range' 62360 705).all (C18.nodeOK G18) = true :=
  all_comb q85_15 p85_16 (by norm_num) (by norm_num)

theorem q85_17 : (List.range' 62360 721).all (C18.nodeOK G18) = true :=
  all_comb q85_16 p85_17 (by norm_num) (by norm_num)

theorem q85_18 : (List.range' 62360 744).all (C18.nodeOK G18) = true :=
  all_comb q85_17 p85_18 (by norm_num) (by norm_num)

theorem q85_19 : (List.range' 62360 772).all (C18.nodeOK G18) = true :=
  all_comb q85_18 p85_19 (by norm_num) (by norm_num)

theorem q85_20 : (List.range' 62360 808).all (C18.nodeOK G18) = true :=
  all_comb q85_19 p85_20 (by norm_num) (by norm_num)

theorem q85_21 : (List.range' 62360 841).all (C18.nodeOK G18) = true :=
  all_comb q85_20 p85_21 (by norm_num) (by norm_num)

theorem q85_22 : (List.range' 62360 879).all (C18.nodeOK G18) = true :=
  all_comb q85_21 p85_22 (by norm_num) (by norm_num)

theorem q85_23 : (List.range' 62360 916).all (C18.nodeOK G18) = true :=
  all_comb q85_22 p85_23 (by norm_num) (by norm_num)

theorem q85_24 : (List.range' 62360 943).all (C18.nodeOK G18) = true :=
  all_comb q85_23 p85_24 (by norm_num) (by norm_num)

theorem q85_25 : (List.range' 62360 980).all (C18.nodeOK G18) = true :=
  all_comb q85_24 p85_25 (by norm_num) (by norm_num)

theorem q85_26 : (List.range' 62360 1020).all (C18.nodeOK G18) = true :=
  all_comb q85_25 p85_26 (by norm_num) (by norm_num)

theorem q85_27 : (List.range' 62360 1064).all (C18.nodeOK G18) = true :=
  all_comb q85_26 p85_27 (by norm_num) (by norm_num)

theorem q85_28 : (List.range' 62360 1109).all (C18.nodeOK G18) = true :=
  all_comb q85_27 p85_28 (by norm_num) (by norm_num)

theorem q85_29 : (List.range' 62360 1143).all (C18.nodeOK G18) = true :=
  all_comb q85_28 p85_29 (by norm_num) (by norm_num)

theorem q85_30 : (List.range' 62360 1177).all (C18.nodeOK G18) = true :=
  all_comb q85_29 p85_30 (by norm_num) (by norm_num)

theorem q85_31 : (List.range' 62360 1224).all (C18.nodeOK G18) = true :=
  all_comb q85_30 p85_31 (by norm_num) (by norm_num)

theorem q85_32 : (List.range' 62360 1257).all (C18.nodeOK G18) = true :=
  all_comb q85_31 p85_32 (by norm_num) (by norm_num)

theorem q85_33 : (List.range' 62360 1303).all (C18.nodeOK G18) = true :=
  all_comb q85_32 p85_33 (by norm_num) (by norm_num)

theorem q85_34 : (List.range' 62360 1331).all (C18.nodeOK G18) = true :=
  all_comb q85_33 p85_34 (by norm_num) (by norm_num)

theorem q85_35 : (List.range' 62360 1364).all (C18.nodeOK G18) = true :=
  all_comb q85_34 p85_35 (by norm_num) (by norm_num)

theorem q85_36 : (List.range' 62360 1407).all (C18.nodeOK G18) = true :=
  all_comb q85_35 p85_36 (by norm_num) (by norm_num)

theorem q85_37 : (List.range' 62360 1454).all (C18.nodeOK G18) = true :=
  all_comb q85_36 p85_37 (by norm_num) (by norm_num)

theorem q85_38 : (List.range' 62360 1485).all (C18.nodeOK G18) = true :=
  all_comb q85_37 p85_38 (by norm_num) (by norm_num)

theorem q85_39 : (List.range' 62360 1527).all (C18.nodeOK G18) = true :=
  all_comb q85_38 p85_39 (by norm_num) (by norm_num)

theorem q85_40 : (List.range' 62360 1586).all (C18.nodeOK G18) = true :=
  all_comb q85_39 p85_40 (by norm_num) (by norm_num)

theorem q85_41 : (List.range' 62360 1633).all (C18.nodeOK G18) = true :=
  all_comb q85_40 p85_41 (by norm_num) (by norm_num)

theorem q85_42 : (List.range' 62360 1691).all (C18.nodeOK G18) = true :=
  all_comb q85_41 p85_42 (by norm_num) (by norm_num)

theorem q85_43 : (List.range' 62360 1721).all (C18.nodeOK G18) = true :=
  all_comb q85_42 p85_43 (by norm_num) (by norm_num)

theorem q85_44 : (List.range' 62360 1751).all (C18.nodeOK G18) = true :=
  all_comb q85_43 p85_44 (by norm_num) (by norm_num)

theorem q85_45 : (List.range' 62360 1797).all (C18.nodeOK G18) = true :=
  all_comb q85_44 p85_45 (by norm_num) (by norm_num)

theorem q85_46 : (List.range' 62360 1859).all (C18.nodeOK G18) = true :=
  all_comb q85_45 p85_46 (by norm_num) (by norm_num)

theorem q85_47 : (List.range' 62360 1908).all (C18.nodeOK G18) = true :=
  all_comb q85_46 p85_47 (by norm_num) (by norm_num)

theorem ok85 : (List.range' 62360 1908).all (C18.nodeOK G18) = true :=
  q85_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
