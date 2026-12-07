/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 107972..110181. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p105_0 : (List.range' 107972 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_1 : (List.range' 108021 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_2 : (List.range' 108070 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_3 : (List.range' 108103 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_4 : (List.range' 108135 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_5 : (List.range' 108181 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_6 : (List.range' 108211 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_7 : (List.range' 108259 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_8 : (List.range' 108315 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_9 : (List.range' 108318 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_10 : (List.range' 108340 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_11 : (List.range' 108373 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_12 : (List.range' 108412 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_13 : (List.range' 108454 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_14 : (List.range' 108517 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_15 : (List.range' 108586 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_16 : (List.range' 108660 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_17 : (List.range' 108702 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_18 : (List.range' 108765 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_19 : (List.range' 108811 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_20 : (List.range' 108845 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_21 : (List.range' 108889 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_22 : (List.range' 108929 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_23 : (List.range' 108979 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_24 : (List.range' 109010 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_25 : (List.range' 109052 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_26 : (List.range' 109084 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_27 : (List.range' 109141 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_28 : (List.range' 109205 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_29 : (List.range' 109219 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_30 : (List.range' 109256 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_31 : (List.range' 109308 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_32 : (List.range' 109353 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_33 : (List.range' 109407 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_34 : (List.range' 109464 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_35 : (List.range' 109527 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_36 : (List.range' 109585 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_37 : (List.range' 109611 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_38 : (List.range' 109670 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_39 : (List.range' 109728 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_40 : (List.range' 109786 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_41 : (List.range' 109825 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_42 : (List.range' 109872 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_43 : (List.range' 109909 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_44 : (List.range' 109961 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_45 : (List.range' 110013 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_46 : (List.range' 110053 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_47 : (List.range' 110116 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p105_48 : (List.range' 110162 20).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q105_0 : (List.range' 107972 49).all (C18.nodeOK G18) = true :=
  p105_0

theorem q105_1 : (List.range' 107972 98).all (C18.nodeOK G18) = true :=
  all_comb q105_0 p105_1 (by norm_num) (by norm_num)

theorem q105_2 : (List.range' 107972 131).all (C18.nodeOK G18) = true :=
  all_comb q105_1 p105_2 (by norm_num) (by norm_num)

theorem q105_3 : (List.range' 107972 163).all (C18.nodeOK G18) = true :=
  all_comb q105_2 p105_3 (by norm_num) (by norm_num)

theorem q105_4 : (List.range' 107972 209).all (C18.nodeOK G18) = true :=
  all_comb q105_3 p105_4 (by norm_num) (by norm_num)

theorem q105_5 : (List.range' 107972 239).all (C18.nodeOK G18) = true :=
  all_comb q105_4 p105_5 (by norm_num) (by norm_num)

theorem q105_6 : (List.range' 107972 287).all (C18.nodeOK G18) = true :=
  all_comb q105_5 p105_6 (by norm_num) (by norm_num)

theorem q105_7 : (List.range' 107972 343).all (C18.nodeOK G18) = true :=
  all_comb q105_6 p105_7 (by norm_num) (by norm_num)

theorem q105_8 : (List.range' 107972 346).all (C18.nodeOK G18) = true :=
  all_comb q105_7 p105_8 (by norm_num) (by norm_num)

theorem q105_9 : (List.range' 107972 368).all (C18.nodeOK G18) = true :=
  all_comb q105_8 p105_9 (by norm_num) (by norm_num)

theorem q105_10 : (List.range' 107972 401).all (C18.nodeOK G18) = true :=
  all_comb q105_9 p105_10 (by norm_num) (by norm_num)

theorem q105_11 : (List.range' 107972 440).all (C18.nodeOK G18) = true :=
  all_comb q105_10 p105_11 (by norm_num) (by norm_num)

theorem q105_12 : (List.range' 107972 482).all (C18.nodeOK G18) = true :=
  all_comb q105_11 p105_12 (by norm_num) (by norm_num)

theorem q105_13 : (List.range' 107972 545).all (C18.nodeOK G18) = true :=
  all_comb q105_12 p105_13 (by norm_num) (by norm_num)

theorem q105_14 : (List.range' 107972 614).all (C18.nodeOK G18) = true :=
  all_comb q105_13 p105_14 (by norm_num) (by norm_num)

theorem q105_15 : (List.range' 107972 688).all (C18.nodeOK G18) = true :=
  all_comb q105_14 p105_15 (by norm_num) (by norm_num)

theorem q105_16 : (List.range' 107972 730).all (C18.nodeOK G18) = true :=
  all_comb q105_15 p105_16 (by norm_num) (by norm_num)

theorem q105_17 : (List.range' 107972 793).all (C18.nodeOK G18) = true :=
  all_comb q105_16 p105_17 (by norm_num) (by norm_num)

theorem q105_18 : (List.range' 107972 839).all (C18.nodeOK G18) = true :=
  all_comb q105_17 p105_18 (by norm_num) (by norm_num)

theorem q105_19 : (List.range' 107972 873).all (C18.nodeOK G18) = true :=
  all_comb q105_18 p105_19 (by norm_num) (by norm_num)

theorem q105_20 : (List.range' 107972 917).all (C18.nodeOK G18) = true :=
  all_comb q105_19 p105_20 (by norm_num) (by norm_num)

theorem q105_21 : (List.range' 107972 957).all (C18.nodeOK G18) = true :=
  all_comb q105_20 p105_21 (by norm_num) (by norm_num)

theorem q105_22 : (List.range' 107972 1007).all (C18.nodeOK G18) = true :=
  all_comb q105_21 p105_22 (by norm_num) (by norm_num)

theorem q105_23 : (List.range' 107972 1038).all (C18.nodeOK G18) = true :=
  all_comb q105_22 p105_23 (by norm_num) (by norm_num)

theorem q105_24 : (List.range' 107972 1080).all (C18.nodeOK G18) = true :=
  all_comb q105_23 p105_24 (by norm_num) (by norm_num)

theorem q105_25 : (List.range' 107972 1112).all (C18.nodeOK G18) = true :=
  all_comb q105_24 p105_25 (by norm_num) (by norm_num)

theorem q105_26 : (List.range' 107972 1169).all (C18.nodeOK G18) = true :=
  all_comb q105_25 p105_26 (by norm_num) (by norm_num)

theorem q105_27 : (List.range' 107972 1233).all (C18.nodeOK G18) = true :=
  all_comb q105_26 p105_27 (by norm_num) (by norm_num)

theorem q105_28 : (List.range' 107972 1247).all (C18.nodeOK G18) = true :=
  all_comb q105_27 p105_28 (by norm_num) (by norm_num)

theorem q105_29 : (List.range' 107972 1284).all (C18.nodeOK G18) = true :=
  all_comb q105_28 p105_29 (by norm_num) (by norm_num)

theorem q105_30 : (List.range' 107972 1336).all (C18.nodeOK G18) = true :=
  all_comb q105_29 p105_30 (by norm_num) (by norm_num)

theorem q105_31 : (List.range' 107972 1381).all (C18.nodeOK G18) = true :=
  all_comb q105_30 p105_31 (by norm_num) (by norm_num)

theorem q105_32 : (List.range' 107972 1435).all (C18.nodeOK G18) = true :=
  all_comb q105_31 p105_32 (by norm_num) (by norm_num)

theorem q105_33 : (List.range' 107972 1492).all (C18.nodeOK G18) = true :=
  all_comb q105_32 p105_33 (by norm_num) (by norm_num)

theorem q105_34 : (List.range' 107972 1555).all (C18.nodeOK G18) = true :=
  all_comb q105_33 p105_34 (by norm_num) (by norm_num)

theorem q105_35 : (List.range' 107972 1613).all (C18.nodeOK G18) = true :=
  all_comb q105_34 p105_35 (by norm_num) (by norm_num)

theorem q105_36 : (List.range' 107972 1639).all (C18.nodeOK G18) = true :=
  all_comb q105_35 p105_36 (by norm_num) (by norm_num)

theorem q105_37 : (List.range' 107972 1698).all (C18.nodeOK G18) = true :=
  all_comb q105_36 p105_37 (by norm_num) (by norm_num)

theorem q105_38 : (List.range' 107972 1756).all (C18.nodeOK G18) = true :=
  all_comb q105_37 p105_38 (by norm_num) (by norm_num)

theorem q105_39 : (List.range' 107972 1814).all (C18.nodeOK G18) = true :=
  all_comb q105_38 p105_39 (by norm_num) (by norm_num)

theorem q105_40 : (List.range' 107972 1853).all (C18.nodeOK G18) = true :=
  all_comb q105_39 p105_40 (by norm_num) (by norm_num)

theorem q105_41 : (List.range' 107972 1900).all (C18.nodeOK G18) = true :=
  all_comb q105_40 p105_41 (by norm_num) (by norm_num)

theorem q105_42 : (List.range' 107972 1937).all (C18.nodeOK G18) = true :=
  all_comb q105_41 p105_42 (by norm_num) (by norm_num)

theorem q105_43 : (List.range' 107972 1989).all (C18.nodeOK G18) = true :=
  all_comb q105_42 p105_43 (by norm_num) (by norm_num)

theorem q105_44 : (List.range' 107972 2041).all (C18.nodeOK G18) = true :=
  all_comb q105_43 p105_44 (by norm_num) (by norm_num)

theorem q105_45 : (List.range' 107972 2081).all (C18.nodeOK G18) = true :=
  all_comb q105_44 p105_45 (by norm_num) (by norm_num)

theorem q105_46 : (List.range' 107972 2144).all (C18.nodeOK G18) = true :=
  all_comb q105_45 p105_46 (by norm_num) (by norm_num)

theorem q105_47 : (List.range' 107972 2190).all (C18.nodeOK G18) = true :=
  all_comb q105_46 p105_47 (by norm_num) (by norm_num)

theorem q105_48 : (List.range' 107972 2210).all (C18.nodeOK G18) = true :=
  all_comb q105_47 p105_48 (by norm_num) (by norm_num)

theorem ok105 : (List.range' 107972 2210).all (C18.nodeOK G18) = true :=
  q105_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
