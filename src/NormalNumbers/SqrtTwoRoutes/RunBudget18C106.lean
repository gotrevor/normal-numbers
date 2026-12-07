/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 110182..112231. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p106_0 : (List.range' 110182 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_1 : (List.range' 110242 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_2 : (List.range' 110283 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_3 : (List.range' 110338 7).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_4 : (List.range' 110345 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_5 : (List.range' 110379 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_6 : (List.range' 110416 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_7 : (List.range' 110449 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_8 : (List.range' 110475 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_9 : (List.range' 110517 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_10 : (List.range' 110560 6).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_11 : (List.range' 110566 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_12 : (List.range' 110608 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_13 : (List.range' 110669 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_14 : (List.range' 110731 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_15 : (List.range' 110788 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_16 : (List.range' 110839 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_17 : (List.range' 110889 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_18 : (List.range' 110925 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_19 : (List.range' 110967 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_20 : (List.range' 111049 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_21 : (List.range' 111108 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_22 : (List.range' 111132 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_23 : (List.range' 111182 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_24 : (List.range' 111244 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_25 : (List.range' 111292 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_26 : (List.range' 111349 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_27 : (List.range' 111377 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_28 : (List.range' 111424 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_29 : (List.range' 111461 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_30 : (List.range' 111525 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_31 : (List.range' 111559 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_32 : (List.range' 111624 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_33 : (List.range' 111677 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_34 : (List.range' 111710 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_35 : (List.range' 111748 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_36 : (List.range' 111793 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_37 : (List.range' 111835 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_38 : (List.range' 111874 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_39 : (List.range' 111914 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_40 : (List.range' 111946 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_41 : (List.range' 111992 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_42 : (List.range' 112036 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_43 : (List.range' 112065 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_44 : (List.range' 112086 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_45 : (List.range' 112121 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_46 : (List.range' 112156 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p106_47 : (List.range' 112201 31).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q106_0 : (List.range' 110182 60).all (C18.nodeOK G18) = true :=
  p106_0

theorem q106_1 : (List.range' 110182 101).all (C18.nodeOK G18) = true :=
  all_comb q106_0 p106_1 (by norm_num) (by norm_num)

theorem q106_2 : (List.range' 110182 156).all (C18.nodeOK G18) = true :=
  all_comb q106_1 p106_2 (by norm_num) (by norm_num)

theorem q106_3 : (List.range' 110182 163).all (C18.nodeOK G18) = true :=
  all_comb q106_2 p106_3 (by norm_num) (by norm_num)

theorem q106_4 : (List.range' 110182 197).all (C18.nodeOK G18) = true :=
  all_comb q106_3 p106_4 (by norm_num) (by norm_num)

theorem q106_5 : (List.range' 110182 234).all (C18.nodeOK G18) = true :=
  all_comb q106_4 p106_5 (by norm_num) (by norm_num)

theorem q106_6 : (List.range' 110182 267).all (C18.nodeOK G18) = true :=
  all_comb q106_5 p106_6 (by norm_num) (by norm_num)

theorem q106_7 : (List.range' 110182 293).all (C18.nodeOK G18) = true :=
  all_comb q106_6 p106_7 (by norm_num) (by norm_num)

theorem q106_8 : (List.range' 110182 335).all (C18.nodeOK G18) = true :=
  all_comb q106_7 p106_8 (by norm_num) (by norm_num)

theorem q106_9 : (List.range' 110182 378).all (C18.nodeOK G18) = true :=
  all_comb q106_8 p106_9 (by norm_num) (by norm_num)

theorem q106_10 : (List.range' 110182 384).all (C18.nodeOK G18) = true :=
  all_comb q106_9 p106_10 (by norm_num) (by norm_num)

theorem q106_11 : (List.range' 110182 426).all (C18.nodeOK G18) = true :=
  all_comb q106_10 p106_11 (by norm_num) (by norm_num)

theorem q106_12 : (List.range' 110182 487).all (C18.nodeOK G18) = true :=
  all_comb q106_11 p106_12 (by norm_num) (by norm_num)

theorem q106_13 : (List.range' 110182 549).all (C18.nodeOK G18) = true :=
  all_comb q106_12 p106_13 (by norm_num) (by norm_num)

theorem q106_14 : (List.range' 110182 606).all (C18.nodeOK G18) = true :=
  all_comb q106_13 p106_14 (by norm_num) (by norm_num)

theorem q106_15 : (List.range' 110182 657).all (C18.nodeOK G18) = true :=
  all_comb q106_14 p106_15 (by norm_num) (by norm_num)

theorem q106_16 : (List.range' 110182 707).all (C18.nodeOK G18) = true :=
  all_comb q106_15 p106_16 (by norm_num) (by norm_num)

theorem q106_17 : (List.range' 110182 743).all (C18.nodeOK G18) = true :=
  all_comb q106_16 p106_17 (by norm_num) (by norm_num)

theorem q106_18 : (List.range' 110182 785).all (C18.nodeOK G18) = true :=
  all_comb q106_17 p106_18 (by norm_num) (by norm_num)

theorem q106_19 : (List.range' 110182 867).all (C18.nodeOK G18) = true :=
  all_comb q106_18 p106_19 (by norm_num) (by norm_num)

theorem q106_20 : (List.range' 110182 926).all (C18.nodeOK G18) = true :=
  all_comb q106_19 p106_20 (by norm_num) (by norm_num)

theorem q106_21 : (List.range' 110182 950).all (C18.nodeOK G18) = true :=
  all_comb q106_20 p106_21 (by norm_num) (by norm_num)

theorem q106_22 : (List.range' 110182 1000).all (C18.nodeOK G18) = true :=
  all_comb q106_21 p106_22 (by norm_num) (by norm_num)

theorem q106_23 : (List.range' 110182 1062).all (C18.nodeOK G18) = true :=
  all_comb q106_22 p106_23 (by norm_num) (by norm_num)

theorem q106_24 : (List.range' 110182 1110).all (C18.nodeOK G18) = true :=
  all_comb q106_23 p106_24 (by norm_num) (by norm_num)

theorem q106_25 : (List.range' 110182 1167).all (C18.nodeOK G18) = true :=
  all_comb q106_24 p106_25 (by norm_num) (by norm_num)

theorem q106_26 : (List.range' 110182 1195).all (C18.nodeOK G18) = true :=
  all_comb q106_25 p106_26 (by norm_num) (by norm_num)

theorem q106_27 : (List.range' 110182 1242).all (C18.nodeOK G18) = true :=
  all_comb q106_26 p106_27 (by norm_num) (by norm_num)

theorem q106_28 : (List.range' 110182 1279).all (C18.nodeOK G18) = true :=
  all_comb q106_27 p106_28 (by norm_num) (by norm_num)

theorem q106_29 : (List.range' 110182 1343).all (C18.nodeOK G18) = true :=
  all_comb q106_28 p106_29 (by norm_num) (by norm_num)

theorem q106_30 : (List.range' 110182 1377).all (C18.nodeOK G18) = true :=
  all_comb q106_29 p106_30 (by norm_num) (by norm_num)

theorem q106_31 : (List.range' 110182 1442).all (C18.nodeOK G18) = true :=
  all_comb q106_30 p106_31 (by norm_num) (by norm_num)

theorem q106_32 : (List.range' 110182 1495).all (C18.nodeOK G18) = true :=
  all_comb q106_31 p106_32 (by norm_num) (by norm_num)

theorem q106_33 : (List.range' 110182 1528).all (C18.nodeOK G18) = true :=
  all_comb q106_32 p106_33 (by norm_num) (by norm_num)

theorem q106_34 : (List.range' 110182 1566).all (C18.nodeOK G18) = true :=
  all_comb q106_33 p106_34 (by norm_num) (by norm_num)

theorem q106_35 : (List.range' 110182 1611).all (C18.nodeOK G18) = true :=
  all_comb q106_34 p106_35 (by norm_num) (by norm_num)

theorem q106_36 : (List.range' 110182 1653).all (C18.nodeOK G18) = true :=
  all_comb q106_35 p106_36 (by norm_num) (by norm_num)

theorem q106_37 : (List.range' 110182 1692).all (C18.nodeOK G18) = true :=
  all_comb q106_36 p106_37 (by norm_num) (by norm_num)

theorem q106_38 : (List.range' 110182 1732).all (C18.nodeOK G18) = true :=
  all_comb q106_37 p106_38 (by norm_num) (by norm_num)

theorem q106_39 : (List.range' 110182 1764).all (C18.nodeOK G18) = true :=
  all_comb q106_38 p106_39 (by norm_num) (by norm_num)

theorem q106_40 : (List.range' 110182 1810).all (C18.nodeOK G18) = true :=
  all_comb q106_39 p106_40 (by norm_num) (by norm_num)

theorem q106_41 : (List.range' 110182 1854).all (C18.nodeOK G18) = true :=
  all_comb q106_40 p106_41 (by norm_num) (by norm_num)

theorem q106_42 : (List.range' 110182 1883).all (C18.nodeOK G18) = true :=
  all_comb q106_41 p106_42 (by norm_num) (by norm_num)

theorem q106_43 : (List.range' 110182 1904).all (C18.nodeOK G18) = true :=
  all_comb q106_42 p106_43 (by norm_num) (by norm_num)

theorem q106_44 : (List.range' 110182 1939).all (C18.nodeOK G18) = true :=
  all_comb q106_43 p106_44 (by norm_num) (by norm_num)

theorem q106_45 : (List.range' 110182 1974).all (C18.nodeOK G18) = true :=
  all_comb q106_44 p106_45 (by norm_num) (by norm_num)

theorem q106_46 : (List.range' 110182 2019).all (C18.nodeOK G18) = true :=
  all_comb q106_45 p106_46 (by norm_num) (by norm_num)

theorem q106_47 : (List.range' 110182 2050).all (C18.nodeOK G18) = true :=
  all_comb q106_46 p106_47 (by norm_num) (by norm_num)

theorem ok106 : (List.range' 110182 2050).all (C18.nodeOK G18) = true :=
  q106_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
