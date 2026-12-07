/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 78570..80531. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p92_0 : (List.range' 78570 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_1 : (List.range' 78613 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_2 : (List.range' 78665 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_3 : (List.range' 78729 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_4 : (List.range' 78795 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_5 : (List.range' 78834 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_6 : (List.range' 78896 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_7 : (List.range' 78952 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_8 : (List.range' 78987 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_9 : (List.range' 79022 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_10 : (List.range' 79051 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_11 : (List.range' 79107 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_12 : (List.range' 79145 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_13 : (List.range' 79190 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_14 : (List.range' 79239 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_15 : (List.range' 79280 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_16 : (List.range' 79312 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_17 : (List.range' 79353 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_18 : (List.range' 79396 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_19 : (List.range' 79431 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_20 : (List.range' 79473 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_21 : (List.range' 79513 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_22 : (List.range' 79567 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_23 : (List.range' 79609 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_24 : (List.range' 79658 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_25 : (List.range' 79674 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_26 : (List.range' 79706 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_27 : (List.range' 79728 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_28 : (List.range' 79749 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_29 : (List.range' 79788 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_30 : (List.range' 79826 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_31 : (List.range' 79897 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_32 : (List.range' 79938 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_33 : (List.range' 79988 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_34 : (List.range' 80031 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_35 : (List.range' 80060 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_36 : (List.range' 80098 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_37 : (List.range' 80141 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_38 : (List.range' 80204 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_39 : (List.range' 80244 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_40 : (List.range' 80269 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_41 : (List.range' 80298 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_42 : (List.range' 80340 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_43 : (List.range' 80381 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_44 : (List.range' 80407 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_45 : (List.range' 80458 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_46 : (List.range' 80483 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p92_47 : (List.range' 80511 21).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q92_0 : (List.range' 78570 43).all (C18.nodeOK G18) = true :=
  p92_0

theorem q92_1 : (List.range' 78570 95).all (C18.nodeOK G18) = true :=
  all_comb q92_0 p92_1 (by norm_num) (by norm_num)

theorem q92_2 : (List.range' 78570 159).all (C18.nodeOK G18) = true :=
  all_comb q92_1 p92_2 (by norm_num) (by norm_num)

theorem q92_3 : (List.range' 78570 225).all (C18.nodeOK G18) = true :=
  all_comb q92_2 p92_3 (by norm_num) (by norm_num)

theorem q92_4 : (List.range' 78570 264).all (C18.nodeOK G18) = true :=
  all_comb q92_3 p92_4 (by norm_num) (by norm_num)

theorem q92_5 : (List.range' 78570 326).all (C18.nodeOK G18) = true :=
  all_comb q92_4 p92_5 (by norm_num) (by norm_num)

theorem q92_6 : (List.range' 78570 382).all (C18.nodeOK G18) = true :=
  all_comb q92_5 p92_6 (by norm_num) (by norm_num)

theorem q92_7 : (List.range' 78570 417).all (C18.nodeOK G18) = true :=
  all_comb q92_6 p92_7 (by norm_num) (by norm_num)

theorem q92_8 : (List.range' 78570 452).all (C18.nodeOK G18) = true :=
  all_comb q92_7 p92_8 (by norm_num) (by norm_num)

theorem q92_9 : (List.range' 78570 481).all (C18.nodeOK G18) = true :=
  all_comb q92_8 p92_9 (by norm_num) (by norm_num)

theorem q92_10 : (List.range' 78570 537).all (C18.nodeOK G18) = true :=
  all_comb q92_9 p92_10 (by norm_num) (by norm_num)

theorem q92_11 : (List.range' 78570 575).all (C18.nodeOK G18) = true :=
  all_comb q92_10 p92_11 (by norm_num) (by norm_num)

theorem q92_12 : (List.range' 78570 620).all (C18.nodeOK G18) = true :=
  all_comb q92_11 p92_12 (by norm_num) (by norm_num)

theorem q92_13 : (List.range' 78570 669).all (C18.nodeOK G18) = true :=
  all_comb q92_12 p92_13 (by norm_num) (by norm_num)

theorem q92_14 : (List.range' 78570 710).all (C18.nodeOK G18) = true :=
  all_comb q92_13 p92_14 (by norm_num) (by norm_num)

theorem q92_15 : (List.range' 78570 742).all (C18.nodeOK G18) = true :=
  all_comb q92_14 p92_15 (by norm_num) (by norm_num)

theorem q92_16 : (List.range' 78570 783).all (C18.nodeOK G18) = true :=
  all_comb q92_15 p92_16 (by norm_num) (by norm_num)

theorem q92_17 : (List.range' 78570 826).all (C18.nodeOK G18) = true :=
  all_comb q92_16 p92_17 (by norm_num) (by norm_num)

theorem q92_18 : (List.range' 78570 861).all (C18.nodeOK G18) = true :=
  all_comb q92_17 p92_18 (by norm_num) (by norm_num)

theorem q92_19 : (List.range' 78570 903).all (C18.nodeOK G18) = true :=
  all_comb q92_18 p92_19 (by norm_num) (by norm_num)

theorem q92_20 : (List.range' 78570 943).all (C18.nodeOK G18) = true :=
  all_comb q92_19 p92_20 (by norm_num) (by norm_num)

theorem q92_21 : (List.range' 78570 997).all (C18.nodeOK G18) = true :=
  all_comb q92_20 p92_21 (by norm_num) (by norm_num)

theorem q92_22 : (List.range' 78570 1039).all (C18.nodeOK G18) = true :=
  all_comb q92_21 p92_22 (by norm_num) (by norm_num)

theorem q92_23 : (List.range' 78570 1088).all (C18.nodeOK G18) = true :=
  all_comb q92_22 p92_23 (by norm_num) (by norm_num)

theorem q92_24 : (List.range' 78570 1104).all (C18.nodeOK G18) = true :=
  all_comb q92_23 p92_24 (by norm_num) (by norm_num)

theorem q92_25 : (List.range' 78570 1136).all (C18.nodeOK G18) = true :=
  all_comb q92_24 p92_25 (by norm_num) (by norm_num)

theorem q92_26 : (List.range' 78570 1158).all (C18.nodeOK G18) = true :=
  all_comb q92_25 p92_26 (by norm_num) (by norm_num)

theorem q92_27 : (List.range' 78570 1179).all (C18.nodeOK G18) = true :=
  all_comb q92_26 p92_27 (by norm_num) (by norm_num)

theorem q92_28 : (List.range' 78570 1218).all (C18.nodeOK G18) = true :=
  all_comb q92_27 p92_28 (by norm_num) (by norm_num)

theorem q92_29 : (List.range' 78570 1256).all (C18.nodeOK G18) = true :=
  all_comb q92_28 p92_29 (by norm_num) (by norm_num)

theorem q92_30 : (List.range' 78570 1327).all (C18.nodeOK G18) = true :=
  all_comb q92_29 p92_30 (by norm_num) (by norm_num)

theorem q92_31 : (List.range' 78570 1368).all (C18.nodeOK G18) = true :=
  all_comb q92_30 p92_31 (by norm_num) (by norm_num)

theorem q92_32 : (List.range' 78570 1418).all (C18.nodeOK G18) = true :=
  all_comb q92_31 p92_32 (by norm_num) (by norm_num)

theorem q92_33 : (List.range' 78570 1461).all (C18.nodeOK G18) = true :=
  all_comb q92_32 p92_33 (by norm_num) (by norm_num)

theorem q92_34 : (List.range' 78570 1490).all (C18.nodeOK G18) = true :=
  all_comb q92_33 p92_34 (by norm_num) (by norm_num)

theorem q92_35 : (List.range' 78570 1528).all (C18.nodeOK G18) = true :=
  all_comb q92_34 p92_35 (by norm_num) (by norm_num)

theorem q92_36 : (List.range' 78570 1571).all (C18.nodeOK G18) = true :=
  all_comb q92_35 p92_36 (by norm_num) (by norm_num)

theorem q92_37 : (List.range' 78570 1634).all (C18.nodeOK G18) = true :=
  all_comb q92_36 p92_37 (by norm_num) (by norm_num)

theorem q92_38 : (List.range' 78570 1674).all (C18.nodeOK G18) = true :=
  all_comb q92_37 p92_38 (by norm_num) (by norm_num)

theorem q92_39 : (List.range' 78570 1699).all (C18.nodeOK G18) = true :=
  all_comb q92_38 p92_39 (by norm_num) (by norm_num)

theorem q92_40 : (List.range' 78570 1728).all (C18.nodeOK G18) = true :=
  all_comb q92_39 p92_40 (by norm_num) (by norm_num)

theorem q92_41 : (List.range' 78570 1770).all (C18.nodeOK G18) = true :=
  all_comb q92_40 p92_41 (by norm_num) (by norm_num)

theorem q92_42 : (List.range' 78570 1811).all (C18.nodeOK G18) = true :=
  all_comb q92_41 p92_42 (by norm_num) (by norm_num)

theorem q92_43 : (List.range' 78570 1837).all (C18.nodeOK G18) = true :=
  all_comb q92_42 p92_43 (by norm_num) (by norm_num)

theorem q92_44 : (List.range' 78570 1888).all (C18.nodeOK G18) = true :=
  all_comb q92_43 p92_44 (by norm_num) (by norm_num)

theorem q92_45 : (List.range' 78570 1913).all (C18.nodeOK G18) = true :=
  all_comb q92_44 p92_45 (by norm_num) (by norm_num)

theorem q92_46 : (List.range' 78570 1941).all (C18.nodeOK G18) = true :=
  all_comb q92_45 p92_46 (by norm_num) (by norm_num)

theorem q92_47 : (List.range' 78570 1962).all (C18.nodeOK G18) = true :=
  all_comb q92_46 p92_47 (by norm_num) (by norm_num)

theorem ok92 : (List.range' 78570 1962).all (C18.nodeOK G18) = true :=
  q92_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
