/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 68655..71206. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p88_0 : (List.range' 68655 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_1 : (List.range' 68717 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_2 : (List.range' 68766 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_3 : (List.range' 68835 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_4 : (List.range' 68891 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_5 : (List.range' 68956 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_6 : (List.range' 69036 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_7 : (List.range' 69099 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_8 : (List.range' 69139 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_9 : (List.range' 69170 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_10 : (List.range' 69198 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_11 : (List.range' 69229 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_12 : (List.range' 69254 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_13 : (List.range' 69323 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_14 : (List.range' 69396 79).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_15 : (List.range' 69475 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_16 : (List.range' 69550 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_17 : (List.range' 69592 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_18 : (List.range' 69636 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_19 : (List.range' 69701 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_20 : (List.range' 69749 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_21 : (List.range' 69801 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_22 : (List.range' 69861 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_23 : (List.range' 69928 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_24 : (List.range' 69997 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_25 : (List.range' 70069 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_26 : (List.range' 70122 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_27 : (List.range' 70185 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_28 : (List.range' 70241 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_29 : (List.range' 70288 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_30 : (List.range' 70337 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_31 : (List.range' 70408 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_32 : (List.range' 70457 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_33 : (List.range' 70510 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_34 : (List.range' 70562 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_35 : (List.range' 70621 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_36 : (List.range' 70639 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_37 : (List.range' 70681 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_38 : (List.range' 70715 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_39 : (List.range' 70777 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_40 : (List.range' 70808 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_41 : (List.range' 70840 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_42 : (List.range' 70873 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_43 : (List.range' 70920 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_44 : (List.range' 70981 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_45 : (List.range' 71049 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_46 : (List.range' 71101 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_47 : (List.range' 71156 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p88_48 : (List.range' 71202 5).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q88_0 : (List.range' 68655 62).all (C18.nodeOK G18) = true :=
  p88_0

theorem q88_1 : (List.range' 68655 111).all (C18.nodeOK G18) = true :=
  all_comb q88_0 p88_1 (by norm_num) (by norm_num)

theorem q88_2 : (List.range' 68655 180).all (C18.nodeOK G18) = true :=
  all_comb q88_1 p88_2 (by norm_num) (by norm_num)

theorem q88_3 : (List.range' 68655 236).all (C18.nodeOK G18) = true :=
  all_comb q88_2 p88_3 (by norm_num) (by norm_num)

theorem q88_4 : (List.range' 68655 301).all (C18.nodeOK G18) = true :=
  all_comb q88_3 p88_4 (by norm_num) (by norm_num)

theorem q88_5 : (List.range' 68655 381).all (C18.nodeOK G18) = true :=
  all_comb q88_4 p88_5 (by norm_num) (by norm_num)

theorem q88_6 : (List.range' 68655 444).all (C18.nodeOK G18) = true :=
  all_comb q88_5 p88_6 (by norm_num) (by norm_num)

theorem q88_7 : (List.range' 68655 484).all (C18.nodeOK G18) = true :=
  all_comb q88_6 p88_7 (by norm_num) (by norm_num)

theorem q88_8 : (List.range' 68655 515).all (C18.nodeOK G18) = true :=
  all_comb q88_7 p88_8 (by norm_num) (by norm_num)

theorem q88_9 : (List.range' 68655 543).all (C18.nodeOK G18) = true :=
  all_comb q88_8 p88_9 (by norm_num) (by norm_num)

theorem q88_10 : (List.range' 68655 574).all (C18.nodeOK G18) = true :=
  all_comb q88_9 p88_10 (by norm_num) (by norm_num)

theorem q88_11 : (List.range' 68655 599).all (C18.nodeOK G18) = true :=
  all_comb q88_10 p88_11 (by norm_num) (by norm_num)

theorem q88_12 : (List.range' 68655 668).all (C18.nodeOK G18) = true :=
  all_comb q88_11 p88_12 (by norm_num) (by norm_num)

theorem q88_13 : (List.range' 68655 741).all (C18.nodeOK G18) = true :=
  all_comb q88_12 p88_13 (by norm_num) (by norm_num)

theorem q88_14 : (List.range' 68655 820).all (C18.nodeOK G18) = true :=
  all_comb q88_13 p88_14 (by norm_num) (by norm_num)

theorem q88_15 : (List.range' 68655 895).all (C18.nodeOK G18) = true :=
  all_comb q88_14 p88_15 (by norm_num) (by norm_num)

theorem q88_16 : (List.range' 68655 937).all (C18.nodeOK G18) = true :=
  all_comb q88_15 p88_16 (by norm_num) (by norm_num)

theorem q88_17 : (List.range' 68655 981).all (C18.nodeOK G18) = true :=
  all_comb q88_16 p88_17 (by norm_num) (by norm_num)

theorem q88_18 : (List.range' 68655 1046).all (C18.nodeOK G18) = true :=
  all_comb q88_17 p88_18 (by norm_num) (by norm_num)

theorem q88_19 : (List.range' 68655 1094).all (C18.nodeOK G18) = true :=
  all_comb q88_18 p88_19 (by norm_num) (by norm_num)

theorem q88_20 : (List.range' 68655 1146).all (C18.nodeOK G18) = true :=
  all_comb q88_19 p88_20 (by norm_num) (by norm_num)

theorem q88_21 : (List.range' 68655 1206).all (C18.nodeOK G18) = true :=
  all_comb q88_20 p88_21 (by norm_num) (by norm_num)

theorem q88_22 : (List.range' 68655 1273).all (C18.nodeOK G18) = true :=
  all_comb q88_21 p88_22 (by norm_num) (by norm_num)

theorem q88_23 : (List.range' 68655 1342).all (C18.nodeOK G18) = true :=
  all_comb q88_22 p88_23 (by norm_num) (by norm_num)

theorem q88_24 : (List.range' 68655 1414).all (C18.nodeOK G18) = true :=
  all_comb q88_23 p88_24 (by norm_num) (by norm_num)

theorem q88_25 : (List.range' 68655 1467).all (C18.nodeOK G18) = true :=
  all_comb q88_24 p88_25 (by norm_num) (by norm_num)

theorem q88_26 : (List.range' 68655 1530).all (C18.nodeOK G18) = true :=
  all_comb q88_25 p88_26 (by norm_num) (by norm_num)

theorem q88_27 : (List.range' 68655 1586).all (C18.nodeOK G18) = true :=
  all_comb q88_26 p88_27 (by norm_num) (by norm_num)

theorem q88_28 : (List.range' 68655 1633).all (C18.nodeOK G18) = true :=
  all_comb q88_27 p88_28 (by norm_num) (by norm_num)

theorem q88_29 : (List.range' 68655 1682).all (C18.nodeOK G18) = true :=
  all_comb q88_28 p88_29 (by norm_num) (by norm_num)

theorem q88_30 : (List.range' 68655 1753).all (C18.nodeOK G18) = true :=
  all_comb q88_29 p88_30 (by norm_num) (by norm_num)

theorem q88_31 : (List.range' 68655 1802).all (C18.nodeOK G18) = true :=
  all_comb q88_30 p88_31 (by norm_num) (by norm_num)

theorem q88_32 : (List.range' 68655 1855).all (C18.nodeOK G18) = true :=
  all_comb q88_31 p88_32 (by norm_num) (by norm_num)

theorem q88_33 : (List.range' 68655 1907).all (C18.nodeOK G18) = true :=
  all_comb q88_32 p88_33 (by norm_num) (by norm_num)

theorem q88_34 : (List.range' 68655 1966).all (C18.nodeOK G18) = true :=
  all_comb q88_33 p88_34 (by norm_num) (by norm_num)

theorem q88_35 : (List.range' 68655 1984).all (C18.nodeOK G18) = true :=
  all_comb q88_34 p88_35 (by norm_num) (by norm_num)

theorem q88_36 : (List.range' 68655 2026).all (C18.nodeOK G18) = true :=
  all_comb q88_35 p88_36 (by norm_num) (by norm_num)

theorem q88_37 : (List.range' 68655 2060).all (C18.nodeOK G18) = true :=
  all_comb q88_36 p88_37 (by norm_num) (by norm_num)

theorem q88_38 : (List.range' 68655 2122).all (C18.nodeOK G18) = true :=
  all_comb q88_37 p88_38 (by norm_num) (by norm_num)

theorem q88_39 : (List.range' 68655 2153).all (C18.nodeOK G18) = true :=
  all_comb q88_38 p88_39 (by norm_num) (by norm_num)

theorem q88_40 : (List.range' 68655 2185).all (C18.nodeOK G18) = true :=
  all_comb q88_39 p88_40 (by norm_num) (by norm_num)

theorem q88_41 : (List.range' 68655 2218).all (C18.nodeOK G18) = true :=
  all_comb q88_40 p88_41 (by norm_num) (by norm_num)

theorem q88_42 : (List.range' 68655 2265).all (C18.nodeOK G18) = true :=
  all_comb q88_41 p88_42 (by norm_num) (by norm_num)

theorem q88_43 : (List.range' 68655 2326).all (C18.nodeOK G18) = true :=
  all_comb q88_42 p88_43 (by norm_num) (by norm_num)

theorem q88_44 : (List.range' 68655 2394).all (C18.nodeOK G18) = true :=
  all_comb q88_43 p88_44 (by norm_num) (by norm_num)

theorem q88_45 : (List.range' 68655 2446).all (C18.nodeOK G18) = true :=
  all_comb q88_44 p88_45 (by norm_num) (by norm_num)

theorem q88_46 : (List.range' 68655 2501).all (C18.nodeOK G18) = true :=
  all_comb q88_45 p88_46 (by norm_num) (by norm_num)

theorem q88_47 : (List.range' 68655 2547).all (C18.nodeOK G18) = true :=
  all_comb q88_46 p88_47 (by norm_num) (by norm_num)

theorem q88_48 : (List.range' 68655 2552).all (C18.nodeOK G18) = true :=
  all_comb q88_47 p88_48 (by norm_num) (by norm_num)

theorem ok88 : (List.range' 68655 2552).all (C18.nodeOK G18) = true :=
  q88_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
