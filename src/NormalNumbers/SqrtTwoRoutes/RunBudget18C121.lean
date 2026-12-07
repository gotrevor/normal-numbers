/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 144566..146957. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p121_0 : (List.range' 144566 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_1 : (List.range' 144610 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_2 : (List.range' 144653 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_3 : (List.range' 144703 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_4 : (List.range' 144749 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_5 : (List.range' 144798 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_6 : (List.range' 144843 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_7 : (List.range' 144879 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_8 : (List.range' 144935 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_9 : (List.range' 144985 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_10 : (List.range' 145033 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_11 : (List.range' 145076 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_12 : (List.range' 145140 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_13 : (List.range' 145192 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_14 : (List.range' 145232 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_15 : (List.range' 145294 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_16 : (List.range' 145327 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_17 : (List.range' 145385 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_18 : (List.range' 145436 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_19 : (List.range' 145470 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_20 : (List.range' 145525 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_21 : (List.range' 145572 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_22 : (List.range' 145612 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_23 : (List.range' 145683 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_24 : (List.range' 145731 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_25 : (List.range' 145781 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_26 : (List.range' 145836 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_27 : (List.range' 145880 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_28 : (List.range' 145931 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_29 : (List.range' 145960 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_30 : (List.range' 146018 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_31 : (List.range' 146062 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_32 : (List.range' 146117 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_33 : (List.range' 146167 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_34 : (List.range' 146234 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_35 : (List.range' 146288 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_36 : (List.range' 146329 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_37 : (List.range' 146388 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_38 : (List.range' 146439 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_39 : (List.range' 146500 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_40 : (List.range' 146537 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_41 : (List.range' 146590 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_42 : (List.range' 146636 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_43 : (List.range' 146681 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_44 : (List.range' 146734 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_45 : (List.range' 146783 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_46 : (List.range' 146838 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_47 : (List.range' 146896 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p121_48 : (List.range' 146936 22).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q121_0 : (List.range' 144566 44).all (C18.nodeOK G18) = true :=
  p121_0

theorem q121_1 : (List.range' 144566 87).all (C18.nodeOK G18) = true :=
  all_comb q121_0 p121_1 (by norm_num) (by norm_num)

theorem q121_2 : (List.range' 144566 137).all (C18.nodeOK G18) = true :=
  all_comb q121_1 p121_2 (by norm_num) (by norm_num)

theorem q121_3 : (List.range' 144566 183).all (C18.nodeOK G18) = true :=
  all_comb q121_2 p121_3 (by norm_num) (by norm_num)

theorem q121_4 : (List.range' 144566 232).all (C18.nodeOK G18) = true :=
  all_comb q121_3 p121_4 (by norm_num) (by norm_num)

theorem q121_5 : (List.range' 144566 277).all (C18.nodeOK G18) = true :=
  all_comb q121_4 p121_5 (by norm_num) (by norm_num)

theorem q121_6 : (List.range' 144566 313).all (C18.nodeOK G18) = true :=
  all_comb q121_5 p121_6 (by norm_num) (by norm_num)

theorem q121_7 : (List.range' 144566 369).all (C18.nodeOK G18) = true :=
  all_comb q121_6 p121_7 (by norm_num) (by norm_num)

theorem q121_8 : (List.range' 144566 419).all (C18.nodeOK G18) = true :=
  all_comb q121_7 p121_8 (by norm_num) (by norm_num)

theorem q121_9 : (List.range' 144566 467).all (C18.nodeOK G18) = true :=
  all_comb q121_8 p121_9 (by norm_num) (by norm_num)

theorem q121_10 : (List.range' 144566 510).all (C18.nodeOK G18) = true :=
  all_comb q121_9 p121_10 (by norm_num) (by norm_num)

theorem q121_11 : (List.range' 144566 574).all (C18.nodeOK G18) = true :=
  all_comb q121_10 p121_11 (by norm_num) (by norm_num)

theorem q121_12 : (List.range' 144566 626).all (C18.nodeOK G18) = true :=
  all_comb q121_11 p121_12 (by norm_num) (by norm_num)

theorem q121_13 : (List.range' 144566 666).all (C18.nodeOK G18) = true :=
  all_comb q121_12 p121_13 (by norm_num) (by norm_num)

theorem q121_14 : (List.range' 144566 728).all (C18.nodeOK G18) = true :=
  all_comb q121_13 p121_14 (by norm_num) (by norm_num)

theorem q121_15 : (List.range' 144566 761).all (C18.nodeOK G18) = true :=
  all_comb q121_14 p121_15 (by norm_num) (by norm_num)

theorem q121_16 : (List.range' 144566 819).all (C18.nodeOK G18) = true :=
  all_comb q121_15 p121_16 (by norm_num) (by norm_num)

theorem q121_17 : (List.range' 144566 870).all (C18.nodeOK G18) = true :=
  all_comb q121_16 p121_17 (by norm_num) (by norm_num)

theorem q121_18 : (List.range' 144566 904).all (C18.nodeOK G18) = true :=
  all_comb q121_17 p121_18 (by norm_num) (by norm_num)

theorem q121_19 : (List.range' 144566 959).all (C18.nodeOK G18) = true :=
  all_comb q121_18 p121_19 (by norm_num) (by norm_num)

theorem q121_20 : (List.range' 144566 1006).all (C18.nodeOK G18) = true :=
  all_comb q121_19 p121_20 (by norm_num) (by norm_num)

theorem q121_21 : (List.range' 144566 1046).all (C18.nodeOK G18) = true :=
  all_comb q121_20 p121_21 (by norm_num) (by norm_num)

theorem q121_22 : (List.range' 144566 1117).all (C18.nodeOK G18) = true :=
  all_comb q121_21 p121_22 (by norm_num) (by norm_num)

theorem q121_23 : (List.range' 144566 1165).all (C18.nodeOK G18) = true :=
  all_comb q121_22 p121_23 (by norm_num) (by norm_num)

theorem q121_24 : (List.range' 144566 1215).all (C18.nodeOK G18) = true :=
  all_comb q121_23 p121_24 (by norm_num) (by norm_num)

theorem q121_25 : (List.range' 144566 1270).all (C18.nodeOK G18) = true :=
  all_comb q121_24 p121_25 (by norm_num) (by norm_num)

theorem q121_26 : (List.range' 144566 1314).all (C18.nodeOK G18) = true :=
  all_comb q121_25 p121_26 (by norm_num) (by norm_num)

theorem q121_27 : (List.range' 144566 1365).all (C18.nodeOK G18) = true :=
  all_comb q121_26 p121_27 (by norm_num) (by norm_num)

theorem q121_28 : (List.range' 144566 1394).all (C18.nodeOK G18) = true :=
  all_comb q121_27 p121_28 (by norm_num) (by norm_num)

theorem q121_29 : (List.range' 144566 1452).all (C18.nodeOK G18) = true :=
  all_comb q121_28 p121_29 (by norm_num) (by norm_num)

theorem q121_30 : (List.range' 144566 1496).all (C18.nodeOK G18) = true :=
  all_comb q121_29 p121_30 (by norm_num) (by norm_num)

theorem q121_31 : (List.range' 144566 1551).all (C18.nodeOK G18) = true :=
  all_comb q121_30 p121_31 (by norm_num) (by norm_num)

theorem q121_32 : (List.range' 144566 1601).all (C18.nodeOK G18) = true :=
  all_comb q121_31 p121_32 (by norm_num) (by norm_num)

theorem q121_33 : (List.range' 144566 1668).all (C18.nodeOK G18) = true :=
  all_comb q121_32 p121_33 (by norm_num) (by norm_num)

theorem q121_34 : (List.range' 144566 1722).all (C18.nodeOK G18) = true :=
  all_comb q121_33 p121_34 (by norm_num) (by norm_num)

theorem q121_35 : (List.range' 144566 1763).all (C18.nodeOK G18) = true :=
  all_comb q121_34 p121_35 (by norm_num) (by norm_num)

theorem q121_36 : (List.range' 144566 1822).all (C18.nodeOK G18) = true :=
  all_comb q121_35 p121_36 (by norm_num) (by norm_num)

theorem q121_37 : (List.range' 144566 1873).all (C18.nodeOK G18) = true :=
  all_comb q121_36 p121_37 (by norm_num) (by norm_num)

theorem q121_38 : (List.range' 144566 1934).all (C18.nodeOK G18) = true :=
  all_comb q121_37 p121_38 (by norm_num) (by norm_num)

theorem q121_39 : (List.range' 144566 1971).all (C18.nodeOK G18) = true :=
  all_comb q121_38 p121_39 (by norm_num) (by norm_num)

theorem q121_40 : (List.range' 144566 2024).all (C18.nodeOK G18) = true :=
  all_comb q121_39 p121_40 (by norm_num) (by norm_num)

theorem q121_41 : (List.range' 144566 2070).all (C18.nodeOK G18) = true :=
  all_comb q121_40 p121_41 (by norm_num) (by norm_num)

theorem q121_42 : (List.range' 144566 2115).all (C18.nodeOK G18) = true :=
  all_comb q121_41 p121_42 (by norm_num) (by norm_num)

theorem q121_43 : (List.range' 144566 2168).all (C18.nodeOK G18) = true :=
  all_comb q121_42 p121_43 (by norm_num) (by norm_num)

theorem q121_44 : (List.range' 144566 2217).all (C18.nodeOK G18) = true :=
  all_comb q121_43 p121_44 (by norm_num) (by norm_num)

theorem q121_45 : (List.range' 144566 2272).all (C18.nodeOK G18) = true :=
  all_comb q121_44 p121_45 (by norm_num) (by norm_num)

theorem q121_46 : (List.range' 144566 2330).all (C18.nodeOK G18) = true :=
  all_comb q121_45 p121_46 (by norm_num) (by norm_num)

theorem q121_47 : (List.range' 144566 2370).all (C18.nodeOK G18) = true :=
  all_comb q121_46 p121_47 (by norm_num) (by norm_num)

theorem q121_48 : (List.range' 144566 2392).all (C18.nodeOK G18) = true :=
  all_comb q121_47 p121_48 (by norm_num) (by norm_num)

theorem ok121 : (List.range' 144566 2392).all (C18.nodeOK G18) = true :=
  q121_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
