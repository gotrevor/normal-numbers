/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 23060..24860. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p68_0 : (List.range' 23060 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_1 : (List.range' 23131 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_2 : (List.range' 23164 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_3 : (List.range' 23210 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_4 : (List.range' 23250 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_5 : (List.range' 23295 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_6 : (List.range' 23346 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_7 : (List.range' 23399 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_8 : (List.range' 23454 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_9 : (List.range' 23510 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_10 : (List.range' 23544 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_11 : (List.range' 23587 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_12 : (List.range' 23633 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_13 : (List.range' 23672 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_14 : (List.range' 23723 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_15 : (List.range' 23754 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_16 : (List.range' 23806 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_17 : (List.range' 23841 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_18 : (List.range' 23879 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_19 : (List.range' 23920 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_20 : (List.range' 23953 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_21 : (List.range' 23977 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_22 : (List.range' 24024 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_23 : (List.range' 24064 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_24 : (List.range' 24089 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_25 : (List.range' 24126 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_26 : (List.range' 24159 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_27 : (List.range' 24183 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_28 : (List.range' 24205 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_29 : (List.range' 24239 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_30 : (List.range' 24255 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_31 : (List.range' 24305 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_32 : (List.range' 24331 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_33 : (List.range' 24367 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_34 : (List.range' 24412 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_35 : (List.range' 24437 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_36 : (List.range' 24470 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_37 : (List.range' 24494 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_38 : (List.range' 24535 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_39 : (List.range' 24579 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_40 : (List.range' 24599 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_41 : (List.range' 24632 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_42 : (List.range' 24676 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_43 : (List.range' 24697 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_44 : (List.range' 24725 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_45 : (List.range' 24754 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_46 : (List.range' 24776 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p68_47 : (List.range' 24822 39).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q68_0 : (List.range' 23060 71).all (C18.nodeOK G18) = true :=
  p68_0

theorem q68_1 : (List.range' 23060 104).all (C18.nodeOK G18) = true :=
  all_comb q68_0 p68_1 (by norm_num) (by norm_num)

theorem q68_2 : (List.range' 23060 150).all (C18.nodeOK G18) = true :=
  all_comb q68_1 p68_2 (by norm_num) (by norm_num)

theorem q68_3 : (List.range' 23060 190).all (C18.nodeOK G18) = true :=
  all_comb q68_2 p68_3 (by norm_num) (by norm_num)

theorem q68_4 : (List.range' 23060 235).all (C18.nodeOK G18) = true :=
  all_comb q68_3 p68_4 (by norm_num) (by norm_num)

theorem q68_5 : (List.range' 23060 286).all (C18.nodeOK G18) = true :=
  all_comb q68_4 p68_5 (by norm_num) (by norm_num)

theorem q68_6 : (List.range' 23060 339).all (C18.nodeOK G18) = true :=
  all_comb q68_5 p68_6 (by norm_num) (by norm_num)

theorem q68_7 : (List.range' 23060 394).all (C18.nodeOK G18) = true :=
  all_comb q68_6 p68_7 (by norm_num) (by norm_num)

theorem q68_8 : (List.range' 23060 450).all (C18.nodeOK G18) = true :=
  all_comb q68_7 p68_8 (by norm_num) (by norm_num)

theorem q68_9 : (List.range' 23060 484).all (C18.nodeOK G18) = true :=
  all_comb q68_8 p68_9 (by norm_num) (by norm_num)

theorem q68_10 : (List.range' 23060 527).all (C18.nodeOK G18) = true :=
  all_comb q68_9 p68_10 (by norm_num) (by norm_num)

theorem q68_11 : (List.range' 23060 573).all (C18.nodeOK G18) = true :=
  all_comb q68_10 p68_11 (by norm_num) (by norm_num)

theorem q68_12 : (List.range' 23060 612).all (C18.nodeOK G18) = true :=
  all_comb q68_11 p68_12 (by norm_num) (by norm_num)

theorem q68_13 : (List.range' 23060 663).all (C18.nodeOK G18) = true :=
  all_comb q68_12 p68_13 (by norm_num) (by norm_num)

theorem q68_14 : (List.range' 23060 694).all (C18.nodeOK G18) = true :=
  all_comb q68_13 p68_14 (by norm_num) (by norm_num)

theorem q68_15 : (List.range' 23060 746).all (C18.nodeOK G18) = true :=
  all_comb q68_14 p68_15 (by norm_num) (by norm_num)

theorem q68_16 : (List.range' 23060 781).all (C18.nodeOK G18) = true :=
  all_comb q68_15 p68_16 (by norm_num) (by norm_num)

theorem q68_17 : (List.range' 23060 819).all (C18.nodeOK G18) = true :=
  all_comb q68_16 p68_17 (by norm_num) (by norm_num)

theorem q68_18 : (List.range' 23060 860).all (C18.nodeOK G18) = true :=
  all_comb q68_17 p68_18 (by norm_num) (by norm_num)

theorem q68_19 : (List.range' 23060 893).all (C18.nodeOK G18) = true :=
  all_comb q68_18 p68_19 (by norm_num) (by norm_num)

theorem q68_20 : (List.range' 23060 917).all (C18.nodeOK G18) = true :=
  all_comb q68_19 p68_20 (by norm_num) (by norm_num)

theorem q68_21 : (List.range' 23060 964).all (C18.nodeOK G18) = true :=
  all_comb q68_20 p68_21 (by norm_num) (by norm_num)

theorem q68_22 : (List.range' 23060 1004).all (C18.nodeOK G18) = true :=
  all_comb q68_21 p68_22 (by norm_num) (by norm_num)

theorem q68_23 : (List.range' 23060 1029).all (C18.nodeOK G18) = true :=
  all_comb q68_22 p68_23 (by norm_num) (by norm_num)

theorem q68_24 : (List.range' 23060 1066).all (C18.nodeOK G18) = true :=
  all_comb q68_23 p68_24 (by norm_num) (by norm_num)

theorem q68_25 : (List.range' 23060 1099).all (C18.nodeOK G18) = true :=
  all_comb q68_24 p68_25 (by norm_num) (by norm_num)

theorem q68_26 : (List.range' 23060 1123).all (C18.nodeOK G18) = true :=
  all_comb q68_25 p68_26 (by norm_num) (by norm_num)

theorem q68_27 : (List.range' 23060 1145).all (C18.nodeOK G18) = true :=
  all_comb q68_26 p68_27 (by norm_num) (by norm_num)

theorem q68_28 : (List.range' 23060 1179).all (C18.nodeOK G18) = true :=
  all_comb q68_27 p68_28 (by norm_num) (by norm_num)

theorem q68_29 : (List.range' 23060 1195).all (C18.nodeOK G18) = true :=
  all_comb q68_28 p68_29 (by norm_num) (by norm_num)

theorem q68_30 : (List.range' 23060 1245).all (C18.nodeOK G18) = true :=
  all_comb q68_29 p68_30 (by norm_num) (by norm_num)

theorem q68_31 : (List.range' 23060 1271).all (C18.nodeOK G18) = true :=
  all_comb q68_30 p68_31 (by norm_num) (by norm_num)

theorem q68_32 : (List.range' 23060 1307).all (C18.nodeOK G18) = true :=
  all_comb q68_31 p68_32 (by norm_num) (by norm_num)

theorem q68_33 : (List.range' 23060 1352).all (C18.nodeOK G18) = true :=
  all_comb q68_32 p68_33 (by norm_num) (by norm_num)

theorem q68_34 : (List.range' 23060 1377).all (C18.nodeOK G18) = true :=
  all_comb q68_33 p68_34 (by norm_num) (by norm_num)

theorem q68_35 : (List.range' 23060 1410).all (C18.nodeOK G18) = true :=
  all_comb q68_34 p68_35 (by norm_num) (by norm_num)

theorem q68_36 : (List.range' 23060 1434).all (C18.nodeOK G18) = true :=
  all_comb q68_35 p68_36 (by norm_num) (by norm_num)

theorem q68_37 : (List.range' 23060 1475).all (C18.nodeOK G18) = true :=
  all_comb q68_36 p68_37 (by norm_num) (by norm_num)

theorem q68_38 : (List.range' 23060 1519).all (C18.nodeOK G18) = true :=
  all_comb q68_37 p68_38 (by norm_num) (by norm_num)

theorem q68_39 : (List.range' 23060 1539).all (C18.nodeOK G18) = true :=
  all_comb q68_38 p68_39 (by norm_num) (by norm_num)

theorem q68_40 : (List.range' 23060 1572).all (C18.nodeOK G18) = true :=
  all_comb q68_39 p68_40 (by norm_num) (by norm_num)

theorem q68_41 : (List.range' 23060 1616).all (C18.nodeOK G18) = true :=
  all_comb q68_40 p68_41 (by norm_num) (by norm_num)

theorem q68_42 : (List.range' 23060 1637).all (C18.nodeOK G18) = true :=
  all_comb q68_41 p68_42 (by norm_num) (by norm_num)

theorem q68_43 : (List.range' 23060 1665).all (C18.nodeOK G18) = true :=
  all_comb q68_42 p68_43 (by norm_num) (by norm_num)

theorem q68_44 : (List.range' 23060 1694).all (C18.nodeOK G18) = true :=
  all_comb q68_43 p68_44 (by norm_num) (by norm_num)

theorem q68_45 : (List.range' 23060 1716).all (C18.nodeOK G18) = true :=
  all_comb q68_44 p68_45 (by norm_num) (by norm_num)

theorem q68_46 : (List.range' 23060 1762).all (C18.nodeOK G18) = true :=
  all_comb q68_45 p68_46 (by norm_num) (by norm_num)

theorem q68_47 : (List.range' 23060 1801).all (C18.nodeOK G18) = true :=
  all_comb q68_46 p68_47 (by norm_num) (by norm_num)

theorem ok68 : (List.range' 23060 1801).all (C18.nodeOK G18) = true :=
  q68_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
