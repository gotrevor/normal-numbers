/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 84649..86693. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p95_0 : (List.range' 84649 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_1 : (List.range' 84691 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_2 : (List.range' 84739 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_3 : (List.range' 84771 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_4 : (List.range' 84804 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_5 : (List.range' 84856 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_6 : (List.range' 84895 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_7 : (List.range' 84937 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_8 : (List.range' 85010 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_9 : (List.range' 85063 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_10 : (List.range' 85136 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_11 : (List.range' 85180 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_12 : (List.range' 85228 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_13 : (List.range' 85282 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_14 : (List.range' 85331 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_15 : (List.range' 85370 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_16 : (List.range' 85423 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_17 : (List.range' 85469 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_18 : (List.range' 85508 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_19 : (List.range' 85553 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_20 : (List.range' 85578 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_21 : (List.range' 85613 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_22 : (List.range' 85649 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_23 : (List.range' 85698 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_24 : (List.range' 85738 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_25 : (List.range' 85778 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_26 : (List.range' 85827 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_27 : (List.range' 85877 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_28 : (List.range' 85917 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_29 : (List.range' 85947 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_30 : (List.range' 86019 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_31 : (List.range' 86060 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_32 : (List.range' 86100 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_33 : (List.range' 86128 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_34 : (List.range' 86159 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_35 : (List.range' 86195 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_36 : (List.range' 86237 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_37 : (List.range' 86285 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_38 : (List.range' 86317 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_39 : (List.range' 86339 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_40 : (List.range' 86362 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_41 : (List.range' 86391 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_42 : (List.range' 86450 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_43 : (List.range' 86492 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_44 : (List.range' 86530 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_45 : (List.range' 86575 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_46 : (List.range' 86631 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_47 : (List.range' 86663 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p95_48 : (List.range' 86686 8).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q95_0 : (List.range' 84649 42).all (C18.nodeOK G18) = true :=
  p95_0

theorem q95_1 : (List.range' 84649 90).all (C18.nodeOK G18) = true :=
  all_comb q95_0 p95_1 (by norm_num) (by norm_num)

theorem q95_2 : (List.range' 84649 122).all (C18.nodeOK G18) = true :=
  all_comb q95_1 p95_2 (by norm_num) (by norm_num)

theorem q95_3 : (List.range' 84649 155).all (C18.nodeOK G18) = true :=
  all_comb q95_2 p95_3 (by norm_num) (by norm_num)

theorem q95_4 : (List.range' 84649 207).all (C18.nodeOK G18) = true :=
  all_comb q95_3 p95_4 (by norm_num) (by norm_num)

theorem q95_5 : (List.range' 84649 246).all (C18.nodeOK G18) = true :=
  all_comb q95_4 p95_5 (by norm_num) (by norm_num)

theorem q95_6 : (List.range' 84649 288).all (C18.nodeOK G18) = true :=
  all_comb q95_5 p95_6 (by norm_num) (by norm_num)

theorem q95_7 : (List.range' 84649 361).all (C18.nodeOK G18) = true :=
  all_comb q95_6 p95_7 (by norm_num) (by norm_num)

theorem q95_8 : (List.range' 84649 414).all (C18.nodeOK G18) = true :=
  all_comb q95_7 p95_8 (by norm_num) (by norm_num)

theorem q95_9 : (List.range' 84649 487).all (C18.nodeOK G18) = true :=
  all_comb q95_8 p95_9 (by norm_num) (by norm_num)

theorem q95_10 : (List.range' 84649 531).all (C18.nodeOK G18) = true :=
  all_comb q95_9 p95_10 (by norm_num) (by norm_num)

theorem q95_11 : (List.range' 84649 579).all (C18.nodeOK G18) = true :=
  all_comb q95_10 p95_11 (by norm_num) (by norm_num)

theorem q95_12 : (List.range' 84649 633).all (C18.nodeOK G18) = true :=
  all_comb q95_11 p95_12 (by norm_num) (by norm_num)

theorem q95_13 : (List.range' 84649 682).all (C18.nodeOK G18) = true :=
  all_comb q95_12 p95_13 (by norm_num) (by norm_num)

theorem q95_14 : (List.range' 84649 721).all (C18.nodeOK G18) = true :=
  all_comb q95_13 p95_14 (by norm_num) (by norm_num)

theorem q95_15 : (List.range' 84649 774).all (C18.nodeOK G18) = true :=
  all_comb q95_14 p95_15 (by norm_num) (by norm_num)

theorem q95_16 : (List.range' 84649 820).all (C18.nodeOK G18) = true :=
  all_comb q95_15 p95_16 (by norm_num) (by norm_num)

theorem q95_17 : (List.range' 84649 859).all (C18.nodeOK G18) = true :=
  all_comb q95_16 p95_17 (by norm_num) (by norm_num)

theorem q95_18 : (List.range' 84649 904).all (C18.nodeOK G18) = true :=
  all_comb q95_17 p95_18 (by norm_num) (by norm_num)

theorem q95_19 : (List.range' 84649 929).all (C18.nodeOK G18) = true :=
  all_comb q95_18 p95_19 (by norm_num) (by norm_num)

theorem q95_20 : (List.range' 84649 964).all (C18.nodeOK G18) = true :=
  all_comb q95_19 p95_20 (by norm_num) (by norm_num)

theorem q95_21 : (List.range' 84649 1000).all (C18.nodeOK G18) = true :=
  all_comb q95_20 p95_21 (by norm_num) (by norm_num)

theorem q95_22 : (List.range' 84649 1049).all (C18.nodeOK G18) = true :=
  all_comb q95_21 p95_22 (by norm_num) (by norm_num)

theorem q95_23 : (List.range' 84649 1089).all (C18.nodeOK G18) = true :=
  all_comb q95_22 p95_23 (by norm_num) (by norm_num)

theorem q95_24 : (List.range' 84649 1129).all (C18.nodeOK G18) = true :=
  all_comb q95_23 p95_24 (by norm_num) (by norm_num)

theorem q95_25 : (List.range' 84649 1178).all (C18.nodeOK G18) = true :=
  all_comb q95_24 p95_25 (by norm_num) (by norm_num)

theorem q95_26 : (List.range' 84649 1228).all (C18.nodeOK G18) = true :=
  all_comb q95_25 p95_26 (by norm_num) (by norm_num)

theorem q95_27 : (List.range' 84649 1268).all (C18.nodeOK G18) = true :=
  all_comb q95_26 p95_27 (by norm_num) (by norm_num)

theorem q95_28 : (List.range' 84649 1298).all (C18.nodeOK G18) = true :=
  all_comb q95_27 p95_28 (by norm_num) (by norm_num)

theorem q95_29 : (List.range' 84649 1370).all (C18.nodeOK G18) = true :=
  all_comb q95_28 p95_29 (by norm_num) (by norm_num)

theorem q95_30 : (List.range' 84649 1411).all (C18.nodeOK G18) = true :=
  all_comb q95_29 p95_30 (by norm_num) (by norm_num)

theorem q95_31 : (List.range' 84649 1451).all (C18.nodeOK G18) = true :=
  all_comb q95_30 p95_31 (by norm_num) (by norm_num)

theorem q95_32 : (List.range' 84649 1479).all (C18.nodeOK G18) = true :=
  all_comb q95_31 p95_32 (by norm_num) (by norm_num)

theorem q95_33 : (List.range' 84649 1510).all (C18.nodeOK G18) = true :=
  all_comb q95_32 p95_33 (by norm_num) (by norm_num)

theorem q95_34 : (List.range' 84649 1546).all (C18.nodeOK G18) = true :=
  all_comb q95_33 p95_34 (by norm_num) (by norm_num)

theorem q95_35 : (List.range' 84649 1588).all (C18.nodeOK G18) = true :=
  all_comb q95_34 p95_35 (by norm_num) (by norm_num)

theorem q95_36 : (List.range' 84649 1636).all (C18.nodeOK G18) = true :=
  all_comb q95_35 p95_36 (by norm_num) (by norm_num)

theorem q95_37 : (List.range' 84649 1668).all (C18.nodeOK G18) = true :=
  all_comb q95_36 p95_37 (by norm_num) (by norm_num)

theorem q95_38 : (List.range' 84649 1690).all (C18.nodeOK G18) = true :=
  all_comb q95_37 p95_38 (by norm_num) (by norm_num)

theorem q95_39 : (List.range' 84649 1713).all (C18.nodeOK G18) = true :=
  all_comb q95_38 p95_39 (by norm_num) (by norm_num)

theorem q95_40 : (List.range' 84649 1742).all (C18.nodeOK G18) = true :=
  all_comb q95_39 p95_40 (by norm_num) (by norm_num)

theorem q95_41 : (List.range' 84649 1801).all (C18.nodeOK G18) = true :=
  all_comb q95_40 p95_41 (by norm_num) (by norm_num)

theorem q95_42 : (List.range' 84649 1843).all (C18.nodeOK G18) = true :=
  all_comb q95_41 p95_42 (by norm_num) (by norm_num)

theorem q95_43 : (List.range' 84649 1881).all (C18.nodeOK G18) = true :=
  all_comb q95_42 p95_43 (by norm_num) (by norm_num)

theorem q95_44 : (List.range' 84649 1926).all (C18.nodeOK G18) = true :=
  all_comb q95_43 p95_44 (by norm_num) (by norm_num)

theorem q95_45 : (List.range' 84649 1982).all (C18.nodeOK G18) = true :=
  all_comb q95_44 p95_45 (by norm_num) (by norm_num)

theorem q95_46 : (List.range' 84649 2014).all (C18.nodeOK G18) = true :=
  all_comb q95_45 p95_46 (by norm_num) (by norm_num)

theorem q95_47 : (List.range' 84649 2037).all (C18.nodeOK G18) = true :=
  all_comb q95_46 p95_47 (by norm_num) (by norm_num)

theorem q95_48 : (List.range' 84649 2045).all (C18.nodeOK G18) = true :=
  all_comb q95_47 p95_48 (by norm_num) (by norm_num)

theorem ok95 : (List.range' 84649 2045).all (C18.nodeOK G18) = true :=
  q95_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
