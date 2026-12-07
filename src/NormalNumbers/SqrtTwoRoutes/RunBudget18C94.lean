/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 82773..84648. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p94_0 : (List.range' 82773 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_1 : (List.range' 82810 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_2 : (List.range' 82859 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_3 : (List.range' 82880 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_4 : (List.range' 82925 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_5 : (List.range' 82951 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_6 : (List.range' 82991 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_7 : (List.range' 83033 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_8 : (List.range' 83086 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_9 : (List.range' 83112 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_10 : (List.range' 83163 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_11 : (List.range' 83196 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_12 : (List.range' 83237 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_13 : (List.range' 83278 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_14 : (List.range' 83313 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_15 : (List.range' 83355 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_16 : (List.range' 83379 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_17 : (List.range' 83395 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_18 : (List.range' 83415 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_19 : (List.range' 83456 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_20 : (List.range' 83474 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_21 : (List.range' 83515 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_22 : (List.range' 83557 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_23 : (List.range' 83604 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_24 : (List.range' 83651 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_25 : (List.range' 83690 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_26 : (List.range' 83750 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_27 : (List.range' 83783 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_28 : (List.range' 83813 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_29 : (List.range' 83878 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_30 : (List.range' 83921 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_31 : (List.range' 83975 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_32 : (List.range' 84023 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_33 : (List.range' 84072 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_34 : (List.range' 84111 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_35 : (List.range' 84138 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_36 : (List.range' 84173 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_37 : (List.range' 84213 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_38 : (List.range' 84250 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_39 : (List.range' 84285 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_40 : (List.range' 84317 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_41 : (List.range' 84366 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_42 : (List.range' 84396 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_43 : (List.range' 84428 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_44 : (List.range' 84472 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_45 : (List.range' 84514 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_46 : (List.range' 84554 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p94_47 : (List.range' 84601 48).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q94_0 : (List.range' 82773 37).all (C18.nodeOK G18) = true :=
  p94_0

theorem q94_1 : (List.range' 82773 86).all (C18.nodeOK G18) = true :=
  all_comb q94_0 p94_1 (by norm_num) (by norm_num)

theorem q94_2 : (List.range' 82773 107).all (C18.nodeOK G18) = true :=
  all_comb q94_1 p94_2 (by norm_num) (by norm_num)

theorem q94_3 : (List.range' 82773 152).all (C18.nodeOK G18) = true :=
  all_comb q94_2 p94_3 (by norm_num) (by norm_num)

theorem q94_4 : (List.range' 82773 178).all (C18.nodeOK G18) = true :=
  all_comb q94_3 p94_4 (by norm_num) (by norm_num)

theorem q94_5 : (List.range' 82773 218).all (C18.nodeOK G18) = true :=
  all_comb q94_4 p94_5 (by norm_num) (by norm_num)

theorem q94_6 : (List.range' 82773 260).all (C18.nodeOK G18) = true :=
  all_comb q94_5 p94_6 (by norm_num) (by norm_num)

theorem q94_7 : (List.range' 82773 313).all (C18.nodeOK G18) = true :=
  all_comb q94_6 p94_7 (by norm_num) (by norm_num)

theorem q94_8 : (List.range' 82773 339).all (C18.nodeOK G18) = true :=
  all_comb q94_7 p94_8 (by norm_num) (by norm_num)

theorem q94_9 : (List.range' 82773 390).all (C18.nodeOK G18) = true :=
  all_comb q94_8 p94_9 (by norm_num) (by norm_num)

theorem q94_10 : (List.range' 82773 423).all (C18.nodeOK G18) = true :=
  all_comb q94_9 p94_10 (by norm_num) (by norm_num)

theorem q94_11 : (List.range' 82773 464).all (C18.nodeOK G18) = true :=
  all_comb q94_10 p94_11 (by norm_num) (by norm_num)

theorem q94_12 : (List.range' 82773 505).all (C18.nodeOK G18) = true :=
  all_comb q94_11 p94_12 (by norm_num) (by norm_num)

theorem q94_13 : (List.range' 82773 540).all (C18.nodeOK G18) = true :=
  all_comb q94_12 p94_13 (by norm_num) (by norm_num)

theorem q94_14 : (List.range' 82773 582).all (C18.nodeOK G18) = true :=
  all_comb q94_13 p94_14 (by norm_num) (by norm_num)

theorem q94_15 : (List.range' 82773 606).all (C18.nodeOK G18) = true :=
  all_comb q94_14 p94_15 (by norm_num) (by norm_num)

theorem q94_16 : (List.range' 82773 622).all (C18.nodeOK G18) = true :=
  all_comb q94_15 p94_16 (by norm_num) (by norm_num)

theorem q94_17 : (List.range' 82773 642).all (C18.nodeOK G18) = true :=
  all_comb q94_16 p94_17 (by norm_num) (by norm_num)

theorem q94_18 : (List.range' 82773 683).all (C18.nodeOK G18) = true :=
  all_comb q94_17 p94_18 (by norm_num) (by norm_num)

theorem q94_19 : (List.range' 82773 701).all (C18.nodeOK G18) = true :=
  all_comb q94_18 p94_19 (by norm_num) (by norm_num)

theorem q94_20 : (List.range' 82773 742).all (C18.nodeOK G18) = true :=
  all_comb q94_19 p94_20 (by norm_num) (by norm_num)

theorem q94_21 : (List.range' 82773 784).all (C18.nodeOK G18) = true :=
  all_comb q94_20 p94_21 (by norm_num) (by norm_num)

theorem q94_22 : (List.range' 82773 831).all (C18.nodeOK G18) = true :=
  all_comb q94_21 p94_22 (by norm_num) (by norm_num)

theorem q94_23 : (List.range' 82773 878).all (C18.nodeOK G18) = true :=
  all_comb q94_22 p94_23 (by norm_num) (by norm_num)

theorem q94_24 : (List.range' 82773 917).all (C18.nodeOK G18) = true :=
  all_comb q94_23 p94_24 (by norm_num) (by norm_num)

theorem q94_25 : (List.range' 82773 977).all (C18.nodeOK G18) = true :=
  all_comb q94_24 p94_25 (by norm_num) (by norm_num)

theorem q94_26 : (List.range' 82773 1010).all (C18.nodeOK G18) = true :=
  all_comb q94_25 p94_26 (by norm_num) (by norm_num)

theorem q94_27 : (List.range' 82773 1040).all (C18.nodeOK G18) = true :=
  all_comb q94_26 p94_27 (by norm_num) (by norm_num)

theorem q94_28 : (List.range' 82773 1105).all (C18.nodeOK G18) = true :=
  all_comb q94_27 p94_28 (by norm_num) (by norm_num)

theorem q94_29 : (List.range' 82773 1148).all (C18.nodeOK G18) = true :=
  all_comb q94_28 p94_29 (by norm_num) (by norm_num)

theorem q94_30 : (List.range' 82773 1202).all (C18.nodeOK G18) = true :=
  all_comb q94_29 p94_30 (by norm_num) (by norm_num)

theorem q94_31 : (List.range' 82773 1250).all (C18.nodeOK G18) = true :=
  all_comb q94_30 p94_31 (by norm_num) (by norm_num)

theorem q94_32 : (List.range' 82773 1299).all (C18.nodeOK G18) = true :=
  all_comb q94_31 p94_32 (by norm_num) (by norm_num)

theorem q94_33 : (List.range' 82773 1338).all (C18.nodeOK G18) = true :=
  all_comb q94_32 p94_33 (by norm_num) (by norm_num)

theorem q94_34 : (List.range' 82773 1365).all (C18.nodeOK G18) = true :=
  all_comb q94_33 p94_34 (by norm_num) (by norm_num)

theorem q94_35 : (List.range' 82773 1400).all (C18.nodeOK G18) = true :=
  all_comb q94_34 p94_35 (by norm_num) (by norm_num)

theorem q94_36 : (List.range' 82773 1440).all (C18.nodeOK G18) = true :=
  all_comb q94_35 p94_36 (by norm_num) (by norm_num)

theorem q94_37 : (List.range' 82773 1477).all (C18.nodeOK G18) = true :=
  all_comb q94_36 p94_37 (by norm_num) (by norm_num)

theorem q94_38 : (List.range' 82773 1512).all (C18.nodeOK G18) = true :=
  all_comb q94_37 p94_38 (by norm_num) (by norm_num)

theorem q94_39 : (List.range' 82773 1544).all (C18.nodeOK G18) = true :=
  all_comb q94_38 p94_39 (by norm_num) (by norm_num)

theorem q94_40 : (List.range' 82773 1593).all (C18.nodeOK G18) = true :=
  all_comb q94_39 p94_40 (by norm_num) (by norm_num)

theorem q94_41 : (List.range' 82773 1623).all (C18.nodeOK G18) = true :=
  all_comb q94_40 p94_41 (by norm_num) (by norm_num)

theorem q94_42 : (List.range' 82773 1655).all (C18.nodeOK G18) = true :=
  all_comb q94_41 p94_42 (by norm_num) (by norm_num)

theorem q94_43 : (List.range' 82773 1699).all (C18.nodeOK G18) = true :=
  all_comb q94_42 p94_43 (by norm_num) (by norm_num)

theorem q94_44 : (List.range' 82773 1741).all (C18.nodeOK G18) = true :=
  all_comb q94_43 p94_44 (by norm_num) (by norm_num)

theorem q94_45 : (List.range' 82773 1781).all (C18.nodeOK G18) = true :=
  all_comb q94_44 p94_45 (by norm_num) (by norm_num)

theorem q94_46 : (List.range' 82773 1828).all (C18.nodeOK G18) = true :=
  all_comb q94_45 p94_46 (by norm_num) (by norm_num)

theorem q94_47 : (List.range' 82773 1876).all (C18.nodeOK G18) = true :=
  all_comb q94_46 p94_47 (by norm_num) (by norm_num)

theorem ok94 : (List.range' 82773 1876).all (C18.nodeOK G18) = true :=
  q94_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
