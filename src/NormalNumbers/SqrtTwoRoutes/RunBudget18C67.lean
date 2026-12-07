/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 21107..23059. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p67_0 : (List.range' 21107 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_1 : (List.range' 21155 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_2 : (List.range' 21173 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_3 : (List.range' 21210 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_4 : (List.range' 21240 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_5 : (List.range' 21290 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_6 : (List.range' 21318 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_7 : (List.range' 21339 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_8 : (List.range' 21380 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_9 : (List.range' 21414 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_10 : (List.range' 21439 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_11 : (List.range' 21464 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_12 : (List.range' 21506 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_13 : (List.range' 21564 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_14 : (List.range' 21594 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_15 : (List.range' 21621 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_16 : (List.range' 21643 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_17 : (List.range' 21678 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_18 : (List.range' 21712 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_19 : (List.range' 21747 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_20 : (List.range' 21774 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_21 : (List.range' 21804 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_22 : (List.range' 21838 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_23 : (List.range' 21877 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_24 : (List.range' 21905 6).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_25 : (List.range' 21911 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_26 : (List.range' 21950 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_27 : (List.range' 21991 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_28 : (List.range' 22053 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_29 : (List.range' 22117 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_30 : (List.range' 22150 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_31 : (List.range' 22190 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_32 : (List.range' 22234 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_33 : (List.range' 22273 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_34 : (List.range' 22323 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_35 : (List.range' 22369 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_36 : (List.range' 22433 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_37 : (List.range' 22472 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_38 : (List.range' 22544 78).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_39 : (List.range' 22622 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_40 : (List.range' 22674 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_41 : (List.range' 22727 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_42 : (List.range' 22779 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_43 : (List.range' 22829 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_44 : (List.range' 22887 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_45 : (List.range' 22934 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_46 : (List.range' 22985 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p67_47 : (List.range' 23035 25).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q67_0 : (List.range' 21107 48).all (C18.nodeOK G18) = true :=
  p67_0

theorem q67_1 : (List.range' 21107 66).all (C18.nodeOK G18) = true :=
  all_comb q67_0 p67_1 (by norm_num) (by norm_num)

theorem q67_2 : (List.range' 21107 103).all (C18.nodeOK G18) = true :=
  all_comb q67_1 p67_2 (by norm_num) (by norm_num)

theorem q67_3 : (List.range' 21107 133).all (C18.nodeOK G18) = true :=
  all_comb q67_2 p67_3 (by norm_num) (by norm_num)

theorem q67_4 : (List.range' 21107 183).all (C18.nodeOK G18) = true :=
  all_comb q67_3 p67_4 (by norm_num) (by norm_num)

theorem q67_5 : (List.range' 21107 211).all (C18.nodeOK G18) = true :=
  all_comb q67_4 p67_5 (by norm_num) (by norm_num)

theorem q67_6 : (List.range' 21107 232).all (C18.nodeOK G18) = true :=
  all_comb q67_5 p67_6 (by norm_num) (by norm_num)

theorem q67_7 : (List.range' 21107 273).all (C18.nodeOK G18) = true :=
  all_comb q67_6 p67_7 (by norm_num) (by norm_num)

theorem q67_8 : (List.range' 21107 307).all (C18.nodeOK G18) = true :=
  all_comb q67_7 p67_8 (by norm_num) (by norm_num)

theorem q67_9 : (List.range' 21107 332).all (C18.nodeOK G18) = true :=
  all_comb q67_8 p67_9 (by norm_num) (by norm_num)

theorem q67_10 : (List.range' 21107 357).all (C18.nodeOK G18) = true :=
  all_comb q67_9 p67_10 (by norm_num) (by norm_num)

theorem q67_11 : (List.range' 21107 399).all (C18.nodeOK G18) = true :=
  all_comb q67_10 p67_11 (by norm_num) (by norm_num)

theorem q67_12 : (List.range' 21107 457).all (C18.nodeOK G18) = true :=
  all_comb q67_11 p67_12 (by norm_num) (by norm_num)

theorem q67_13 : (List.range' 21107 487).all (C18.nodeOK G18) = true :=
  all_comb q67_12 p67_13 (by norm_num) (by norm_num)

theorem q67_14 : (List.range' 21107 514).all (C18.nodeOK G18) = true :=
  all_comb q67_13 p67_14 (by norm_num) (by norm_num)

theorem q67_15 : (List.range' 21107 536).all (C18.nodeOK G18) = true :=
  all_comb q67_14 p67_15 (by norm_num) (by norm_num)

theorem q67_16 : (List.range' 21107 571).all (C18.nodeOK G18) = true :=
  all_comb q67_15 p67_16 (by norm_num) (by norm_num)

theorem q67_17 : (List.range' 21107 605).all (C18.nodeOK G18) = true :=
  all_comb q67_16 p67_17 (by norm_num) (by norm_num)

theorem q67_18 : (List.range' 21107 640).all (C18.nodeOK G18) = true :=
  all_comb q67_17 p67_18 (by norm_num) (by norm_num)

theorem q67_19 : (List.range' 21107 667).all (C18.nodeOK G18) = true :=
  all_comb q67_18 p67_19 (by norm_num) (by norm_num)

theorem q67_20 : (List.range' 21107 697).all (C18.nodeOK G18) = true :=
  all_comb q67_19 p67_20 (by norm_num) (by norm_num)

theorem q67_21 : (List.range' 21107 731).all (C18.nodeOK G18) = true :=
  all_comb q67_20 p67_21 (by norm_num) (by norm_num)

theorem q67_22 : (List.range' 21107 770).all (C18.nodeOK G18) = true :=
  all_comb q67_21 p67_22 (by norm_num) (by norm_num)

theorem q67_23 : (List.range' 21107 798).all (C18.nodeOK G18) = true :=
  all_comb q67_22 p67_23 (by norm_num) (by norm_num)

theorem q67_24 : (List.range' 21107 804).all (C18.nodeOK G18) = true :=
  all_comb q67_23 p67_24 (by norm_num) (by norm_num)

theorem q67_25 : (List.range' 21107 843).all (C18.nodeOK G18) = true :=
  all_comb q67_24 p67_25 (by norm_num) (by norm_num)

theorem q67_26 : (List.range' 21107 884).all (C18.nodeOK G18) = true :=
  all_comb q67_25 p67_26 (by norm_num) (by norm_num)

theorem q67_27 : (List.range' 21107 946).all (C18.nodeOK G18) = true :=
  all_comb q67_26 p67_27 (by norm_num) (by norm_num)

theorem q67_28 : (List.range' 21107 1010).all (C18.nodeOK G18) = true :=
  all_comb q67_27 p67_28 (by norm_num) (by norm_num)

theorem q67_29 : (List.range' 21107 1043).all (C18.nodeOK G18) = true :=
  all_comb q67_28 p67_29 (by norm_num) (by norm_num)

theorem q67_30 : (List.range' 21107 1083).all (C18.nodeOK G18) = true :=
  all_comb q67_29 p67_30 (by norm_num) (by norm_num)

theorem q67_31 : (List.range' 21107 1127).all (C18.nodeOK G18) = true :=
  all_comb q67_30 p67_31 (by norm_num) (by norm_num)

theorem q67_32 : (List.range' 21107 1166).all (C18.nodeOK G18) = true :=
  all_comb q67_31 p67_32 (by norm_num) (by norm_num)

theorem q67_33 : (List.range' 21107 1216).all (C18.nodeOK G18) = true :=
  all_comb q67_32 p67_33 (by norm_num) (by norm_num)

theorem q67_34 : (List.range' 21107 1262).all (C18.nodeOK G18) = true :=
  all_comb q67_33 p67_34 (by norm_num) (by norm_num)

theorem q67_35 : (List.range' 21107 1326).all (C18.nodeOK G18) = true :=
  all_comb q67_34 p67_35 (by norm_num) (by norm_num)

theorem q67_36 : (List.range' 21107 1365).all (C18.nodeOK G18) = true :=
  all_comb q67_35 p67_36 (by norm_num) (by norm_num)

theorem q67_37 : (List.range' 21107 1437).all (C18.nodeOK G18) = true :=
  all_comb q67_36 p67_37 (by norm_num) (by norm_num)

theorem q67_38 : (List.range' 21107 1515).all (C18.nodeOK G18) = true :=
  all_comb q67_37 p67_38 (by norm_num) (by norm_num)

theorem q67_39 : (List.range' 21107 1567).all (C18.nodeOK G18) = true :=
  all_comb q67_38 p67_39 (by norm_num) (by norm_num)

theorem q67_40 : (List.range' 21107 1620).all (C18.nodeOK G18) = true :=
  all_comb q67_39 p67_40 (by norm_num) (by norm_num)

theorem q67_41 : (List.range' 21107 1672).all (C18.nodeOK G18) = true :=
  all_comb q67_40 p67_41 (by norm_num) (by norm_num)

theorem q67_42 : (List.range' 21107 1722).all (C18.nodeOK G18) = true :=
  all_comb q67_41 p67_42 (by norm_num) (by norm_num)

theorem q67_43 : (List.range' 21107 1780).all (C18.nodeOK G18) = true :=
  all_comb q67_42 p67_43 (by norm_num) (by norm_num)

theorem q67_44 : (List.range' 21107 1827).all (C18.nodeOK G18) = true :=
  all_comb q67_43 p67_44 (by norm_num) (by norm_num)

theorem q67_45 : (List.range' 21107 1878).all (C18.nodeOK G18) = true :=
  all_comb q67_44 p67_45 (by norm_num) (by norm_num)

theorem q67_46 : (List.range' 21107 1928).all (C18.nodeOK G18) = true :=
  all_comb q67_45 p67_46 (by norm_num) (by norm_num)

theorem q67_47 : (List.range' 21107 1953).all (C18.nodeOK G18) = true :=
  all_comb q67_46 p67_47 (by norm_num) (by norm_num)

theorem ok67 : (List.range' 21107 1953).all (C18.nodeOK G18) = true :=
  q67_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
