/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 105570..107971. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p104_0 : (List.range' 105570 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_1 : (List.range' 105641 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_2 : (List.range' 105710 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_3 : (List.range' 105755 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_4 : (List.range' 105788 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_5 : (List.range' 105824 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_6 : (List.range' 105867 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_7 : (List.range' 105887 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_8 : (List.range' 105911 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_9 : (List.range' 105953 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_10 : (List.range' 105999 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_11 : (List.range' 106037 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_12 : (List.range' 106075 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_13 : (List.range' 106144 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_14 : (List.range' 106193 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_15 : (List.range' 106234 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_16 : (List.range' 106280 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_17 : (List.range' 106318 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_18 : (List.range' 106372 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_19 : (List.range' 106419 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_20 : (List.range' 106480 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_21 : (List.range' 106525 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_22 : (List.range' 106568 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_23 : (List.range' 106595 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_24 : (List.range' 106636 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_25 : (List.range' 106668 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_26 : (List.range' 106708 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_27 : (List.range' 106752 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_28 : (List.range' 106795 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_29 : (List.range' 106827 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_30 : (List.range' 106884 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_31 : (List.range' 106930 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_32 : (List.range' 107001 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_33 : (List.range' 107035 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_34 : (List.range' 107100 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_35 : (List.range' 107151 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_36 : (List.range' 107211 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_37 : (List.range' 107275 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_38 : (List.range' 107331 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_39 : (List.range' 107394 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_40 : (List.range' 107447 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_41 : (List.range' 107510 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_42 : (List.range' 107574 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_43 : (List.range' 107645 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_44 : (List.range' 107693 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_45 : (List.range' 107754 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_46 : (List.range' 107811 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_47 : (List.range' 107864 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p104_48 : (List.range' 107916 56).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q104_0 : (List.range' 105570 71).all (C18.nodeOK G18) = true :=
  p104_0

theorem q104_1 : (List.range' 105570 140).all (C18.nodeOK G18) = true :=
  all_comb q104_0 p104_1 (by norm_num) (by norm_num)

theorem q104_2 : (List.range' 105570 185).all (C18.nodeOK G18) = true :=
  all_comb q104_1 p104_2 (by norm_num) (by norm_num)

theorem q104_3 : (List.range' 105570 218).all (C18.nodeOK G18) = true :=
  all_comb q104_2 p104_3 (by norm_num) (by norm_num)

theorem q104_4 : (List.range' 105570 254).all (C18.nodeOK G18) = true :=
  all_comb q104_3 p104_4 (by norm_num) (by norm_num)

theorem q104_5 : (List.range' 105570 297).all (C18.nodeOK G18) = true :=
  all_comb q104_4 p104_5 (by norm_num) (by norm_num)

theorem q104_6 : (List.range' 105570 317).all (C18.nodeOK G18) = true :=
  all_comb q104_5 p104_6 (by norm_num) (by norm_num)

theorem q104_7 : (List.range' 105570 341).all (C18.nodeOK G18) = true :=
  all_comb q104_6 p104_7 (by norm_num) (by norm_num)

theorem q104_8 : (List.range' 105570 383).all (C18.nodeOK G18) = true :=
  all_comb q104_7 p104_8 (by norm_num) (by norm_num)

theorem q104_9 : (List.range' 105570 429).all (C18.nodeOK G18) = true :=
  all_comb q104_8 p104_9 (by norm_num) (by norm_num)

theorem q104_10 : (List.range' 105570 467).all (C18.nodeOK G18) = true :=
  all_comb q104_9 p104_10 (by norm_num) (by norm_num)

theorem q104_11 : (List.range' 105570 505).all (C18.nodeOK G18) = true :=
  all_comb q104_10 p104_11 (by norm_num) (by norm_num)

theorem q104_12 : (List.range' 105570 574).all (C18.nodeOK G18) = true :=
  all_comb q104_11 p104_12 (by norm_num) (by norm_num)

theorem q104_13 : (List.range' 105570 623).all (C18.nodeOK G18) = true :=
  all_comb q104_12 p104_13 (by norm_num) (by norm_num)

theorem q104_14 : (List.range' 105570 664).all (C18.nodeOK G18) = true :=
  all_comb q104_13 p104_14 (by norm_num) (by norm_num)

theorem q104_15 : (List.range' 105570 710).all (C18.nodeOK G18) = true :=
  all_comb q104_14 p104_15 (by norm_num) (by norm_num)

theorem q104_16 : (List.range' 105570 748).all (C18.nodeOK G18) = true :=
  all_comb q104_15 p104_16 (by norm_num) (by norm_num)

theorem q104_17 : (List.range' 105570 802).all (C18.nodeOK G18) = true :=
  all_comb q104_16 p104_17 (by norm_num) (by norm_num)

theorem q104_18 : (List.range' 105570 849).all (C18.nodeOK G18) = true :=
  all_comb q104_17 p104_18 (by norm_num) (by norm_num)

theorem q104_19 : (List.range' 105570 910).all (C18.nodeOK G18) = true :=
  all_comb q104_18 p104_19 (by norm_num) (by norm_num)

theorem q104_20 : (List.range' 105570 955).all (C18.nodeOK G18) = true :=
  all_comb q104_19 p104_20 (by norm_num) (by norm_num)

theorem q104_21 : (List.range' 105570 998).all (C18.nodeOK G18) = true :=
  all_comb q104_20 p104_21 (by norm_num) (by norm_num)

theorem q104_22 : (List.range' 105570 1025).all (C18.nodeOK G18) = true :=
  all_comb q104_21 p104_22 (by norm_num) (by norm_num)

theorem q104_23 : (List.range' 105570 1066).all (C18.nodeOK G18) = true :=
  all_comb q104_22 p104_23 (by norm_num) (by norm_num)

theorem q104_24 : (List.range' 105570 1098).all (C18.nodeOK G18) = true :=
  all_comb q104_23 p104_24 (by norm_num) (by norm_num)

theorem q104_25 : (List.range' 105570 1138).all (C18.nodeOK G18) = true :=
  all_comb q104_24 p104_25 (by norm_num) (by norm_num)

theorem q104_26 : (List.range' 105570 1182).all (C18.nodeOK G18) = true :=
  all_comb q104_25 p104_26 (by norm_num) (by norm_num)

theorem q104_27 : (List.range' 105570 1225).all (C18.nodeOK G18) = true :=
  all_comb q104_26 p104_27 (by norm_num) (by norm_num)

theorem q104_28 : (List.range' 105570 1257).all (C18.nodeOK G18) = true :=
  all_comb q104_27 p104_28 (by norm_num) (by norm_num)

theorem q104_29 : (List.range' 105570 1314).all (C18.nodeOK G18) = true :=
  all_comb q104_28 p104_29 (by norm_num) (by norm_num)

theorem q104_30 : (List.range' 105570 1360).all (C18.nodeOK G18) = true :=
  all_comb q104_29 p104_30 (by norm_num) (by norm_num)

theorem q104_31 : (List.range' 105570 1431).all (C18.nodeOK G18) = true :=
  all_comb q104_30 p104_31 (by norm_num) (by norm_num)

theorem q104_32 : (List.range' 105570 1465).all (C18.nodeOK G18) = true :=
  all_comb q104_31 p104_32 (by norm_num) (by norm_num)

theorem q104_33 : (List.range' 105570 1530).all (C18.nodeOK G18) = true :=
  all_comb q104_32 p104_33 (by norm_num) (by norm_num)

theorem q104_34 : (List.range' 105570 1581).all (C18.nodeOK G18) = true :=
  all_comb q104_33 p104_34 (by norm_num) (by norm_num)

theorem q104_35 : (List.range' 105570 1641).all (C18.nodeOK G18) = true :=
  all_comb q104_34 p104_35 (by norm_num) (by norm_num)

theorem q104_36 : (List.range' 105570 1705).all (C18.nodeOK G18) = true :=
  all_comb q104_35 p104_36 (by norm_num) (by norm_num)

theorem q104_37 : (List.range' 105570 1761).all (C18.nodeOK G18) = true :=
  all_comb q104_36 p104_37 (by norm_num) (by norm_num)

theorem q104_38 : (List.range' 105570 1824).all (C18.nodeOK G18) = true :=
  all_comb q104_37 p104_38 (by norm_num) (by norm_num)

theorem q104_39 : (List.range' 105570 1877).all (C18.nodeOK G18) = true :=
  all_comb q104_38 p104_39 (by norm_num) (by norm_num)

theorem q104_40 : (List.range' 105570 1940).all (C18.nodeOK G18) = true :=
  all_comb q104_39 p104_40 (by norm_num) (by norm_num)

theorem q104_41 : (List.range' 105570 2004).all (C18.nodeOK G18) = true :=
  all_comb q104_40 p104_41 (by norm_num) (by norm_num)

theorem q104_42 : (List.range' 105570 2075).all (C18.nodeOK G18) = true :=
  all_comb q104_41 p104_42 (by norm_num) (by norm_num)

theorem q104_43 : (List.range' 105570 2123).all (C18.nodeOK G18) = true :=
  all_comb q104_42 p104_43 (by norm_num) (by norm_num)

theorem q104_44 : (List.range' 105570 2184).all (C18.nodeOK G18) = true :=
  all_comb q104_43 p104_44 (by norm_num) (by norm_num)

theorem q104_45 : (List.range' 105570 2241).all (C18.nodeOK G18) = true :=
  all_comb q104_44 p104_45 (by norm_num) (by norm_num)

theorem q104_46 : (List.range' 105570 2294).all (C18.nodeOK G18) = true :=
  all_comb q104_45 p104_46 (by norm_num) (by norm_num)

theorem q104_47 : (List.range' 105570 2346).all (C18.nodeOK G18) = true :=
  all_comb q104_46 p104_47 (by norm_num) (by norm_num)

theorem q104_48 : (List.range' 105570 2402).all (C18.nodeOK G18) = true :=
  all_comb q104_47 p104_48 (by norm_num) (by norm_num)

theorem ok104 : (List.range' 105570 2402).all (C18.nodeOK G18) = true :=
  q104_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
