/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 119950..122336. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p110_0 : (List.range' 119950 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_1 : (List.range' 120014 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_2 : (List.range' 120087 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_3 : (List.range' 120160 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_4 : (List.range' 120225 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_5 : (List.range' 120285 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_6 : (List.range' 120328 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_7 : (List.range' 120382 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_8 : (List.range' 120452 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_9 : (List.range' 120523 84).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_10 : (List.range' 120607 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_11 : (List.range' 120636 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_12 : (List.range' 120666 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_13 : (List.range' 120695 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_14 : (List.range' 120744 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_15 : (List.range' 120782 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_16 : (List.range' 120814 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_17 : (List.range' 120840 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_18 : (List.range' 120887 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_19 : (List.range' 120932 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_20 : (List.range' 120973 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_21 : (List.range' 121023 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_22 : (List.range' 121076 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_23 : (List.range' 121125 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_24 : (List.range' 121171 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_25 : (List.range' 121220 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_26 : (List.range' 121261 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_27 : (List.range' 121313 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_28 : (List.range' 121386 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_29 : (List.range' 121440 81).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_30 : (List.range' 121521 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_31 : (List.range' 121586 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_32 : (List.range' 121650 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_33 : (List.range' 121685 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_34 : (List.range' 121732 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_35 : (List.range' 121775 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_36 : (List.range' 121829 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_37 : (List.range' 121880 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_38 : (List.range' 121944 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_39 : (List.range' 121990 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_40 : (List.range' 122035 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_41 : (List.range' 122081 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_42 : (List.range' 122123 15).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_43 : (List.range' 122138 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_44 : (List.range' 122179 18).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_45 : (List.range' 122197 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_46 : (List.range' 122244 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_47 : (List.range' 122282 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p110_48 : (List.range' 122325 12).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q110_0 : (List.range' 119950 64).all (C18.nodeOK G18) = true :=
  p110_0

theorem q110_1 : (List.range' 119950 137).all (C18.nodeOK G18) = true :=
  all_comb q110_0 p110_1 (by norm_num) (by norm_num)

theorem q110_2 : (List.range' 119950 210).all (C18.nodeOK G18) = true :=
  all_comb q110_1 p110_2 (by norm_num) (by norm_num)

theorem q110_3 : (List.range' 119950 275).all (C18.nodeOK G18) = true :=
  all_comb q110_2 p110_3 (by norm_num) (by norm_num)

theorem q110_4 : (List.range' 119950 335).all (C18.nodeOK G18) = true :=
  all_comb q110_3 p110_4 (by norm_num) (by norm_num)

theorem q110_5 : (List.range' 119950 378).all (C18.nodeOK G18) = true :=
  all_comb q110_4 p110_5 (by norm_num) (by norm_num)

theorem q110_6 : (List.range' 119950 432).all (C18.nodeOK G18) = true :=
  all_comb q110_5 p110_6 (by norm_num) (by norm_num)

theorem q110_7 : (List.range' 119950 502).all (C18.nodeOK G18) = true :=
  all_comb q110_6 p110_7 (by norm_num) (by norm_num)

theorem q110_8 : (List.range' 119950 573).all (C18.nodeOK G18) = true :=
  all_comb q110_7 p110_8 (by norm_num) (by norm_num)

theorem q110_9 : (List.range' 119950 657).all (C18.nodeOK G18) = true :=
  all_comb q110_8 p110_9 (by norm_num) (by norm_num)

theorem q110_10 : (List.range' 119950 686).all (C18.nodeOK G18) = true :=
  all_comb q110_9 p110_10 (by norm_num) (by norm_num)

theorem q110_11 : (List.range' 119950 716).all (C18.nodeOK G18) = true :=
  all_comb q110_10 p110_11 (by norm_num) (by norm_num)

theorem q110_12 : (List.range' 119950 745).all (C18.nodeOK G18) = true :=
  all_comb q110_11 p110_12 (by norm_num) (by norm_num)

theorem q110_13 : (List.range' 119950 794).all (C18.nodeOK G18) = true :=
  all_comb q110_12 p110_13 (by norm_num) (by norm_num)

theorem q110_14 : (List.range' 119950 832).all (C18.nodeOK G18) = true :=
  all_comb q110_13 p110_14 (by norm_num) (by norm_num)

theorem q110_15 : (List.range' 119950 864).all (C18.nodeOK G18) = true :=
  all_comb q110_14 p110_15 (by norm_num) (by norm_num)

theorem q110_16 : (List.range' 119950 890).all (C18.nodeOK G18) = true :=
  all_comb q110_15 p110_16 (by norm_num) (by norm_num)

theorem q110_17 : (List.range' 119950 937).all (C18.nodeOK G18) = true :=
  all_comb q110_16 p110_17 (by norm_num) (by norm_num)

theorem q110_18 : (List.range' 119950 982).all (C18.nodeOK G18) = true :=
  all_comb q110_17 p110_18 (by norm_num) (by norm_num)

theorem q110_19 : (List.range' 119950 1023).all (C18.nodeOK G18) = true :=
  all_comb q110_18 p110_19 (by norm_num) (by norm_num)

theorem q110_20 : (List.range' 119950 1073).all (C18.nodeOK G18) = true :=
  all_comb q110_19 p110_20 (by norm_num) (by norm_num)

theorem q110_21 : (List.range' 119950 1126).all (C18.nodeOK G18) = true :=
  all_comb q110_20 p110_21 (by norm_num) (by norm_num)

theorem q110_22 : (List.range' 119950 1175).all (C18.nodeOK G18) = true :=
  all_comb q110_21 p110_22 (by norm_num) (by norm_num)

theorem q110_23 : (List.range' 119950 1221).all (C18.nodeOK G18) = true :=
  all_comb q110_22 p110_23 (by norm_num) (by norm_num)

theorem q110_24 : (List.range' 119950 1270).all (C18.nodeOK G18) = true :=
  all_comb q110_23 p110_24 (by norm_num) (by norm_num)

theorem q110_25 : (List.range' 119950 1311).all (C18.nodeOK G18) = true :=
  all_comb q110_24 p110_25 (by norm_num) (by norm_num)

theorem q110_26 : (List.range' 119950 1363).all (C18.nodeOK G18) = true :=
  all_comb q110_25 p110_26 (by norm_num) (by norm_num)

theorem q110_27 : (List.range' 119950 1436).all (C18.nodeOK G18) = true :=
  all_comb q110_26 p110_27 (by norm_num) (by norm_num)

theorem q110_28 : (List.range' 119950 1490).all (C18.nodeOK G18) = true :=
  all_comb q110_27 p110_28 (by norm_num) (by norm_num)

theorem q110_29 : (List.range' 119950 1571).all (C18.nodeOK G18) = true :=
  all_comb q110_28 p110_29 (by norm_num) (by norm_num)

theorem q110_30 : (List.range' 119950 1636).all (C18.nodeOK G18) = true :=
  all_comb q110_29 p110_30 (by norm_num) (by norm_num)

theorem q110_31 : (List.range' 119950 1700).all (C18.nodeOK G18) = true :=
  all_comb q110_30 p110_31 (by norm_num) (by norm_num)

theorem q110_32 : (List.range' 119950 1735).all (C18.nodeOK G18) = true :=
  all_comb q110_31 p110_32 (by norm_num) (by norm_num)

theorem q110_33 : (List.range' 119950 1782).all (C18.nodeOK G18) = true :=
  all_comb q110_32 p110_33 (by norm_num) (by norm_num)

theorem q110_34 : (List.range' 119950 1825).all (C18.nodeOK G18) = true :=
  all_comb q110_33 p110_34 (by norm_num) (by norm_num)

theorem q110_35 : (List.range' 119950 1879).all (C18.nodeOK G18) = true :=
  all_comb q110_34 p110_35 (by norm_num) (by norm_num)

theorem q110_36 : (List.range' 119950 1930).all (C18.nodeOK G18) = true :=
  all_comb q110_35 p110_36 (by norm_num) (by norm_num)

theorem q110_37 : (List.range' 119950 1994).all (C18.nodeOK G18) = true :=
  all_comb q110_36 p110_37 (by norm_num) (by norm_num)

theorem q110_38 : (List.range' 119950 2040).all (C18.nodeOK G18) = true :=
  all_comb q110_37 p110_38 (by norm_num) (by norm_num)

theorem q110_39 : (List.range' 119950 2085).all (C18.nodeOK G18) = true :=
  all_comb q110_38 p110_39 (by norm_num) (by norm_num)

theorem q110_40 : (List.range' 119950 2131).all (C18.nodeOK G18) = true :=
  all_comb q110_39 p110_40 (by norm_num) (by norm_num)

theorem q110_41 : (List.range' 119950 2173).all (C18.nodeOK G18) = true :=
  all_comb q110_40 p110_41 (by norm_num) (by norm_num)

theorem q110_42 : (List.range' 119950 2188).all (C18.nodeOK G18) = true :=
  all_comb q110_41 p110_42 (by norm_num) (by norm_num)

theorem q110_43 : (List.range' 119950 2229).all (C18.nodeOK G18) = true :=
  all_comb q110_42 p110_43 (by norm_num) (by norm_num)

theorem q110_44 : (List.range' 119950 2247).all (C18.nodeOK G18) = true :=
  all_comb q110_43 p110_44 (by norm_num) (by norm_num)

theorem q110_45 : (List.range' 119950 2294).all (C18.nodeOK G18) = true :=
  all_comb q110_44 p110_45 (by norm_num) (by norm_num)

theorem q110_46 : (List.range' 119950 2332).all (C18.nodeOK G18) = true :=
  all_comb q110_45 p110_46 (by norm_num) (by norm_num)

theorem q110_47 : (List.range' 119950 2375).all (C18.nodeOK G18) = true :=
  all_comb q110_46 p110_47 (by norm_num) (by norm_num)

theorem q110_48 : (List.range' 119950 2387).all (C18.nodeOK G18) = true :=
  all_comb q110_47 p110_48 (by norm_num) (by norm_num)

theorem ok110 : (List.range' 119950 2387).all (C18.nodeOK G18) = true :=
  q110_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
