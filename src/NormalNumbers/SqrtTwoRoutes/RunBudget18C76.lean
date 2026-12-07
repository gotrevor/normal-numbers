/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 41715..44022. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p76_0 : (List.range' 41715 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_1 : (List.range' 41763 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_2 : (List.range' 41813 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_3 : (List.range' 41865 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_4 : (List.range' 41929 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_5 : (List.range' 41976 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_6 : (List.range' 42025 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_7 : (List.range' 42084 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_8 : (List.range' 42152 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_9 : (List.range' 42209 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_10 : (List.range' 42255 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_11 : (List.range' 42292 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_12 : (List.range' 42333 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_13 : (List.range' 42372 86).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_14 : (List.range' 42458 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_15 : (List.range' 42506 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_16 : (List.range' 42552 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_17 : (List.range' 42608 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_18 : (List.range' 42642 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_19 : (List.range' 42699 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_20 : (List.range' 42743 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_21 : (List.range' 42780 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_22 : (List.range' 42825 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_23 : (List.range' 42889 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_24 : (List.range' 42921 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_25 : (List.range' 42959 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_26 : (List.range' 42982 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_27 : (List.range' 43013 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_28 : (List.range' 43041 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_29 : (List.range' 43081 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_30 : (List.range' 43123 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_31 : (List.range' 43165 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_32 : (List.range' 43210 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_33 : (List.range' 43246 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_34 : (List.range' 43312 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_35 : (List.range' 43350 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_36 : (List.range' 43416 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_37 : (List.range' 43451 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_38 : (List.range' 43506 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_39 : (List.range' 43546 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_40 : (List.range' 43584 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_41 : (List.range' 43632 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_42 : (List.range' 43699 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_43 : (List.range' 43753 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_44 : (List.range' 43824 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_45 : (List.range' 43856 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_46 : (List.range' 43910 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p76_47 : (List.range' 43979 44).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q76_0 : (List.range' 41715 48).all (C18.nodeOK G18) = true :=
  p76_0

theorem q76_1 : (List.range' 41715 98).all (C18.nodeOK G18) = true :=
  all_comb q76_0 p76_1 (by norm_num) (by norm_num)

theorem q76_2 : (List.range' 41715 150).all (C18.nodeOK G18) = true :=
  all_comb q76_1 p76_2 (by norm_num) (by norm_num)

theorem q76_3 : (List.range' 41715 214).all (C18.nodeOK G18) = true :=
  all_comb q76_2 p76_3 (by norm_num) (by norm_num)

theorem q76_4 : (List.range' 41715 261).all (C18.nodeOK G18) = true :=
  all_comb q76_3 p76_4 (by norm_num) (by norm_num)

theorem q76_5 : (List.range' 41715 310).all (C18.nodeOK G18) = true :=
  all_comb q76_4 p76_5 (by norm_num) (by norm_num)

theorem q76_6 : (List.range' 41715 369).all (C18.nodeOK G18) = true :=
  all_comb q76_5 p76_6 (by norm_num) (by norm_num)

theorem q76_7 : (List.range' 41715 437).all (C18.nodeOK G18) = true :=
  all_comb q76_6 p76_7 (by norm_num) (by norm_num)

theorem q76_8 : (List.range' 41715 494).all (C18.nodeOK G18) = true :=
  all_comb q76_7 p76_8 (by norm_num) (by norm_num)

theorem q76_9 : (List.range' 41715 540).all (C18.nodeOK G18) = true :=
  all_comb q76_8 p76_9 (by norm_num) (by norm_num)

theorem q76_10 : (List.range' 41715 577).all (C18.nodeOK G18) = true :=
  all_comb q76_9 p76_10 (by norm_num) (by norm_num)

theorem q76_11 : (List.range' 41715 618).all (C18.nodeOK G18) = true :=
  all_comb q76_10 p76_11 (by norm_num) (by norm_num)

theorem q76_12 : (List.range' 41715 657).all (C18.nodeOK G18) = true :=
  all_comb q76_11 p76_12 (by norm_num) (by norm_num)

theorem q76_13 : (List.range' 41715 743).all (C18.nodeOK G18) = true :=
  all_comb q76_12 p76_13 (by norm_num) (by norm_num)

theorem q76_14 : (List.range' 41715 791).all (C18.nodeOK G18) = true :=
  all_comb q76_13 p76_14 (by norm_num) (by norm_num)

theorem q76_15 : (List.range' 41715 837).all (C18.nodeOK G18) = true :=
  all_comb q76_14 p76_15 (by norm_num) (by norm_num)

theorem q76_16 : (List.range' 41715 893).all (C18.nodeOK G18) = true :=
  all_comb q76_15 p76_16 (by norm_num) (by norm_num)

theorem q76_17 : (List.range' 41715 927).all (C18.nodeOK G18) = true :=
  all_comb q76_16 p76_17 (by norm_num) (by norm_num)

theorem q76_18 : (List.range' 41715 984).all (C18.nodeOK G18) = true :=
  all_comb q76_17 p76_18 (by norm_num) (by norm_num)

theorem q76_19 : (List.range' 41715 1028).all (C18.nodeOK G18) = true :=
  all_comb q76_18 p76_19 (by norm_num) (by norm_num)

theorem q76_20 : (List.range' 41715 1065).all (C18.nodeOK G18) = true :=
  all_comb q76_19 p76_20 (by norm_num) (by norm_num)

theorem q76_21 : (List.range' 41715 1110).all (C18.nodeOK G18) = true :=
  all_comb q76_20 p76_21 (by norm_num) (by norm_num)

theorem q76_22 : (List.range' 41715 1174).all (C18.nodeOK G18) = true :=
  all_comb q76_21 p76_22 (by norm_num) (by norm_num)

theorem q76_23 : (List.range' 41715 1206).all (C18.nodeOK G18) = true :=
  all_comb q76_22 p76_23 (by norm_num) (by norm_num)

theorem q76_24 : (List.range' 41715 1244).all (C18.nodeOK G18) = true :=
  all_comb q76_23 p76_24 (by norm_num) (by norm_num)

theorem q76_25 : (List.range' 41715 1267).all (C18.nodeOK G18) = true :=
  all_comb q76_24 p76_25 (by norm_num) (by norm_num)

theorem q76_26 : (List.range' 41715 1298).all (C18.nodeOK G18) = true :=
  all_comb q76_25 p76_26 (by norm_num) (by norm_num)

theorem q76_27 : (List.range' 41715 1326).all (C18.nodeOK G18) = true :=
  all_comb q76_26 p76_27 (by norm_num) (by norm_num)

theorem q76_28 : (List.range' 41715 1366).all (C18.nodeOK G18) = true :=
  all_comb q76_27 p76_28 (by norm_num) (by norm_num)

theorem q76_29 : (List.range' 41715 1408).all (C18.nodeOK G18) = true :=
  all_comb q76_28 p76_29 (by norm_num) (by norm_num)

theorem q76_30 : (List.range' 41715 1450).all (C18.nodeOK G18) = true :=
  all_comb q76_29 p76_30 (by norm_num) (by norm_num)

theorem q76_31 : (List.range' 41715 1495).all (C18.nodeOK G18) = true :=
  all_comb q76_30 p76_31 (by norm_num) (by norm_num)

theorem q76_32 : (List.range' 41715 1531).all (C18.nodeOK G18) = true :=
  all_comb q76_31 p76_32 (by norm_num) (by norm_num)

theorem q76_33 : (List.range' 41715 1597).all (C18.nodeOK G18) = true :=
  all_comb q76_32 p76_33 (by norm_num) (by norm_num)

theorem q76_34 : (List.range' 41715 1635).all (C18.nodeOK G18) = true :=
  all_comb q76_33 p76_34 (by norm_num) (by norm_num)

theorem q76_35 : (List.range' 41715 1701).all (C18.nodeOK G18) = true :=
  all_comb q76_34 p76_35 (by norm_num) (by norm_num)

theorem q76_36 : (List.range' 41715 1736).all (C18.nodeOK G18) = true :=
  all_comb q76_35 p76_36 (by norm_num) (by norm_num)

theorem q76_37 : (List.range' 41715 1791).all (C18.nodeOK G18) = true :=
  all_comb q76_36 p76_37 (by norm_num) (by norm_num)

theorem q76_38 : (List.range' 41715 1831).all (C18.nodeOK G18) = true :=
  all_comb q76_37 p76_38 (by norm_num) (by norm_num)

theorem q76_39 : (List.range' 41715 1869).all (C18.nodeOK G18) = true :=
  all_comb q76_38 p76_39 (by norm_num) (by norm_num)

theorem q76_40 : (List.range' 41715 1917).all (C18.nodeOK G18) = true :=
  all_comb q76_39 p76_40 (by norm_num) (by norm_num)

theorem q76_41 : (List.range' 41715 1984).all (C18.nodeOK G18) = true :=
  all_comb q76_40 p76_41 (by norm_num) (by norm_num)

theorem q76_42 : (List.range' 41715 2038).all (C18.nodeOK G18) = true :=
  all_comb q76_41 p76_42 (by norm_num) (by norm_num)

theorem q76_43 : (List.range' 41715 2109).all (C18.nodeOK G18) = true :=
  all_comb q76_42 p76_43 (by norm_num) (by norm_num)

theorem q76_44 : (List.range' 41715 2141).all (C18.nodeOK G18) = true :=
  all_comb q76_43 p76_44 (by norm_num) (by norm_num)

theorem q76_45 : (List.range' 41715 2195).all (C18.nodeOK G18) = true :=
  all_comb q76_44 p76_45 (by norm_num) (by norm_num)

theorem q76_46 : (List.range' 41715 2264).all (C18.nodeOK G18) = true :=
  all_comb q76_45 p76_46 (by norm_num) (by norm_num)

theorem q76_47 : (List.range' 41715 2308).all (C18.nodeOK G18) = true :=
  all_comb q76_46 p76_47 (by norm_num) (by norm_num)

theorem ok76 : (List.range' 41715 2308).all (C18.nodeOK G18) = true :=
  q76_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
