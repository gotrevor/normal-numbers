/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 60356..62359. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p84_0 : (List.range' 60356 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_1 : (List.range' 60398 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_2 : (List.range' 60459 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_3 : (List.range' 60489 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_4 : (List.range' 60514 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_5 : (List.range' 60543 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_6 : (List.range' 60578 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_7 : (List.range' 60602 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_8 : (List.range' 60656 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_9 : (List.range' 60686 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_10 : (List.range' 60728 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_11 : (List.range' 60759 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_12 : (List.range' 60787 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_13 : (List.range' 60831 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_14 : (List.range' 60892 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_15 : (List.range' 60934 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_16 : (List.range' 60983 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_17 : (List.range' 61032 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_18 : (List.range' 61057 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_19 : (List.range' 61088 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_20 : (List.range' 61120 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_21 : (List.range' 61163 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_22 : (List.range' 61220 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_23 : (List.range' 61255 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_24 : (List.range' 61304 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_25 : (List.range' 61356 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_26 : (List.range' 61396 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_27 : (List.range' 61440 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_28 : (List.range' 61487 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_29 : (List.range' 61523 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_30 : (List.range' 61571 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_31 : (List.range' 61620 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_32 : (List.range' 61686 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_33 : (List.range' 61748 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_34 : (List.range' 61785 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_35 : (List.range' 61811 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_36 : (List.range' 61866 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_37 : (List.range' 61901 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_38 : (List.range' 61962 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_39 : (List.range' 62001 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_40 : (List.range' 62055 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_41 : (List.range' 62104 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_42 : (List.range' 62141 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_43 : (List.range' 62179 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_44 : (List.range' 62214 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_45 : (List.range' 62246 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_46 : (List.range' 62291 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_47 : (List.range' 62321 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p84_48 : (List.range' 62346 14).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q84_0 : (List.range' 60356 42).all (C18.nodeOK G18) = true :=
  p84_0

theorem q84_1 : (List.range' 60356 103).all (C18.nodeOK G18) = true :=
  all_comb q84_0 p84_1 (by norm_num) (by norm_num)

theorem q84_2 : (List.range' 60356 133).all (C18.nodeOK G18) = true :=
  all_comb q84_1 p84_2 (by norm_num) (by norm_num)

theorem q84_3 : (List.range' 60356 158).all (C18.nodeOK G18) = true :=
  all_comb q84_2 p84_3 (by norm_num) (by norm_num)

theorem q84_4 : (List.range' 60356 187).all (C18.nodeOK G18) = true :=
  all_comb q84_3 p84_4 (by norm_num) (by norm_num)

theorem q84_5 : (List.range' 60356 222).all (C18.nodeOK G18) = true :=
  all_comb q84_4 p84_5 (by norm_num) (by norm_num)

theorem q84_6 : (List.range' 60356 246).all (C18.nodeOK G18) = true :=
  all_comb q84_5 p84_6 (by norm_num) (by norm_num)

theorem q84_7 : (List.range' 60356 300).all (C18.nodeOK G18) = true :=
  all_comb q84_6 p84_7 (by norm_num) (by norm_num)

theorem q84_8 : (List.range' 60356 330).all (C18.nodeOK G18) = true :=
  all_comb q84_7 p84_8 (by norm_num) (by norm_num)

theorem q84_9 : (List.range' 60356 372).all (C18.nodeOK G18) = true :=
  all_comb q84_8 p84_9 (by norm_num) (by norm_num)

theorem q84_10 : (List.range' 60356 403).all (C18.nodeOK G18) = true :=
  all_comb q84_9 p84_10 (by norm_num) (by norm_num)

theorem q84_11 : (List.range' 60356 431).all (C18.nodeOK G18) = true :=
  all_comb q84_10 p84_11 (by norm_num) (by norm_num)

theorem q84_12 : (List.range' 60356 475).all (C18.nodeOK G18) = true :=
  all_comb q84_11 p84_12 (by norm_num) (by norm_num)

theorem q84_13 : (List.range' 60356 536).all (C18.nodeOK G18) = true :=
  all_comb q84_12 p84_13 (by norm_num) (by norm_num)

theorem q84_14 : (List.range' 60356 578).all (C18.nodeOK G18) = true :=
  all_comb q84_13 p84_14 (by norm_num) (by norm_num)

theorem q84_15 : (List.range' 60356 627).all (C18.nodeOK G18) = true :=
  all_comb q84_14 p84_15 (by norm_num) (by norm_num)

theorem q84_16 : (List.range' 60356 676).all (C18.nodeOK G18) = true :=
  all_comb q84_15 p84_16 (by norm_num) (by norm_num)

theorem q84_17 : (List.range' 60356 701).all (C18.nodeOK G18) = true :=
  all_comb q84_16 p84_17 (by norm_num) (by norm_num)

theorem q84_18 : (List.range' 60356 732).all (C18.nodeOK G18) = true :=
  all_comb q84_17 p84_18 (by norm_num) (by norm_num)

theorem q84_19 : (List.range' 60356 764).all (C18.nodeOK G18) = true :=
  all_comb q84_18 p84_19 (by norm_num) (by norm_num)

theorem q84_20 : (List.range' 60356 807).all (C18.nodeOK G18) = true :=
  all_comb q84_19 p84_20 (by norm_num) (by norm_num)

theorem q84_21 : (List.range' 60356 864).all (C18.nodeOK G18) = true :=
  all_comb q84_20 p84_21 (by norm_num) (by norm_num)

theorem q84_22 : (List.range' 60356 899).all (C18.nodeOK G18) = true :=
  all_comb q84_21 p84_22 (by norm_num) (by norm_num)

theorem q84_23 : (List.range' 60356 948).all (C18.nodeOK G18) = true :=
  all_comb q84_22 p84_23 (by norm_num) (by norm_num)

theorem q84_24 : (List.range' 60356 1000).all (C18.nodeOK G18) = true :=
  all_comb q84_23 p84_24 (by norm_num) (by norm_num)

theorem q84_25 : (List.range' 60356 1040).all (C18.nodeOK G18) = true :=
  all_comb q84_24 p84_25 (by norm_num) (by norm_num)

theorem q84_26 : (List.range' 60356 1084).all (C18.nodeOK G18) = true :=
  all_comb q84_25 p84_26 (by norm_num) (by norm_num)

theorem q84_27 : (List.range' 60356 1131).all (C18.nodeOK G18) = true :=
  all_comb q84_26 p84_27 (by norm_num) (by norm_num)

theorem q84_28 : (List.range' 60356 1167).all (C18.nodeOK G18) = true :=
  all_comb q84_27 p84_28 (by norm_num) (by norm_num)

theorem q84_29 : (List.range' 60356 1215).all (C18.nodeOK G18) = true :=
  all_comb q84_28 p84_29 (by norm_num) (by norm_num)

theorem q84_30 : (List.range' 60356 1264).all (C18.nodeOK G18) = true :=
  all_comb q84_29 p84_30 (by norm_num) (by norm_num)

theorem q84_31 : (List.range' 60356 1330).all (C18.nodeOK G18) = true :=
  all_comb q84_30 p84_31 (by norm_num) (by norm_num)

theorem q84_32 : (List.range' 60356 1392).all (C18.nodeOK G18) = true :=
  all_comb q84_31 p84_32 (by norm_num) (by norm_num)

theorem q84_33 : (List.range' 60356 1429).all (C18.nodeOK G18) = true :=
  all_comb q84_32 p84_33 (by norm_num) (by norm_num)

theorem q84_34 : (List.range' 60356 1455).all (C18.nodeOK G18) = true :=
  all_comb q84_33 p84_34 (by norm_num) (by norm_num)

theorem q84_35 : (List.range' 60356 1510).all (C18.nodeOK G18) = true :=
  all_comb q84_34 p84_35 (by norm_num) (by norm_num)

theorem q84_36 : (List.range' 60356 1545).all (C18.nodeOK G18) = true :=
  all_comb q84_35 p84_36 (by norm_num) (by norm_num)

theorem q84_37 : (List.range' 60356 1606).all (C18.nodeOK G18) = true :=
  all_comb q84_36 p84_37 (by norm_num) (by norm_num)

theorem q84_38 : (List.range' 60356 1645).all (C18.nodeOK G18) = true :=
  all_comb q84_37 p84_38 (by norm_num) (by norm_num)

theorem q84_39 : (List.range' 60356 1699).all (C18.nodeOK G18) = true :=
  all_comb q84_38 p84_39 (by norm_num) (by norm_num)

theorem q84_40 : (List.range' 60356 1748).all (C18.nodeOK G18) = true :=
  all_comb q84_39 p84_40 (by norm_num) (by norm_num)

theorem q84_41 : (List.range' 60356 1785).all (C18.nodeOK G18) = true :=
  all_comb q84_40 p84_41 (by norm_num) (by norm_num)

theorem q84_42 : (List.range' 60356 1823).all (C18.nodeOK G18) = true :=
  all_comb q84_41 p84_42 (by norm_num) (by norm_num)

theorem q84_43 : (List.range' 60356 1858).all (C18.nodeOK G18) = true :=
  all_comb q84_42 p84_43 (by norm_num) (by norm_num)

theorem q84_44 : (List.range' 60356 1890).all (C18.nodeOK G18) = true :=
  all_comb q84_43 p84_44 (by norm_num) (by norm_num)

theorem q84_45 : (List.range' 60356 1935).all (C18.nodeOK G18) = true :=
  all_comb q84_44 p84_45 (by norm_num) (by norm_num)

theorem q84_46 : (List.range' 60356 1965).all (C18.nodeOK G18) = true :=
  all_comb q84_45 p84_46 (by norm_num) (by norm_num)

theorem q84_47 : (List.range' 60356 1990).all (C18.nodeOK G18) = true :=
  all_comb q84_46 p84_47 (by norm_num) (by norm_num)

theorem q84_48 : (List.range' 60356 2004).all (C18.nodeOK G18) = true :=
  all_comb q84_47 p84_48 (by norm_num) (by norm_num)

theorem ok84 : (List.range' 60356 2004).all (C18.nodeOK G18) = true :=
  q84_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
