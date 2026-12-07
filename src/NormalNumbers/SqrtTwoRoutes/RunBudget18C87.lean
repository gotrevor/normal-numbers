/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 66530..68654. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p87_0 : (List.range' 66530 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_1 : (List.range' 66567 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_2 : (List.range' 66611 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_3 : (List.range' 66640 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_4 : (List.range' 66702 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_5 : (List.range' 66747 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_6 : (List.range' 66803 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_7 : (List.range' 66843 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_8 : (List.range' 66883 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_9 : (List.range' 66902 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_10 : (List.range' 66935 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_11 : (List.range' 66961 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_12 : (List.range' 66985 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_13 : (List.range' 67010 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_14 : (List.range' 67048 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_15 : (List.range' 67081 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_16 : (List.range' 67108 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_17 : (List.range' 67151 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_18 : (List.range' 67199 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_19 : (List.range' 67224 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_20 : (List.range' 67271 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_21 : (List.range' 67316 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_22 : (List.range' 67371 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_23 : (List.range' 67402 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_24 : (List.range' 67430 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_25 : (List.range' 67476 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_26 : (List.range' 67527 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_27 : (List.range' 67573 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_28 : (List.range' 67616 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_29 : (List.range' 67657 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_30 : (List.range' 67691 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_31 : (List.range' 67739 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_32 : (List.range' 67769 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_33 : (List.range' 67798 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_34 : (List.range' 67862 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_35 : (List.range' 67918 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_36 : (List.range' 67973 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_37 : (List.range' 68018 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_38 : (List.range' 68080 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_39 : (List.range' 68131 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_40 : (List.range' 68201 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_41 : (List.range' 68251 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_42 : (List.range' 68327 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_43 : (List.range' 68396 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_44 : (List.range' 68437 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_45 : (List.range' 68519 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_46 : (List.range' 68576 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p87_47 : (List.range' 68632 23).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q87_0 : (List.range' 66530 37).all (C18.nodeOK G18) = true :=
  p87_0

theorem q87_1 : (List.range' 66530 81).all (C18.nodeOK G18) = true :=
  all_comb q87_0 p87_1 (by norm_num) (by norm_num)

theorem q87_2 : (List.range' 66530 110).all (C18.nodeOK G18) = true :=
  all_comb q87_1 p87_2 (by norm_num) (by norm_num)

theorem q87_3 : (List.range' 66530 172).all (C18.nodeOK G18) = true :=
  all_comb q87_2 p87_3 (by norm_num) (by norm_num)

theorem q87_4 : (List.range' 66530 217).all (C18.nodeOK G18) = true :=
  all_comb q87_3 p87_4 (by norm_num) (by norm_num)

theorem q87_5 : (List.range' 66530 273).all (C18.nodeOK G18) = true :=
  all_comb q87_4 p87_5 (by norm_num) (by norm_num)

theorem q87_6 : (List.range' 66530 313).all (C18.nodeOK G18) = true :=
  all_comb q87_5 p87_6 (by norm_num) (by norm_num)

theorem q87_7 : (List.range' 66530 353).all (C18.nodeOK G18) = true :=
  all_comb q87_6 p87_7 (by norm_num) (by norm_num)

theorem q87_8 : (List.range' 66530 372).all (C18.nodeOK G18) = true :=
  all_comb q87_7 p87_8 (by norm_num) (by norm_num)

theorem q87_9 : (List.range' 66530 405).all (C18.nodeOK G18) = true :=
  all_comb q87_8 p87_9 (by norm_num) (by norm_num)

theorem q87_10 : (List.range' 66530 431).all (C18.nodeOK G18) = true :=
  all_comb q87_9 p87_10 (by norm_num) (by norm_num)

theorem q87_11 : (List.range' 66530 455).all (C18.nodeOK G18) = true :=
  all_comb q87_10 p87_11 (by norm_num) (by norm_num)

theorem q87_12 : (List.range' 66530 480).all (C18.nodeOK G18) = true :=
  all_comb q87_11 p87_12 (by norm_num) (by norm_num)

theorem q87_13 : (List.range' 66530 518).all (C18.nodeOK G18) = true :=
  all_comb q87_12 p87_13 (by norm_num) (by norm_num)

theorem q87_14 : (List.range' 66530 551).all (C18.nodeOK G18) = true :=
  all_comb q87_13 p87_14 (by norm_num) (by norm_num)

theorem q87_15 : (List.range' 66530 578).all (C18.nodeOK G18) = true :=
  all_comb q87_14 p87_15 (by norm_num) (by norm_num)

theorem q87_16 : (List.range' 66530 621).all (C18.nodeOK G18) = true :=
  all_comb q87_15 p87_16 (by norm_num) (by norm_num)

theorem q87_17 : (List.range' 66530 669).all (C18.nodeOK G18) = true :=
  all_comb q87_16 p87_17 (by norm_num) (by norm_num)

theorem q87_18 : (List.range' 66530 694).all (C18.nodeOK G18) = true :=
  all_comb q87_17 p87_18 (by norm_num) (by norm_num)

theorem q87_19 : (List.range' 66530 741).all (C18.nodeOK G18) = true :=
  all_comb q87_18 p87_19 (by norm_num) (by norm_num)

theorem q87_20 : (List.range' 66530 786).all (C18.nodeOK G18) = true :=
  all_comb q87_19 p87_20 (by norm_num) (by norm_num)

theorem q87_21 : (List.range' 66530 841).all (C18.nodeOK G18) = true :=
  all_comb q87_20 p87_21 (by norm_num) (by norm_num)

theorem q87_22 : (List.range' 66530 872).all (C18.nodeOK G18) = true :=
  all_comb q87_21 p87_22 (by norm_num) (by norm_num)

theorem q87_23 : (List.range' 66530 900).all (C18.nodeOK G18) = true :=
  all_comb q87_22 p87_23 (by norm_num) (by norm_num)

theorem q87_24 : (List.range' 66530 946).all (C18.nodeOK G18) = true :=
  all_comb q87_23 p87_24 (by norm_num) (by norm_num)

theorem q87_25 : (List.range' 66530 997).all (C18.nodeOK G18) = true :=
  all_comb q87_24 p87_25 (by norm_num) (by norm_num)

theorem q87_26 : (List.range' 66530 1043).all (C18.nodeOK G18) = true :=
  all_comb q87_25 p87_26 (by norm_num) (by norm_num)

theorem q87_27 : (List.range' 66530 1086).all (C18.nodeOK G18) = true :=
  all_comb q87_26 p87_27 (by norm_num) (by norm_num)

theorem q87_28 : (List.range' 66530 1127).all (C18.nodeOK G18) = true :=
  all_comb q87_27 p87_28 (by norm_num) (by norm_num)

theorem q87_29 : (List.range' 66530 1161).all (C18.nodeOK G18) = true :=
  all_comb q87_28 p87_29 (by norm_num) (by norm_num)

theorem q87_30 : (List.range' 66530 1209).all (C18.nodeOK G18) = true :=
  all_comb q87_29 p87_30 (by norm_num) (by norm_num)

theorem q87_31 : (List.range' 66530 1239).all (C18.nodeOK G18) = true :=
  all_comb q87_30 p87_31 (by norm_num) (by norm_num)

theorem q87_32 : (List.range' 66530 1268).all (C18.nodeOK G18) = true :=
  all_comb q87_31 p87_32 (by norm_num) (by norm_num)

theorem q87_33 : (List.range' 66530 1332).all (C18.nodeOK G18) = true :=
  all_comb q87_32 p87_33 (by norm_num) (by norm_num)

theorem q87_34 : (List.range' 66530 1388).all (C18.nodeOK G18) = true :=
  all_comb q87_33 p87_34 (by norm_num) (by norm_num)

theorem q87_35 : (List.range' 66530 1443).all (C18.nodeOK G18) = true :=
  all_comb q87_34 p87_35 (by norm_num) (by norm_num)

theorem q87_36 : (List.range' 66530 1488).all (C18.nodeOK G18) = true :=
  all_comb q87_35 p87_36 (by norm_num) (by norm_num)

theorem q87_37 : (List.range' 66530 1550).all (C18.nodeOK G18) = true :=
  all_comb q87_36 p87_37 (by norm_num) (by norm_num)

theorem q87_38 : (List.range' 66530 1601).all (C18.nodeOK G18) = true :=
  all_comb q87_37 p87_38 (by norm_num) (by norm_num)

theorem q87_39 : (List.range' 66530 1671).all (C18.nodeOK G18) = true :=
  all_comb q87_38 p87_39 (by norm_num) (by norm_num)

theorem q87_40 : (List.range' 66530 1721).all (C18.nodeOK G18) = true :=
  all_comb q87_39 p87_40 (by norm_num) (by norm_num)

theorem q87_41 : (List.range' 66530 1797).all (C18.nodeOK G18) = true :=
  all_comb q87_40 p87_41 (by norm_num) (by norm_num)

theorem q87_42 : (List.range' 66530 1866).all (C18.nodeOK G18) = true :=
  all_comb q87_41 p87_42 (by norm_num) (by norm_num)

theorem q87_43 : (List.range' 66530 1907).all (C18.nodeOK G18) = true :=
  all_comb q87_42 p87_43 (by norm_num) (by norm_num)

theorem q87_44 : (List.range' 66530 1989).all (C18.nodeOK G18) = true :=
  all_comb q87_43 p87_44 (by norm_num) (by norm_num)

theorem q87_45 : (List.range' 66530 2046).all (C18.nodeOK G18) = true :=
  all_comb q87_44 p87_45 (by norm_num) (by norm_num)

theorem q87_46 : (List.range' 66530 2102).all (C18.nodeOK G18) = true :=
  all_comb q87_45 p87_46 (by norm_num) (by norm_num)

theorem q87_47 : (List.range' 66530 2125).all (C18.nodeOK G18) = true :=
  all_comb q87_46 p87_47 (by norm_num) (by norm_num)

theorem ok87 : (List.range' 66530 2125).all (C18.nodeOK G18) = true :=
  q87_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
