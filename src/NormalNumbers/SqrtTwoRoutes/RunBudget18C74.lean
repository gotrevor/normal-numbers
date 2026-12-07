/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 36872..39514. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p74_0 : (List.range' 36872 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_1 : (List.range' 36939 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_2 : (List.range' 36993 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_3 : (List.range' 37031 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_4 : (List.range' 37111 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_5 : (List.range' 37175 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_6 : (List.range' 37249 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_7 : (List.range' 37305 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_8 : (List.range' 37360 17).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_9 : (List.range' 37377 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_10 : (List.range' 37423 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_11 : (List.range' 37481 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_12 : (List.range' 37541 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_13 : (List.range' 37575 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_14 : (List.range' 37635 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_15 : (List.range' 37690 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_16 : (List.range' 37746 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_17 : (List.range' 37803 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_18 : (List.range' 37835 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_19 : (List.range' 37863 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_20 : (List.range' 37924 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_21 : (List.range' 37960 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_22 : (List.range' 37998 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_23 : (List.range' 38043 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_24 : (List.range' 38123 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_25 : (List.range' 38177 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_26 : (List.range' 38248 81).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_27 : (List.range' 38329 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_28 : (List.range' 38391 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_29 : (List.range' 38466 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_30 : (List.range' 38528 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_31 : (List.range' 38589 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_32 : (List.range' 38644 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_33 : (List.range' 38700 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_34 : (List.range' 38764 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_35 : (List.range' 38823 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_36 : (List.range' 38892 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_37 : (List.range' 38935 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_38 : (List.range' 38995 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_39 : (List.range' 39063 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_40 : (List.range' 39100 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_41 : (List.range' 39140 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_42 : (List.range' 39215 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_43 : (List.range' 39250 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_44 : (List.range' 39293 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_45 : (List.range' 39346 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_46 : (List.range' 39390 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_47 : (List.range' 39436 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p74_48 : (List.range' 39489 26).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q74_0 : (List.range' 36872 67).all (C18.nodeOK G18) = true :=
  p74_0

theorem q74_1 : (List.range' 36872 121).all (C18.nodeOK G18) = true :=
  all_comb q74_0 p74_1 (by norm_num) (by norm_num)

theorem q74_2 : (List.range' 36872 159).all (C18.nodeOK G18) = true :=
  all_comb q74_1 p74_2 (by norm_num) (by norm_num)

theorem q74_3 : (List.range' 36872 239).all (C18.nodeOK G18) = true :=
  all_comb q74_2 p74_3 (by norm_num) (by norm_num)

theorem q74_4 : (List.range' 36872 303).all (C18.nodeOK G18) = true :=
  all_comb q74_3 p74_4 (by norm_num) (by norm_num)

theorem q74_5 : (List.range' 36872 377).all (C18.nodeOK G18) = true :=
  all_comb q74_4 p74_5 (by norm_num) (by norm_num)

theorem q74_6 : (List.range' 36872 433).all (C18.nodeOK G18) = true :=
  all_comb q74_5 p74_6 (by norm_num) (by norm_num)

theorem q74_7 : (List.range' 36872 488).all (C18.nodeOK G18) = true :=
  all_comb q74_6 p74_7 (by norm_num) (by norm_num)

theorem q74_8 : (List.range' 36872 505).all (C18.nodeOK G18) = true :=
  all_comb q74_7 p74_8 (by norm_num) (by norm_num)

theorem q74_9 : (List.range' 36872 551).all (C18.nodeOK G18) = true :=
  all_comb q74_8 p74_9 (by norm_num) (by norm_num)

theorem q74_10 : (List.range' 36872 609).all (C18.nodeOK G18) = true :=
  all_comb q74_9 p74_10 (by norm_num) (by norm_num)

theorem q74_11 : (List.range' 36872 669).all (C18.nodeOK G18) = true :=
  all_comb q74_10 p74_11 (by norm_num) (by norm_num)

theorem q74_12 : (List.range' 36872 703).all (C18.nodeOK G18) = true :=
  all_comb q74_11 p74_12 (by norm_num) (by norm_num)

theorem q74_13 : (List.range' 36872 763).all (C18.nodeOK G18) = true :=
  all_comb q74_12 p74_13 (by norm_num) (by norm_num)

theorem q74_14 : (List.range' 36872 818).all (C18.nodeOK G18) = true :=
  all_comb q74_13 p74_14 (by norm_num) (by norm_num)

theorem q74_15 : (List.range' 36872 874).all (C18.nodeOK G18) = true :=
  all_comb q74_14 p74_15 (by norm_num) (by norm_num)

theorem q74_16 : (List.range' 36872 931).all (C18.nodeOK G18) = true :=
  all_comb q74_15 p74_16 (by norm_num) (by norm_num)

theorem q74_17 : (List.range' 36872 963).all (C18.nodeOK G18) = true :=
  all_comb q74_16 p74_17 (by norm_num) (by norm_num)

theorem q74_18 : (List.range' 36872 991).all (C18.nodeOK G18) = true :=
  all_comb q74_17 p74_18 (by norm_num) (by norm_num)

theorem q74_19 : (List.range' 36872 1052).all (C18.nodeOK G18) = true :=
  all_comb q74_18 p74_19 (by norm_num) (by norm_num)

theorem q74_20 : (List.range' 36872 1088).all (C18.nodeOK G18) = true :=
  all_comb q74_19 p74_20 (by norm_num) (by norm_num)

theorem q74_21 : (List.range' 36872 1126).all (C18.nodeOK G18) = true :=
  all_comb q74_20 p74_21 (by norm_num) (by norm_num)

theorem q74_22 : (List.range' 36872 1171).all (C18.nodeOK G18) = true :=
  all_comb q74_21 p74_22 (by norm_num) (by norm_num)

theorem q74_23 : (List.range' 36872 1251).all (C18.nodeOK G18) = true :=
  all_comb q74_22 p74_23 (by norm_num) (by norm_num)

theorem q74_24 : (List.range' 36872 1305).all (C18.nodeOK G18) = true :=
  all_comb q74_23 p74_24 (by norm_num) (by norm_num)

theorem q74_25 : (List.range' 36872 1376).all (C18.nodeOK G18) = true :=
  all_comb q74_24 p74_25 (by norm_num) (by norm_num)

theorem q74_26 : (List.range' 36872 1457).all (C18.nodeOK G18) = true :=
  all_comb q74_25 p74_26 (by norm_num) (by norm_num)

theorem q74_27 : (List.range' 36872 1519).all (C18.nodeOK G18) = true :=
  all_comb q74_26 p74_27 (by norm_num) (by norm_num)

theorem q74_28 : (List.range' 36872 1594).all (C18.nodeOK G18) = true :=
  all_comb q74_27 p74_28 (by norm_num) (by norm_num)

theorem q74_29 : (List.range' 36872 1656).all (C18.nodeOK G18) = true :=
  all_comb q74_28 p74_29 (by norm_num) (by norm_num)

theorem q74_30 : (List.range' 36872 1717).all (C18.nodeOK G18) = true :=
  all_comb q74_29 p74_30 (by norm_num) (by norm_num)

theorem q74_31 : (List.range' 36872 1772).all (C18.nodeOK G18) = true :=
  all_comb q74_30 p74_31 (by norm_num) (by norm_num)

theorem q74_32 : (List.range' 36872 1828).all (C18.nodeOK G18) = true :=
  all_comb q74_31 p74_32 (by norm_num) (by norm_num)

theorem q74_33 : (List.range' 36872 1892).all (C18.nodeOK G18) = true :=
  all_comb q74_32 p74_33 (by norm_num) (by norm_num)

theorem q74_34 : (List.range' 36872 1951).all (C18.nodeOK G18) = true :=
  all_comb q74_33 p74_34 (by norm_num) (by norm_num)

theorem q74_35 : (List.range' 36872 2020).all (C18.nodeOK G18) = true :=
  all_comb q74_34 p74_35 (by norm_num) (by norm_num)

theorem q74_36 : (List.range' 36872 2063).all (C18.nodeOK G18) = true :=
  all_comb q74_35 p74_36 (by norm_num) (by norm_num)

theorem q74_37 : (List.range' 36872 2123).all (C18.nodeOK G18) = true :=
  all_comb q74_36 p74_37 (by norm_num) (by norm_num)

theorem q74_38 : (List.range' 36872 2191).all (C18.nodeOK G18) = true :=
  all_comb q74_37 p74_38 (by norm_num) (by norm_num)

theorem q74_39 : (List.range' 36872 2228).all (C18.nodeOK G18) = true :=
  all_comb q74_38 p74_39 (by norm_num) (by norm_num)

theorem q74_40 : (List.range' 36872 2268).all (C18.nodeOK G18) = true :=
  all_comb q74_39 p74_40 (by norm_num) (by norm_num)

theorem q74_41 : (List.range' 36872 2343).all (C18.nodeOK G18) = true :=
  all_comb q74_40 p74_41 (by norm_num) (by norm_num)

theorem q74_42 : (List.range' 36872 2378).all (C18.nodeOK G18) = true :=
  all_comb q74_41 p74_42 (by norm_num) (by norm_num)

theorem q74_43 : (List.range' 36872 2421).all (C18.nodeOK G18) = true :=
  all_comb q74_42 p74_43 (by norm_num) (by norm_num)

theorem q74_44 : (List.range' 36872 2474).all (C18.nodeOK G18) = true :=
  all_comb q74_43 p74_44 (by norm_num) (by norm_num)

theorem q74_45 : (List.range' 36872 2518).all (C18.nodeOK G18) = true :=
  all_comb q74_44 p74_45 (by norm_num) (by norm_num)

theorem q74_46 : (List.range' 36872 2564).all (C18.nodeOK G18) = true :=
  all_comb q74_45 p74_46 (by norm_num) (by norm_num)

theorem q74_47 : (List.range' 36872 2617).all (C18.nodeOK G18) = true :=
  all_comb q74_46 p74_47 (by norm_num) (by norm_num)

theorem q74_48 : (List.range' 36872 2643).all (C18.nodeOK G18) = true :=
  all_comb q74_47 p74_48 (by norm_num) (by norm_num)

theorem ok74 : (List.range' 36872 2643).all (C18.nodeOK G18) = true :=
  q74_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
