/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 80532..82772. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p93_0 : (List.range' 80532 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_1 : (List.range' 80553 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_2 : (List.range' 80579 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_3 : (List.range' 80614 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_4 : (List.range' 80660 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_5 : (List.range' 80710 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_6 : (List.range' 80759 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_7 : (List.range' 80819 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_8 : (List.range' 80878 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_9 : (List.range' 80925 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_10 : (List.range' 80977 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_11 : (List.range' 81018 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_12 : (List.range' 81067 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_13 : (List.range' 81137 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_14 : (List.range' 81171 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_15 : (List.range' 81227 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_16 : (List.range' 81276 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_17 : (List.range' 81315 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_18 : (List.range' 81338 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_19 : (List.range' 81367 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_20 : (List.range' 81400 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_21 : (List.range' 81435 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_22 : (List.range' 81492 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_23 : (List.range' 81539 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_24 : (List.range' 81574 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_25 : (List.range' 81637 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_26 : (List.range' 81683 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_27 : (List.range' 81739 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_28 : (List.range' 81795 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_29 : (List.range' 81840 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_30 : (List.range' 81903 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_31 : (List.range' 81966 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_32 : (List.range' 82025 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_33 : (List.range' 82083 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_34 : (List.range' 82130 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_35 : (List.range' 82193 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_36 : (List.range' 82222 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_37 : (List.range' 82259 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_38 : (List.range' 82311 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_39 : (List.range' 82378 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_40 : (List.range' 82418 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_41 : (List.range' 82473 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_42 : (List.range' 82534 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_43 : (List.range' 82584 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_44 : (List.range' 82628 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_45 : (List.range' 82658 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_46 : (List.range' 82683 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_47 : (List.range' 82720 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p93_48 : (List.range' 82770 3).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q93_0 : (List.range' 80532 21).all (C18.nodeOK G18) = true :=
  p93_0

theorem q93_1 : (List.range' 80532 47).all (C18.nodeOK G18) = true :=
  all_comb q93_0 p93_1 (by norm_num) (by norm_num)

theorem q93_2 : (List.range' 80532 82).all (C18.nodeOK G18) = true :=
  all_comb q93_1 p93_2 (by norm_num) (by norm_num)

theorem q93_3 : (List.range' 80532 128).all (C18.nodeOK G18) = true :=
  all_comb q93_2 p93_3 (by norm_num) (by norm_num)

theorem q93_4 : (List.range' 80532 178).all (C18.nodeOK G18) = true :=
  all_comb q93_3 p93_4 (by norm_num) (by norm_num)

theorem q93_5 : (List.range' 80532 227).all (C18.nodeOK G18) = true :=
  all_comb q93_4 p93_5 (by norm_num) (by norm_num)

theorem q93_6 : (List.range' 80532 287).all (C18.nodeOK G18) = true :=
  all_comb q93_5 p93_6 (by norm_num) (by norm_num)

theorem q93_7 : (List.range' 80532 346).all (C18.nodeOK G18) = true :=
  all_comb q93_6 p93_7 (by norm_num) (by norm_num)

theorem q93_8 : (List.range' 80532 393).all (C18.nodeOK G18) = true :=
  all_comb q93_7 p93_8 (by norm_num) (by norm_num)

theorem q93_9 : (List.range' 80532 445).all (C18.nodeOK G18) = true :=
  all_comb q93_8 p93_9 (by norm_num) (by norm_num)

theorem q93_10 : (List.range' 80532 486).all (C18.nodeOK G18) = true :=
  all_comb q93_9 p93_10 (by norm_num) (by norm_num)

theorem q93_11 : (List.range' 80532 535).all (C18.nodeOK G18) = true :=
  all_comb q93_10 p93_11 (by norm_num) (by norm_num)

theorem q93_12 : (List.range' 80532 605).all (C18.nodeOK G18) = true :=
  all_comb q93_11 p93_12 (by norm_num) (by norm_num)

theorem q93_13 : (List.range' 80532 639).all (C18.nodeOK G18) = true :=
  all_comb q93_12 p93_13 (by norm_num) (by norm_num)

theorem q93_14 : (List.range' 80532 695).all (C18.nodeOK G18) = true :=
  all_comb q93_13 p93_14 (by norm_num) (by norm_num)

theorem q93_15 : (List.range' 80532 744).all (C18.nodeOK G18) = true :=
  all_comb q93_14 p93_15 (by norm_num) (by norm_num)

theorem q93_16 : (List.range' 80532 783).all (C18.nodeOK G18) = true :=
  all_comb q93_15 p93_16 (by norm_num) (by norm_num)

theorem q93_17 : (List.range' 80532 806).all (C18.nodeOK G18) = true :=
  all_comb q93_16 p93_17 (by norm_num) (by norm_num)

theorem q93_18 : (List.range' 80532 835).all (C18.nodeOK G18) = true :=
  all_comb q93_17 p93_18 (by norm_num) (by norm_num)

theorem q93_19 : (List.range' 80532 868).all (C18.nodeOK G18) = true :=
  all_comb q93_18 p93_19 (by norm_num) (by norm_num)

theorem q93_20 : (List.range' 80532 903).all (C18.nodeOK G18) = true :=
  all_comb q93_19 p93_20 (by norm_num) (by norm_num)

theorem q93_21 : (List.range' 80532 960).all (C18.nodeOK G18) = true :=
  all_comb q93_20 p93_21 (by norm_num) (by norm_num)

theorem q93_22 : (List.range' 80532 1007).all (C18.nodeOK G18) = true :=
  all_comb q93_21 p93_22 (by norm_num) (by norm_num)

theorem q93_23 : (List.range' 80532 1042).all (C18.nodeOK G18) = true :=
  all_comb q93_22 p93_23 (by norm_num) (by norm_num)

theorem q93_24 : (List.range' 80532 1105).all (C18.nodeOK G18) = true :=
  all_comb q93_23 p93_24 (by norm_num) (by norm_num)

theorem q93_25 : (List.range' 80532 1151).all (C18.nodeOK G18) = true :=
  all_comb q93_24 p93_25 (by norm_num) (by norm_num)

theorem q93_26 : (List.range' 80532 1207).all (C18.nodeOK G18) = true :=
  all_comb q93_25 p93_26 (by norm_num) (by norm_num)

theorem q93_27 : (List.range' 80532 1263).all (C18.nodeOK G18) = true :=
  all_comb q93_26 p93_27 (by norm_num) (by norm_num)

theorem q93_28 : (List.range' 80532 1308).all (C18.nodeOK G18) = true :=
  all_comb q93_27 p93_28 (by norm_num) (by norm_num)

theorem q93_29 : (List.range' 80532 1371).all (C18.nodeOK G18) = true :=
  all_comb q93_28 p93_29 (by norm_num) (by norm_num)

theorem q93_30 : (List.range' 80532 1434).all (C18.nodeOK G18) = true :=
  all_comb q93_29 p93_30 (by norm_num) (by norm_num)

theorem q93_31 : (List.range' 80532 1493).all (C18.nodeOK G18) = true :=
  all_comb q93_30 p93_31 (by norm_num) (by norm_num)

theorem q93_32 : (List.range' 80532 1551).all (C18.nodeOK G18) = true :=
  all_comb q93_31 p93_32 (by norm_num) (by norm_num)

theorem q93_33 : (List.range' 80532 1598).all (C18.nodeOK G18) = true :=
  all_comb q93_32 p93_33 (by norm_num) (by norm_num)

theorem q93_34 : (List.range' 80532 1661).all (C18.nodeOK G18) = true :=
  all_comb q93_33 p93_34 (by norm_num) (by norm_num)

theorem q93_35 : (List.range' 80532 1690).all (C18.nodeOK G18) = true :=
  all_comb q93_34 p93_35 (by norm_num) (by norm_num)

theorem q93_36 : (List.range' 80532 1727).all (C18.nodeOK G18) = true :=
  all_comb q93_35 p93_36 (by norm_num) (by norm_num)

theorem q93_37 : (List.range' 80532 1779).all (C18.nodeOK G18) = true :=
  all_comb q93_36 p93_37 (by norm_num) (by norm_num)

theorem q93_38 : (List.range' 80532 1846).all (C18.nodeOK G18) = true :=
  all_comb q93_37 p93_38 (by norm_num) (by norm_num)

theorem q93_39 : (List.range' 80532 1886).all (C18.nodeOK G18) = true :=
  all_comb q93_38 p93_39 (by norm_num) (by norm_num)

theorem q93_40 : (List.range' 80532 1941).all (C18.nodeOK G18) = true :=
  all_comb q93_39 p93_40 (by norm_num) (by norm_num)

theorem q93_41 : (List.range' 80532 2002).all (C18.nodeOK G18) = true :=
  all_comb q93_40 p93_41 (by norm_num) (by norm_num)

theorem q93_42 : (List.range' 80532 2052).all (C18.nodeOK G18) = true :=
  all_comb q93_41 p93_42 (by norm_num) (by norm_num)

theorem q93_43 : (List.range' 80532 2096).all (C18.nodeOK G18) = true :=
  all_comb q93_42 p93_43 (by norm_num) (by norm_num)

theorem q93_44 : (List.range' 80532 2126).all (C18.nodeOK G18) = true :=
  all_comb q93_43 p93_44 (by norm_num) (by norm_num)

theorem q93_45 : (List.range' 80532 2151).all (C18.nodeOK G18) = true :=
  all_comb q93_44 p93_45 (by norm_num) (by norm_num)

theorem q93_46 : (List.range' 80532 2188).all (C18.nodeOK G18) = true :=
  all_comb q93_45 p93_46 (by norm_num) (by norm_num)

theorem q93_47 : (List.range' 80532 2238).all (C18.nodeOK G18) = true :=
  all_comb q93_46 p93_47 (by norm_num) (by norm_num)

theorem q93_48 : (List.range' 80532 2241).all (C18.nodeOK G18) = true :=
  all_comb q93_47 p93_48 (by norm_num) (by norm_num)

theorem ok93 : (List.range' 80532 2241).all (C18.nodeOK G18) = true :=
  q93_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
