/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 75825..78569. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p91_0 : (List.range' 75825 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_1 : (List.range' 75878 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_2 : (List.range' 75936 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_3 : (List.range' 75993 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_4 : (List.range' 76075 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_5 : (List.range' 76143 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_6 : (List.range' 76215 86).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_7 : (List.range' 76301 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_8 : (List.range' 76336 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_9 : (List.range' 76376 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_10 : (List.range' 76428 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_11 : (List.range' 76469 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_12 : (List.range' 76522 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_13 : (List.range' 76571 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_14 : (List.range' 76618 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_15 : (List.range' 76659 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_16 : (List.range' 76718 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_17 : (List.range' 76766 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_18 : (List.range' 76824 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_19 : (List.range' 76876 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_20 : (List.range' 76931 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_21 : (List.range' 76976 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_22 : (List.range' 77047 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_23 : (List.range' 77095 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_24 : (List.range' 77148 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_25 : (List.range' 77197 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_26 : (List.range' 77256 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_27 : (List.range' 77312 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_28 : (List.range' 77377 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_29 : (List.range' 77437 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_30 : (List.range' 77488 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_31 : (List.range' 77522 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_32 : (List.range' 77579 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_33 : (List.range' 77648 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_34 : (List.range' 77694 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_35 : (List.range' 77761 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_36 : (List.range' 77819 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_37 : (List.range' 77889 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_38 : (List.range' 77953 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_39 : (List.range' 78021 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_40 : (List.range' 78091 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_41 : (List.range' 78160 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_42 : (List.range' 78223 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_43 : (List.range' 78287 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_44 : (List.range' 78331 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_45 : (List.range' 78384 78).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_46 : (List.range' 78462 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p91_47 : (List.range' 78510 60).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q91_0 : (List.range' 75825 53).all (C18.nodeOK G18) = true :=
  p91_0

theorem q91_1 : (List.range' 75825 111).all (C18.nodeOK G18) = true :=
  all_comb q91_0 p91_1 (by norm_num) (by norm_num)

theorem q91_2 : (List.range' 75825 168).all (C18.nodeOK G18) = true :=
  all_comb q91_1 p91_2 (by norm_num) (by norm_num)

theorem q91_3 : (List.range' 75825 250).all (C18.nodeOK G18) = true :=
  all_comb q91_2 p91_3 (by norm_num) (by norm_num)

theorem q91_4 : (List.range' 75825 318).all (C18.nodeOK G18) = true :=
  all_comb q91_3 p91_4 (by norm_num) (by norm_num)

theorem q91_5 : (List.range' 75825 390).all (C18.nodeOK G18) = true :=
  all_comb q91_4 p91_5 (by norm_num) (by norm_num)

theorem q91_6 : (List.range' 75825 476).all (C18.nodeOK G18) = true :=
  all_comb q91_5 p91_6 (by norm_num) (by norm_num)

theorem q91_7 : (List.range' 75825 511).all (C18.nodeOK G18) = true :=
  all_comb q91_6 p91_7 (by norm_num) (by norm_num)

theorem q91_8 : (List.range' 75825 551).all (C18.nodeOK G18) = true :=
  all_comb q91_7 p91_8 (by norm_num) (by norm_num)

theorem q91_9 : (List.range' 75825 603).all (C18.nodeOK G18) = true :=
  all_comb q91_8 p91_9 (by norm_num) (by norm_num)

theorem q91_10 : (List.range' 75825 644).all (C18.nodeOK G18) = true :=
  all_comb q91_9 p91_10 (by norm_num) (by norm_num)

theorem q91_11 : (List.range' 75825 697).all (C18.nodeOK G18) = true :=
  all_comb q91_10 p91_11 (by norm_num) (by norm_num)

theorem q91_12 : (List.range' 75825 746).all (C18.nodeOK G18) = true :=
  all_comb q91_11 p91_12 (by norm_num) (by norm_num)

theorem q91_13 : (List.range' 75825 793).all (C18.nodeOK G18) = true :=
  all_comb q91_12 p91_13 (by norm_num) (by norm_num)

theorem q91_14 : (List.range' 75825 834).all (C18.nodeOK G18) = true :=
  all_comb q91_13 p91_14 (by norm_num) (by norm_num)

theorem q91_15 : (List.range' 75825 893).all (C18.nodeOK G18) = true :=
  all_comb q91_14 p91_15 (by norm_num) (by norm_num)

theorem q91_16 : (List.range' 75825 941).all (C18.nodeOK G18) = true :=
  all_comb q91_15 p91_16 (by norm_num) (by norm_num)

theorem q91_17 : (List.range' 75825 999).all (C18.nodeOK G18) = true :=
  all_comb q91_16 p91_17 (by norm_num) (by norm_num)

theorem q91_18 : (List.range' 75825 1051).all (C18.nodeOK G18) = true :=
  all_comb q91_17 p91_18 (by norm_num) (by norm_num)

theorem q91_19 : (List.range' 75825 1106).all (C18.nodeOK G18) = true :=
  all_comb q91_18 p91_19 (by norm_num) (by norm_num)

theorem q91_20 : (List.range' 75825 1151).all (C18.nodeOK G18) = true :=
  all_comb q91_19 p91_20 (by norm_num) (by norm_num)

theorem q91_21 : (List.range' 75825 1222).all (C18.nodeOK G18) = true :=
  all_comb q91_20 p91_21 (by norm_num) (by norm_num)

theorem q91_22 : (List.range' 75825 1270).all (C18.nodeOK G18) = true :=
  all_comb q91_21 p91_22 (by norm_num) (by norm_num)

theorem q91_23 : (List.range' 75825 1323).all (C18.nodeOK G18) = true :=
  all_comb q91_22 p91_23 (by norm_num) (by norm_num)

theorem q91_24 : (List.range' 75825 1372).all (C18.nodeOK G18) = true :=
  all_comb q91_23 p91_24 (by norm_num) (by norm_num)

theorem q91_25 : (List.range' 75825 1431).all (C18.nodeOK G18) = true :=
  all_comb q91_24 p91_25 (by norm_num) (by norm_num)

theorem q91_26 : (List.range' 75825 1487).all (C18.nodeOK G18) = true :=
  all_comb q91_25 p91_26 (by norm_num) (by norm_num)

theorem q91_27 : (List.range' 75825 1552).all (C18.nodeOK G18) = true :=
  all_comb q91_26 p91_27 (by norm_num) (by norm_num)

theorem q91_28 : (List.range' 75825 1612).all (C18.nodeOK G18) = true :=
  all_comb q91_27 p91_28 (by norm_num) (by norm_num)

theorem q91_29 : (List.range' 75825 1663).all (C18.nodeOK G18) = true :=
  all_comb q91_28 p91_29 (by norm_num) (by norm_num)

theorem q91_30 : (List.range' 75825 1697).all (C18.nodeOK G18) = true :=
  all_comb q91_29 p91_30 (by norm_num) (by norm_num)

theorem q91_31 : (List.range' 75825 1754).all (C18.nodeOK G18) = true :=
  all_comb q91_30 p91_31 (by norm_num) (by norm_num)

theorem q91_32 : (List.range' 75825 1823).all (C18.nodeOK G18) = true :=
  all_comb q91_31 p91_32 (by norm_num) (by norm_num)

theorem q91_33 : (List.range' 75825 1869).all (C18.nodeOK G18) = true :=
  all_comb q91_32 p91_33 (by norm_num) (by norm_num)

theorem q91_34 : (List.range' 75825 1936).all (C18.nodeOK G18) = true :=
  all_comb q91_33 p91_34 (by norm_num) (by norm_num)

theorem q91_35 : (List.range' 75825 1994).all (C18.nodeOK G18) = true :=
  all_comb q91_34 p91_35 (by norm_num) (by norm_num)

theorem q91_36 : (List.range' 75825 2064).all (C18.nodeOK G18) = true :=
  all_comb q91_35 p91_36 (by norm_num) (by norm_num)

theorem q91_37 : (List.range' 75825 2128).all (C18.nodeOK G18) = true :=
  all_comb q91_36 p91_37 (by norm_num) (by norm_num)

theorem q91_38 : (List.range' 75825 2196).all (C18.nodeOK G18) = true :=
  all_comb q91_37 p91_38 (by norm_num) (by norm_num)

theorem q91_39 : (List.range' 75825 2266).all (C18.nodeOK G18) = true :=
  all_comb q91_38 p91_39 (by norm_num) (by norm_num)

theorem q91_40 : (List.range' 75825 2335).all (C18.nodeOK G18) = true :=
  all_comb q91_39 p91_40 (by norm_num) (by norm_num)

theorem q91_41 : (List.range' 75825 2398).all (C18.nodeOK G18) = true :=
  all_comb q91_40 p91_41 (by norm_num) (by norm_num)

theorem q91_42 : (List.range' 75825 2462).all (C18.nodeOK G18) = true :=
  all_comb q91_41 p91_42 (by norm_num) (by norm_num)

theorem q91_43 : (List.range' 75825 2506).all (C18.nodeOK G18) = true :=
  all_comb q91_42 p91_43 (by norm_num) (by norm_num)

theorem q91_44 : (List.range' 75825 2559).all (C18.nodeOK G18) = true :=
  all_comb q91_43 p91_44 (by norm_num) (by norm_num)

theorem q91_45 : (List.range' 75825 2637).all (C18.nodeOK G18) = true :=
  all_comb q91_44 p91_45 (by norm_num) (by norm_num)

theorem q91_46 : (List.range' 75825 2685).all (C18.nodeOK G18) = true :=
  all_comb q91_45 p91_46 (by norm_num) (by norm_num)

theorem q91_47 : (List.range' 75825 2745).all (C18.nodeOK G18) = true :=
  all_comb q91_46 p91_47 (by norm_num) (by norm_num)

theorem ok91 : (List.range' 75825 2745).all (C18.nodeOK G18) = true :=
  q91_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
