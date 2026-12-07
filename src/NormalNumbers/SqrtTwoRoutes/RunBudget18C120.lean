/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 142311..144565. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p120_0 : (List.range' 142311 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_1 : (List.range' 142371 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_2 : (List.range' 142411 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_3 : (List.range' 142481 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_4 : (List.range' 142551 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_5 : (List.range' 142591 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_6 : (List.range' 142633 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_7 : (List.range' 142682 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_8 : (List.range' 142730 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_9 : (List.range' 142784 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_10 : (List.range' 142832 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_11 : (List.range' 142899 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_12 : (List.range' 142955 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_13 : (List.range' 143019 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_14 : (List.range' 143066 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_15 : (List.range' 143108 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_16 : (List.range' 143160 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_17 : (List.range' 143221 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_18 : (List.range' 143271 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_19 : (List.range' 143317 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_20 : (List.range' 143381 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_21 : (List.range' 143426 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_22 : (List.range' 143494 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_23 : (List.range' 143510 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_24 : (List.range' 143553 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_25 : (List.range' 143578 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_26 : (List.range' 143610 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_27 : (List.range' 143671 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_28 : (List.range' 143722 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_29 : (List.range' 143764 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_30 : (List.range' 143815 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_31 : (List.range' 143848 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_32 : (List.range' 143904 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_33 : (List.range' 143948 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_34 : (List.range' 144011 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_35 : (List.range' 144053 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_36 : (List.range' 144103 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_37 : (List.range' 144152 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_38 : (List.range' 144197 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_39 : (List.range' 144257 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_40 : (List.range' 144297 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_41 : (List.range' 144326 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_42 : (List.range' 144358 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_43 : (List.range' 144393 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_44 : (List.range' 144421 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_45 : (List.range' 144456 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_46 : (List.range' 144496 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p120_47 : (List.range' 144539 27).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q120_0 : (List.range' 142311 60).all (C18.nodeOK G18) = true :=
  p120_0

theorem q120_1 : (List.range' 142311 100).all (C18.nodeOK G18) = true :=
  all_comb q120_0 p120_1 (by norm_num) (by norm_num)

theorem q120_2 : (List.range' 142311 170).all (C18.nodeOK G18) = true :=
  all_comb q120_1 p120_2 (by norm_num) (by norm_num)

theorem q120_3 : (List.range' 142311 240).all (C18.nodeOK G18) = true :=
  all_comb q120_2 p120_3 (by norm_num) (by norm_num)

theorem q120_4 : (List.range' 142311 280).all (C18.nodeOK G18) = true :=
  all_comb q120_3 p120_4 (by norm_num) (by norm_num)

theorem q120_5 : (List.range' 142311 322).all (C18.nodeOK G18) = true :=
  all_comb q120_4 p120_5 (by norm_num) (by norm_num)

theorem q120_6 : (List.range' 142311 371).all (C18.nodeOK G18) = true :=
  all_comb q120_5 p120_6 (by norm_num) (by norm_num)

theorem q120_7 : (List.range' 142311 419).all (C18.nodeOK G18) = true :=
  all_comb q120_6 p120_7 (by norm_num) (by norm_num)

theorem q120_8 : (List.range' 142311 473).all (C18.nodeOK G18) = true :=
  all_comb q120_7 p120_8 (by norm_num) (by norm_num)

theorem q120_9 : (List.range' 142311 521).all (C18.nodeOK G18) = true :=
  all_comb q120_8 p120_9 (by norm_num) (by norm_num)

theorem q120_10 : (List.range' 142311 588).all (C18.nodeOK G18) = true :=
  all_comb q120_9 p120_10 (by norm_num) (by norm_num)

theorem q120_11 : (List.range' 142311 644).all (C18.nodeOK G18) = true :=
  all_comb q120_10 p120_11 (by norm_num) (by norm_num)

theorem q120_12 : (List.range' 142311 708).all (C18.nodeOK G18) = true :=
  all_comb q120_11 p120_12 (by norm_num) (by norm_num)

theorem q120_13 : (List.range' 142311 755).all (C18.nodeOK G18) = true :=
  all_comb q120_12 p120_13 (by norm_num) (by norm_num)

theorem q120_14 : (List.range' 142311 797).all (C18.nodeOK G18) = true :=
  all_comb q120_13 p120_14 (by norm_num) (by norm_num)

theorem q120_15 : (List.range' 142311 849).all (C18.nodeOK G18) = true :=
  all_comb q120_14 p120_15 (by norm_num) (by norm_num)

theorem q120_16 : (List.range' 142311 910).all (C18.nodeOK G18) = true :=
  all_comb q120_15 p120_16 (by norm_num) (by norm_num)

theorem q120_17 : (List.range' 142311 960).all (C18.nodeOK G18) = true :=
  all_comb q120_16 p120_17 (by norm_num) (by norm_num)

theorem q120_18 : (List.range' 142311 1006).all (C18.nodeOK G18) = true :=
  all_comb q120_17 p120_18 (by norm_num) (by norm_num)

theorem q120_19 : (List.range' 142311 1070).all (C18.nodeOK G18) = true :=
  all_comb q120_18 p120_19 (by norm_num) (by norm_num)

theorem q120_20 : (List.range' 142311 1115).all (C18.nodeOK G18) = true :=
  all_comb q120_19 p120_20 (by norm_num) (by norm_num)

theorem q120_21 : (List.range' 142311 1183).all (C18.nodeOK G18) = true :=
  all_comb q120_20 p120_21 (by norm_num) (by norm_num)

theorem q120_22 : (List.range' 142311 1199).all (C18.nodeOK G18) = true :=
  all_comb q120_21 p120_22 (by norm_num) (by norm_num)

theorem q120_23 : (List.range' 142311 1242).all (C18.nodeOK G18) = true :=
  all_comb q120_22 p120_23 (by norm_num) (by norm_num)

theorem q120_24 : (List.range' 142311 1267).all (C18.nodeOK G18) = true :=
  all_comb q120_23 p120_24 (by norm_num) (by norm_num)

theorem q120_25 : (List.range' 142311 1299).all (C18.nodeOK G18) = true :=
  all_comb q120_24 p120_25 (by norm_num) (by norm_num)

theorem q120_26 : (List.range' 142311 1360).all (C18.nodeOK G18) = true :=
  all_comb q120_25 p120_26 (by norm_num) (by norm_num)

theorem q120_27 : (List.range' 142311 1411).all (C18.nodeOK G18) = true :=
  all_comb q120_26 p120_27 (by norm_num) (by norm_num)

theorem q120_28 : (List.range' 142311 1453).all (C18.nodeOK G18) = true :=
  all_comb q120_27 p120_28 (by norm_num) (by norm_num)

theorem q120_29 : (List.range' 142311 1504).all (C18.nodeOK G18) = true :=
  all_comb q120_28 p120_29 (by norm_num) (by norm_num)

theorem q120_30 : (List.range' 142311 1537).all (C18.nodeOK G18) = true :=
  all_comb q120_29 p120_30 (by norm_num) (by norm_num)

theorem q120_31 : (List.range' 142311 1593).all (C18.nodeOK G18) = true :=
  all_comb q120_30 p120_31 (by norm_num) (by norm_num)

theorem q120_32 : (List.range' 142311 1637).all (C18.nodeOK G18) = true :=
  all_comb q120_31 p120_32 (by norm_num) (by norm_num)

theorem q120_33 : (List.range' 142311 1700).all (C18.nodeOK G18) = true :=
  all_comb q120_32 p120_33 (by norm_num) (by norm_num)

theorem q120_34 : (List.range' 142311 1742).all (C18.nodeOK G18) = true :=
  all_comb q120_33 p120_34 (by norm_num) (by norm_num)

theorem q120_35 : (List.range' 142311 1792).all (C18.nodeOK G18) = true :=
  all_comb q120_34 p120_35 (by norm_num) (by norm_num)

theorem q120_36 : (List.range' 142311 1841).all (C18.nodeOK G18) = true :=
  all_comb q120_35 p120_36 (by norm_num) (by norm_num)

theorem q120_37 : (List.range' 142311 1886).all (C18.nodeOK G18) = true :=
  all_comb q120_36 p120_37 (by norm_num) (by norm_num)

theorem q120_38 : (List.range' 142311 1946).all (C18.nodeOK G18) = true :=
  all_comb q120_37 p120_38 (by norm_num) (by norm_num)

theorem q120_39 : (List.range' 142311 1986).all (C18.nodeOK G18) = true :=
  all_comb q120_38 p120_39 (by norm_num) (by norm_num)

theorem q120_40 : (List.range' 142311 2015).all (C18.nodeOK G18) = true :=
  all_comb q120_39 p120_40 (by norm_num) (by norm_num)

theorem q120_41 : (List.range' 142311 2047).all (C18.nodeOK G18) = true :=
  all_comb q120_40 p120_41 (by norm_num) (by norm_num)

theorem q120_42 : (List.range' 142311 2082).all (C18.nodeOK G18) = true :=
  all_comb q120_41 p120_42 (by norm_num) (by norm_num)

theorem q120_43 : (List.range' 142311 2110).all (C18.nodeOK G18) = true :=
  all_comb q120_42 p120_43 (by norm_num) (by norm_num)

theorem q120_44 : (List.range' 142311 2145).all (C18.nodeOK G18) = true :=
  all_comb q120_43 p120_44 (by norm_num) (by norm_num)

theorem q120_45 : (List.range' 142311 2185).all (C18.nodeOK G18) = true :=
  all_comb q120_44 p120_45 (by norm_num) (by norm_num)

theorem q120_46 : (List.range' 142311 2228).all (C18.nodeOK G18) = true :=
  all_comb q120_45 p120_46 (by norm_num) (by norm_num)

theorem q120_47 : (List.range' 142311 2255).all (C18.nodeOK G18) = true :=
  all_comb q120_46 p120_47 (by norm_num) (by norm_num)

theorem ok120 : (List.range' 142311 2255).all (C18.nodeOK G18) = true :=
  q120_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
