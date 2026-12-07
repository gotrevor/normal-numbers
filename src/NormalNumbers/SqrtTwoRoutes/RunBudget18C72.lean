/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 31653..34156. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p72_0 : (List.range' 31653 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_1 : (List.range' 31677 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_2 : (List.range' 31740 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_3 : (List.range' 31786 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_4 : (List.range' 31824 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_5 : (List.range' 31880 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_6 : (List.range' 31957 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_7 : (List.range' 32009 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_8 : (List.range' 32079 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_9 : (List.range' 32141 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_10 : (List.range' 32186 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_11 : (List.range' 32229 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_12 : (List.range' 32287 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_13 : (List.range' 32327 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_14 : (List.range' 32377 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_15 : (List.range' 32416 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_16 : (List.range' 32454 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_17 : (List.range' 32491 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_18 : (List.range' 32524 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_19 : (List.range' 32557 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_20 : (List.range' 32609 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_21 : (List.range' 32640 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_22 : (List.range' 32654 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_23 : (List.range' 32695 87).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_24 : (List.range' 32782 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_25 : (List.range' 32835 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_26 : (List.range' 32893 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_27 : (List.range' 32967 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_28 : (List.range' 33023 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_29 : (List.range' 33080 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_30 : (List.range' 33140 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_31 : (List.range' 33207 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_32 : (List.range' 33282 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_33 : (List.range' 33345 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_34 : (List.range' 33409 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_35 : (List.range' 33476 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_36 : (List.range' 33530 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_37 : (List.range' 33577 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_38 : (List.range' 33640 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_39 : (List.range' 33696 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_40 : (List.range' 33755 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_41 : (List.range' 33804 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_42 : (List.range' 33856 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_43 : (List.range' 33912 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_44 : (List.range' 33962 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_45 : (List.range' 33994 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_46 : (List.range' 34050 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_47 : (List.range' 34089 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p72_48 : (List.range' 34142 15).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q72_0 : (List.range' 31653 24).all (C18.nodeOK G18) = true :=
  p72_0

theorem q72_1 : (List.range' 31653 87).all (C18.nodeOK G18) = true :=
  all_comb q72_0 p72_1 (by norm_num) (by norm_num)

theorem q72_2 : (List.range' 31653 133).all (C18.nodeOK G18) = true :=
  all_comb q72_1 p72_2 (by norm_num) (by norm_num)

theorem q72_3 : (List.range' 31653 171).all (C18.nodeOK G18) = true :=
  all_comb q72_2 p72_3 (by norm_num) (by norm_num)

theorem q72_4 : (List.range' 31653 227).all (C18.nodeOK G18) = true :=
  all_comb q72_3 p72_4 (by norm_num) (by norm_num)

theorem q72_5 : (List.range' 31653 304).all (C18.nodeOK G18) = true :=
  all_comb q72_4 p72_5 (by norm_num) (by norm_num)

theorem q72_6 : (List.range' 31653 356).all (C18.nodeOK G18) = true :=
  all_comb q72_5 p72_6 (by norm_num) (by norm_num)

theorem q72_7 : (List.range' 31653 426).all (C18.nodeOK G18) = true :=
  all_comb q72_6 p72_7 (by norm_num) (by norm_num)

theorem q72_8 : (List.range' 31653 488).all (C18.nodeOK G18) = true :=
  all_comb q72_7 p72_8 (by norm_num) (by norm_num)

theorem q72_9 : (List.range' 31653 533).all (C18.nodeOK G18) = true :=
  all_comb q72_8 p72_9 (by norm_num) (by norm_num)

theorem q72_10 : (List.range' 31653 576).all (C18.nodeOK G18) = true :=
  all_comb q72_9 p72_10 (by norm_num) (by norm_num)

theorem q72_11 : (List.range' 31653 634).all (C18.nodeOK G18) = true :=
  all_comb q72_10 p72_11 (by norm_num) (by norm_num)

theorem q72_12 : (List.range' 31653 674).all (C18.nodeOK G18) = true :=
  all_comb q72_11 p72_12 (by norm_num) (by norm_num)

theorem q72_13 : (List.range' 31653 724).all (C18.nodeOK G18) = true :=
  all_comb q72_12 p72_13 (by norm_num) (by norm_num)

theorem q72_14 : (List.range' 31653 763).all (C18.nodeOK G18) = true :=
  all_comb q72_13 p72_14 (by norm_num) (by norm_num)

theorem q72_15 : (List.range' 31653 801).all (C18.nodeOK G18) = true :=
  all_comb q72_14 p72_15 (by norm_num) (by norm_num)

theorem q72_16 : (List.range' 31653 838).all (C18.nodeOK G18) = true :=
  all_comb q72_15 p72_16 (by norm_num) (by norm_num)

theorem q72_17 : (List.range' 31653 871).all (C18.nodeOK G18) = true :=
  all_comb q72_16 p72_17 (by norm_num) (by norm_num)

theorem q72_18 : (List.range' 31653 904).all (C18.nodeOK G18) = true :=
  all_comb q72_17 p72_18 (by norm_num) (by norm_num)

theorem q72_19 : (List.range' 31653 956).all (C18.nodeOK G18) = true :=
  all_comb q72_18 p72_19 (by norm_num) (by norm_num)

theorem q72_20 : (List.range' 31653 987).all (C18.nodeOK G18) = true :=
  all_comb q72_19 p72_20 (by norm_num) (by norm_num)

theorem q72_21 : (List.range' 31653 1001).all (C18.nodeOK G18) = true :=
  all_comb q72_20 p72_21 (by norm_num) (by norm_num)

theorem q72_22 : (List.range' 31653 1042).all (C18.nodeOK G18) = true :=
  all_comb q72_21 p72_22 (by norm_num) (by norm_num)

theorem q72_23 : (List.range' 31653 1129).all (C18.nodeOK G18) = true :=
  all_comb q72_22 p72_23 (by norm_num) (by norm_num)

theorem q72_24 : (List.range' 31653 1182).all (C18.nodeOK G18) = true :=
  all_comb q72_23 p72_24 (by norm_num) (by norm_num)

theorem q72_25 : (List.range' 31653 1240).all (C18.nodeOK G18) = true :=
  all_comb q72_24 p72_25 (by norm_num) (by norm_num)

theorem q72_26 : (List.range' 31653 1314).all (C18.nodeOK G18) = true :=
  all_comb q72_25 p72_26 (by norm_num) (by norm_num)

theorem q72_27 : (List.range' 31653 1370).all (C18.nodeOK G18) = true :=
  all_comb q72_26 p72_27 (by norm_num) (by norm_num)

theorem q72_28 : (List.range' 31653 1427).all (C18.nodeOK G18) = true :=
  all_comb q72_27 p72_28 (by norm_num) (by norm_num)

theorem q72_29 : (List.range' 31653 1487).all (C18.nodeOK G18) = true :=
  all_comb q72_28 p72_29 (by norm_num) (by norm_num)

theorem q72_30 : (List.range' 31653 1554).all (C18.nodeOK G18) = true :=
  all_comb q72_29 p72_30 (by norm_num) (by norm_num)

theorem q72_31 : (List.range' 31653 1629).all (C18.nodeOK G18) = true :=
  all_comb q72_30 p72_31 (by norm_num) (by norm_num)

theorem q72_32 : (List.range' 31653 1692).all (C18.nodeOK G18) = true :=
  all_comb q72_31 p72_32 (by norm_num) (by norm_num)

theorem q72_33 : (List.range' 31653 1756).all (C18.nodeOK G18) = true :=
  all_comb q72_32 p72_33 (by norm_num) (by norm_num)

theorem q72_34 : (List.range' 31653 1823).all (C18.nodeOK G18) = true :=
  all_comb q72_33 p72_34 (by norm_num) (by norm_num)

theorem q72_35 : (List.range' 31653 1877).all (C18.nodeOK G18) = true :=
  all_comb q72_34 p72_35 (by norm_num) (by norm_num)

theorem q72_36 : (List.range' 31653 1924).all (C18.nodeOK G18) = true :=
  all_comb q72_35 p72_36 (by norm_num) (by norm_num)

theorem q72_37 : (List.range' 31653 1987).all (C18.nodeOK G18) = true :=
  all_comb q72_36 p72_37 (by norm_num) (by norm_num)

theorem q72_38 : (List.range' 31653 2043).all (C18.nodeOK G18) = true :=
  all_comb q72_37 p72_38 (by norm_num) (by norm_num)

theorem q72_39 : (List.range' 31653 2102).all (C18.nodeOK G18) = true :=
  all_comb q72_38 p72_39 (by norm_num) (by norm_num)

theorem q72_40 : (List.range' 31653 2151).all (C18.nodeOK G18) = true :=
  all_comb q72_39 p72_40 (by norm_num) (by norm_num)

theorem q72_41 : (List.range' 31653 2203).all (C18.nodeOK G18) = true :=
  all_comb q72_40 p72_41 (by norm_num) (by norm_num)

theorem q72_42 : (List.range' 31653 2259).all (C18.nodeOK G18) = true :=
  all_comb q72_41 p72_42 (by norm_num) (by norm_num)

theorem q72_43 : (List.range' 31653 2309).all (C18.nodeOK G18) = true :=
  all_comb q72_42 p72_43 (by norm_num) (by norm_num)

theorem q72_44 : (List.range' 31653 2341).all (C18.nodeOK G18) = true :=
  all_comb q72_43 p72_44 (by norm_num) (by norm_num)

theorem q72_45 : (List.range' 31653 2397).all (C18.nodeOK G18) = true :=
  all_comb q72_44 p72_45 (by norm_num) (by norm_num)

theorem q72_46 : (List.range' 31653 2436).all (C18.nodeOK G18) = true :=
  all_comb q72_45 p72_46 (by norm_num) (by norm_num)

theorem q72_47 : (List.range' 31653 2489).all (C18.nodeOK G18) = true :=
  all_comb q72_46 p72_47 (by norm_num) (by norm_num)

theorem q72_48 : (List.range' 31653 2504).all (C18.nodeOK G18) = true :=
  all_comb q72_47 p72_48 (by norm_num) (by norm_num)

theorem ok72 : (List.range' 31653 2504).all (C18.nodeOK G18) = true :=
  q72_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
