/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 24861..27050. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p69_0 : (List.range' 24861 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_1 : (List.range' 24921 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_2 : (List.range' 24975 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_3 : (List.range' 25018 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_4 : (List.range' 25067 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_5 : (List.range' 25105 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_6 : (List.range' 25160 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_7 : (List.range' 25215 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_8 : (List.range' 25276 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_9 : (List.range' 25338 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_10 : (List.range' 25387 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_11 : (List.range' 25426 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_12 : (List.range' 25467 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_13 : (List.range' 25515 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_14 : (List.range' 25590 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_15 : (List.range' 25620 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_16 : (List.range' 25668 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_17 : (List.range' 25727 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_18 : (List.range' 25788 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_19 : (List.range' 25836 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_20 : (List.range' 25879 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_21 : (List.range' 25924 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_22 : (List.range' 25977 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_23 : (List.range' 26014 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_24 : (List.range' 26065 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_25 : (List.range' 26121 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_26 : (List.range' 26178 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_27 : (List.range' 26230 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_28 : (List.range' 26278 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_29 : (List.range' 26319 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_30 : (List.range' 26342 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_31 : (List.range' 26377 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_32 : (List.range' 26416 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_33 : (List.range' 26455 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_34 : (List.range' 26478 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_35 : (List.range' 26523 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_36 : (List.range' 26574 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_37 : (List.range' 26609 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_38 : (List.range' 26647 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_39 : (List.range' 26700 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_40 : (List.range' 26780 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_41 : (List.range' 26837 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_42 : (List.range' 26888 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_43 : (List.range' 26902 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_44 : (List.range' 26953 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_45 : (List.range' 26980 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_46 : (List.range' 27006 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p69_47 : (List.range' 27035 16).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q69_0 : (List.range' 24861 60).all (C18.nodeOK G18) = true :=
  p69_0

theorem q69_1 : (List.range' 24861 114).all (C18.nodeOK G18) = true :=
  all_comb q69_0 p69_1 (by norm_num) (by norm_num)

theorem q69_2 : (List.range' 24861 157).all (C18.nodeOK G18) = true :=
  all_comb q69_1 p69_2 (by norm_num) (by norm_num)

theorem q69_3 : (List.range' 24861 206).all (C18.nodeOK G18) = true :=
  all_comb q69_2 p69_3 (by norm_num) (by norm_num)

theorem q69_4 : (List.range' 24861 244).all (C18.nodeOK G18) = true :=
  all_comb q69_3 p69_4 (by norm_num) (by norm_num)

theorem q69_5 : (List.range' 24861 299).all (C18.nodeOK G18) = true :=
  all_comb q69_4 p69_5 (by norm_num) (by norm_num)

theorem q69_6 : (List.range' 24861 354).all (C18.nodeOK G18) = true :=
  all_comb q69_5 p69_6 (by norm_num) (by norm_num)

theorem q69_7 : (List.range' 24861 415).all (C18.nodeOK G18) = true :=
  all_comb q69_6 p69_7 (by norm_num) (by norm_num)

theorem q69_8 : (List.range' 24861 477).all (C18.nodeOK G18) = true :=
  all_comb q69_7 p69_8 (by norm_num) (by norm_num)

theorem q69_9 : (List.range' 24861 526).all (C18.nodeOK G18) = true :=
  all_comb q69_8 p69_9 (by norm_num) (by norm_num)

theorem q69_10 : (List.range' 24861 565).all (C18.nodeOK G18) = true :=
  all_comb q69_9 p69_10 (by norm_num) (by norm_num)

theorem q69_11 : (List.range' 24861 606).all (C18.nodeOK G18) = true :=
  all_comb q69_10 p69_11 (by norm_num) (by norm_num)

theorem q69_12 : (List.range' 24861 654).all (C18.nodeOK G18) = true :=
  all_comb q69_11 p69_12 (by norm_num) (by norm_num)

theorem q69_13 : (List.range' 24861 729).all (C18.nodeOK G18) = true :=
  all_comb q69_12 p69_13 (by norm_num) (by norm_num)

theorem q69_14 : (List.range' 24861 759).all (C18.nodeOK G18) = true :=
  all_comb q69_13 p69_14 (by norm_num) (by norm_num)

theorem q69_15 : (List.range' 24861 807).all (C18.nodeOK G18) = true :=
  all_comb q69_14 p69_15 (by norm_num) (by norm_num)

theorem q69_16 : (List.range' 24861 866).all (C18.nodeOK G18) = true :=
  all_comb q69_15 p69_16 (by norm_num) (by norm_num)

theorem q69_17 : (List.range' 24861 927).all (C18.nodeOK G18) = true :=
  all_comb q69_16 p69_17 (by norm_num) (by norm_num)

theorem q69_18 : (List.range' 24861 975).all (C18.nodeOK G18) = true :=
  all_comb q69_17 p69_18 (by norm_num) (by norm_num)

theorem q69_19 : (List.range' 24861 1018).all (C18.nodeOK G18) = true :=
  all_comb q69_18 p69_19 (by norm_num) (by norm_num)

theorem q69_20 : (List.range' 24861 1063).all (C18.nodeOK G18) = true :=
  all_comb q69_19 p69_20 (by norm_num) (by norm_num)

theorem q69_21 : (List.range' 24861 1116).all (C18.nodeOK G18) = true :=
  all_comb q69_20 p69_21 (by norm_num) (by norm_num)

theorem q69_22 : (List.range' 24861 1153).all (C18.nodeOK G18) = true :=
  all_comb q69_21 p69_22 (by norm_num) (by norm_num)

theorem q69_23 : (List.range' 24861 1204).all (C18.nodeOK G18) = true :=
  all_comb q69_22 p69_23 (by norm_num) (by norm_num)

theorem q69_24 : (List.range' 24861 1260).all (C18.nodeOK G18) = true :=
  all_comb q69_23 p69_24 (by norm_num) (by norm_num)

theorem q69_25 : (List.range' 24861 1317).all (C18.nodeOK G18) = true :=
  all_comb q69_24 p69_25 (by norm_num) (by norm_num)

theorem q69_26 : (List.range' 24861 1369).all (C18.nodeOK G18) = true :=
  all_comb q69_25 p69_26 (by norm_num) (by norm_num)

theorem q69_27 : (List.range' 24861 1417).all (C18.nodeOK G18) = true :=
  all_comb q69_26 p69_27 (by norm_num) (by norm_num)

theorem q69_28 : (List.range' 24861 1458).all (C18.nodeOK G18) = true :=
  all_comb q69_27 p69_28 (by norm_num) (by norm_num)

theorem q69_29 : (List.range' 24861 1481).all (C18.nodeOK G18) = true :=
  all_comb q69_28 p69_29 (by norm_num) (by norm_num)

theorem q69_30 : (List.range' 24861 1516).all (C18.nodeOK G18) = true :=
  all_comb q69_29 p69_30 (by norm_num) (by norm_num)

theorem q69_31 : (List.range' 24861 1555).all (C18.nodeOK G18) = true :=
  all_comb q69_30 p69_31 (by norm_num) (by norm_num)

theorem q69_32 : (List.range' 24861 1594).all (C18.nodeOK G18) = true :=
  all_comb q69_31 p69_32 (by norm_num) (by norm_num)

theorem q69_33 : (List.range' 24861 1617).all (C18.nodeOK G18) = true :=
  all_comb q69_32 p69_33 (by norm_num) (by norm_num)

theorem q69_34 : (List.range' 24861 1662).all (C18.nodeOK G18) = true :=
  all_comb q69_33 p69_34 (by norm_num) (by norm_num)

theorem q69_35 : (List.range' 24861 1713).all (C18.nodeOK G18) = true :=
  all_comb q69_34 p69_35 (by norm_num) (by norm_num)

theorem q69_36 : (List.range' 24861 1748).all (C18.nodeOK G18) = true :=
  all_comb q69_35 p69_36 (by norm_num) (by norm_num)

theorem q69_37 : (List.range' 24861 1786).all (C18.nodeOK G18) = true :=
  all_comb q69_36 p69_37 (by norm_num) (by norm_num)

theorem q69_38 : (List.range' 24861 1839).all (C18.nodeOK G18) = true :=
  all_comb q69_37 p69_38 (by norm_num) (by norm_num)

theorem q69_39 : (List.range' 24861 1919).all (C18.nodeOK G18) = true :=
  all_comb q69_38 p69_39 (by norm_num) (by norm_num)

theorem q69_40 : (List.range' 24861 1976).all (C18.nodeOK G18) = true :=
  all_comb q69_39 p69_40 (by norm_num) (by norm_num)

theorem q69_41 : (List.range' 24861 2027).all (C18.nodeOK G18) = true :=
  all_comb q69_40 p69_41 (by norm_num) (by norm_num)

theorem q69_42 : (List.range' 24861 2041).all (C18.nodeOK G18) = true :=
  all_comb q69_41 p69_42 (by norm_num) (by norm_num)

theorem q69_43 : (List.range' 24861 2092).all (C18.nodeOK G18) = true :=
  all_comb q69_42 p69_43 (by norm_num) (by norm_num)

theorem q69_44 : (List.range' 24861 2119).all (C18.nodeOK G18) = true :=
  all_comb q69_43 p69_44 (by norm_num) (by norm_num)

theorem q69_45 : (List.range' 24861 2145).all (C18.nodeOK G18) = true :=
  all_comb q69_44 p69_45 (by norm_num) (by norm_num)

theorem q69_46 : (List.range' 24861 2174).all (C18.nodeOK G18) = true :=
  all_comb q69_45 p69_46 (by norm_num) (by norm_num)

theorem q69_47 : (List.range' 24861 2190).all (C18.nodeOK G18) = true :=
  all_comb q69_46 p69_47 (by norm_num) (by norm_num)

theorem ok69 : (List.range' 24861 2190).all (C18.nodeOK G18) = true :=
  q69_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
