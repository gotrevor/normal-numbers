/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 131180..132920. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p115_0 : (List.range' 131180 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_1 : (List.range' 131215 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_2 : (List.range' 131241 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_3 : (List.range' 131267 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_4 : (List.range' 131299 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_5 : (List.range' 131329 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_6 : (List.range' 131363 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_7 : (List.range' 131415 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_8 : (List.range' 131458 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_9 : (List.range' 131478 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_10 : (List.range' 131500 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_11 : (List.range' 131527 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_12 : (List.range' 131555 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_13 : (List.range' 131598 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_14 : (List.range' 131635 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_15 : (List.range' 131670 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_16 : (List.range' 131700 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_17 : (List.range' 131736 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_18 : (List.range' 131768 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_19 : (List.range' 131791 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_20 : (List.range' 131844 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_21 : (List.range' 131884 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_22 : (List.range' 131922 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_23 : (List.range' 131948 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_24 : (List.range' 131989 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_25 : (List.range' 132021 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_26 : (List.range' 132060 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_27 : (List.range' 132096 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_28 : (List.range' 132133 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_29 : (List.range' 132174 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_30 : (List.range' 132212 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_31 : (List.range' 132234 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_32 : (List.range' 132261 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_33 : (List.range' 132306 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_34 : (List.range' 132349 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_35 : (List.range' 132368 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_36 : (List.range' 132389 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_37 : (List.range' 132410 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_38 : (List.range' 132452 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_39 : (List.range' 132517 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_40 : (List.range' 132560 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_41 : (List.range' 132610 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_42 : (List.range' 132670 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_43 : (List.range' 132708 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_44 : (List.range' 132755 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_45 : (List.range' 132797 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_46 : (List.range' 132843 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p115_47 : (List.range' 132886 35).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q115_0 : (List.range' 131180 35).all (C18.nodeOK G18) = true :=
  p115_0

theorem q115_1 : (List.range' 131180 61).all (C18.nodeOK G18) = true :=
  all_comb q115_0 p115_1 (by norm_num) (by norm_num)

theorem q115_2 : (List.range' 131180 87).all (C18.nodeOK G18) = true :=
  all_comb q115_1 p115_2 (by norm_num) (by norm_num)

theorem q115_3 : (List.range' 131180 119).all (C18.nodeOK G18) = true :=
  all_comb q115_2 p115_3 (by norm_num) (by norm_num)

theorem q115_4 : (List.range' 131180 149).all (C18.nodeOK G18) = true :=
  all_comb q115_3 p115_4 (by norm_num) (by norm_num)

theorem q115_5 : (List.range' 131180 183).all (C18.nodeOK G18) = true :=
  all_comb q115_4 p115_5 (by norm_num) (by norm_num)

theorem q115_6 : (List.range' 131180 235).all (C18.nodeOK G18) = true :=
  all_comb q115_5 p115_6 (by norm_num) (by norm_num)

theorem q115_7 : (List.range' 131180 278).all (C18.nodeOK G18) = true :=
  all_comb q115_6 p115_7 (by norm_num) (by norm_num)

theorem q115_8 : (List.range' 131180 298).all (C18.nodeOK G18) = true :=
  all_comb q115_7 p115_8 (by norm_num) (by norm_num)

theorem q115_9 : (List.range' 131180 320).all (C18.nodeOK G18) = true :=
  all_comb q115_8 p115_9 (by norm_num) (by norm_num)

theorem q115_10 : (List.range' 131180 347).all (C18.nodeOK G18) = true :=
  all_comb q115_9 p115_10 (by norm_num) (by norm_num)

theorem q115_11 : (List.range' 131180 375).all (C18.nodeOK G18) = true :=
  all_comb q115_10 p115_11 (by norm_num) (by norm_num)

theorem q115_12 : (List.range' 131180 418).all (C18.nodeOK G18) = true :=
  all_comb q115_11 p115_12 (by norm_num) (by norm_num)

theorem q115_13 : (List.range' 131180 455).all (C18.nodeOK G18) = true :=
  all_comb q115_12 p115_13 (by norm_num) (by norm_num)

theorem q115_14 : (List.range' 131180 490).all (C18.nodeOK G18) = true :=
  all_comb q115_13 p115_14 (by norm_num) (by norm_num)

theorem q115_15 : (List.range' 131180 520).all (C18.nodeOK G18) = true :=
  all_comb q115_14 p115_15 (by norm_num) (by norm_num)

theorem q115_16 : (List.range' 131180 556).all (C18.nodeOK G18) = true :=
  all_comb q115_15 p115_16 (by norm_num) (by norm_num)

theorem q115_17 : (List.range' 131180 588).all (C18.nodeOK G18) = true :=
  all_comb q115_16 p115_17 (by norm_num) (by norm_num)

theorem q115_18 : (List.range' 131180 611).all (C18.nodeOK G18) = true :=
  all_comb q115_17 p115_18 (by norm_num) (by norm_num)

theorem q115_19 : (List.range' 131180 664).all (C18.nodeOK G18) = true :=
  all_comb q115_18 p115_19 (by norm_num) (by norm_num)

theorem q115_20 : (List.range' 131180 704).all (C18.nodeOK G18) = true :=
  all_comb q115_19 p115_20 (by norm_num) (by norm_num)

theorem q115_21 : (List.range' 131180 742).all (C18.nodeOK G18) = true :=
  all_comb q115_20 p115_21 (by norm_num) (by norm_num)

theorem q115_22 : (List.range' 131180 768).all (C18.nodeOK G18) = true :=
  all_comb q115_21 p115_22 (by norm_num) (by norm_num)

theorem q115_23 : (List.range' 131180 809).all (C18.nodeOK G18) = true :=
  all_comb q115_22 p115_23 (by norm_num) (by norm_num)

theorem q115_24 : (List.range' 131180 841).all (C18.nodeOK G18) = true :=
  all_comb q115_23 p115_24 (by norm_num) (by norm_num)

theorem q115_25 : (List.range' 131180 880).all (C18.nodeOK G18) = true :=
  all_comb q115_24 p115_25 (by norm_num) (by norm_num)

theorem q115_26 : (List.range' 131180 916).all (C18.nodeOK G18) = true :=
  all_comb q115_25 p115_26 (by norm_num) (by norm_num)

theorem q115_27 : (List.range' 131180 953).all (C18.nodeOK G18) = true :=
  all_comb q115_26 p115_27 (by norm_num) (by norm_num)

theorem q115_28 : (List.range' 131180 994).all (C18.nodeOK G18) = true :=
  all_comb q115_27 p115_28 (by norm_num) (by norm_num)

theorem q115_29 : (List.range' 131180 1032).all (C18.nodeOK G18) = true :=
  all_comb q115_28 p115_29 (by norm_num) (by norm_num)

theorem q115_30 : (List.range' 131180 1054).all (C18.nodeOK G18) = true :=
  all_comb q115_29 p115_30 (by norm_num) (by norm_num)

theorem q115_31 : (List.range' 131180 1081).all (C18.nodeOK G18) = true :=
  all_comb q115_30 p115_31 (by norm_num) (by norm_num)

theorem q115_32 : (List.range' 131180 1126).all (C18.nodeOK G18) = true :=
  all_comb q115_31 p115_32 (by norm_num) (by norm_num)

theorem q115_33 : (List.range' 131180 1169).all (C18.nodeOK G18) = true :=
  all_comb q115_32 p115_33 (by norm_num) (by norm_num)

theorem q115_34 : (List.range' 131180 1188).all (C18.nodeOK G18) = true :=
  all_comb q115_33 p115_34 (by norm_num) (by norm_num)

theorem q115_35 : (List.range' 131180 1209).all (C18.nodeOK G18) = true :=
  all_comb q115_34 p115_35 (by norm_num) (by norm_num)

theorem q115_36 : (List.range' 131180 1230).all (C18.nodeOK G18) = true :=
  all_comb q115_35 p115_36 (by norm_num) (by norm_num)

theorem q115_37 : (List.range' 131180 1272).all (C18.nodeOK G18) = true :=
  all_comb q115_36 p115_37 (by norm_num) (by norm_num)

theorem q115_38 : (List.range' 131180 1337).all (C18.nodeOK G18) = true :=
  all_comb q115_37 p115_38 (by norm_num) (by norm_num)

theorem q115_39 : (List.range' 131180 1380).all (C18.nodeOK G18) = true :=
  all_comb q115_38 p115_39 (by norm_num) (by norm_num)

theorem q115_40 : (List.range' 131180 1430).all (C18.nodeOK G18) = true :=
  all_comb q115_39 p115_40 (by norm_num) (by norm_num)

theorem q115_41 : (List.range' 131180 1490).all (C18.nodeOK G18) = true :=
  all_comb q115_40 p115_41 (by norm_num) (by norm_num)

theorem q115_42 : (List.range' 131180 1528).all (C18.nodeOK G18) = true :=
  all_comb q115_41 p115_42 (by norm_num) (by norm_num)

theorem q115_43 : (List.range' 131180 1575).all (C18.nodeOK G18) = true :=
  all_comb q115_42 p115_43 (by norm_num) (by norm_num)

theorem q115_44 : (List.range' 131180 1617).all (C18.nodeOK G18) = true :=
  all_comb q115_43 p115_44 (by norm_num) (by norm_num)

theorem q115_45 : (List.range' 131180 1663).all (C18.nodeOK G18) = true :=
  all_comb q115_44 p115_45 (by norm_num) (by norm_num)

theorem q115_46 : (List.range' 131180 1706).all (C18.nodeOK G18) = true :=
  all_comb q115_45 p115_46 (by norm_num) (by norm_num)

theorem q115_47 : (List.range' 131180 1741).all (C18.nodeOK G18) = true :=
  all_comb q115_46 p115_47 (by norm_num) (by norm_num)

theorem ok115 : (List.range' 131180 1741).all (C18.nodeOK G18) = true :=
  q115_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
