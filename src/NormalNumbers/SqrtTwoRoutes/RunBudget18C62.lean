/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 9771..12078. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p62_0 : (List.range' 9771 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_1 : (List.range' 9829 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_2 : (List.range' 9885 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_3 : (List.range' 9930 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_4 : (List.range' 9988 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_5 : (List.range' 10049 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_6 : (List.range' 10092 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_7 : (List.range' 10150 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_8 : (List.range' 10175 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_9 : (List.range' 10219 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_10 : (List.range' 10254 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_11 : (List.range' 10275 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_12 : (List.range' 10316 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_13 : (List.range' 10342 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_14 : (List.range' 10391 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_15 : (List.range' 10446 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_16 : (List.range' 10494 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_17 : (List.range' 10542 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_18 : (List.range' 10580 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_19 : (List.range' 10635 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_20 : (List.range' 10698 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_21 : (List.range' 10744 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_22 : (List.range' 10785 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_23 : (List.range' 10834 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_24 : (List.range' 10876 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_25 : (List.range' 10934 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_26 : (List.range' 10978 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_27 : (List.range' 11014 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_28 : (List.range' 11048 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_29 : (List.range' 11076 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_30 : (List.range' 11104 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_31 : (List.range' 11171 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_32 : (List.range' 11218 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_33 : (List.range' 11287 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_34 : (List.range' 11327 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_35 : (List.range' 11381 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_36 : (List.range' 11430 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_37 : (List.range' 11478 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_38 : (List.range' 11538 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_39 : (List.range' 11602 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_40 : (List.range' 11648 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_41 : (List.range' 11730 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_42 : (List.range' 11775 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_43 : (List.range' 11826 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_44 : (List.range' 11879 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_45 : (List.range' 11923 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_46 : (List.range' 11977 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_47 : (List.range' 12039 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p62_48 : (List.range' 12074 5).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q62_0 : (List.range' 9771 58).all (C18.nodeOK G18) = true :=
  p62_0

theorem q62_1 : (List.range' 9771 114).all (C18.nodeOK G18) = true :=
  all_comb q62_0 p62_1 (by norm_num) (by norm_num)

theorem q62_2 : (List.range' 9771 159).all (C18.nodeOK G18) = true :=
  all_comb q62_1 p62_2 (by norm_num) (by norm_num)

theorem q62_3 : (List.range' 9771 217).all (C18.nodeOK G18) = true :=
  all_comb q62_2 p62_3 (by norm_num) (by norm_num)

theorem q62_4 : (List.range' 9771 278).all (C18.nodeOK G18) = true :=
  all_comb q62_3 p62_4 (by norm_num) (by norm_num)

theorem q62_5 : (List.range' 9771 321).all (C18.nodeOK G18) = true :=
  all_comb q62_4 p62_5 (by norm_num) (by norm_num)

theorem q62_6 : (List.range' 9771 379).all (C18.nodeOK G18) = true :=
  all_comb q62_5 p62_6 (by norm_num) (by norm_num)

theorem q62_7 : (List.range' 9771 404).all (C18.nodeOK G18) = true :=
  all_comb q62_6 p62_7 (by norm_num) (by norm_num)

theorem q62_8 : (List.range' 9771 448).all (C18.nodeOK G18) = true :=
  all_comb q62_7 p62_8 (by norm_num) (by norm_num)

theorem q62_9 : (List.range' 9771 483).all (C18.nodeOK G18) = true :=
  all_comb q62_8 p62_9 (by norm_num) (by norm_num)

theorem q62_10 : (List.range' 9771 504).all (C18.nodeOK G18) = true :=
  all_comb q62_9 p62_10 (by norm_num) (by norm_num)

theorem q62_11 : (List.range' 9771 545).all (C18.nodeOK G18) = true :=
  all_comb q62_10 p62_11 (by norm_num) (by norm_num)

theorem q62_12 : (List.range' 9771 571).all (C18.nodeOK G18) = true :=
  all_comb q62_11 p62_12 (by norm_num) (by norm_num)

theorem q62_13 : (List.range' 9771 620).all (C18.nodeOK G18) = true :=
  all_comb q62_12 p62_13 (by norm_num) (by norm_num)

theorem q62_14 : (List.range' 9771 675).all (C18.nodeOK G18) = true :=
  all_comb q62_13 p62_14 (by norm_num) (by norm_num)

theorem q62_15 : (List.range' 9771 723).all (C18.nodeOK G18) = true :=
  all_comb q62_14 p62_15 (by norm_num) (by norm_num)

theorem q62_16 : (List.range' 9771 771).all (C18.nodeOK G18) = true :=
  all_comb q62_15 p62_16 (by norm_num) (by norm_num)

theorem q62_17 : (List.range' 9771 809).all (C18.nodeOK G18) = true :=
  all_comb q62_16 p62_17 (by norm_num) (by norm_num)

theorem q62_18 : (List.range' 9771 864).all (C18.nodeOK G18) = true :=
  all_comb q62_17 p62_18 (by norm_num) (by norm_num)

theorem q62_19 : (List.range' 9771 927).all (C18.nodeOK G18) = true :=
  all_comb q62_18 p62_19 (by norm_num) (by norm_num)

theorem q62_20 : (List.range' 9771 973).all (C18.nodeOK G18) = true :=
  all_comb q62_19 p62_20 (by norm_num) (by norm_num)

theorem q62_21 : (List.range' 9771 1014).all (C18.nodeOK G18) = true :=
  all_comb q62_20 p62_21 (by norm_num) (by norm_num)

theorem q62_22 : (List.range' 9771 1063).all (C18.nodeOK G18) = true :=
  all_comb q62_21 p62_22 (by norm_num) (by norm_num)

theorem q62_23 : (List.range' 9771 1105).all (C18.nodeOK G18) = true :=
  all_comb q62_22 p62_23 (by norm_num) (by norm_num)

theorem q62_24 : (List.range' 9771 1163).all (C18.nodeOK G18) = true :=
  all_comb q62_23 p62_24 (by norm_num) (by norm_num)

theorem q62_25 : (List.range' 9771 1207).all (C18.nodeOK G18) = true :=
  all_comb q62_24 p62_25 (by norm_num) (by norm_num)

theorem q62_26 : (List.range' 9771 1243).all (C18.nodeOK G18) = true :=
  all_comb q62_25 p62_26 (by norm_num) (by norm_num)

theorem q62_27 : (List.range' 9771 1277).all (C18.nodeOK G18) = true :=
  all_comb q62_26 p62_27 (by norm_num) (by norm_num)

theorem q62_28 : (List.range' 9771 1305).all (C18.nodeOK G18) = true :=
  all_comb q62_27 p62_28 (by norm_num) (by norm_num)

theorem q62_29 : (List.range' 9771 1333).all (C18.nodeOK G18) = true :=
  all_comb q62_28 p62_29 (by norm_num) (by norm_num)

theorem q62_30 : (List.range' 9771 1400).all (C18.nodeOK G18) = true :=
  all_comb q62_29 p62_30 (by norm_num) (by norm_num)

theorem q62_31 : (List.range' 9771 1447).all (C18.nodeOK G18) = true :=
  all_comb q62_30 p62_31 (by norm_num) (by norm_num)

theorem q62_32 : (List.range' 9771 1516).all (C18.nodeOK G18) = true :=
  all_comb q62_31 p62_32 (by norm_num) (by norm_num)

theorem q62_33 : (List.range' 9771 1556).all (C18.nodeOK G18) = true :=
  all_comb q62_32 p62_33 (by norm_num) (by norm_num)

theorem q62_34 : (List.range' 9771 1610).all (C18.nodeOK G18) = true :=
  all_comb q62_33 p62_34 (by norm_num) (by norm_num)

theorem q62_35 : (List.range' 9771 1659).all (C18.nodeOK G18) = true :=
  all_comb q62_34 p62_35 (by norm_num) (by norm_num)

theorem q62_36 : (List.range' 9771 1707).all (C18.nodeOK G18) = true :=
  all_comb q62_35 p62_36 (by norm_num) (by norm_num)

theorem q62_37 : (List.range' 9771 1767).all (C18.nodeOK G18) = true :=
  all_comb q62_36 p62_37 (by norm_num) (by norm_num)

theorem q62_38 : (List.range' 9771 1831).all (C18.nodeOK G18) = true :=
  all_comb q62_37 p62_38 (by norm_num) (by norm_num)

theorem q62_39 : (List.range' 9771 1877).all (C18.nodeOK G18) = true :=
  all_comb q62_38 p62_39 (by norm_num) (by norm_num)

theorem q62_40 : (List.range' 9771 1959).all (C18.nodeOK G18) = true :=
  all_comb q62_39 p62_40 (by norm_num) (by norm_num)

theorem q62_41 : (List.range' 9771 2004).all (C18.nodeOK G18) = true :=
  all_comb q62_40 p62_41 (by norm_num) (by norm_num)

theorem q62_42 : (List.range' 9771 2055).all (C18.nodeOK G18) = true :=
  all_comb q62_41 p62_42 (by norm_num) (by norm_num)

theorem q62_43 : (List.range' 9771 2108).all (C18.nodeOK G18) = true :=
  all_comb q62_42 p62_43 (by norm_num) (by norm_num)

theorem q62_44 : (List.range' 9771 2152).all (C18.nodeOK G18) = true :=
  all_comb q62_43 p62_44 (by norm_num) (by norm_num)

theorem q62_45 : (List.range' 9771 2206).all (C18.nodeOK G18) = true :=
  all_comb q62_44 p62_45 (by norm_num) (by norm_num)

theorem q62_46 : (List.range' 9771 2268).all (C18.nodeOK G18) = true :=
  all_comb q62_45 p62_46 (by norm_num) (by norm_num)

theorem q62_47 : (List.range' 9771 2303).all (C18.nodeOK G18) = true :=
  all_comb q62_46 p62_47 (by norm_num) (by norm_num)

theorem q62_48 : (List.range' 9771 2308).all (C18.nodeOK G18) = true :=
  all_comb q62_47 p62_48 (by norm_num) (by norm_num)

theorem ok62 : (List.range' 9771 2308).all (C18.nodeOK G18) = true :=
  q62_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
