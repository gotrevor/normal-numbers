/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 132921..135123. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p116_0 : (List.range' 132921 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_1 : (List.range' 132960 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_2 : (List.range' 133013 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_3 : (List.range' 133059 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_4 : (List.range' 133089 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_5 : (List.range' 133117 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_6 : (List.range' 133155 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_7 : (List.range' 133209 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_8 : (List.range' 133232 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_9 : (List.range' 133280 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_10 : (List.range' 133336 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_11 : (List.range' 133380 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_12 : (List.range' 133427 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_13 : (List.range' 133495 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_14 : (List.range' 133534 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_15 : (List.range' 133589 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_16 : (List.range' 133626 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_17 : (List.range' 133665 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_18 : (List.range' 133723 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_19 : (List.range' 133768 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_20 : (List.range' 133809 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_21 : (List.range' 133864 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_22 : (List.range' 133920 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_23 : (List.range' 133972 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_24 : (List.range' 134020 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_25 : (List.range' 134070 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_26 : (List.range' 134123 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_27 : (List.range' 134192 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_28 : (List.range' 134274 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_29 : (List.range' 134324 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_30 : (List.range' 134401 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_31 : (List.range' 134464 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_32 : (List.range' 134541 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_33 : (List.range' 134609 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_34 : (List.range' 134676 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_35 : (List.range' 134705 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_36 : (List.range' 134754 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_37 : (List.range' 134783 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_38 : (List.range' 134822 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_39 : (List.range' 134852 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_40 : (List.range' 134884 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_41 : (List.range' 134898 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_42 : (List.range' 134945 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_43 : (List.range' 134997 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_44 : (List.range' 135022 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_45 : (List.range' 135053 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_46 : (List.range' 135075 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p116_47 : (List.range' 135113 11).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q116_0 : (List.range' 132921 39).all (C18.nodeOK G18) = true :=
  p116_0

theorem q116_1 : (List.range' 132921 92).all (C18.nodeOK G18) = true :=
  all_comb q116_0 p116_1 (by norm_num) (by norm_num)

theorem q116_2 : (List.range' 132921 138).all (C18.nodeOK G18) = true :=
  all_comb q116_1 p116_2 (by norm_num) (by norm_num)

theorem q116_3 : (List.range' 132921 168).all (C18.nodeOK G18) = true :=
  all_comb q116_2 p116_3 (by norm_num) (by norm_num)

theorem q116_4 : (List.range' 132921 196).all (C18.nodeOK G18) = true :=
  all_comb q116_3 p116_4 (by norm_num) (by norm_num)

theorem q116_5 : (List.range' 132921 234).all (C18.nodeOK G18) = true :=
  all_comb q116_4 p116_5 (by norm_num) (by norm_num)

theorem q116_6 : (List.range' 132921 288).all (C18.nodeOK G18) = true :=
  all_comb q116_5 p116_6 (by norm_num) (by norm_num)

theorem q116_7 : (List.range' 132921 311).all (C18.nodeOK G18) = true :=
  all_comb q116_6 p116_7 (by norm_num) (by norm_num)

theorem q116_8 : (List.range' 132921 359).all (C18.nodeOK G18) = true :=
  all_comb q116_7 p116_8 (by norm_num) (by norm_num)

theorem q116_9 : (List.range' 132921 415).all (C18.nodeOK G18) = true :=
  all_comb q116_8 p116_9 (by norm_num) (by norm_num)

theorem q116_10 : (List.range' 132921 459).all (C18.nodeOK G18) = true :=
  all_comb q116_9 p116_10 (by norm_num) (by norm_num)

theorem q116_11 : (List.range' 132921 506).all (C18.nodeOK G18) = true :=
  all_comb q116_10 p116_11 (by norm_num) (by norm_num)

theorem q116_12 : (List.range' 132921 574).all (C18.nodeOK G18) = true :=
  all_comb q116_11 p116_12 (by norm_num) (by norm_num)

theorem q116_13 : (List.range' 132921 613).all (C18.nodeOK G18) = true :=
  all_comb q116_12 p116_13 (by norm_num) (by norm_num)

theorem q116_14 : (List.range' 132921 668).all (C18.nodeOK G18) = true :=
  all_comb q116_13 p116_14 (by norm_num) (by norm_num)

theorem q116_15 : (List.range' 132921 705).all (C18.nodeOK G18) = true :=
  all_comb q116_14 p116_15 (by norm_num) (by norm_num)

theorem q116_16 : (List.range' 132921 744).all (C18.nodeOK G18) = true :=
  all_comb q116_15 p116_16 (by norm_num) (by norm_num)

theorem q116_17 : (List.range' 132921 802).all (C18.nodeOK G18) = true :=
  all_comb q116_16 p116_17 (by norm_num) (by norm_num)

theorem q116_18 : (List.range' 132921 847).all (C18.nodeOK G18) = true :=
  all_comb q116_17 p116_18 (by norm_num) (by norm_num)

theorem q116_19 : (List.range' 132921 888).all (C18.nodeOK G18) = true :=
  all_comb q116_18 p116_19 (by norm_num) (by norm_num)

theorem q116_20 : (List.range' 132921 943).all (C18.nodeOK G18) = true :=
  all_comb q116_19 p116_20 (by norm_num) (by norm_num)

theorem q116_21 : (List.range' 132921 999).all (C18.nodeOK G18) = true :=
  all_comb q116_20 p116_21 (by norm_num) (by norm_num)

theorem q116_22 : (List.range' 132921 1051).all (C18.nodeOK G18) = true :=
  all_comb q116_21 p116_22 (by norm_num) (by norm_num)

theorem q116_23 : (List.range' 132921 1099).all (C18.nodeOK G18) = true :=
  all_comb q116_22 p116_23 (by norm_num) (by norm_num)

theorem q116_24 : (List.range' 132921 1149).all (C18.nodeOK G18) = true :=
  all_comb q116_23 p116_24 (by norm_num) (by norm_num)

theorem q116_25 : (List.range' 132921 1202).all (C18.nodeOK G18) = true :=
  all_comb q116_24 p116_25 (by norm_num) (by norm_num)

theorem q116_26 : (List.range' 132921 1271).all (C18.nodeOK G18) = true :=
  all_comb q116_25 p116_26 (by norm_num) (by norm_num)

theorem q116_27 : (List.range' 132921 1353).all (C18.nodeOK G18) = true :=
  all_comb q116_26 p116_27 (by norm_num) (by norm_num)

theorem q116_28 : (List.range' 132921 1403).all (C18.nodeOK G18) = true :=
  all_comb q116_27 p116_28 (by norm_num) (by norm_num)

theorem q116_29 : (List.range' 132921 1480).all (C18.nodeOK G18) = true :=
  all_comb q116_28 p116_29 (by norm_num) (by norm_num)

theorem q116_30 : (List.range' 132921 1543).all (C18.nodeOK G18) = true :=
  all_comb q116_29 p116_30 (by norm_num) (by norm_num)

theorem q116_31 : (List.range' 132921 1620).all (C18.nodeOK G18) = true :=
  all_comb q116_30 p116_31 (by norm_num) (by norm_num)

theorem q116_32 : (List.range' 132921 1688).all (C18.nodeOK G18) = true :=
  all_comb q116_31 p116_32 (by norm_num) (by norm_num)

theorem q116_33 : (List.range' 132921 1755).all (C18.nodeOK G18) = true :=
  all_comb q116_32 p116_33 (by norm_num) (by norm_num)

theorem q116_34 : (List.range' 132921 1784).all (C18.nodeOK G18) = true :=
  all_comb q116_33 p116_34 (by norm_num) (by norm_num)

theorem q116_35 : (List.range' 132921 1833).all (C18.nodeOK G18) = true :=
  all_comb q116_34 p116_35 (by norm_num) (by norm_num)

theorem q116_36 : (List.range' 132921 1862).all (C18.nodeOK G18) = true :=
  all_comb q116_35 p116_36 (by norm_num) (by norm_num)

theorem q116_37 : (List.range' 132921 1901).all (C18.nodeOK G18) = true :=
  all_comb q116_36 p116_37 (by norm_num) (by norm_num)

theorem q116_38 : (List.range' 132921 1931).all (C18.nodeOK G18) = true :=
  all_comb q116_37 p116_38 (by norm_num) (by norm_num)

theorem q116_39 : (List.range' 132921 1963).all (C18.nodeOK G18) = true :=
  all_comb q116_38 p116_39 (by norm_num) (by norm_num)

theorem q116_40 : (List.range' 132921 1977).all (C18.nodeOK G18) = true :=
  all_comb q116_39 p116_40 (by norm_num) (by norm_num)

theorem q116_41 : (List.range' 132921 2024).all (C18.nodeOK G18) = true :=
  all_comb q116_40 p116_41 (by norm_num) (by norm_num)

theorem q116_42 : (List.range' 132921 2076).all (C18.nodeOK G18) = true :=
  all_comb q116_41 p116_42 (by norm_num) (by norm_num)

theorem q116_43 : (List.range' 132921 2101).all (C18.nodeOK G18) = true :=
  all_comb q116_42 p116_43 (by norm_num) (by norm_num)

theorem q116_44 : (List.range' 132921 2132).all (C18.nodeOK G18) = true :=
  all_comb q116_43 p116_44 (by norm_num) (by norm_num)

theorem q116_45 : (List.range' 132921 2154).all (C18.nodeOK G18) = true :=
  all_comb q116_44 p116_45 (by norm_num) (by norm_num)

theorem q116_46 : (List.range' 132921 2192).all (C18.nodeOK G18) = true :=
  all_comb q116_45 p116_46 (by norm_num) (by norm_num)

theorem q116_47 : (List.range' 132921 2203).all (C18.nodeOK G18) = true :=
  all_comb q116_46 p116_47 (by norm_num) (by norm_num)

theorem ok116 : (List.range' 132921 2203).all (C18.nodeOK G18) = true :=
  q116_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
