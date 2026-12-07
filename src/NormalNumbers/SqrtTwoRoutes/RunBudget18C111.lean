/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 122337..124730. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p111_0 : (List.range' 122337 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_1 : (List.range' 122369 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_2 : (List.range' 122402 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_3 : (List.range' 122449 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_4 : (List.range' 122491 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_5 : (List.range' 122543 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_6 : (List.range' 122578 13).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_7 : (List.range' 122591 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_8 : (List.range' 122637 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_9 : (List.range' 122697 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_10 : (List.range' 122725 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_11 : (List.range' 122759 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_12 : (List.range' 122820 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_13 : (List.range' 122883 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_14 : (List.range' 122904 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_15 : (List.range' 122957 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_16 : (List.range' 123022 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_17 : (List.range' 123077 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_18 : (List.range' 123125 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_19 : (List.range' 123182 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_20 : (List.range' 123227 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_21 : (List.range' 123284 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_22 : (List.range' 123312 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_23 : (List.range' 123382 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_24 : (List.range' 123436 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_25 : (List.range' 123496 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_26 : (List.range' 123546 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_27 : (List.range' 123588 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_28 : (List.range' 123635 79).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_29 : (List.range' 123714 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_30 : (List.range' 123767 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_31 : (List.range' 123823 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_32 : (List.range' 123853 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_33 : (List.range' 123907 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_34 : (List.range' 123968 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_35 : (List.range' 124025 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_36 : (List.range' 124091 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_37 : (List.range' 124144 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_38 : (List.range' 124207 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_39 : (List.range' 124266 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_40 : (List.range' 124319 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_41 : (List.range' 124387 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_42 : (List.range' 124462 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_43 : (List.range' 124517 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_44 : (List.range' 124555 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_45 : (List.range' 124599 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_46 : (List.range' 124642 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p111_47 : (List.range' 124691 40).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q111_0 : (List.range' 122337 32).all (C18.nodeOK G18) = true :=
  p111_0

theorem q111_1 : (List.range' 122337 65).all (C18.nodeOK G18) = true :=
  all_comb q111_0 p111_1 (by norm_num) (by norm_num)

theorem q111_2 : (List.range' 122337 112).all (C18.nodeOK G18) = true :=
  all_comb q111_1 p111_2 (by norm_num) (by norm_num)

theorem q111_3 : (List.range' 122337 154).all (C18.nodeOK G18) = true :=
  all_comb q111_2 p111_3 (by norm_num) (by norm_num)

theorem q111_4 : (List.range' 122337 206).all (C18.nodeOK G18) = true :=
  all_comb q111_3 p111_4 (by norm_num) (by norm_num)

theorem q111_5 : (List.range' 122337 241).all (C18.nodeOK G18) = true :=
  all_comb q111_4 p111_5 (by norm_num) (by norm_num)

theorem q111_6 : (List.range' 122337 254).all (C18.nodeOK G18) = true :=
  all_comb q111_5 p111_6 (by norm_num) (by norm_num)

theorem q111_7 : (List.range' 122337 300).all (C18.nodeOK G18) = true :=
  all_comb q111_6 p111_7 (by norm_num) (by norm_num)

theorem q111_8 : (List.range' 122337 360).all (C18.nodeOK G18) = true :=
  all_comb q111_7 p111_8 (by norm_num) (by norm_num)

theorem q111_9 : (List.range' 122337 388).all (C18.nodeOK G18) = true :=
  all_comb q111_8 p111_9 (by norm_num) (by norm_num)

theorem q111_10 : (List.range' 122337 422).all (C18.nodeOK G18) = true :=
  all_comb q111_9 p111_10 (by norm_num) (by norm_num)

theorem q111_11 : (List.range' 122337 483).all (C18.nodeOK G18) = true :=
  all_comb q111_10 p111_11 (by norm_num) (by norm_num)

theorem q111_12 : (List.range' 122337 546).all (C18.nodeOK G18) = true :=
  all_comb q111_11 p111_12 (by norm_num) (by norm_num)

theorem q111_13 : (List.range' 122337 567).all (C18.nodeOK G18) = true :=
  all_comb q111_12 p111_13 (by norm_num) (by norm_num)

theorem q111_14 : (List.range' 122337 620).all (C18.nodeOK G18) = true :=
  all_comb q111_13 p111_14 (by norm_num) (by norm_num)

theorem q111_15 : (List.range' 122337 685).all (C18.nodeOK G18) = true :=
  all_comb q111_14 p111_15 (by norm_num) (by norm_num)

theorem q111_16 : (List.range' 122337 740).all (C18.nodeOK G18) = true :=
  all_comb q111_15 p111_16 (by norm_num) (by norm_num)

theorem q111_17 : (List.range' 122337 788).all (C18.nodeOK G18) = true :=
  all_comb q111_16 p111_17 (by norm_num) (by norm_num)

theorem q111_18 : (List.range' 122337 845).all (C18.nodeOK G18) = true :=
  all_comb q111_17 p111_18 (by norm_num) (by norm_num)

theorem q111_19 : (List.range' 122337 890).all (C18.nodeOK G18) = true :=
  all_comb q111_18 p111_19 (by norm_num) (by norm_num)

theorem q111_20 : (List.range' 122337 947).all (C18.nodeOK G18) = true :=
  all_comb q111_19 p111_20 (by norm_num) (by norm_num)

theorem q111_21 : (List.range' 122337 975).all (C18.nodeOK G18) = true :=
  all_comb q111_20 p111_21 (by norm_num) (by norm_num)

theorem q111_22 : (List.range' 122337 1045).all (C18.nodeOK G18) = true :=
  all_comb q111_21 p111_22 (by norm_num) (by norm_num)

theorem q111_23 : (List.range' 122337 1099).all (C18.nodeOK G18) = true :=
  all_comb q111_22 p111_23 (by norm_num) (by norm_num)

theorem q111_24 : (List.range' 122337 1159).all (C18.nodeOK G18) = true :=
  all_comb q111_23 p111_24 (by norm_num) (by norm_num)

theorem q111_25 : (List.range' 122337 1209).all (C18.nodeOK G18) = true :=
  all_comb q111_24 p111_25 (by norm_num) (by norm_num)

theorem q111_26 : (List.range' 122337 1251).all (C18.nodeOK G18) = true :=
  all_comb q111_25 p111_26 (by norm_num) (by norm_num)

theorem q111_27 : (List.range' 122337 1298).all (C18.nodeOK G18) = true :=
  all_comb q111_26 p111_27 (by norm_num) (by norm_num)

theorem q111_28 : (List.range' 122337 1377).all (C18.nodeOK G18) = true :=
  all_comb q111_27 p111_28 (by norm_num) (by norm_num)

theorem q111_29 : (List.range' 122337 1430).all (C18.nodeOK G18) = true :=
  all_comb q111_28 p111_29 (by norm_num) (by norm_num)

theorem q111_30 : (List.range' 122337 1486).all (C18.nodeOK G18) = true :=
  all_comb q111_29 p111_30 (by norm_num) (by norm_num)

theorem q111_31 : (List.range' 122337 1516).all (C18.nodeOK G18) = true :=
  all_comb q111_30 p111_31 (by norm_num) (by norm_num)

theorem q111_32 : (List.range' 122337 1570).all (C18.nodeOK G18) = true :=
  all_comb q111_31 p111_32 (by norm_num) (by norm_num)

theorem q111_33 : (List.range' 122337 1631).all (C18.nodeOK G18) = true :=
  all_comb q111_32 p111_33 (by norm_num) (by norm_num)

theorem q111_34 : (List.range' 122337 1688).all (C18.nodeOK G18) = true :=
  all_comb q111_33 p111_34 (by norm_num) (by norm_num)

theorem q111_35 : (List.range' 122337 1754).all (C18.nodeOK G18) = true :=
  all_comb q111_34 p111_35 (by norm_num) (by norm_num)

theorem q111_36 : (List.range' 122337 1807).all (C18.nodeOK G18) = true :=
  all_comb q111_35 p111_36 (by norm_num) (by norm_num)

theorem q111_37 : (List.range' 122337 1870).all (C18.nodeOK G18) = true :=
  all_comb q111_36 p111_37 (by norm_num) (by norm_num)

theorem q111_38 : (List.range' 122337 1929).all (C18.nodeOK G18) = true :=
  all_comb q111_37 p111_38 (by norm_num) (by norm_num)

theorem q111_39 : (List.range' 122337 1982).all (C18.nodeOK G18) = true :=
  all_comb q111_38 p111_39 (by norm_num) (by norm_num)

theorem q111_40 : (List.range' 122337 2050).all (C18.nodeOK G18) = true :=
  all_comb q111_39 p111_40 (by norm_num) (by norm_num)

theorem q111_41 : (List.range' 122337 2125).all (C18.nodeOK G18) = true :=
  all_comb q111_40 p111_41 (by norm_num) (by norm_num)

theorem q111_42 : (List.range' 122337 2180).all (C18.nodeOK G18) = true :=
  all_comb q111_41 p111_42 (by norm_num) (by norm_num)

theorem q111_43 : (List.range' 122337 2218).all (C18.nodeOK G18) = true :=
  all_comb q111_42 p111_43 (by norm_num) (by norm_num)

theorem q111_44 : (List.range' 122337 2262).all (C18.nodeOK G18) = true :=
  all_comb q111_43 p111_44 (by norm_num) (by norm_num)

theorem q111_45 : (List.range' 122337 2305).all (C18.nodeOK G18) = true :=
  all_comb q111_44 p111_45 (by norm_num) (by norm_num)

theorem q111_46 : (List.range' 122337 2354).all (C18.nodeOK G18) = true :=
  all_comb q111_45 p111_46 (by norm_num) (by norm_num)

theorem q111_47 : (List.range' 122337 2394).all (C18.nodeOK G18) = true :=
  all_comb q111_46 p111_47 (by norm_num) (by norm_num)

theorem ok111 : (List.range' 122337 2394).all (C18.nodeOK G18) = true :=
  q111_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
