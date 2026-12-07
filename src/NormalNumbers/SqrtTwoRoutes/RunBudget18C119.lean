/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 139695..142310. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p119_0 : (List.range' 139695 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_1 : (List.range' 139732 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_2 : (List.range' 139780 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_3 : (List.range' 139818 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_4 : (List.range' 139863 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_5 : (List.range' 139929 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_6 : (List.range' 139998 89).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_7 : (List.range' 140087 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_8 : (List.range' 140136 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_9 : (List.range' 140201 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_10 : (List.range' 140239 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_11 : (List.range' 140293 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_12 : (List.range' 140354 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_13 : (List.range' 140393 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_14 : (List.range' 140448 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_15 : (List.range' 140500 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_16 : (List.range' 140532 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_17 : (List.range' 140577 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_18 : (List.range' 140631 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_19 : (List.range' 140680 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_20 : (List.range' 140734 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_21 : (List.range' 140793 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_22 : (List.range' 140847 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_23 : (List.range' 140898 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_24 : (List.range' 140963 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_25 : (List.range' 141016 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_26 : (List.range' 141078 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_27 : (List.range' 141134 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_28 : (List.range' 141202 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_29 : (List.range' 141249 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_30 : (List.range' 141296 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_31 : (List.range' 141367 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_32 : (List.range' 141431 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_33 : (List.range' 141479 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_34 : (List.range' 141536 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_35 : (List.range' 141591 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_36 : (List.range' 141642 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_37 : (List.range' 141712 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_38 : (List.range' 141775 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_39 : (List.range' 141831 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_40 : (List.range' 141884 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_41 : (List.range' 141923 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_42 : (List.range' 141960 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_43 : (List.range' 142036 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_44 : (List.range' 142092 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_45 : (List.range' 142132 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_46 : (List.range' 142193 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_47 : (List.range' 142238 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p119_48 : (List.range' 142285 26).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q119_0 : (List.range' 139695 37).all (C18.nodeOK G18) = true :=
  p119_0

theorem q119_1 : (List.range' 139695 85).all (C18.nodeOK G18) = true :=
  all_comb q119_0 p119_1 (by norm_num) (by norm_num)

theorem q119_2 : (List.range' 139695 123).all (C18.nodeOK G18) = true :=
  all_comb q119_1 p119_2 (by norm_num) (by norm_num)

theorem q119_3 : (List.range' 139695 168).all (C18.nodeOK G18) = true :=
  all_comb q119_2 p119_3 (by norm_num) (by norm_num)

theorem q119_4 : (List.range' 139695 234).all (C18.nodeOK G18) = true :=
  all_comb q119_3 p119_4 (by norm_num) (by norm_num)

theorem q119_5 : (List.range' 139695 303).all (C18.nodeOK G18) = true :=
  all_comb q119_4 p119_5 (by norm_num) (by norm_num)

theorem q119_6 : (List.range' 139695 392).all (C18.nodeOK G18) = true :=
  all_comb q119_5 p119_6 (by norm_num) (by norm_num)

theorem q119_7 : (List.range' 139695 441).all (C18.nodeOK G18) = true :=
  all_comb q119_6 p119_7 (by norm_num) (by norm_num)

theorem q119_8 : (List.range' 139695 506).all (C18.nodeOK G18) = true :=
  all_comb q119_7 p119_8 (by norm_num) (by norm_num)

theorem q119_9 : (List.range' 139695 544).all (C18.nodeOK G18) = true :=
  all_comb q119_8 p119_9 (by norm_num) (by norm_num)

theorem q119_10 : (List.range' 139695 598).all (C18.nodeOK G18) = true :=
  all_comb q119_9 p119_10 (by norm_num) (by norm_num)

theorem q119_11 : (List.range' 139695 659).all (C18.nodeOK G18) = true :=
  all_comb q119_10 p119_11 (by norm_num) (by norm_num)

theorem q119_12 : (List.range' 139695 698).all (C18.nodeOK G18) = true :=
  all_comb q119_11 p119_12 (by norm_num) (by norm_num)

theorem q119_13 : (List.range' 139695 753).all (C18.nodeOK G18) = true :=
  all_comb q119_12 p119_13 (by norm_num) (by norm_num)

theorem q119_14 : (List.range' 139695 805).all (C18.nodeOK G18) = true :=
  all_comb q119_13 p119_14 (by norm_num) (by norm_num)

theorem q119_15 : (List.range' 139695 837).all (C18.nodeOK G18) = true :=
  all_comb q119_14 p119_15 (by norm_num) (by norm_num)

theorem q119_16 : (List.range' 139695 882).all (C18.nodeOK G18) = true :=
  all_comb q119_15 p119_16 (by norm_num) (by norm_num)

theorem q119_17 : (List.range' 139695 936).all (C18.nodeOK G18) = true :=
  all_comb q119_16 p119_17 (by norm_num) (by norm_num)

theorem q119_18 : (List.range' 139695 985).all (C18.nodeOK G18) = true :=
  all_comb q119_17 p119_18 (by norm_num) (by norm_num)

theorem q119_19 : (List.range' 139695 1039).all (C18.nodeOK G18) = true :=
  all_comb q119_18 p119_19 (by norm_num) (by norm_num)

theorem q119_20 : (List.range' 139695 1098).all (C18.nodeOK G18) = true :=
  all_comb q119_19 p119_20 (by norm_num) (by norm_num)

theorem q119_21 : (List.range' 139695 1152).all (C18.nodeOK G18) = true :=
  all_comb q119_20 p119_21 (by norm_num) (by norm_num)

theorem q119_22 : (List.range' 139695 1203).all (C18.nodeOK G18) = true :=
  all_comb q119_21 p119_22 (by norm_num) (by norm_num)

theorem q119_23 : (List.range' 139695 1268).all (C18.nodeOK G18) = true :=
  all_comb q119_22 p119_23 (by norm_num) (by norm_num)

theorem q119_24 : (List.range' 139695 1321).all (C18.nodeOK G18) = true :=
  all_comb q119_23 p119_24 (by norm_num) (by norm_num)

theorem q119_25 : (List.range' 139695 1383).all (C18.nodeOK G18) = true :=
  all_comb q119_24 p119_25 (by norm_num) (by norm_num)

theorem q119_26 : (List.range' 139695 1439).all (C18.nodeOK G18) = true :=
  all_comb q119_25 p119_26 (by norm_num) (by norm_num)

theorem q119_27 : (List.range' 139695 1507).all (C18.nodeOK G18) = true :=
  all_comb q119_26 p119_27 (by norm_num) (by norm_num)

theorem q119_28 : (List.range' 139695 1554).all (C18.nodeOK G18) = true :=
  all_comb q119_27 p119_28 (by norm_num) (by norm_num)

theorem q119_29 : (List.range' 139695 1601).all (C18.nodeOK G18) = true :=
  all_comb q119_28 p119_29 (by norm_num) (by norm_num)

theorem q119_30 : (List.range' 139695 1672).all (C18.nodeOK G18) = true :=
  all_comb q119_29 p119_30 (by norm_num) (by norm_num)

theorem q119_31 : (List.range' 139695 1736).all (C18.nodeOK G18) = true :=
  all_comb q119_30 p119_31 (by norm_num) (by norm_num)

theorem q119_32 : (List.range' 139695 1784).all (C18.nodeOK G18) = true :=
  all_comb q119_31 p119_32 (by norm_num) (by norm_num)

theorem q119_33 : (List.range' 139695 1841).all (C18.nodeOK G18) = true :=
  all_comb q119_32 p119_33 (by norm_num) (by norm_num)

theorem q119_34 : (List.range' 139695 1896).all (C18.nodeOK G18) = true :=
  all_comb q119_33 p119_34 (by norm_num) (by norm_num)

theorem q119_35 : (List.range' 139695 1947).all (C18.nodeOK G18) = true :=
  all_comb q119_34 p119_35 (by norm_num) (by norm_num)

theorem q119_36 : (List.range' 139695 2017).all (C18.nodeOK G18) = true :=
  all_comb q119_35 p119_36 (by norm_num) (by norm_num)

theorem q119_37 : (List.range' 139695 2080).all (C18.nodeOK G18) = true :=
  all_comb q119_36 p119_37 (by norm_num) (by norm_num)

theorem q119_38 : (List.range' 139695 2136).all (C18.nodeOK G18) = true :=
  all_comb q119_37 p119_38 (by norm_num) (by norm_num)

theorem q119_39 : (List.range' 139695 2189).all (C18.nodeOK G18) = true :=
  all_comb q119_38 p119_39 (by norm_num) (by norm_num)

theorem q119_40 : (List.range' 139695 2228).all (C18.nodeOK G18) = true :=
  all_comb q119_39 p119_40 (by norm_num) (by norm_num)

theorem q119_41 : (List.range' 139695 2265).all (C18.nodeOK G18) = true :=
  all_comb q119_40 p119_41 (by norm_num) (by norm_num)

theorem q119_42 : (List.range' 139695 2341).all (C18.nodeOK G18) = true :=
  all_comb q119_41 p119_42 (by norm_num) (by norm_num)

theorem q119_43 : (List.range' 139695 2397).all (C18.nodeOK G18) = true :=
  all_comb q119_42 p119_43 (by norm_num) (by norm_num)

theorem q119_44 : (List.range' 139695 2437).all (C18.nodeOK G18) = true :=
  all_comb q119_43 p119_44 (by norm_num) (by norm_num)

theorem q119_45 : (List.range' 139695 2498).all (C18.nodeOK G18) = true :=
  all_comb q119_44 p119_45 (by norm_num) (by norm_num)

theorem q119_46 : (List.range' 139695 2543).all (C18.nodeOK G18) = true :=
  all_comb q119_45 p119_46 (by norm_num) (by norm_num)

theorem q119_47 : (List.range' 139695 2590).all (C18.nodeOK G18) = true :=
  all_comb q119_46 p119_47 (by norm_num) (by norm_num)

theorem q119_48 : (List.range' 139695 2616).all (C18.nodeOK G18) = true :=
  all_comb q119_47 p119_48 (by norm_num) (by norm_num)

theorem ok119 : (List.range' 139695 2616).all (C18.nodeOK G18) = true :=
  q119_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
