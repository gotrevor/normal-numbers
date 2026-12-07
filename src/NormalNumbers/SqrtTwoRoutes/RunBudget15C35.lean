/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 33783..35188. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p35_0 : (List.range' 33783 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_1 : (List.range' 33808 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_2 : (List.range' 33831 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_3 : (List.range' 33847 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_4 : (List.range' 33860 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_5 : (List.range' 33875 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_6 : (List.range' 33897 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_7 : (List.range' 33922 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_8 : (List.range' 33941 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_9 : (List.range' 33967 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_10 : (List.range' 33991 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_11 : (List.range' 34020 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_12 : (List.range' 34041 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_13 : (List.range' 34077 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_14 : (List.range' 34107 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_15 : (List.range' 34128 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_16 : (List.range' 34155 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_17 : (List.range' 34173 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_18 : (List.range' 34197 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_19 : (List.range' 34238 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_20 : (List.range' 34277 48).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_21 : (List.range' 34325 57).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_22 : (List.range' 34382 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_23 : (List.range' 34408 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_24 : (List.range' 34410 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_25 : (List.range' 34442 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_26 : (List.range' 34468 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_27 : (List.range' 34508 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_28 : (List.range' 34526 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_29 : (List.range' 34538 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_30 : (List.range' 34582 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_31 : (List.range' 34608 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_32 : (List.range' 34642 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_33 : (List.range' 34671 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_34 : (List.range' 34686 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_35 : (List.range' 34712 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_36 : (List.range' 34723 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_37 : (List.range' 34729 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_38 : (List.range' 34753 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_39 : (List.range' 34774 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_40 : (List.range' 34791 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_41 : (List.range' 34827 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_42 : (List.range' 34835 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_43 : (List.range' 34870 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_44 : (List.range' 34894 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_45 : (List.range' 34917 59).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_46 : (List.range' 34976 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_47 : (List.range' 35005 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_48 : (List.range' 35031 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_49 : (List.range' 35065 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_50 : (List.range' 35105 38).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_51 : (List.range' 35143 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_52 : (List.range' 35187 2).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q35_0 : (List.range' 33783 25).all (C15.nodeOK G15) = true :=
  p35_0

theorem q35_1 : (List.range' 33783 48).all (C15.nodeOK G15) = true :=
  all_comb q35_0 p35_1 (by norm_num) (by norm_num)

theorem q35_2 : (List.range' 33783 64).all (C15.nodeOK G15) = true :=
  all_comb q35_1 p35_2 (by norm_num) (by norm_num)

theorem q35_3 : (List.range' 33783 77).all (C15.nodeOK G15) = true :=
  all_comb q35_2 p35_3 (by norm_num) (by norm_num)

theorem q35_4 : (List.range' 33783 92).all (C15.nodeOK G15) = true :=
  all_comb q35_3 p35_4 (by norm_num) (by norm_num)

theorem q35_5 : (List.range' 33783 114).all (C15.nodeOK G15) = true :=
  all_comb q35_4 p35_5 (by norm_num) (by norm_num)

theorem q35_6 : (List.range' 33783 139).all (C15.nodeOK G15) = true :=
  all_comb q35_5 p35_6 (by norm_num) (by norm_num)

theorem q35_7 : (List.range' 33783 158).all (C15.nodeOK G15) = true :=
  all_comb q35_6 p35_7 (by norm_num) (by norm_num)

theorem q35_8 : (List.range' 33783 184).all (C15.nodeOK G15) = true :=
  all_comb q35_7 p35_8 (by norm_num) (by norm_num)

theorem q35_9 : (List.range' 33783 208).all (C15.nodeOK G15) = true :=
  all_comb q35_8 p35_9 (by norm_num) (by norm_num)

theorem q35_10 : (List.range' 33783 237).all (C15.nodeOK G15) = true :=
  all_comb q35_9 p35_10 (by norm_num) (by norm_num)

theorem q35_11 : (List.range' 33783 258).all (C15.nodeOK G15) = true :=
  all_comb q35_10 p35_11 (by norm_num) (by norm_num)

theorem q35_12 : (List.range' 33783 294).all (C15.nodeOK G15) = true :=
  all_comb q35_11 p35_12 (by norm_num) (by norm_num)

theorem q35_13 : (List.range' 33783 324).all (C15.nodeOK G15) = true :=
  all_comb q35_12 p35_13 (by norm_num) (by norm_num)

theorem q35_14 : (List.range' 33783 345).all (C15.nodeOK G15) = true :=
  all_comb q35_13 p35_14 (by norm_num) (by norm_num)

theorem q35_15 : (List.range' 33783 372).all (C15.nodeOK G15) = true :=
  all_comb q35_14 p35_15 (by norm_num) (by norm_num)

theorem q35_16 : (List.range' 33783 390).all (C15.nodeOK G15) = true :=
  all_comb q35_15 p35_16 (by norm_num) (by norm_num)

theorem q35_17 : (List.range' 33783 414).all (C15.nodeOK G15) = true :=
  all_comb q35_16 p35_17 (by norm_num) (by norm_num)

theorem q35_18 : (List.range' 33783 455).all (C15.nodeOK G15) = true :=
  all_comb q35_17 p35_18 (by norm_num) (by norm_num)

theorem q35_19 : (List.range' 33783 494).all (C15.nodeOK G15) = true :=
  all_comb q35_18 p35_19 (by norm_num) (by norm_num)

theorem q35_20 : (List.range' 33783 542).all (C15.nodeOK G15) = true :=
  all_comb q35_19 p35_20 (by norm_num) (by norm_num)

theorem q35_21 : (List.range' 33783 599).all (C15.nodeOK G15) = true :=
  all_comb q35_20 p35_21 (by norm_num) (by norm_num)

theorem q35_22 : (List.range' 33783 625).all (C15.nodeOK G15) = true :=
  all_comb q35_21 p35_22 (by norm_num) (by norm_num)

theorem q35_23 : (List.range' 33783 627).all (C15.nodeOK G15) = true :=
  all_comb q35_22 p35_23 (by norm_num) (by norm_num)

theorem q35_24 : (List.range' 33783 659).all (C15.nodeOK G15) = true :=
  all_comb q35_23 p35_24 (by norm_num) (by norm_num)

theorem q35_25 : (List.range' 33783 685).all (C15.nodeOK G15) = true :=
  all_comb q35_24 p35_25 (by norm_num) (by norm_num)

theorem q35_26 : (List.range' 33783 725).all (C15.nodeOK G15) = true :=
  all_comb q35_25 p35_26 (by norm_num) (by norm_num)

theorem q35_27 : (List.range' 33783 743).all (C15.nodeOK G15) = true :=
  all_comb q35_26 p35_27 (by norm_num) (by norm_num)

theorem q35_28 : (List.range' 33783 755).all (C15.nodeOK G15) = true :=
  all_comb q35_27 p35_28 (by norm_num) (by norm_num)

theorem q35_29 : (List.range' 33783 799).all (C15.nodeOK G15) = true :=
  all_comb q35_28 p35_29 (by norm_num) (by norm_num)

theorem q35_30 : (List.range' 33783 825).all (C15.nodeOK G15) = true :=
  all_comb q35_29 p35_30 (by norm_num) (by norm_num)

theorem q35_31 : (List.range' 33783 859).all (C15.nodeOK G15) = true :=
  all_comb q35_30 p35_31 (by norm_num) (by norm_num)

theorem q35_32 : (List.range' 33783 888).all (C15.nodeOK G15) = true :=
  all_comb q35_31 p35_32 (by norm_num) (by norm_num)

theorem q35_33 : (List.range' 33783 903).all (C15.nodeOK G15) = true :=
  all_comb q35_32 p35_33 (by norm_num) (by norm_num)

theorem q35_34 : (List.range' 33783 929).all (C15.nodeOK G15) = true :=
  all_comb q35_33 p35_34 (by norm_num) (by norm_num)

theorem q35_35 : (List.range' 33783 940).all (C15.nodeOK G15) = true :=
  all_comb q35_34 p35_35 (by norm_num) (by norm_num)

theorem q35_36 : (List.range' 33783 946).all (C15.nodeOK G15) = true :=
  all_comb q35_35 p35_36 (by norm_num) (by norm_num)

theorem q35_37 : (List.range' 33783 970).all (C15.nodeOK G15) = true :=
  all_comb q35_36 p35_37 (by norm_num) (by norm_num)

theorem q35_38 : (List.range' 33783 991).all (C15.nodeOK G15) = true :=
  all_comb q35_37 p35_38 (by norm_num) (by norm_num)

theorem q35_39 : (List.range' 33783 1008).all (C15.nodeOK G15) = true :=
  all_comb q35_38 p35_39 (by norm_num) (by norm_num)

theorem q35_40 : (List.range' 33783 1044).all (C15.nodeOK G15) = true :=
  all_comb q35_39 p35_40 (by norm_num) (by norm_num)

theorem q35_41 : (List.range' 33783 1052).all (C15.nodeOK G15) = true :=
  all_comb q35_40 p35_41 (by norm_num) (by norm_num)

theorem q35_42 : (List.range' 33783 1087).all (C15.nodeOK G15) = true :=
  all_comb q35_41 p35_42 (by norm_num) (by norm_num)

theorem q35_43 : (List.range' 33783 1111).all (C15.nodeOK G15) = true :=
  all_comb q35_42 p35_43 (by norm_num) (by norm_num)

theorem q35_44 : (List.range' 33783 1134).all (C15.nodeOK G15) = true :=
  all_comb q35_43 p35_44 (by norm_num) (by norm_num)

theorem q35_45 : (List.range' 33783 1193).all (C15.nodeOK G15) = true :=
  all_comb q35_44 p35_45 (by norm_num) (by norm_num)

theorem q35_46 : (List.range' 33783 1222).all (C15.nodeOK G15) = true :=
  all_comb q35_45 p35_46 (by norm_num) (by norm_num)

theorem q35_47 : (List.range' 33783 1248).all (C15.nodeOK G15) = true :=
  all_comb q35_46 p35_47 (by norm_num) (by norm_num)

theorem q35_48 : (List.range' 33783 1282).all (C15.nodeOK G15) = true :=
  all_comb q35_47 p35_48 (by norm_num) (by norm_num)

theorem q35_49 : (List.range' 33783 1322).all (C15.nodeOK G15) = true :=
  all_comb q35_48 p35_49 (by norm_num) (by norm_num)

theorem q35_50 : (List.range' 33783 1360).all (C15.nodeOK G15) = true :=
  all_comb q35_49 p35_50 (by norm_num) (by norm_num)

theorem q35_51 : (List.range' 33783 1404).all (C15.nodeOK G15) = true :=
  all_comb q35_50 p35_51 (by norm_num) (by norm_num)

theorem q35_52 : (List.range' 33783 1406).all (C15.nodeOK G15) = true :=
  all_comb q35_51 p35_52 (by norm_num) (by norm_num)

theorem ok35 : (List.range' 33783 1406).all (C15.nodeOK G15) = true :=
  q35_52

end NormalNumbers.SqrtTwoRoutes.RunBudget15
