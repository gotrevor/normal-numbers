/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 27509..28636. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p29_0 : (List.range' 27509 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_1 : (List.range' 27531 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_2 : (List.range' 27558 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_3 : (List.range' 27578 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_4 : (List.range' 27589 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_5 : (List.range' 27604 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_6 : (List.range' 27617 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_7 : (List.range' 27639 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_8 : (List.range' 27656 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_9 : (List.range' 27679 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_10 : (List.range' 27687 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_11 : (List.range' 27728 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_12 : (List.range' 27757 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_13 : (List.range' 27792 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_14 : (List.range' 27825 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_15 : (List.range' 27842 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_16 : (List.range' 27860 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_17 : (List.range' 27904 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_18 : (List.range' 27925 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_19 : (List.range' 27955 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_20 : (List.range' 27973 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_21 : (List.range' 28010 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_22 : (List.range' 28043 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_23 : (List.range' 28062 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_24 : (List.range' 28093 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_25 : (List.range' 28108 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_26 : (List.range' 28112 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_27 : (List.range' 28130 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_28 : (List.range' 28142 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_29 : (List.range' 28161 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_30 : (List.range' 28183 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_31 : (List.range' 28220 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_32 : (List.range' 28260 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_33 : (List.range' 28273 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_34 : (List.range' 28292 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_35 : (List.range' 28321 56).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_36 : (List.range' 28377 51).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_37 : (List.range' 28428 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_38 : (List.range' 28453 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_39 : (List.range' 28454 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_40 : (List.range' 28457 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_41 : (List.range' 28483 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_42 : (List.range' 28504 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_43 : (List.range' 28520 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_44 : (List.range' 28535 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_45 : (List.range' 28562 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_46 : (List.range' 28580 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_47 : (List.range' 28606 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p29_48 : (List.range' 28624 13).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q29_0 : (List.range' 27509 22).all (C15.nodeOK G15) = true :=
  p29_0

theorem q29_1 : (List.range' 27509 49).all (C15.nodeOK G15) = true :=
  all_comb q29_0 p29_1 (by norm_num) (by norm_num)

theorem q29_2 : (List.range' 27509 69).all (C15.nodeOK G15) = true :=
  all_comb q29_1 p29_2 (by norm_num) (by norm_num)

theorem q29_3 : (List.range' 27509 80).all (C15.nodeOK G15) = true :=
  all_comb q29_2 p29_3 (by norm_num) (by norm_num)

theorem q29_4 : (List.range' 27509 95).all (C15.nodeOK G15) = true :=
  all_comb q29_3 p29_4 (by norm_num) (by norm_num)

theorem q29_5 : (List.range' 27509 108).all (C15.nodeOK G15) = true :=
  all_comb q29_4 p29_5 (by norm_num) (by norm_num)

theorem q29_6 : (List.range' 27509 130).all (C15.nodeOK G15) = true :=
  all_comb q29_5 p29_6 (by norm_num) (by norm_num)

theorem q29_7 : (List.range' 27509 147).all (C15.nodeOK G15) = true :=
  all_comb q29_6 p29_7 (by norm_num) (by norm_num)

theorem q29_8 : (List.range' 27509 170).all (C15.nodeOK G15) = true :=
  all_comb q29_7 p29_8 (by norm_num) (by norm_num)

theorem q29_9 : (List.range' 27509 178).all (C15.nodeOK G15) = true :=
  all_comb q29_8 p29_9 (by norm_num) (by norm_num)

theorem q29_10 : (List.range' 27509 219).all (C15.nodeOK G15) = true :=
  all_comb q29_9 p29_10 (by norm_num) (by norm_num)

theorem q29_11 : (List.range' 27509 248).all (C15.nodeOK G15) = true :=
  all_comb q29_10 p29_11 (by norm_num) (by norm_num)

theorem q29_12 : (List.range' 27509 283).all (C15.nodeOK G15) = true :=
  all_comb q29_11 p29_12 (by norm_num) (by norm_num)

theorem q29_13 : (List.range' 27509 316).all (C15.nodeOK G15) = true :=
  all_comb q29_12 p29_13 (by norm_num) (by norm_num)

theorem q29_14 : (List.range' 27509 333).all (C15.nodeOK G15) = true :=
  all_comb q29_13 p29_14 (by norm_num) (by norm_num)

theorem q29_15 : (List.range' 27509 351).all (C15.nodeOK G15) = true :=
  all_comb q29_14 p29_15 (by norm_num) (by norm_num)

theorem q29_16 : (List.range' 27509 395).all (C15.nodeOK G15) = true :=
  all_comb q29_15 p29_16 (by norm_num) (by norm_num)

theorem q29_17 : (List.range' 27509 416).all (C15.nodeOK G15) = true :=
  all_comb q29_16 p29_17 (by norm_num) (by norm_num)

theorem q29_18 : (List.range' 27509 446).all (C15.nodeOK G15) = true :=
  all_comb q29_17 p29_18 (by norm_num) (by norm_num)

theorem q29_19 : (List.range' 27509 464).all (C15.nodeOK G15) = true :=
  all_comb q29_18 p29_19 (by norm_num) (by norm_num)

theorem q29_20 : (List.range' 27509 501).all (C15.nodeOK G15) = true :=
  all_comb q29_19 p29_20 (by norm_num) (by norm_num)

theorem q29_21 : (List.range' 27509 534).all (C15.nodeOK G15) = true :=
  all_comb q29_20 p29_21 (by norm_num) (by norm_num)

theorem q29_22 : (List.range' 27509 553).all (C15.nodeOK G15) = true :=
  all_comb q29_21 p29_22 (by norm_num) (by norm_num)

theorem q29_23 : (List.range' 27509 584).all (C15.nodeOK G15) = true :=
  all_comb q29_22 p29_23 (by norm_num) (by norm_num)

theorem q29_24 : (List.range' 27509 599).all (C15.nodeOK G15) = true :=
  all_comb q29_23 p29_24 (by norm_num) (by norm_num)

theorem q29_25 : (List.range' 27509 603).all (C15.nodeOK G15) = true :=
  all_comb q29_24 p29_25 (by norm_num) (by norm_num)

theorem q29_26 : (List.range' 27509 621).all (C15.nodeOK G15) = true :=
  all_comb q29_25 p29_26 (by norm_num) (by norm_num)

theorem q29_27 : (List.range' 27509 633).all (C15.nodeOK G15) = true :=
  all_comb q29_26 p29_27 (by norm_num) (by norm_num)

theorem q29_28 : (List.range' 27509 652).all (C15.nodeOK G15) = true :=
  all_comb q29_27 p29_28 (by norm_num) (by norm_num)

theorem q29_29 : (List.range' 27509 674).all (C15.nodeOK G15) = true :=
  all_comb q29_28 p29_29 (by norm_num) (by norm_num)

theorem q29_30 : (List.range' 27509 711).all (C15.nodeOK G15) = true :=
  all_comb q29_29 p29_30 (by norm_num) (by norm_num)

theorem q29_31 : (List.range' 27509 751).all (C15.nodeOK G15) = true :=
  all_comb q29_30 p29_31 (by norm_num) (by norm_num)

theorem q29_32 : (List.range' 27509 764).all (C15.nodeOK G15) = true :=
  all_comb q29_31 p29_32 (by norm_num) (by norm_num)

theorem q29_33 : (List.range' 27509 783).all (C15.nodeOK G15) = true :=
  all_comb q29_32 p29_33 (by norm_num) (by norm_num)

theorem q29_34 : (List.range' 27509 812).all (C15.nodeOK G15) = true :=
  all_comb q29_33 p29_34 (by norm_num) (by norm_num)

theorem q29_35 : (List.range' 27509 868).all (C15.nodeOK G15) = true :=
  all_comb q29_34 p29_35 (by norm_num) (by norm_num)

theorem q29_36 : (List.range' 27509 919).all (C15.nodeOK G15) = true :=
  all_comb q29_35 p29_36 (by norm_num) (by norm_num)

theorem q29_37 : (List.range' 27509 944).all (C15.nodeOK G15) = true :=
  all_comb q29_36 p29_37 (by norm_num) (by norm_num)

theorem q29_38 : (List.range' 27509 945).all (C15.nodeOK G15) = true :=
  all_comb q29_37 p29_38 (by norm_num) (by norm_num)

theorem q29_39 : (List.range' 27509 948).all (C15.nodeOK G15) = true :=
  all_comb q29_38 p29_39 (by norm_num) (by norm_num)

theorem q29_40 : (List.range' 27509 974).all (C15.nodeOK G15) = true :=
  all_comb q29_39 p29_40 (by norm_num) (by norm_num)

theorem q29_41 : (List.range' 27509 995).all (C15.nodeOK G15) = true :=
  all_comb q29_40 p29_41 (by norm_num) (by norm_num)

theorem q29_42 : (List.range' 27509 1011).all (C15.nodeOK G15) = true :=
  all_comb q29_41 p29_42 (by norm_num) (by norm_num)

theorem q29_43 : (List.range' 27509 1026).all (C15.nodeOK G15) = true :=
  all_comb q29_42 p29_43 (by norm_num) (by norm_num)

theorem q29_44 : (List.range' 27509 1053).all (C15.nodeOK G15) = true :=
  all_comb q29_43 p29_44 (by norm_num) (by norm_num)

theorem q29_45 : (List.range' 27509 1071).all (C15.nodeOK G15) = true :=
  all_comb q29_44 p29_45 (by norm_num) (by norm_num)

theorem q29_46 : (List.range' 27509 1097).all (C15.nodeOK G15) = true :=
  all_comb q29_45 p29_46 (by norm_num) (by norm_num)

theorem q29_47 : (List.range' 27509 1115).all (C15.nodeOK G15) = true :=
  all_comb q29_46 p29_47 (by norm_num) (by norm_num)

theorem q29_48 : (List.range' 27509 1128).all (C15.nodeOK G15) = true :=
  all_comb q29_47 p29_48 (by norm_num) (by norm_num)

theorem ok29 : (List.range' 27509 1128).all (C15.nodeOK G15) = true :=
  q29_48

end NormalNumbers.SqrtTwoRoutes.RunBudget15
