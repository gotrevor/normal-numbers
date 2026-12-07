/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 19032..20129. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p21_0 : (List.range' 19032 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_1 : (List.range' 19051 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_2 : (List.range' 19074 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_3 : (List.range' 19113 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_4 : (List.range' 19117 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_5 : (List.range' 19129 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_6 : (List.range' 19152 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_7 : (List.range' 19165 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_8 : (List.range' 19190 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_9 : (List.range' 19222 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_10 : (List.range' 19240 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_11 : (List.range' 19261 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_12 : (List.range' 19284 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_13 : (List.range' 19321 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_14 : (List.range' 19358 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_15 : (List.range' 19384 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_16 : (List.range' 19421 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_17 : (List.range' 19458 46).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_18 : (List.range' 19504 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_19 : (List.range' 19534 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_20 : (List.range' 19561 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_21 : (List.range' 19582 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_22 : (List.range' 19612 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_23 : (List.range' 19627 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_24 : (List.range' 19636 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_25 : (List.range' 19653 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_26 : (List.range' 19678 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_27 : (List.range' 19698 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_28 : (List.range' 19721 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_29 : (List.range' 19743 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_30 : (List.range' 19764 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_31 : (List.range' 19791 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_32 : (List.range' 19821 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_33 : (List.range' 19850 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_34 : (List.range' 19879 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_35 : (List.range' 19902 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_36 : (List.range' 19921 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_37 : (List.range' 19923 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_38 : (List.range' 19926 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_39 : (List.range' 19956 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_40 : (List.range' 19975 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_41 : (List.range' 20001 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_42 : (List.range' 20019 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_43 : (List.range' 20036 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_44 : (List.range' 20044 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_45 : (List.range' 20065 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_46 : (List.range' 20092 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_47 : (List.range' 20108 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p21_48 : (List.range' 20111 19).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q21_0 : (List.range' 19032 19).all (C15.nodeOK G15) = true :=
  p21_0

theorem q21_1 : (List.range' 19032 42).all (C15.nodeOK G15) = true :=
  all_comb q21_0 p21_1 (by norm_num) (by norm_num)

theorem q21_2 : (List.range' 19032 81).all (C15.nodeOK G15) = true :=
  all_comb q21_1 p21_2 (by norm_num) (by norm_num)

theorem q21_3 : (List.range' 19032 85).all (C15.nodeOK G15) = true :=
  all_comb q21_2 p21_3 (by norm_num) (by norm_num)

theorem q21_4 : (List.range' 19032 97).all (C15.nodeOK G15) = true :=
  all_comb q21_3 p21_4 (by norm_num) (by norm_num)

theorem q21_5 : (List.range' 19032 120).all (C15.nodeOK G15) = true :=
  all_comb q21_4 p21_5 (by norm_num) (by norm_num)

theorem q21_6 : (List.range' 19032 133).all (C15.nodeOK G15) = true :=
  all_comb q21_5 p21_6 (by norm_num) (by norm_num)

theorem q21_7 : (List.range' 19032 158).all (C15.nodeOK G15) = true :=
  all_comb q21_6 p21_7 (by norm_num) (by norm_num)

theorem q21_8 : (List.range' 19032 190).all (C15.nodeOK G15) = true :=
  all_comb q21_7 p21_8 (by norm_num) (by norm_num)

theorem q21_9 : (List.range' 19032 208).all (C15.nodeOK G15) = true :=
  all_comb q21_8 p21_9 (by norm_num) (by norm_num)

theorem q21_10 : (List.range' 19032 229).all (C15.nodeOK G15) = true :=
  all_comb q21_9 p21_10 (by norm_num) (by norm_num)

theorem q21_11 : (List.range' 19032 252).all (C15.nodeOK G15) = true :=
  all_comb q21_10 p21_11 (by norm_num) (by norm_num)

theorem q21_12 : (List.range' 19032 289).all (C15.nodeOK G15) = true :=
  all_comb q21_11 p21_12 (by norm_num) (by norm_num)

theorem q21_13 : (List.range' 19032 326).all (C15.nodeOK G15) = true :=
  all_comb q21_12 p21_13 (by norm_num) (by norm_num)

theorem q21_14 : (List.range' 19032 352).all (C15.nodeOK G15) = true :=
  all_comb q21_13 p21_14 (by norm_num) (by norm_num)

theorem q21_15 : (List.range' 19032 389).all (C15.nodeOK G15) = true :=
  all_comb q21_14 p21_15 (by norm_num) (by norm_num)

theorem q21_16 : (List.range' 19032 426).all (C15.nodeOK G15) = true :=
  all_comb q21_15 p21_16 (by norm_num) (by norm_num)

theorem q21_17 : (List.range' 19032 472).all (C15.nodeOK G15) = true :=
  all_comb q21_16 p21_17 (by norm_num) (by norm_num)

theorem q21_18 : (List.range' 19032 502).all (C15.nodeOK G15) = true :=
  all_comb q21_17 p21_18 (by norm_num) (by norm_num)

theorem q21_19 : (List.range' 19032 529).all (C15.nodeOK G15) = true :=
  all_comb q21_18 p21_19 (by norm_num) (by norm_num)

theorem q21_20 : (List.range' 19032 550).all (C15.nodeOK G15) = true :=
  all_comb q21_19 p21_20 (by norm_num) (by norm_num)

theorem q21_21 : (List.range' 19032 580).all (C15.nodeOK G15) = true :=
  all_comb q21_20 p21_21 (by norm_num) (by norm_num)

theorem q21_22 : (List.range' 19032 595).all (C15.nodeOK G15) = true :=
  all_comb q21_21 p21_22 (by norm_num) (by norm_num)

theorem q21_23 : (List.range' 19032 604).all (C15.nodeOK G15) = true :=
  all_comb q21_22 p21_23 (by norm_num) (by norm_num)

theorem q21_24 : (List.range' 19032 621).all (C15.nodeOK G15) = true :=
  all_comb q21_23 p21_24 (by norm_num) (by norm_num)

theorem q21_25 : (List.range' 19032 646).all (C15.nodeOK G15) = true :=
  all_comb q21_24 p21_25 (by norm_num) (by norm_num)

theorem q21_26 : (List.range' 19032 666).all (C15.nodeOK G15) = true :=
  all_comb q21_25 p21_26 (by norm_num) (by norm_num)

theorem q21_27 : (List.range' 19032 689).all (C15.nodeOK G15) = true :=
  all_comb q21_26 p21_27 (by norm_num) (by norm_num)

theorem q21_28 : (List.range' 19032 711).all (C15.nodeOK G15) = true :=
  all_comb q21_27 p21_28 (by norm_num) (by norm_num)

theorem q21_29 : (List.range' 19032 732).all (C15.nodeOK G15) = true :=
  all_comb q21_28 p21_29 (by norm_num) (by norm_num)

theorem q21_30 : (List.range' 19032 759).all (C15.nodeOK G15) = true :=
  all_comb q21_29 p21_30 (by norm_num) (by norm_num)

theorem q21_31 : (List.range' 19032 789).all (C15.nodeOK G15) = true :=
  all_comb q21_30 p21_31 (by norm_num) (by norm_num)

theorem q21_32 : (List.range' 19032 818).all (C15.nodeOK G15) = true :=
  all_comb q21_31 p21_32 (by norm_num) (by norm_num)

theorem q21_33 : (List.range' 19032 847).all (C15.nodeOK G15) = true :=
  all_comb q21_32 p21_33 (by norm_num) (by norm_num)

theorem q21_34 : (List.range' 19032 870).all (C15.nodeOK G15) = true :=
  all_comb q21_33 p21_34 (by norm_num) (by norm_num)

theorem q21_35 : (List.range' 19032 889).all (C15.nodeOK G15) = true :=
  all_comb q21_34 p21_35 (by norm_num) (by norm_num)

theorem q21_36 : (List.range' 19032 891).all (C15.nodeOK G15) = true :=
  all_comb q21_35 p21_36 (by norm_num) (by norm_num)

theorem q21_37 : (List.range' 19032 894).all (C15.nodeOK G15) = true :=
  all_comb q21_36 p21_37 (by norm_num) (by norm_num)

theorem q21_38 : (List.range' 19032 924).all (C15.nodeOK G15) = true :=
  all_comb q21_37 p21_38 (by norm_num) (by norm_num)

theorem q21_39 : (List.range' 19032 943).all (C15.nodeOK G15) = true :=
  all_comb q21_38 p21_39 (by norm_num) (by norm_num)

theorem q21_40 : (List.range' 19032 969).all (C15.nodeOK G15) = true :=
  all_comb q21_39 p21_40 (by norm_num) (by norm_num)

theorem q21_41 : (List.range' 19032 987).all (C15.nodeOK G15) = true :=
  all_comb q21_40 p21_41 (by norm_num) (by norm_num)

theorem q21_42 : (List.range' 19032 1004).all (C15.nodeOK G15) = true :=
  all_comb q21_41 p21_42 (by norm_num) (by norm_num)

theorem q21_43 : (List.range' 19032 1012).all (C15.nodeOK G15) = true :=
  all_comb q21_42 p21_43 (by norm_num) (by norm_num)

theorem q21_44 : (List.range' 19032 1033).all (C15.nodeOK G15) = true :=
  all_comb q21_43 p21_44 (by norm_num) (by norm_num)

theorem q21_45 : (List.range' 19032 1060).all (C15.nodeOK G15) = true :=
  all_comb q21_44 p21_45 (by norm_num) (by norm_num)

theorem q21_46 : (List.range' 19032 1076).all (C15.nodeOK G15) = true :=
  all_comb q21_45 p21_46 (by norm_num) (by norm_num)

theorem q21_47 : (List.range' 19032 1079).all (C15.nodeOK G15) = true :=
  all_comb q21_46 p21_47 (by norm_num) (by norm_num)

theorem q21_48 : (List.range' 19032 1098).all (C15.nodeOK G15) = true :=
  all_comb q21_47 p21_48 (by norm_num) (by norm_num)

theorem ok21 : (List.range' 19032 1098).all (C15.nodeOK G15) = true :=
  q21_48

end NormalNumbers.SqrtTwoRoutes.RunBudget15
