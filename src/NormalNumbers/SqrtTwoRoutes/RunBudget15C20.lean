/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 18010..19031. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p20_0 : (List.range' 18010 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_1 : (List.range' 18026 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_2 : (List.range' 18041 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_3 : (List.range' 18062 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_4 : (List.range' 18071 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_5 : (List.range' 18095 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_6 : (List.range' 18122 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_7 : (List.range' 18128 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_8 : (List.range' 18140 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_9 : (List.range' 18152 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_10 : (List.range' 18170 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_11 : (List.range' 18187 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_12 : (List.range' 18207 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_13 : (List.range' 18241 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_14 : (List.range' 18255 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_15 : (List.range' 18273 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_16 : (List.range' 18293 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_17 : (List.range' 18306 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_18 : (List.range' 18327 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_19 : (List.range' 18330 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_20 : (List.range' 18349 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_21 : (List.range' 18370 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_22 : (List.range' 18389 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_23 : (List.range' 18408 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_24 : (List.range' 18434 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_25 : (List.range' 18452 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_26 : (List.range' 18465 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_27 : (List.range' 18486 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_28 : (List.range' 18506 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_29 : (List.range' 18535 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_30 : (List.range' 18550 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_31 : (List.range' 18563 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_32 : (List.range' 18579 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_33 : (List.range' 18593 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_34 : (List.range' 18606 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_35 : (List.range' 18622 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_36 : (List.range' 18651 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_37 : (List.range' 18676 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_38 : (List.range' 18708 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_39 : (List.range' 18734 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_40 : (List.range' 18769 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_41 : (List.range' 18790 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_42 : (List.range' 18816 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_43 : (List.range' 18849 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_44 : (List.range' 18885 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_45 : (List.range' 18904 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_46 : (List.range' 18937 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_47 : (List.range' 18947 46).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_48 : (List.range' 18993 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_49 : (List.range' 19005 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p20_50 : (List.range' 19028 4).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q20_0 : (List.range' 18010 16).all (C15.nodeOK G15) = true :=
  p20_0

theorem q20_1 : (List.range' 18010 31).all (C15.nodeOK G15) = true :=
  all_comb q20_0 p20_1 (by norm_num) (by norm_num)

theorem q20_2 : (List.range' 18010 52).all (C15.nodeOK G15) = true :=
  all_comb q20_1 p20_2 (by norm_num) (by norm_num)

theorem q20_3 : (List.range' 18010 61).all (C15.nodeOK G15) = true :=
  all_comb q20_2 p20_3 (by norm_num) (by norm_num)

theorem q20_4 : (List.range' 18010 85).all (C15.nodeOK G15) = true :=
  all_comb q20_3 p20_4 (by norm_num) (by norm_num)

theorem q20_5 : (List.range' 18010 112).all (C15.nodeOK G15) = true :=
  all_comb q20_4 p20_5 (by norm_num) (by norm_num)

theorem q20_6 : (List.range' 18010 118).all (C15.nodeOK G15) = true :=
  all_comb q20_5 p20_6 (by norm_num) (by norm_num)

theorem q20_7 : (List.range' 18010 130).all (C15.nodeOK G15) = true :=
  all_comb q20_6 p20_7 (by norm_num) (by norm_num)

theorem q20_8 : (List.range' 18010 142).all (C15.nodeOK G15) = true :=
  all_comb q20_7 p20_8 (by norm_num) (by norm_num)

theorem q20_9 : (List.range' 18010 160).all (C15.nodeOK G15) = true :=
  all_comb q20_8 p20_9 (by norm_num) (by norm_num)

theorem q20_10 : (List.range' 18010 177).all (C15.nodeOK G15) = true :=
  all_comb q20_9 p20_10 (by norm_num) (by norm_num)

theorem q20_11 : (List.range' 18010 197).all (C15.nodeOK G15) = true :=
  all_comb q20_10 p20_11 (by norm_num) (by norm_num)

theorem q20_12 : (List.range' 18010 231).all (C15.nodeOK G15) = true :=
  all_comb q20_11 p20_12 (by norm_num) (by norm_num)

theorem q20_13 : (List.range' 18010 245).all (C15.nodeOK G15) = true :=
  all_comb q20_12 p20_13 (by norm_num) (by norm_num)

theorem q20_14 : (List.range' 18010 263).all (C15.nodeOK G15) = true :=
  all_comb q20_13 p20_14 (by norm_num) (by norm_num)

theorem q20_15 : (List.range' 18010 283).all (C15.nodeOK G15) = true :=
  all_comb q20_14 p20_15 (by norm_num) (by norm_num)

theorem q20_16 : (List.range' 18010 296).all (C15.nodeOK G15) = true :=
  all_comb q20_15 p20_16 (by norm_num) (by norm_num)

theorem q20_17 : (List.range' 18010 317).all (C15.nodeOK G15) = true :=
  all_comb q20_16 p20_17 (by norm_num) (by norm_num)

theorem q20_18 : (List.range' 18010 320).all (C15.nodeOK G15) = true :=
  all_comb q20_17 p20_18 (by norm_num) (by norm_num)

theorem q20_19 : (List.range' 18010 339).all (C15.nodeOK G15) = true :=
  all_comb q20_18 p20_19 (by norm_num) (by norm_num)

theorem q20_20 : (List.range' 18010 360).all (C15.nodeOK G15) = true :=
  all_comb q20_19 p20_20 (by norm_num) (by norm_num)

theorem q20_21 : (List.range' 18010 379).all (C15.nodeOK G15) = true :=
  all_comb q20_20 p20_21 (by norm_num) (by norm_num)

theorem q20_22 : (List.range' 18010 398).all (C15.nodeOK G15) = true :=
  all_comb q20_21 p20_22 (by norm_num) (by norm_num)

theorem q20_23 : (List.range' 18010 424).all (C15.nodeOK G15) = true :=
  all_comb q20_22 p20_23 (by norm_num) (by norm_num)

theorem q20_24 : (List.range' 18010 442).all (C15.nodeOK G15) = true :=
  all_comb q20_23 p20_24 (by norm_num) (by norm_num)

theorem q20_25 : (List.range' 18010 455).all (C15.nodeOK G15) = true :=
  all_comb q20_24 p20_25 (by norm_num) (by norm_num)

theorem q20_26 : (List.range' 18010 476).all (C15.nodeOK G15) = true :=
  all_comb q20_25 p20_26 (by norm_num) (by norm_num)

theorem q20_27 : (List.range' 18010 496).all (C15.nodeOK G15) = true :=
  all_comb q20_26 p20_27 (by norm_num) (by norm_num)

theorem q20_28 : (List.range' 18010 525).all (C15.nodeOK G15) = true :=
  all_comb q20_27 p20_28 (by norm_num) (by norm_num)

theorem q20_29 : (List.range' 18010 540).all (C15.nodeOK G15) = true :=
  all_comb q20_28 p20_29 (by norm_num) (by norm_num)

theorem q20_30 : (List.range' 18010 553).all (C15.nodeOK G15) = true :=
  all_comb q20_29 p20_30 (by norm_num) (by norm_num)

theorem q20_31 : (List.range' 18010 569).all (C15.nodeOK G15) = true :=
  all_comb q20_30 p20_31 (by norm_num) (by norm_num)

theorem q20_32 : (List.range' 18010 583).all (C15.nodeOK G15) = true :=
  all_comb q20_31 p20_32 (by norm_num) (by norm_num)

theorem q20_33 : (List.range' 18010 596).all (C15.nodeOK G15) = true :=
  all_comb q20_32 p20_33 (by norm_num) (by norm_num)

theorem q20_34 : (List.range' 18010 612).all (C15.nodeOK G15) = true :=
  all_comb q20_33 p20_34 (by norm_num) (by norm_num)

theorem q20_35 : (List.range' 18010 641).all (C15.nodeOK G15) = true :=
  all_comb q20_34 p20_35 (by norm_num) (by norm_num)

theorem q20_36 : (List.range' 18010 666).all (C15.nodeOK G15) = true :=
  all_comb q20_35 p20_36 (by norm_num) (by norm_num)

theorem q20_37 : (List.range' 18010 698).all (C15.nodeOK G15) = true :=
  all_comb q20_36 p20_37 (by norm_num) (by norm_num)

theorem q20_38 : (List.range' 18010 724).all (C15.nodeOK G15) = true :=
  all_comb q20_37 p20_38 (by norm_num) (by norm_num)

theorem q20_39 : (List.range' 18010 759).all (C15.nodeOK G15) = true :=
  all_comb q20_38 p20_39 (by norm_num) (by norm_num)

theorem q20_40 : (List.range' 18010 780).all (C15.nodeOK G15) = true :=
  all_comb q20_39 p20_40 (by norm_num) (by norm_num)

theorem q20_41 : (List.range' 18010 806).all (C15.nodeOK G15) = true :=
  all_comb q20_40 p20_41 (by norm_num) (by norm_num)

theorem q20_42 : (List.range' 18010 839).all (C15.nodeOK G15) = true :=
  all_comb q20_41 p20_42 (by norm_num) (by norm_num)

theorem q20_43 : (List.range' 18010 875).all (C15.nodeOK G15) = true :=
  all_comb q20_42 p20_43 (by norm_num) (by norm_num)

theorem q20_44 : (List.range' 18010 894).all (C15.nodeOK G15) = true :=
  all_comb q20_43 p20_44 (by norm_num) (by norm_num)

theorem q20_45 : (List.range' 18010 927).all (C15.nodeOK G15) = true :=
  all_comb q20_44 p20_45 (by norm_num) (by norm_num)

theorem q20_46 : (List.range' 18010 937).all (C15.nodeOK G15) = true :=
  all_comb q20_45 p20_46 (by norm_num) (by norm_num)

theorem q20_47 : (List.range' 18010 983).all (C15.nodeOK G15) = true :=
  all_comb q20_46 p20_47 (by norm_num) (by norm_num)

theorem q20_48 : (List.range' 18010 995).all (C15.nodeOK G15) = true :=
  all_comb q20_47 p20_48 (by norm_num) (by norm_num)

theorem q20_49 : (List.range' 18010 1018).all (C15.nodeOK G15) = true :=
  all_comb q20_48 p20_49 (by norm_num) (by norm_num)

theorem q20_50 : (List.range' 18010 1022).all (C15.nodeOK G15) = true :=
  all_comb q20_49 p20_50 (by norm_num) (by norm_num)

theorem ok20 : (List.range' 18010 1022).all (C15.nodeOK G15) = true :=
  q20_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
