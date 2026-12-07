/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 31617..32634. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p33_0 : (List.range' 31617 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_1 : (List.range' 31626 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_2 : (List.range' 31641 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_3 : (List.range' 31663 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_4 : (List.range' 31687 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_5 : (List.range' 31712 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_6 : (List.range' 31729 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_7 : (List.range' 31737 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_8 : (List.range' 31760 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_9 : (List.range' 31781 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_10 : (List.range' 31804 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_11 : (List.range' 31819 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_12 : (List.range' 31858 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_13 : (List.range' 31867 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_14 : (List.range' 31887 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_15 : (List.range' 31902 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_16 : (List.range' 31917 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_17 : (List.range' 31927 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_18 : (List.range' 31947 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_19 : (List.range' 31974 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_20 : (List.range' 31995 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_21 : (List.range' 32020 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_22 : (List.range' 32041 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_23 : (List.range' 32073 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_24 : (List.range' 32098 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_25 : (List.range' 32124 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_26 : (List.range' 32155 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_27 : (List.range' 32176 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_28 : (List.range' 32205 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_29 : (List.range' 32235 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_30 : (List.range' 32263 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_31 : (List.range' 32298 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_32 : (List.range' 32306 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_33 : (List.range' 32317 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_34 : (List.range' 32335 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_35 : (List.range' 32363 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_36 : (List.range' 32376 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_37 : (List.range' 32388 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_38 : (List.range' 32407 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_39 : (List.range' 32417 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_40 : (List.range' 32437 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_41 : (List.range' 32451 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_42 : (List.range' 32480 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_43 : (List.range' 32496 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_44 : (List.range' 32502 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_45 : (List.range' 32504 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_46 : (List.range' 32520 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_47 : (List.range' 32544 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_48 : (List.range' 32568 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_49 : (List.range' 32584 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_50 : (List.range' 32606 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p33_51 : (List.range' 32617 18).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q33_0 : (List.range' 31617 9).all (C15.nodeOK G15) = true :=
  p33_0

theorem q33_1 : (List.range' 31617 24).all (C15.nodeOK G15) = true :=
  all_comb q33_0 p33_1 (by norm_num) (by norm_num)

theorem q33_2 : (List.range' 31617 46).all (C15.nodeOK G15) = true :=
  all_comb q33_1 p33_2 (by norm_num) (by norm_num)

theorem q33_3 : (List.range' 31617 70).all (C15.nodeOK G15) = true :=
  all_comb q33_2 p33_3 (by norm_num) (by norm_num)

theorem q33_4 : (List.range' 31617 95).all (C15.nodeOK G15) = true :=
  all_comb q33_3 p33_4 (by norm_num) (by norm_num)

theorem q33_5 : (List.range' 31617 112).all (C15.nodeOK G15) = true :=
  all_comb q33_4 p33_5 (by norm_num) (by norm_num)

theorem q33_6 : (List.range' 31617 120).all (C15.nodeOK G15) = true :=
  all_comb q33_5 p33_6 (by norm_num) (by norm_num)

theorem q33_7 : (List.range' 31617 143).all (C15.nodeOK G15) = true :=
  all_comb q33_6 p33_7 (by norm_num) (by norm_num)

theorem q33_8 : (List.range' 31617 164).all (C15.nodeOK G15) = true :=
  all_comb q33_7 p33_8 (by norm_num) (by norm_num)

theorem q33_9 : (List.range' 31617 187).all (C15.nodeOK G15) = true :=
  all_comb q33_8 p33_9 (by norm_num) (by norm_num)

theorem q33_10 : (List.range' 31617 202).all (C15.nodeOK G15) = true :=
  all_comb q33_9 p33_10 (by norm_num) (by norm_num)

theorem q33_11 : (List.range' 31617 241).all (C15.nodeOK G15) = true :=
  all_comb q33_10 p33_11 (by norm_num) (by norm_num)

theorem q33_12 : (List.range' 31617 250).all (C15.nodeOK G15) = true :=
  all_comb q33_11 p33_12 (by norm_num) (by norm_num)

theorem q33_13 : (List.range' 31617 270).all (C15.nodeOK G15) = true :=
  all_comb q33_12 p33_13 (by norm_num) (by norm_num)

theorem q33_14 : (List.range' 31617 285).all (C15.nodeOK G15) = true :=
  all_comb q33_13 p33_14 (by norm_num) (by norm_num)

theorem q33_15 : (List.range' 31617 300).all (C15.nodeOK G15) = true :=
  all_comb q33_14 p33_15 (by norm_num) (by norm_num)

theorem q33_16 : (List.range' 31617 310).all (C15.nodeOK G15) = true :=
  all_comb q33_15 p33_16 (by norm_num) (by norm_num)

theorem q33_17 : (List.range' 31617 330).all (C15.nodeOK G15) = true :=
  all_comb q33_16 p33_17 (by norm_num) (by norm_num)

theorem q33_18 : (List.range' 31617 357).all (C15.nodeOK G15) = true :=
  all_comb q33_17 p33_18 (by norm_num) (by norm_num)

theorem q33_19 : (List.range' 31617 378).all (C15.nodeOK G15) = true :=
  all_comb q33_18 p33_19 (by norm_num) (by norm_num)

theorem q33_20 : (List.range' 31617 403).all (C15.nodeOK G15) = true :=
  all_comb q33_19 p33_20 (by norm_num) (by norm_num)

theorem q33_21 : (List.range' 31617 424).all (C15.nodeOK G15) = true :=
  all_comb q33_20 p33_21 (by norm_num) (by norm_num)

theorem q33_22 : (List.range' 31617 456).all (C15.nodeOK G15) = true :=
  all_comb q33_21 p33_22 (by norm_num) (by norm_num)

theorem q33_23 : (List.range' 31617 481).all (C15.nodeOK G15) = true :=
  all_comb q33_22 p33_23 (by norm_num) (by norm_num)

theorem q33_24 : (List.range' 31617 507).all (C15.nodeOK G15) = true :=
  all_comb q33_23 p33_24 (by norm_num) (by norm_num)

theorem q33_25 : (List.range' 31617 538).all (C15.nodeOK G15) = true :=
  all_comb q33_24 p33_25 (by norm_num) (by norm_num)

theorem q33_26 : (List.range' 31617 559).all (C15.nodeOK G15) = true :=
  all_comb q33_25 p33_26 (by norm_num) (by norm_num)

theorem q33_27 : (List.range' 31617 588).all (C15.nodeOK G15) = true :=
  all_comb q33_26 p33_27 (by norm_num) (by norm_num)

theorem q33_28 : (List.range' 31617 618).all (C15.nodeOK G15) = true :=
  all_comb q33_27 p33_28 (by norm_num) (by norm_num)

theorem q33_29 : (List.range' 31617 646).all (C15.nodeOK G15) = true :=
  all_comb q33_28 p33_29 (by norm_num) (by norm_num)

theorem q33_30 : (List.range' 31617 681).all (C15.nodeOK G15) = true :=
  all_comb q33_29 p33_30 (by norm_num) (by norm_num)

theorem q33_31 : (List.range' 31617 689).all (C15.nodeOK G15) = true :=
  all_comb q33_30 p33_31 (by norm_num) (by norm_num)

theorem q33_32 : (List.range' 31617 700).all (C15.nodeOK G15) = true :=
  all_comb q33_31 p33_32 (by norm_num) (by norm_num)

theorem q33_33 : (List.range' 31617 718).all (C15.nodeOK G15) = true :=
  all_comb q33_32 p33_33 (by norm_num) (by norm_num)

theorem q33_34 : (List.range' 31617 746).all (C15.nodeOK G15) = true :=
  all_comb q33_33 p33_34 (by norm_num) (by norm_num)

theorem q33_35 : (List.range' 31617 759).all (C15.nodeOK G15) = true :=
  all_comb q33_34 p33_35 (by norm_num) (by norm_num)

theorem q33_36 : (List.range' 31617 771).all (C15.nodeOK G15) = true :=
  all_comb q33_35 p33_36 (by norm_num) (by norm_num)

theorem q33_37 : (List.range' 31617 790).all (C15.nodeOK G15) = true :=
  all_comb q33_36 p33_37 (by norm_num) (by norm_num)

theorem q33_38 : (List.range' 31617 800).all (C15.nodeOK G15) = true :=
  all_comb q33_37 p33_38 (by norm_num) (by norm_num)

theorem q33_39 : (List.range' 31617 820).all (C15.nodeOK G15) = true :=
  all_comb q33_38 p33_39 (by norm_num) (by norm_num)

theorem q33_40 : (List.range' 31617 834).all (C15.nodeOK G15) = true :=
  all_comb q33_39 p33_40 (by norm_num) (by norm_num)

theorem q33_41 : (List.range' 31617 863).all (C15.nodeOK G15) = true :=
  all_comb q33_40 p33_41 (by norm_num) (by norm_num)

theorem q33_42 : (List.range' 31617 879).all (C15.nodeOK G15) = true :=
  all_comb q33_41 p33_42 (by norm_num) (by norm_num)

theorem q33_43 : (List.range' 31617 885).all (C15.nodeOK G15) = true :=
  all_comb q33_42 p33_43 (by norm_num) (by norm_num)

theorem q33_44 : (List.range' 31617 887).all (C15.nodeOK G15) = true :=
  all_comb q33_43 p33_44 (by norm_num) (by norm_num)

theorem q33_45 : (List.range' 31617 903).all (C15.nodeOK G15) = true :=
  all_comb q33_44 p33_45 (by norm_num) (by norm_num)

theorem q33_46 : (List.range' 31617 927).all (C15.nodeOK G15) = true :=
  all_comb q33_45 p33_46 (by norm_num) (by norm_num)

theorem q33_47 : (List.range' 31617 951).all (C15.nodeOK G15) = true :=
  all_comb q33_46 p33_47 (by norm_num) (by norm_num)

theorem q33_48 : (List.range' 31617 967).all (C15.nodeOK G15) = true :=
  all_comb q33_47 p33_48 (by norm_num) (by norm_num)

theorem q33_49 : (List.range' 31617 989).all (C15.nodeOK G15) = true :=
  all_comb q33_48 p33_49 (by norm_num) (by norm_num)

theorem q33_50 : (List.range' 31617 1000).all (C15.nodeOK G15) = true :=
  all_comb q33_49 p33_50 (by norm_num) (by norm_num)

theorem q33_51 : (List.range' 31617 1018).all (C15.nodeOK G15) = true :=
  all_comb q33_50 p33_51 (by norm_num) (by norm_num)

theorem ok33 : (List.range' 31617 1018).all (C15.nodeOK G15) = true :=
  q33_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
