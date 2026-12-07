/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 10052..11196. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p12_0 : (List.range' 10052 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_1 : (List.range' 10071 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_2 : (List.range' 10088 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_3 : (List.range' 10105 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_4 : (List.range' 10134 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_5 : (List.range' 10157 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_6 : (List.range' 10188 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_7 : (List.range' 10197 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_8 : (List.range' 10211 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_9 : (List.range' 10235 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_10 : (List.range' 10260 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_11 : (List.range' 10283 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_12 : (List.range' 10297 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_13 : (List.range' 10314 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_14 : (List.range' 10333 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_15 : (List.range' 10350 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_16 : (List.range' 10374 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_17 : (List.range' 10397 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_18 : (List.range' 10415 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_19 : (List.range' 10438 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_20 : (List.range' 10456 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_21 : (List.range' 10464 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_22 : (List.range' 10489 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_23 : (List.range' 10505 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_24 : (List.range' 10520 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_25 : (List.range' 10538 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_26 : (List.range' 10557 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_27 : (List.range' 10570 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_28 : (List.range' 10591 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_29 : (List.range' 10608 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_30 : (List.range' 10629 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_31 : (List.range' 10655 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_32 : (List.range' 10678 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_33 : (List.range' 10706 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_34 : (List.range' 10728 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_35 : (List.range' 10767 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_36 : (List.range' 10792 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_37 : (List.range' 10811 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_38 : (List.range' 10831 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_39 : (List.range' 10857 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_40 : (List.range' 10884 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_41 : (List.range' 10910 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_42 : (List.range' 10934 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_43 : (List.range' 10964 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_44 : (List.range' 10988 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_45 : (List.range' 11017 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_46 : (List.range' 11048 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_47 : (List.range' 11082 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_48 : (List.range' 11123 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_49 : (List.range' 11152 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_50 : (List.range' 11168 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_51 : (List.range' 11186 11).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q12_0 : (List.range' 10052 19).all (C15.nodeOK G15) = true :=
  p12_0

theorem q12_1 : (List.range' 10052 36).all (C15.nodeOK G15) = true :=
  all_comb q12_0 p12_1 (by norm_num) (by norm_num)

theorem q12_2 : (List.range' 10052 53).all (C15.nodeOK G15) = true :=
  all_comb q12_1 p12_2 (by norm_num) (by norm_num)

theorem q12_3 : (List.range' 10052 82).all (C15.nodeOK G15) = true :=
  all_comb q12_2 p12_3 (by norm_num) (by norm_num)

theorem q12_4 : (List.range' 10052 105).all (C15.nodeOK G15) = true :=
  all_comb q12_3 p12_4 (by norm_num) (by norm_num)

theorem q12_5 : (List.range' 10052 136).all (C15.nodeOK G15) = true :=
  all_comb q12_4 p12_5 (by norm_num) (by norm_num)

theorem q12_6 : (List.range' 10052 145).all (C15.nodeOK G15) = true :=
  all_comb q12_5 p12_6 (by norm_num) (by norm_num)

theorem q12_7 : (List.range' 10052 159).all (C15.nodeOK G15) = true :=
  all_comb q12_6 p12_7 (by norm_num) (by norm_num)

theorem q12_8 : (List.range' 10052 183).all (C15.nodeOK G15) = true :=
  all_comb q12_7 p12_8 (by norm_num) (by norm_num)

theorem q12_9 : (List.range' 10052 208).all (C15.nodeOK G15) = true :=
  all_comb q12_8 p12_9 (by norm_num) (by norm_num)

theorem q12_10 : (List.range' 10052 231).all (C15.nodeOK G15) = true :=
  all_comb q12_9 p12_10 (by norm_num) (by norm_num)

theorem q12_11 : (List.range' 10052 245).all (C15.nodeOK G15) = true :=
  all_comb q12_10 p12_11 (by norm_num) (by norm_num)

theorem q12_12 : (List.range' 10052 262).all (C15.nodeOK G15) = true :=
  all_comb q12_11 p12_12 (by norm_num) (by norm_num)

theorem q12_13 : (List.range' 10052 281).all (C15.nodeOK G15) = true :=
  all_comb q12_12 p12_13 (by norm_num) (by norm_num)

theorem q12_14 : (List.range' 10052 298).all (C15.nodeOK G15) = true :=
  all_comb q12_13 p12_14 (by norm_num) (by norm_num)

theorem q12_15 : (List.range' 10052 322).all (C15.nodeOK G15) = true :=
  all_comb q12_14 p12_15 (by norm_num) (by norm_num)

theorem q12_16 : (List.range' 10052 345).all (C15.nodeOK G15) = true :=
  all_comb q12_15 p12_16 (by norm_num) (by norm_num)

theorem q12_17 : (List.range' 10052 363).all (C15.nodeOK G15) = true :=
  all_comb q12_16 p12_17 (by norm_num) (by norm_num)

theorem q12_18 : (List.range' 10052 386).all (C15.nodeOK G15) = true :=
  all_comb q12_17 p12_18 (by norm_num) (by norm_num)

theorem q12_19 : (List.range' 10052 404).all (C15.nodeOK G15) = true :=
  all_comb q12_18 p12_19 (by norm_num) (by norm_num)

theorem q12_20 : (List.range' 10052 412).all (C15.nodeOK G15) = true :=
  all_comb q12_19 p12_20 (by norm_num) (by norm_num)

theorem q12_21 : (List.range' 10052 437).all (C15.nodeOK G15) = true :=
  all_comb q12_20 p12_21 (by norm_num) (by norm_num)

theorem q12_22 : (List.range' 10052 453).all (C15.nodeOK G15) = true :=
  all_comb q12_21 p12_22 (by norm_num) (by norm_num)

theorem q12_23 : (List.range' 10052 468).all (C15.nodeOK G15) = true :=
  all_comb q12_22 p12_23 (by norm_num) (by norm_num)

theorem q12_24 : (List.range' 10052 486).all (C15.nodeOK G15) = true :=
  all_comb q12_23 p12_24 (by norm_num) (by norm_num)

theorem q12_25 : (List.range' 10052 505).all (C15.nodeOK G15) = true :=
  all_comb q12_24 p12_25 (by norm_num) (by norm_num)

theorem q12_26 : (List.range' 10052 518).all (C15.nodeOK G15) = true :=
  all_comb q12_25 p12_26 (by norm_num) (by norm_num)

theorem q12_27 : (List.range' 10052 539).all (C15.nodeOK G15) = true :=
  all_comb q12_26 p12_27 (by norm_num) (by norm_num)

theorem q12_28 : (List.range' 10052 556).all (C15.nodeOK G15) = true :=
  all_comb q12_27 p12_28 (by norm_num) (by norm_num)

theorem q12_29 : (List.range' 10052 577).all (C15.nodeOK G15) = true :=
  all_comb q12_28 p12_29 (by norm_num) (by norm_num)

theorem q12_30 : (List.range' 10052 603).all (C15.nodeOK G15) = true :=
  all_comb q12_29 p12_30 (by norm_num) (by norm_num)

theorem q12_31 : (List.range' 10052 626).all (C15.nodeOK G15) = true :=
  all_comb q12_30 p12_31 (by norm_num) (by norm_num)

theorem q12_32 : (List.range' 10052 654).all (C15.nodeOK G15) = true :=
  all_comb q12_31 p12_32 (by norm_num) (by norm_num)

theorem q12_33 : (List.range' 10052 676).all (C15.nodeOK G15) = true :=
  all_comb q12_32 p12_33 (by norm_num) (by norm_num)

theorem q12_34 : (List.range' 10052 715).all (C15.nodeOK G15) = true :=
  all_comb q12_33 p12_34 (by norm_num) (by norm_num)

theorem q12_35 : (List.range' 10052 740).all (C15.nodeOK G15) = true :=
  all_comb q12_34 p12_35 (by norm_num) (by norm_num)

theorem q12_36 : (List.range' 10052 759).all (C15.nodeOK G15) = true :=
  all_comb q12_35 p12_36 (by norm_num) (by norm_num)

theorem q12_37 : (List.range' 10052 779).all (C15.nodeOK G15) = true :=
  all_comb q12_36 p12_37 (by norm_num) (by norm_num)

theorem q12_38 : (List.range' 10052 805).all (C15.nodeOK G15) = true :=
  all_comb q12_37 p12_38 (by norm_num) (by norm_num)

theorem q12_39 : (List.range' 10052 832).all (C15.nodeOK G15) = true :=
  all_comb q12_38 p12_39 (by norm_num) (by norm_num)

theorem q12_40 : (List.range' 10052 858).all (C15.nodeOK G15) = true :=
  all_comb q12_39 p12_40 (by norm_num) (by norm_num)

theorem q12_41 : (List.range' 10052 882).all (C15.nodeOK G15) = true :=
  all_comb q12_40 p12_41 (by norm_num) (by norm_num)

theorem q12_42 : (List.range' 10052 912).all (C15.nodeOK G15) = true :=
  all_comb q12_41 p12_42 (by norm_num) (by norm_num)

theorem q12_43 : (List.range' 10052 936).all (C15.nodeOK G15) = true :=
  all_comb q12_42 p12_43 (by norm_num) (by norm_num)

theorem q12_44 : (List.range' 10052 965).all (C15.nodeOK G15) = true :=
  all_comb q12_43 p12_44 (by norm_num) (by norm_num)

theorem q12_45 : (List.range' 10052 996).all (C15.nodeOK G15) = true :=
  all_comb q12_44 p12_45 (by norm_num) (by norm_num)

theorem q12_46 : (List.range' 10052 1030).all (C15.nodeOK G15) = true :=
  all_comb q12_45 p12_46 (by norm_num) (by norm_num)

theorem q12_47 : (List.range' 10052 1071).all (C15.nodeOK G15) = true :=
  all_comb q12_46 p12_47 (by norm_num) (by norm_num)

theorem q12_48 : (List.range' 10052 1100).all (C15.nodeOK G15) = true :=
  all_comb q12_47 p12_48 (by norm_num) (by norm_num)

theorem q12_49 : (List.range' 10052 1116).all (C15.nodeOK G15) = true :=
  all_comb q12_48 p12_49 (by norm_num) (by norm_num)

theorem q12_50 : (List.range' 10052 1134).all (C15.nodeOK G15) = true :=
  all_comb q12_49 p12_50 (by norm_num) (by norm_num)

theorem q12_51 : (List.range' 10052 1145).all (C15.nodeOK G15) = true :=
  all_comb q12_50 p12_51 (by norm_num) (by norm_num)

theorem ok12 : (List.range' 10052 1145).all (C15.nodeOK G15) = true :=
  q12_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
