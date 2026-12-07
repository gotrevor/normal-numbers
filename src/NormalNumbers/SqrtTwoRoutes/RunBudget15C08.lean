/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 6524..7550. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p08_0 : (List.range' 6524 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_1 : (List.range' 6557 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_2 : (List.range' 6588 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_3 : (List.range' 6608 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_4 : (List.range' 6629 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_5 : (List.range' 6645 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_6 : (List.range' 6662 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_7 : (List.range' 6687 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_8 : (List.range' 6703 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_9 : (List.range' 6735 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_10 : (List.range' 6758 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_11 : (List.range' 6775 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_12 : (List.range' 6800 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_13 : (List.range' 6822 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_14 : (List.range' 6843 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_15 : (List.range' 6871 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_16 : (List.range' 6893 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_17 : (List.range' 6927 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_18 : (List.range' 6955 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_19 : (List.range' 6968 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_20 : (List.range' 6986 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_21 : (List.range' 7007 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_22 : (List.range' 7016 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_23 : (List.range' 7031 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_24 : (List.range' 7054 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_25 : (List.range' 7068 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_26 : (List.range' 7086 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_27 : (List.range' 7116 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_28 : (List.range' 7136 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_29 : (List.range' 7160 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_30 : (List.range' 7175 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_31 : (List.range' 7182 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_32 : (List.range' 7202 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_33 : (List.range' 7211 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_34 : (List.range' 7226 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_35 : (List.range' 7258 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_36 : (List.range' 7277 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_37 : (List.range' 7299 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_38 : (List.range' 7318 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_39 : (List.range' 7336 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_40 : (List.range' 7340 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_41 : (List.range' 7351 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_42 : (List.range' 7380 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_43 : (List.range' 7400 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_44 : (List.range' 7420 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_45 : (List.range' 7439 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_46 : (List.range' 7457 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_47 : (List.range' 7475 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_48 : (List.range' 7493 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_49 : (List.range' 7511 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_50 : (List.range' 7531 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_51 : (List.range' 7550 1).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q08_0 : (List.range' 6524 33).all (C15.nodeOK G15) = true :=
  p08_0

theorem q08_1 : (List.range' 6524 64).all (C15.nodeOK G15) = true :=
  all_comb q08_0 p08_1 (by norm_num) (by norm_num)

theorem q08_2 : (List.range' 6524 84).all (C15.nodeOK G15) = true :=
  all_comb q08_1 p08_2 (by norm_num) (by norm_num)

theorem q08_3 : (List.range' 6524 105).all (C15.nodeOK G15) = true :=
  all_comb q08_2 p08_3 (by norm_num) (by norm_num)

theorem q08_4 : (List.range' 6524 121).all (C15.nodeOK G15) = true :=
  all_comb q08_3 p08_4 (by norm_num) (by norm_num)

theorem q08_5 : (List.range' 6524 138).all (C15.nodeOK G15) = true :=
  all_comb q08_4 p08_5 (by norm_num) (by norm_num)

theorem q08_6 : (List.range' 6524 163).all (C15.nodeOK G15) = true :=
  all_comb q08_5 p08_6 (by norm_num) (by norm_num)

theorem q08_7 : (List.range' 6524 179).all (C15.nodeOK G15) = true :=
  all_comb q08_6 p08_7 (by norm_num) (by norm_num)

theorem q08_8 : (List.range' 6524 211).all (C15.nodeOK G15) = true :=
  all_comb q08_7 p08_8 (by norm_num) (by norm_num)

theorem q08_9 : (List.range' 6524 234).all (C15.nodeOK G15) = true :=
  all_comb q08_8 p08_9 (by norm_num) (by norm_num)

theorem q08_10 : (List.range' 6524 251).all (C15.nodeOK G15) = true :=
  all_comb q08_9 p08_10 (by norm_num) (by norm_num)

theorem q08_11 : (List.range' 6524 276).all (C15.nodeOK G15) = true :=
  all_comb q08_10 p08_11 (by norm_num) (by norm_num)

theorem q08_12 : (List.range' 6524 298).all (C15.nodeOK G15) = true :=
  all_comb q08_11 p08_12 (by norm_num) (by norm_num)

theorem q08_13 : (List.range' 6524 319).all (C15.nodeOK G15) = true :=
  all_comb q08_12 p08_13 (by norm_num) (by norm_num)

theorem q08_14 : (List.range' 6524 347).all (C15.nodeOK G15) = true :=
  all_comb q08_13 p08_14 (by norm_num) (by norm_num)

theorem q08_15 : (List.range' 6524 369).all (C15.nodeOK G15) = true :=
  all_comb q08_14 p08_15 (by norm_num) (by norm_num)

theorem q08_16 : (List.range' 6524 403).all (C15.nodeOK G15) = true :=
  all_comb q08_15 p08_16 (by norm_num) (by norm_num)

theorem q08_17 : (List.range' 6524 431).all (C15.nodeOK G15) = true :=
  all_comb q08_16 p08_17 (by norm_num) (by norm_num)

theorem q08_18 : (List.range' 6524 444).all (C15.nodeOK G15) = true :=
  all_comb q08_17 p08_18 (by norm_num) (by norm_num)

theorem q08_19 : (List.range' 6524 462).all (C15.nodeOK G15) = true :=
  all_comb q08_18 p08_19 (by norm_num) (by norm_num)

theorem q08_20 : (List.range' 6524 483).all (C15.nodeOK G15) = true :=
  all_comb q08_19 p08_20 (by norm_num) (by norm_num)

theorem q08_21 : (List.range' 6524 492).all (C15.nodeOK G15) = true :=
  all_comb q08_20 p08_21 (by norm_num) (by norm_num)

theorem q08_22 : (List.range' 6524 507).all (C15.nodeOK G15) = true :=
  all_comb q08_21 p08_22 (by norm_num) (by norm_num)

theorem q08_23 : (List.range' 6524 530).all (C15.nodeOK G15) = true :=
  all_comb q08_22 p08_23 (by norm_num) (by norm_num)

theorem q08_24 : (List.range' 6524 544).all (C15.nodeOK G15) = true :=
  all_comb q08_23 p08_24 (by norm_num) (by norm_num)

theorem q08_25 : (List.range' 6524 562).all (C15.nodeOK G15) = true :=
  all_comb q08_24 p08_25 (by norm_num) (by norm_num)

theorem q08_26 : (List.range' 6524 592).all (C15.nodeOK G15) = true :=
  all_comb q08_25 p08_26 (by norm_num) (by norm_num)

theorem q08_27 : (List.range' 6524 612).all (C15.nodeOK G15) = true :=
  all_comb q08_26 p08_27 (by norm_num) (by norm_num)

theorem q08_28 : (List.range' 6524 636).all (C15.nodeOK G15) = true :=
  all_comb q08_27 p08_28 (by norm_num) (by norm_num)

theorem q08_29 : (List.range' 6524 651).all (C15.nodeOK G15) = true :=
  all_comb q08_28 p08_29 (by norm_num) (by norm_num)

theorem q08_30 : (List.range' 6524 658).all (C15.nodeOK G15) = true :=
  all_comb q08_29 p08_30 (by norm_num) (by norm_num)

theorem q08_31 : (List.range' 6524 678).all (C15.nodeOK G15) = true :=
  all_comb q08_30 p08_31 (by norm_num) (by norm_num)

theorem q08_32 : (List.range' 6524 687).all (C15.nodeOK G15) = true :=
  all_comb q08_31 p08_32 (by norm_num) (by norm_num)

theorem q08_33 : (List.range' 6524 702).all (C15.nodeOK G15) = true :=
  all_comb q08_32 p08_33 (by norm_num) (by norm_num)

theorem q08_34 : (List.range' 6524 734).all (C15.nodeOK G15) = true :=
  all_comb q08_33 p08_34 (by norm_num) (by norm_num)

theorem q08_35 : (List.range' 6524 753).all (C15.nodeOK G15) = true :=
  all_comb q08_34 p08_35 (by norm_num) (by norm_num)

theorem q08_36 : (List.range' 6524 775).all (C15.nodeOK G15) = true :=
  all_comb q08_35 p08_36 (by norm_num) (by norm_num)

theorem q08_37 : (List.range' 6524 794).all (C15.nodeOK G15) = true :=
  all_comb q08_36 p08_37 (by norm_num) (by norm_num)

theorem q08_38 : (List.range' 6524 812).all (C15.nodeOK G15) = true :=
  all_comb q08_37 p08_38 (by norm_num) (by norm_num)

theorem q08_39 : (List.range' 6524 816).all (C15.nodeOK G15) = true :=
  all_comb q08_38 p08_39 (by norm_num) (by norm_num)

theorem q08_40 : (List.range' 6524 827).all (C15.nodeOK G15) = true :=
  all_comb q08_39 p08_40 (by norm_num) (by norm_num)

theorem q08_41 : (List.range' 6524 856).all (C15.nodeOK G15) = true :=
  all_comb q08_40 p08_41 (by norm_num) (by norm_num)

theorem q08_42 : (List.range' 6524 876).all (C15.nodeOK G15) = true :=
  all_comb q08_41 p08_42 (by norm_num) (by norm_num)

theorem q08_43 : (List.range' 6524 896).all (C15.nodeOK G15) = true :=
  all_comb q08_42 p08_43 (by norm_num) (by norm_num)

theorem q08_44 : (List.range' 6524 915).all (C15.nodeOK G15) = true :=
  all_comb q08_43 p08_44 (by norm_num) (by norm_num)

theorem q08_45 : (List.range' 6524 933).all (C15.nodeOK G15) = true :=
  all_comb q08_44 p08_45 (by norm_num) (by norm_num)

theorem q08_46 : (List.range' 6524 951).all (C15.nodeOK G15) = true :=
  all_comb q08_45 p08_46 (by norm_num) (by norm_num)

theorem q08_47 : (List.range' 6524 969).all (C15.nodeOK G15) = true :=
  all_comb q08_46 p08_47 (by norm_num) (by norm_num)

theorem q08_48 : (List.range' 6524 987).all (C15.nodeOK G15) = true :=
  all_comb q08_47 p08_48 (by norm_num) (by norm_num)

theorem q08_49 : (List.range' 6524 1007).all (C15.nodeOK G15) = true :=
  all_comb q08_48 p08_49 (by norm_num) (by norm_num)

theorem q08_50 : (List.range' 6524 1026).all (C15.nodeOK G15) = true :=
  all_comb q08_49 p08_50 (by norm_num) (by norm_num)

theorem q08_51 : (List.range' 6524 1027).all (C15.nodeOK G15) = true :=
  all_comb q08_50 p08_51 (by norm_num) (by norm_num)

theorem ok08 : (List.range' 6524 1027).all (C15.nodeOK G15) = true :=
  q08_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
