/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 13793..14876. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p16_0 : (List.range' 13793 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_1 : (List.range' 13816 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_2 : (List.range' 13830 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_3 : (List.range' 13843 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_4 : (List.range' 13851 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_5 : (List.range' 13861 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_6 : (List.range' 13884 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_7 : (List.range' 13909 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_8 : (List.range' 13934 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_9 : (List.range' 13971 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_10 : (List.range' 14003 38).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_11 : (List.range' 14041 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_12 : (List.range' 14072 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_13 : (List.range' 14116 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_14 : (List.range' 14127 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_15 : (List.range' 14142 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_16 : (List.range' 14162 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_17 : (List.range' 14174 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_18 : (List.range' 14192 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_19 : (List.range' 14220 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_20 : (List.range' 14235 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_21 : (List.range' 14254 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_22 : (List.range' 14286 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_23 : (List.range' 14313 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_24 : (List.range' 14331 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_25 : (List.range' 14359 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_26 : (List.range' 14380 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_27 : (List.range' 14400 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_28 : (List.range' 14430 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_29 : (List.range' 14445 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_30 : (List.range' 14456 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_31 : (List.range' 14458 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_32 : (List.range' 14476 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_33 : (List.range' 14510 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_34 : (List.range' 14532 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_35 : (List.range' 14556 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_36 : (List.range' 14565 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_37 : (List.range' 14593 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_38 : (List.range' 14613 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_39 : (List.range' 14636 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_40 : (List.range' 14645 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_41 : (List.range' 14669 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_42 : (List.range' 14705 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_43 : (List.range' 14728 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_44 : (List.range' 14748 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_45 : (List.range' 14773 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_46 : (List.range' 14789 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_47 : (List.range' 14803 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_48 : (List.range' 14822 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_49 : (List.range' 14845 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p16_50 : (List.range' 14857 20).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q16_0 : (List.range' 13793 23).all (C15.nodeOK G15) = true :=
  p16_0

theorem q16_1 : (List.range' 13793 37).all (C15.nodeOK G15) = true :=
  all_comb q16_0 p16_1 (by norm_num) (by norm_num)

theorem q16_2 : (List.range' 13793 50).all (C15.nodeOK G15) = true :=
  all_comb q16_1 p16_2 (by norm_num) (by norm_num)

theorem q16_3 : (List.range' 13793 58).all (C15.nodeOK G15) = true :=
  all_comb q16_2 p16_3 (by norm_num) (by norm_num)

theorem q16_4 : (List.range' 13793 68).all (C15.nodeOK G15) = true :=
  all_comb q16_3 p16_4 (by norm_num) (by norm_num)

theorem q16_5 : (List.range' 13793 91).all (C15.nodeOK G15) = true :=
  all_comb q16_4 p16_5 (by norm_num) (by norm_num)

theorem q16_6 : (List.range' 13793 116).all (C15.nodeOK G15) = true :=
  all_comb q16_5 p16_6 (by norm_num) (by norm_num)

theorem q16_7 : (List.range' 13793 141).all (C15.nodeOK G15) = true :=
  all_comb q16_6 p16_7 (by norm_num) (by norm_num)

theorem q16_8 : (List.range' 13793 178).all (C15.nodeOK G15) = true :=
  all_comb q16_7 p16_8 (by norm_num) (by norm_num)

theorem q16_9 : (List.range' 13793 210).all (C15.nodeOK G15) = true :=
  all_comb q16_8 p16_9 (by norm_num) (by norm_num)

theorem q16_10 : (List.range' 13793 248).all (C15.nodeOK G15) = true :=
  all_comb q16_9 p16_10 (by norm_num) (by norm_num)

theorem q16_11 : (List.range' 13793 279).all (C15.nodeOK G15) = true :=
  all_comb q16_10 p16_11 (by norm_num) (by norm_num)

theorem q16_12 : (List.range' 13793 323).all (C15.nodeOK G15) = true :=
  all_comb q16_11 p16_12 (by norm_num) (by norm_num)

theorem q16_13 : (List.range' 13793 334).all (C15.nodeOK G15) = true :=
  all_comb q16_12 p16_13 (by norm_num) (by norm_num)

theorem q16_14 : (List.range' 13793 349).all (C15.nodeOK G15) = true :=
  all_comb q16_13 p16_14 (by norm_num) (by norm_num)

theorem q16_15 : (List.range' 13793 369).all (C15.nodeOK G15) = true :=
  all_comb q16_14 p16_15 (by norm_num) (by norm_num)

theorem q16_16 : (List.range' 13793 381).all (C15.nodeOK G15) = true :=
  all_comb q16_15 p16_16 (by norm_num) (by norm_num)

theorem q16_17 : (List.range' 13793 399).all (C15.nodeOK G15) = true :=
  all_comb q16_16 p16_17 (by norm_num) (by norm_num)

theorem q16_18 : (List.range' 13793 427).all (C15.nodeOK G15) = true :=
  all_comb q16_17 p16_18 (by norm_num) (by norm_num)

theorem q16_19 : (List.range' 13793 442).all (C15.nodeOK G15) = true :=
  all_comb q16_18 p16_19 (by norm_num) (by norm_num)

theorem q16_20 : (List.range' 13793 461).all (C15.nodeOK G15) = true :=
  all_comb q16_19 p16_20 (by norm_num) (by norm_num)

theorem q16_21 : (List.range' 13793 493).all (C15.nodeOK G15) = true :=
  all_comb q16_20 p16_21 (by norm_num) (by norm_num)

theorem q16_22 : (List.range' 13793 520).all (C15.nodeOK G15) = true :=
  all_comb q16_21 p16_22 (by norm_num) (by norm_num)

theorem q16_23 : (List.range' 13793 538).all (C15.nodeOK G15) = true :=
  all_comb q16_22 p16_23 (by norm_num) (by norm_num)

theorem q16_24 : (List.range' 13793 566).all (C15.nodeOK G15) = true :=
  all_comb q16_23 p16_24 (by norm_num) (by norm_num)

theorem q16_25 : (List.range' 13793 587).all (C15.nodeOK G15) = true :=
  all_comb q16_24 p16_25 (by norm_num) (by norm_num)

theorem q16_26 : (List.range' 13793 607).all (C15.nodeOK G15) = true :=
  all_comb q16_25 p16_26 (by norm_num) (by norm_num)

theorem q16_27 : (List.range' 13793 637).all (C15.nodeOK G15) = true :=
  all_comb q16_26 p16_27 (by norm_num) (by norm_num)

theorem q16_28 : (List.range' 13793 652).all (C15.nodeOK G15) = true :=
  all_comb q16_27 p16_28 (by norm_num) (by norm_num)

theorem q16_29 : (List.range' 13793 663).all (C15.nodeOK G15) = true :=
  all_comb q16_28 p16_29 (by norm_num) (by norm_num)

theorem q16_30 : (List.range' 13793 665).all (C15.nodeOK G15) = true :=
  all_comb q16_29 p16_30 (by norm_num) (by norm_num)

theorem q16_31 : (List.range' 13793 683).all (C15.nodeOK G15) = true :=
  all_comb q16_30 p16_31 (by norm_num) (by norm_num)

theorem q16_32 : (List.range' 13793 717).all (C15.nodeOK G15) = true :=
  all_comb q16_31 p16_32 (by norm_num) (by norm_num)

theorem q16_33 : (List.range' 13793 739).all (C15.nodeOK G15) = true :=
  all_comb q16_32 p16_33 (by norm_num) (by norm_num)

theorem q16_34 : (List.range' 13793 763).all (C15.nodeOK G15) = true :=
  all_comb q16_33 p16_34 (by norm_num) (by norm_num)

theorem q16_35 : (List.range' 13793 772).all (C15.nodeOK G15) = true :=
  all_comb q16_34 p16_35 (by norm_num) (by norm_num)

theorem q16_36 : (List.range' 13793 800).all (C15.nodeOK G15) = true :=
  all_comb q16_35 p16_36 (by norm_num) (by norm_num)

theorem q16_37 : (List.range' 13793 820).all (C15.nodeOK G15) = true :=
  all_comb q16_36 p16_37 (by norm_num) (by norm_num)

theorem q16_38 : (List.range' 13793 843).all (C15.nodeOK G15) = true :=
  all_comb q16_37 p16_38 (by norm_num) (by norm_num)

theorem q16_39 : (List.range' 13793 852).all (C15.nodeOK G15) = true :=
  all_comb q16_38 p16_39 (by norm_num) (by norm_num)

theorem q16_40 : (List.range' 13793 876).all (C15.nodeOK G15) = true :=
  all_comb q16_39 p16_40 (by norm_num) (by norm_num)

theorem q16_41 : (List.range' 13793 912).all (C15.nodeOK G15) = true :=
  all_comb q16_40 p16_41 (by norm_num) (by norm_num)

theorem q16_42 : (List.range' 13793 935).all (C15.nodeOK G15) = true :=
  all_comb q16_41 p16_42 (by norm_num) (by norm_num)

theorem q16_43 : (List.range' 13793 955).all (C15.nodeOK G15) = true :=
  all_comb q16_42 p16_43 (by norm_num) (by norm_num)

theorem q16_44 : (List.range' 13793 980).all (C15.nodeOK G15) = true :=
  all_comb q16_43 p16_44 (by norm_num) (by norm_num)

theorem q16_45 : (List.range' 13793 996).all (C15.nodeOK G15) = true :=
  all_comb q16_44 p16_45 (by norm_num) (by norm_num)

theorem q16_46 : (List.range' 13793 1010).all (C15.nodeOK G15) = true :=
  all_comb q16_45 p16_46 (by norm_num) (by norm_num)

theorem q16_47 : (List.range' 13793 1029).all (C15.nodeOK G15) = true :=
  all_comb q16_46 p16_47 (by norm_num) (by norm_num)

theorem q16_48 : (List.range' 13793 1052).all (C15.nodeOK G15) = true :=
  all_comb q16_47 p16_48 (by norm_num) (by norm_num)

theorem q16_49 : (List.range' 13793 1064).all (C15.nodeOK G15) = true :=
  all_comb q16_48 p16_49 (by norm_num) (by norm_num)

theorem q16_50 : (List.range' 13793 1084).all (C15.nodeOK G15) = true :=
  all_comb q16_49 p16_50 (by norm_num) (by norm_num)

theorem ok16 : (List.range' 13793 1084).all (C15.nodeOK G15) = true :=
  q16_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
