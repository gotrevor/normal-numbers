/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 16307..17184. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p18_0 : (List.range' 16307 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_1 : (List.range' 16327 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_2 : (List.range' 16367 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_3 : (List.range' 16399 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_4 : (List.range' 16420 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_5 : (List.range' 16457 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_6 : (List.range' 16491 42).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_7 : (List.range' 16533 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_8 : (List.range' 16565 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_9 : (List.range' 16574 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_10 : (List.range' 16575 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_11 : (List.range' 16576 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_12 : (List.range' 16577 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_13 : (List.range' 16579 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_14 : (List.range' 16596 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_15 : (List.range' 16618 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_16 : (List.range' 16643 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_17 : (List.range' 16662 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_18 : (List.range' 16672 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_19 : (List.range' 16702 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_20 : (List.range' 16728 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_21 : (List.range' 16758 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_22 : (List.range' 16774 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_23 : (List.range' 16796 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_24 : (List.range' 16802 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_25 : (List.range' 16820 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_26 : (List.range' 16828 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_27 : (List.range' 16847 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_28 : (List.range' 16866 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_29 : (List.range' 16878 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_30 : (List.range' 16900 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_31 : (List.range' 16914 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_32 : (List.range' 16930 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_33 : (List.range' 16944 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_34 : (List.range' 16962 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_35 : (List.range' 16985 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_36 : (List.range' 17009 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_37 : (List.range' 17023 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_38 : (List.range' 17036 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_39 : (List.range' 17055 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_40 : (List.range' 17062 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_41 : (List.range' 17070 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_42 : (List.range' 17083 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_43 : (List.range' 17102 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_44 : (List.range' 17115 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_45 : (List.range' 17138 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_46 : (List.range' 17164 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p18_47 : (List.range' 17180 5).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q18_0 : (List.range' 16307 20).all (C15.nodeOK G15) = true :=
  p18_0

theorem q18_1 : (List.range' 16307 60).all (C15.nodeOK G15) = true :=
  all_comb q18_0 p18_1 (by norm_num) (by norm_num)

theorem q18_2 : (List.range' 16307 92).all (C15.nodeOK G15) = true :=
  all_comb q18_1 p18_2 (by norm_num) (by norm_num)

theorem q18_3 : (List.range' 16307 113).all (C15.nodeOK G15) = true :=
  all_comb q18_2 p18_3 (by norm_num) (by norm_num)

theorem q18_4 : (List.range' 16307 150).all (C15.nodeOK G15) = true :=
  all_comb q18_3 p18_4 (by norm_num) (by norm_num)

theorem q18_5 : (List.range' 16307 184).all (C15.nodeOK G15) = true :=
  all_comb q18_4 p18_5 (by norm_num) (by norm_num)

theorem q18_6 : (List.range' 16307 226).all (C15.nodeOK G15) = true :=
  all_comb q18_5 p18_6 (by norm_num) (by norm_num)

theorem q18_7 : (List.range' 16307 258).all (C15.nodeOK G15) = true :=
  all_comb q18_6 p18_7 (by norm_num) (by norm_num)

theorem q18_8 : (List.range' 16307 267).all (C15.nodeOK G15) = true :=
  all_comb q18_7 p18_8 (by norm_num) (by norm_num)

theorem q18_9 : (List.range' 16307 268).all (C15.nodeOK G15) = true :=
  all_comb q18_8 p18_9 (by norm_num) (by norm_num)

theorem q18_10 : (List.range' 16307 269).all (C15.nodeOK G15) = true :=
  all_comb q18_9 p18_10 (by norm_num) (by norm_num)

theorem q18_11 : (List.range' 16307 270).all (C15.nodeOK G15) = true :=
  all_comb q18_10 p18_11 (by norm_num) (by norm_num)

theorem q18_12 : (List.range' 16307 272).all (C15.nodeOK G15) = true :=
  all_comb q18_11 p18_12 (by norm_num) (by norm_num)

theorem q18_13 : (List.range' 16307 289).all (C15.nodeOK G15) = true :=
  all_comb q18_12 p18_13 (by norm_num) (by norm_num)

theorem q18_14 : (List.range' 16307 311).all (C15.nodeOK G15) = true :=
  all_comb q18_13 p18_14 (by norm_num) (by norm_num)

theorem q18_15 : (List.range' 16307 336).all (C15.nodeOK G15) = true :=
  all_comb q18_14 p18_15 (by norm_num) (by norm_num)

theorem q18_16 : (List.range' 16307 355).all (C15.nodeOK G15) = true :=
  all_comb q18_15 p18_16 (by norm_num) (by norm_num)

theorem q18_17 : (List.range' 16307 365).all (C15.nodeOK G15) = true :=
  all_comb q18_16 p18_17 (by norm_num) (by norm_num)

theorem q18_18 : (List.range' 16307 395).all (C15.nodeOK G15) = true :=
  all_comb q18_17 p18_18 (by norm_num) (by norm_num)

theorem q18_19 : (List.range' 16307 421).all (C15.nodeOK G15) = true :=
  all_comb q18_18 p18_19 (by norm_num) (by norm_num)

theorem q18_20 : (List.range' 16307 451).all (C15.nodeOK G15) = true :=
  all_comb q18_19 p18_20 (by norm_num) (by norm_num)

theorem q18_21 : (List.range' 16307 467).all (C15.nodeOK G15) = true :=
  all_comb q18_20 p18_21 (by norm_num) (by norm_num)

theorem q18_22 : (List.range' 16307 489).all (C15.nodeOK G15) = true :=
  all_comb q18_21 p18_22 (by norm_num) (by norm_num)

theorem q18_23 : (List.range' 16307 495).all (C15.nodeOK G15) = true :=
  all_comb q18_22 p18_23 (by norm_num) (by norm_num)

theorem q18_24 : (List.range' 16307 513).all (C15.nodeOK G15) = true :=
  all_comb q18_23 p18_24 (by norm_num) (by norm_num)

theorem q18_25 : (List.range' 16307 521).all (C15.nodeOK G15) = true :=
  all_comb q18_24 p18_25 (by norm_num) (by norm_num)

theorem q18_26 : (List.range' 16307 540).all (C15.nodeOK G15) = true :=
  all_comb q18_25 p18_26 (by norm_num) (by norm_num)

theorem q18_27 : (List.range' 16307 559).all (C15.nodeOK G15) = true :=
  all_comb q18_26 p18_27 (by norm_num) (by norm_num)

theorem q18_28 : (List.range' 16307 571).all (C15.nodeOK G15) = true :=
  all_comb q18_27 p18_28 (by norm_num) (by norm_num)

theorem q18_29 : (List.range' 16307 593).all (C15.nodeOK G15) = true :=
  all_comb q18_28 p18_29 (by norm_num) (by norm_num)

theorem q18_30 : (List.range' 16307 607).all (C15.nodeOK G15) = true :=
  all_comb q18_29 p18_30 (by norm_num) (by norm_num)

theorem q18_31 : (List.range' 16307 623).all (C15.nodeOK G15) = true :=
  all_comb q18_30 p18_31 (by norm_num) (by norm_num)

theorem q18_32 : (List.range' 16307 637).all (C15.nodeOK G15) = true :=
  all_comb q18_31 p18_32 (by norm_num) (by norm_num)

theorem q18_33 : (List.range' 16307 655).all (C15.nodeOK G15) = true :=
  all_comb q18_32 p18_33 (by norm_num) (by norm_num)

theorem q18_34 : (List.range' 16307 678).all (C15.nodeOK G15) = true :=
  all_comb q18_33 p18_34 (by norm_num) (by norm_num)

theorem q18_35 : (List.range' 16307 702).all (C15.nodeOK G15) = true :=
  all_comb q18_34 p18_35 (by norm_num) (by norm_num)

theorem q18_36 : (List.range' 16307 716).all (C15.nodeOK G15) = true :=
  all_comb q18_35 p18_36 (by norm_num) (by norm_num)

theorem q18_37 : (List.range' 16307 729).all (C15.nodeOK G15) = true :=
  all_comb q18_36 p18_37 (by norm_num) (by norm_num)

theorem q18_38 : (List.range' 16307 748).all (C15.nodeOK G15) = true :=
  all_comb q18_37 p18_38 (by norm_num) (by norm_num)

theorem q18_39 : (List.range' 16307 755).all (C15.nodeOK G15) = true :=
  all_comb q18_38 p18_39 (by norm_num) (by norm_num)

theorem q18_40 : (List.range' 16307 763).all (C15.nodeOK G15) = true :=
  all_comb q18_39 p18_40 (by norm_num) (by norm_num)

theorem q18_41 : (List.range' 16307 776).all (C15.nodeOK G15) = true :=
  all_comb q18_40 p18_41 (by norm_num) (by norm_num)

theorem q18_42 : (List.range' 16307 795).all (C15.nodeOK G15) = true :=
  all_comb q18_41 p18_42 (by norm_num) (by norm_num)

theorem q18_43 : (List.range' 16307 808).all (C15.nodeOK G15) = true :=
  all_comb q18_42 p18_43 (by norm_num) (by norm_num)

theorem q18_44 : (List.range' 16307 831).all (C15.nodeOK G15) = true :=
  all_comb q18_43 p18_44 (by norm_num) (by norm_num)

theorem q18_45 : (List.range' 16307 857).all (C15.nodeOK G15) = true :=
  all_comb q18_44 p18_45 (by norm_num) (by norm_num)

theorem q18_46 : (List.range' 16307 873).all (C15.nodeOK G15) = true :=
  all_comb q18_45 p18_46 (by norm_num) (by norm_num)

theorem q18_47 : (List.range' 16307 878).all (C15.nodeOK G15) = true :=
  all_comb q18_46 p18_47 (by norm_num) (by norm_num)

theorem ok18 : (List.range' 16307 878).all (C15.nodeOK G15) = true :=
  q18_47

end NormalNumbers.SqrtTwoRoutes.RunBudget15
