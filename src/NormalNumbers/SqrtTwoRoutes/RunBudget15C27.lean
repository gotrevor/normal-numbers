/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 25339..26557. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p27_0 : (List.range' 25339 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_1 : (List.range' 25364 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_2 : (List.range' 25386 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_3 : (List.range' 25400 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_4 : (List.range' 25416 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_5 : (List.range' 25456 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_6 : (List.range' 25467 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_7 : (List.range' 25471 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_8 : (List.range' 25501 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_9 : (List.range' 25535 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_10 : (List.range' 25564 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_11 : (List.range' 25584 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_12 : (List.range' 25611 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_13 : (List.range' 25628 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_14 : (List.range' 25641 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_15 : (List.range' 25657 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_16 : (List.range' 25683 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_17 : (List.range' 25709 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_18 : (List.range' 25741 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_19 : (List.range' 25757 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_20 : (List.range' 25791 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_21 : (List.range' 25816 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_22 : (List.range' 25845 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_23 : (List.range' 25870 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_24 : (List.range' 25897 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_25 : (List.range' 25918 42).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_26 : (List.range' 25960 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_27 : (List.range' 25980 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_28 : (List.range' 26013 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_29 : (List.range' 26014 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_30 : (List.range' 26038 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_31 : (List.range' 26058 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_32 : (List.range' 26080 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_33 : (List.range' 26111 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_34 : (List.range' 26137 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_35 : (List.range' 26152 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_36 : (List.range' 26173 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_37 : (List.range' 26187 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_38 : (List.range' 26206 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_39 : (List.range' 26232 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_40 : (List.range' 26263 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_41 : (List.range' 26283 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_42 : (List.range' 26313 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_43 : (List.range' 26344 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_44 : (List.range' 26373 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_45 : (List.range' 26396 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_46 : (List.range' 26432 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_47 : (List.range' 26438 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_48 : (List.range' 26479 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_49 : (List.range' 26515 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p27_50 : (List.range' 26548 10).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q27_0 : (List.range' 25339 25).all (C15.nodeOK G15) = true :=
  p27_0

theorem q27_1 : (List.range' 25339 47).all (C15.nodeOK G15) = true :=
  all_comb q27_0 p27_1 (by norm_num) (by norm_num)

theorem q27_2 : (List.range' 25339 61).all (C15.nodeOK G15) = true :=
  all_comb q27_1 p27_2 (by norm_num) (by norm_num)

theorem q27_3 : (List.range' 25339 77).all (C15.nodeOK G15) = true :=
  all_comb q27_2 p27_3 (by norm_num) (by norm_num)

theorem q27_4 : (List.range' 25339 117).all (C15.nodeOK G15) = true :=
  all_comb q27_3 p27_4 (by norm_num) (by norm_num)

theorem q27_5 : (List.range' 25339 128).all (C15.nodeOK G15) = true :=
  all_comb q27_4 p27_5 (by norm_num) (by norm_num)

theorem q27_6 : (List.range' 25339 132).all (C15.nodeOK G15) = true :=
  all_comb q27_5 p27_6 (by norm_num) (by norm_num)

theorem q27_7 : (List.range' 25339 162).all (C15.nodeOK G15) = true :=
  all_comb q27_6 p27_7 (by norm_num) (by norm_num)

theorem q27_8 : (List.range' 25339 196).all (C15.nodeOK G15) = true :=
  all_comb q27_7 p27_8 (by norm_num) (by norm_num)

theorem q27_9 : (List.range' 25339 225).all (C15.nodeOK G15) = true :=
  all_comb q27_8 p27_9 (by norm_num) (by norm_num)

theorem q27_10 : (List.range' 25339 245).all (C15.nodeOK G15) = true :=
  all_comb q27_9 p27_10 (by norm_num) (by norm_num)

theorem q27_11 : (List.range' 25339 272).all (C15.nodeOK G15) = true :=
  all_comb q27_10 p27_11 (by norm_num) (by norm_num)

theorem q27_12 : (List.range' 25339 289).all (C15.nodeOK G15) = true :=
  all_comb q27_11 p27_12 (by norm_num) (by norm_num)

theorem q27_13 : (List.range' 25339 302).all (C15.nodeOK G15) = true :=
  all_comb q27_12 p27_13 (by norm_num) (by norm_num)

theorem q27_14 : (List.range' 25339 318).all (C15.nodeOK G15) = true :=
  all_comb q27_13 p27_14 (by norm_num) (by norm_num)

theorem q27_15 : (List.range' 25339 344).all (C15.nodeOK G15) = true :=
  all_comb q27_14 p27_15 (by norm_num) (by norm_num)

theorem q27_16 : (List.range' 25339 370).all (C15.nodeOK G15) = true :=
  all_comb q27_15 p27_16 (by norm_num) (by norm_num)

theorem q27_17 : (List.range' 25339 402).all (C15.nodeOK G15) = true :=
  all_comb q27_16 p27_17 (by norm_num) (by norm_num)

theorem q27_18 : (List.range' 25339 418).all (C15.nodeOK G15) = true :=
  all_comb q27_17 p27_18 (by norm_num) (by norm_num)

theorem q27_19 : (List.range' 25339 452).all (C15.nodeOK G15) = true :=
  all_comb q27_18 p27_19 (by norm_num) (by norm_num)

theorem q27_20 : (List.range' 25339 477).all (C15.nodeOK G15) = true :=
  all_comb q27_19 p27_20 (by norm_num) (by norm_num)

theorem q27_21 : (List.range' 25339 506).all (C15.nodeOK G15) = true :=
  all_comb q27_20 p27_21 (by norm_num) (by norm_num)

theorem q27_22 : (List.range' 25339 531).all (C15.nodeOK G15) = true :=
  all_comb q27_21 p27_22 (by norm_num) (by norm_num)

theorem q27_23 : (List.range' 25339 558).all (C15.nodeOK G15) = true :=
  all_comb q27_22 p27_23 (by norm_num) (by norm_num)

theorem q27_24 : (List.range' 25339 579).all (C15.nodeOK G15) = true :=
  all_comb q27_23 p27_24 (by norm_num) (by norm_num)

theorem q27_25 : (List.range' 25339 621).all (C15.nodeOK G15) = true :=
  all_comb q27_24 p27_25 (by norm_num) (by norm_num)

theorem q27_26 : (List.range' 25339 641).all (C15.nodeOK G15) = true :=
  all_comb q27_25 p27_26 (by norm_num) (by norm_num)

theorem q27_27 : (List.range' 25339 674).all (C15.nodeOK G15) = true :=
  all_comb q27_26 p27_27 (by norm_num) (by norm_num)

theorem q27_28 : (List.range' 25339 675).all (C15.nodeOK G15) = true :=
  all_comb q27_27 p27_28 (by norm_num) (by norm_num)

theorem q27_29 : (List.range' 25339 699).all (C15.nodeOK G15) = true :=
  all_comb q27_28 p27_29 (by norm_num) (by norm_num)

theorem q27_30 : (List.range' 25339 719).all (C15.nodeOK G15) = true :=
  all_comb q27_29 p27_30 (by norm_num) (by norm_num)

theorem q27_31 : (List.range' 25339 741).all (C15.nodeOK G15) = true :=
  all_comb q27_30 p27_31 (by norm_num) (by norm_num)

theorem q27_32 : (List.range' 25339 772).all (C15.nodeOK G15) = true :=
  all_comb q27_31 p27_32 (by norm_num) (by norm_num)

theorem q27_33 : (List.range' 25339 798).all (C15.nodeOK G15) = true :=
  all_comb q27_32 p27_33 (by norm_num) (by norm_num)

theorem q27_34 : (List.range' 25339 813).all (C15.nodeOK G15) = true :=
  all_comb q27_33 p27_34 (by norm_num) (by norm_num)

theorem q27_35 : (List.range' 25339 834).all (C15.nodeOK G15) = true :=
  all_comb q27_34 p27_35 (by norm_num) (by norm_num)

theorem q27_36 : (List.range' 25339 848).all (C15.nodeOK G15) = true :=
  all_comb q27_35 p27_36 (by norm_num) (by norm_num)

theorem q27_37 : (List.range' 25339 867).all (C15.nodeOK G15) = true :=
  all_comb q27_36 p27_37 (by norm_num) (by norm_num)

theorem q27_38 : (List.range' 25339 893).all (C15.nodeOK G15) = true :=
  all_comb q27_37 p27_38 (by norm_num) (by norm_num)

theorem q27_39 : (List.range' 25339 924).all (C15.nodeOK G15) = true :=
  all_comb q27_38 p27_39 (by norm_num) (by norm_num)

theorem q27_40 : (List.range' 25339 944).all (C15.nodeOK G15) = true :=
  all_comb q27_39 p27_40 (by norm_num) (by norm_num)

theorem q27_41 : (List.range' 25339 974).all (C15.nodeOK G15) = true :=
  all_comb q27_40 p27_41 (by norm_num) (by norm_num)

theorem q27_42 : (List.range' 25339 1005).all (C15.nodeOK G15) = true :=
  all_comb q27_41 p27_42 (by norm_num) (by norm_num)

theorem q27_43 : (List.range' 25339 1034).all (C15.nodeOK G15) = true :=
  all_comb q27_42 p27_43 (by norm_num) (by norm_num)

theorem q27_44 : (List.range' 25339 1057).all (C15.nodeOK G15) = true :=
  all_comb q27_43 p27_44 (by norm_num) (by norm_num)

theorem q27_45 : (List.range' 25339 1093).all (C15.nodeOK G15) = true :=
  all_comb q27_44 p27_45 (by norm_num) (by norm_num)

theorem q27_46 : (List.range' 25339 1099).all (C15.nodeOK G15) = true :=
  all_comb q27_45 p27_46 (by norm_num) (by norm_num)

theorem q27_47 : (List.range' 25339 1140).all (C15.nodeOK G15) = true :=
  all_comb q27_46 p27_47 (by norm_num) (by norm_num)

theorem q27_48 : (List.range' 25339 1176).all (C15.nodeOK G15) = true :=
  all_comb q27_47 p27_48 (by norm_num) (by norm_num)

theorem q27_49 : (List.range' 25339 1209).all (C15.nodeOK G15) = true :=
  all_comb q27_48 p27_49 (by norm_num) (by norm_num)

theorem q27_50 : (List.range' 25339 1219).all (C15.nodeOK G15) = true :=
  all_comb q27_49 p27_50 (by norm_num) (by norm_num)

theorem ok27 : (List.range' 25339 1219).all (C15.nodeOK G15) = true :=
  q27_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
