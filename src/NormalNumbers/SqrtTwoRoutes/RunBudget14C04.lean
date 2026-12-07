/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 2370..3057. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p04_0 : (List.range' 2370 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_1 : (List.range' 2385 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_2 : (List.range' 2401 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_3 : (List.range' 2418 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_4 : (List.range' 2433 24).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_5 : (List.range' 2457 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_6 : (List.range' 2467 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_7 : (List.range' 2486 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_8 : (List.range' 2497 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_9 : (List.range' 2509 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_10 : (List.range' 2531 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_11 : (List.range' 2544 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_12 : (List.range' 2557 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_13 : (List.range' 2582 5).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_14 : (List.range' 2587 6).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_15 : (List.range' 2593 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_16 : (List.range' 2609 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_17 : (List.range' 2627 35).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_18 : (List.range' 2662 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_19 : (List.range' 2677 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_20 : (List.range' 2695 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_21 : (List.range' 2716 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_22 : (List.range' 2733 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_23 : (List.range' 2747 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_24 : (List.range' 2758 29).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_25 : (List.range' 2787 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_26 : (List.range' 2808 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_27 : (List.range' 2809 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_28 : (List.range' 2811 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_29 : (List.range' 2827 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_30 : (List.range' 2844 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_31 : (List.range' 2858 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_32 : (List.range' 2873 9).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_33 : (List.range' 2882 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_34 : (List.range' 2899 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_35 : (List.range' 2916 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_36 : (List.range' 2930 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_37 : (List.range' 2937 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_38 : (List.range' 2949 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_39 : (List.range' 2961 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_40 : (List.range' 2981 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_41 : (List.range' 2991 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_42 : (List.range' 3006 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_43 : (List.range' 3026 4).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_44 : (List.range' 3030 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_45 : (List.range' 3040 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p04_46 : (List.range' 3054 4).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q04_0 : (List.range' 2370 15).all (C14.nodeOK G14) = true :=
  p04_0

theorem q04_1 : (List.range' 2370 31).all (C14.nodeOK G14) = true :=
  all_comb q04_0 p04_1 (by norm_num) (by norm_num)

theorem q04_2 : (List.range' 2370 48).all (C14.nodeOK G14) = true :=
  all_comb q04_1 p04_2 (by norm_num) (by norm_num)

theorem q04_3 : (List.range' 2370 63).all (C14.nodeOK G14) = true :=
  all_comb q04_2 p04_3 (by norm_num) (by norm_num)

theorem q04_4 : (List.range' 2370 87).all (C14.nodeOK G14) = true :=
  all_comb q04_3 p04_4 (by norm_num) (by norm_num)

theorem q04_5 : (List.range' 2370 97).all (C14.nodeOK G14) = true :=
  all_comb q04_4 p04_5 (by norm_num) (by norm_num)

theorem q04_6 : (List.range' 2370 116).all (C14.nodeOK G14) = true :=
  all_comb q04_5 p04_6 (by norm_num) (by norm_num)

theorem q04_7 : (List.range' 2370 127).all (C14.nodeOK G14) = true :=
  all_comb q04_6 p04_7 (by norm_num) (by norm_num)

theorem q04_8 : (List.range' 2370 139).all (C14.nodeOK G14) = true :=
  all_comb q04_7 p04_8 (by norm_num) (by norm_num)

theorem q04_9 : (List.range' 2370 161).all (C14.nodeOK G14) = true :=
  all_comb q04_8 p04_9 (by norm_num) (by norm_num)

theorem q04_10 : (List.range' 2370 174).all (C14.nodeOK G14) = true :=
  all_comb q04_9 p04_10 (by norm_num) (by norm_num)

theorem q04_11 : (List.range' 2370 187).all (C14.nodeOK G14) = true :=
  all_comb q04_10 p04_11 (by norm_num) (by norm_num)

theorem q04_12 : (List.range' 2370 212).all (C14.nodeOK G14) = true :=
  all_comb q04_11 p04_12 (by norm_num) (by norm_num)

theorem q04_13 : (List.range' 2370 217).all (C14.nodeOK G14) = true :=
  all_comb q04_12 p04_13 (by norm_num) (by norm_num)

theorem q04_14 : (List.range' 2370 223).all (C14.nodeOK G14) = true :=
  all_comb q04_13 p04_14 (by norm_num) (by norm_num)

theorem q04_15 : (List.range' 2370 239).all (C14.nodeOK G14) = true :=
  all_comb q04_14 p04_15 (by norm_num) (by norm_num)

theorem q04_16 : (List.range' 2370 257).all (C14.nodeOK G14) = true :=
  all_comb q04_15 p04_16 (by norm_num) (by norm_num)

theorem q04_17 : (List.range' 2370 292).all (C14.nodeOK G14) = true :=
  all_comb q04_16 p04_17 (by norm_num) (by norm_num)

theorem q04_18 : (List.range' 2370 307).all (C14.nodeOK G14) = true :=
  all_comb q04_17 p04_18 (by norm_num) (by norm_num)

theorem q04_19 : (List.range' 2370 325).all (C14.nodeOK G14) = true :=
  all_comb q04_18 p04_19 (by norm_num) (by norm_num)

theorem q04_20 : (List.range' 2370 346).all (C14.nodeOK G14) = true :=
  all_comb q04_19 p04_20 (by norm_num) (by norm_num)

theorem q04_21 : (List.range' 2370 363).all (C14.nodeOK G14) = true :=
  all_comb q04_20 p04_21 (by norm_num) (by norm_num)

theorem q04_22 : (List.range' 2370 377).all (C14.nodeOK G14) = true :=
  all_comb q04_21 p04_22 (by norm_num) (by norm_num)

theorem q04_23 : (List.range' 2370 388).all (C14.nodeOK G14) = true :=
  all_comb q04_22 p04_23 (by norm_num) (by norm_num)

theorem q04_24 : (List.range' 2370 417).all (C14.nodeOK G14) = true :=
  all_comb q04_23 p04_24 (by norm_num) (by norm_num)

theorem q04_25 : (List.range' 2370 438).all (C14.nodeOK G14) = true :=
  all_comb q04_24 p04_25 (by norm_num) (by norm_num)

theorem q04_26 : (List.range' 2370 439).all (C14.nodeOK G14) = true :=
  all_comb q04_25 p04_26 (by norm_num) (by norm_num)

theorem q04_27 : (List.range' 2370 441).all (C14.nodeOK G14) = true :=
  all_comb q04_26 p04_27 (by norm_num) (by norm_num)

theorem q04_28 : (List.range' 2370 457).all (C14.nodeOK G14) = true :=
  all_comb q04_27 p04_28 (by norm_num) (by norm_num)

theorem q04_29 : (List.range' 2370 474).all (C14.nodeOK G14) = true :=
  all_comb q04_28 p04_29 (by norm_num) (by norm_num)

theorem q04_30 : (List.range' 2370 488).all (C14.nodeOK G14) = true :=
  all_comb q04_29 p04_30 (by norm_num) (by norm_num)

theorem q04_31 : (List.range' 2370 503).all (C14.nodeOK G14) = true :=
  all_comb q04_30 p04_31 (by norm_num) (by norm_num)

theorem q04_32 : (List.range' 2370 512).all (C14.nodeOK G14) = true :=
  all_comb q04_31 p04_32 (by norm_num) (by norm_num)

theorem q04_33 : (List.range' 2370 529).all (C14.nodeOK G14) = true :=
  all_comb q04_32 p04_33 (by norm_num) (by norm_num)

theorem q04_34 : (List.range' 2370 546).all (C14.nodeOK G14) = true :=
  all_comb q04_33 p04_34 (by norm_num) (by norm_num)

theorem q04_35 : (List.range' 2370 560).all (C14.nodeOK G14) = true :=
  all_comb q04_34 p04_35 (by norm_num) (by norm_num)

theorem q04_36 : (List.range' 2370 567).all (C14.nodeOK G14) = true :=
  all_comb q04_35 p04_36 (by norm_num) (by norm_num)

theorem q04_37 : (List.range' 2370 579).all (C14.nodeOK G14) = true :=
  all_comb q04_36 p04_37 (by norm_num) (by norm_num)

theorem q04_38 : (List.range' 2370 591).all (C14.nodeOK G14) = true :=
  all_comb q04_37 p04_38 (by norm_num) (by norm_num)

theorem q04_39 : (List.range' 2370 611).all (C14.nodeOK G14) = true :=
  all_comb q04_38 p04_39 (by norm_num) (by norm_num)

theorem q04_40 : (List.range' 2370 621).all (C14.nodeOK G14) = true :=
  all_comb q04_39 p04_40 (by norm_num) (by norm_num)

theorem q04_41 : (List.range' 2370 636).all (C14.nodeOK G14) = true :=
  all_comb q04_40 p04_41 (by norm_num) (by norm_num)

theorem q04_42 : (List.range' 2370 656).all (C14.nodeOK G14) = true :=
  all_comb q04_41 p04_42 (by norm_num) (by norm_num)

theorem q04_43 : (List.range' 2370 660).all (C14.nodeOK G14) = true :=
  all_comb q04_42 p04_43 (by norm_num) (by norm_num)

theorem q04_44 : (List.range' 2370 670).all (C14.nodeOK G14) = true :=
  all_comb q04_43 p04_44 (by norm_num) (by norm_num)

theorem q04_45 : (List.range' 2370 684).all (C14.nodeOK G14) = true :=
  all_comb q04_44 p04_45 (by norm_num) (by norm_num)

theorem q04_46 : (List.range' 2370 688).all (C14.nodeOK G14) = true :=
  all_comb q04_45 p04_46 (by norm_num) (by norm_num)

theorem ok04 : (List.range' 2370 688).all (C14.nodeOK G14) = true :=
  q04_46

end NormalNumbers.SqrtTwoRoutes.RunBudget14
