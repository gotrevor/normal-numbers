/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 417..1130. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p01_0 : (List.range' 417 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_1 : (List.range' 438 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_2 : (List.range' 459 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_3 : (List.range' 466 6).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_4 : (List.range' 472 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_5 : (List.range' 487 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_6 : (List.range' 502 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_7 : (List.range' 525 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_8 : (List.range' 533 26).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_9 : (List.range' 559 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_10 : (List.range' 581 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_11 : (List.range' 597 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_12 : (List.range' 613 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_13 : (List.range' 627 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_14 : (List.range' 644 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_15 : (List.range' 660 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_16 : (List.range' 679 4).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_17 : (List.range' 683 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_18 : (List.range' 694 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_19 : (List.range' 716 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_20 : (List.range' 728 30).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_21 : (List.range' 758 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_22 : (List.range' 771 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_23 : (List.range' 788 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_24 : (List.range' 806 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_25 : (List.range' 808 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_26 : (List.range' 824 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_27 : (List.range' 843 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_28 : (List.range' 858 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_29 : (List.range' 870 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_30 : (List.range' 886 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_31 : (List.range' 900 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_32 : (List.range' 916 30).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_33 : (List.range' 946 24).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_34 : (List.range' 970 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_35 : (List.range' 991 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_36 : (List.range' 1013 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_37 : (List.range' 1023 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_38 : (List.range' 1039 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_39 : (List.range' 1051 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_40 : (List.range' 1074 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_41 : (List.range' 1087 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_42 : (List.range' 1107 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_43 : (List.range' 1122 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_44 : (List.range' 1130 1).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q01_0 : (List.range' 417 21).all (C14.nodeOK G14) = true :=
  p01_0

theorem q01_1 : (List.range' 417 42).all (C14.nodeOK G14) = true :=
  all_comb q01_0 p01_1 (by norm_num) (by norm_num)

theorem q01_2 : (List.range' 417 49).all (C14.nodeOK G14) = true :=
  all_comb q01_1 p01_2 (by norm_num) (by norm_num)

theorem q01_3 : (List.range' 417 55).all (C14.nodeOK G14) = true :=
  all_comb q01_2 p01_3 (by norm_num) (by norm_num)

theorem q01_4 : (List.range' 417 70).all (C14.nodeOK G14) = true :=
  all_comb q01_3 p01_4 (by norm_num) (by norm_num)

theorem q01_5 : (List.range' 417 85).all (C14.nodeOK G14) = true :=
  all_comb q01_4 p01_5 (by norm_num) (by norm_num)

theorem q01_6 : (List.range' 417 108).all (C14.nodeOK G14) = true :=
  all_comb q01_5 p01_6 (by norm_num) (by norm_num)

theorem q01_7 : (List.range' 417 116).all (C14.nodeOK G14) = true :=
  all_comb q01_6 p01_7 (by norm_num) (by norm_num)

theorem q01_8 : (List.range' 417 142).all (C14.nodeOK G14) = true :=
  all_comb q01_7 p01_8 (by norm_num) (by norm_num)

theorem q01_9 : (List.range' 417 164).all (C14.nodeOK G14) = true :=
  all_comb q01_8 p01_9 (by norm_num) (by norm_num)

theorem q01_10 : (List.range' 417 180).all (C14.nodeOK G14) = true :=
  all_comb q01_9 p01_10 (by norm_num) (by norm_num)

theorem q01_11 : (List.range' 417 196).all (C14.nodeOK G14) = true :=
  all_comb q01_10 p01_11 (by norm_num) (by norm_num)

theorem q01_12 : (List.range' 417 210).all (C14.nodeOK G14) = true :=
  all_comb q01_11 p01_12 (by norm_num) (by norm_num)

theorem q01_13 : (List.range' 417 227).all (C14.nodeOK G14) = true :=
  all_comb q01_12 p01_13 (by norm_num) (by norm_num)

theorem q01_14 : (List.range' 417 243).all (C14.nodeOK G14) = true :=
  all_comb q01_13 p01_14 (by norm_num) (by norm_num)

theorem q01_15 : (List.range' 417 262).all (C14.nodeOK G14) = true :=
  all_comb q01_14 p01_15 (by norm_num) (by norm_num)

theorem q01_16 : (List.range' 417 266).all (C14.nodeOK G14) = true :=
  all_comb q01_15 p01_16 (by norm_num) (by norm_num)

theorem q01_17 : (List.range' 417 277).all (C14.nodeOK G14) = true :=
  all_comb q01_16 p01_17 (by norm_num) (by norm_num)

theorem q01_18 : (List.range' 417 299).all (C14.nodeOK G14) = true :=
  all_comb q01_17 p01_18 (by norm_num) (by norm_num)

theorem q01_19 : (List.range' 417 311).all (C14.nodeOK G14) = true :=
  all_comb q01_18 p01_19 (by norm_num) (by norm_num)

theorem q01_20 : (List.range' 417 341).all (C14.nodeOK G14) = true :=
  all_comb q01_19 p01_20 (by norm_num) (by norm_num)

theorem q01_21 : (List.range' 417 354).all (C14.nodeOK G14) = true :=
  all_comb q01_20 p01_21 (by norm_num) (by norm_num)

theorem q01_22 : (List.range' 417 371).all (C14.nodeOK G14) = true :=
  all_comb q01_21 p01_22 (by norm_num) (by norm_num)

theorem q01_23 : (List.range' 417 389).all (C14.nodeOK G14) = true :=
  all_comb q01_22 p01_23 (by norm_num) (by norm_num)

theorem q01_24 : (List.range' 417 391).all (C14.nodeOK G14) = true :=
  all_comb q01_23 p01_24 (by norm_num) (by norm_num)

theorem q01_25 : (List.range' 417 407).all (C14.nodeOK G14) = true :=
  all_comb q01_24 p01_25 (by norm_num) (by norm_num)

theorem q01_26 : (List.range' 417 426).all (C14.nodeOK G14) = true :=
  all_comb q01_25 p01_26 (by norm_num) (by norm_num)

theorem q01_27 : (List.range' 417 441).all (C14.nodeOK G14) = true :=
  all_comb q01_26 p01_27 (by norm_num) (by norm_num)

theorem q01_28 : (List.range' 417 453).all (C14.nodeOK G14) = true :=
  all_comb q01_27 p01_28 (by norm_num) (by norm_num)

theorem q01_29 : (List.range' 417 469).all (C14.nodeOK G14) = true :=
  all_comb q01_28 p01_29 (by norm_num) (by norm_num)

theorem q01_30 : (List.range' 417 483).all (C14.nodeOK G14) = true :=
  all_comb q01_29 p01_30 (by norm_num) (by norm_num)

theorem q01_31 : (List.range' 417 499).all (C14.nodeOK G14) = true :=
  all_comb q01_30 p01_31 (by norm_num) (by norm_num)

theorem q01_32 : (List.range' 417 529).all (C14.nodeOK G14) = true :=
  all_comb q01_31 p01_32 (by norm_num) (by norm_num)

theorem q01_33 : (List.range' 417 553).all (C14.nodeOK G14) = true :=
  all_comb q01_32 p01_33 (by norm_num) (by norm_num)

theorem q01_34 : (List.range' 417 574).all (C14.nodeOK G14) = true :=
  all_comb q01_33 p01_34 (by norm_num) (by norm_num)

theorem q01_35 : (List.range' 417 596).all (C14.nodeOK G14) = true :=
  all_comb q01_34 p01_35 (by norm_num) (by norm_num)

theorem q01_36 : (List.range' 417 606).all (C14.nodeOK G14) = true :=
  all_comb q01_35 p01_36 (by norm_num) (by norm_num)

theorem q01_37 : (List.range' 417 622).all (C14.nodeOK G14) = true :=
  all_comb q01_36 p01_37 (by norm_num) (by norm_num)

theorem q01_38 : (List.range' 417 634).all (C14.nodeOK G14) = true :=
  all_comb q01_37 p01_38 (by norm_num) (by norm_num)

theorem q01_39 : (List.range' 417 657).all (C14.nodeOK G14) = true :=
  all_comb q01_38 p01_39 (by norm_num) (by norm_num)

theorem q01_40 : (List.range' 417 670).all (C14.nodeOK G14) = true :=
  all_comb q01_39 p01_40 (by norm_num) (by norm_num)

theorem q01_41 : (List.range' 417 690).all (C14.nodeOK G14) = true :=
  all_comb q01_40 p01_41 (by norm_num) (by norm_num)

theorem q01_42 : (List.range' 417 705).all (C14.nodeOK G14) = true :=
  all_comb q01_41 p01_42 (by norm_num) (by norm_num)

theorem q01_43 : (List.range' 417 713).all (C14.nodeOK G14) = true :=
  all_comb q01_42 p01_43 (by norm_num) (by norm_num)

theorem q01_44 : (List.range' 417 714).all (C14.nodeOK G14) = true :=
  all_comb q01_43 p01_44 (by norm_num) (by norm_num)

theorem ok01 : (List.range' 417 714).all (C14.nodeOK G14) = true :=
  q01_44

end NormalNumbers.SqrtTwoRoutes.RunBudget14
