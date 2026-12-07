/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 7174..8092. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p11_0 : (List.range' 7174 40).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_1 : (List.range' 7214 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_2 : (List.range' 7236 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_3 : (List.range' 7238 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_4 : (List.range' 7255 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_5 : (List.range' 7276 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_6 : (List.range' 7289 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_7 : (List.range' 7309 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_8 : (List.range' 7327 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_9 : (List.range' 7343 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_10 : (List.range' 7362 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_11 : (List.range' 7374 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_12 : (List.range' 7388 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_13 : (List.range' 7411 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_14 : (List.range' 7432 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_15 : (List.range' 7444 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_16 : (List.range' 7446 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_17 : (List.range' 7467 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_18 : (List.range' 7483 24).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_19 : (List.range' 7507 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_20 : (List.range' 7526 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_21 : (List.range' 7540 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_22 : (List.range' 7558 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_23 : (List.range' 7578 6).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_24 : (List.range' 7584 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_25 : (List.range' 7605 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_26 : (List.range' 7622 34).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_27 : (List.range' 7656 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_28 : (List.range' 7674 32).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_29 : (List.range' 7706 27).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_30 : (List.range' 7733 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_31 : (List.range' 7751 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_32 : (List.range' 7766 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_33 : (List.range' 7788 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_34 : (List.range' 7803 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_35 : (List.range' 7817 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_36 : (List.range' 7839 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_37 : (List.range' 7860 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_38 : (List.range' 7881 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_39 : (List.range' 7898 30).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_40 : (List.range' 7928 28).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_41 : (List.range' 7956 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_42 : (List.range' 7964 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_43 : (List.range' 7989 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_44 : (List.range' 8007 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_45 : (List.range' 8019 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_46 : (List.range' 8039 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_47 : (List.range' 8060 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_48 : (List.range' 8083 10).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q11_0 : (List.range' 7174 40).all (C14.nodeOK G14) = true :=
  p11_0

theorem q11_1 : (List.range' 7174 62).all (C14.nodeOK G14) = true :=
  all_comb q11_0 p11_1 (by norm_num) (by norm_num)

theorem q11_2 : (List.range' 7174 64).all (C14.nodeOK G14) = true :=
  all_comb q11_1 p11_2 (by norm_num) (by norm_num)

theorem q11_3 : (List.range' 7174 81).all (C14.nodeOK G14) = true :=
  all_comb q11_2 p11_3 (by norm_num) (by norm_num)

theorem q11_4 : (List.range' 7174 102).all (C14.nodeOK G14) = true :=
  all_comb q11_3 p11_4 (by norm_num) (by norm_num)

theorem q11_5 : (List.range' 7174 115).all (C14.nodeOK G14) = true :=
  all_comb q11_4 p11_5 (by norm_num) (by norm_num)

theorem q11_6 : (List.range' 7174 135).all (C14.nodeOK G14) = true :=
  all_comb q11_5 p11_6 (by norm_num) (by norm_num)

theorem q11_7 : (List.range' 7174 153).all (C14.nodeOK G14) = true :=
  all_comb q11_6 p11_7 (by norm_num) (by norm_num)

theorem q11_8 : (List.range' 7174 169).all (C14.nodeOK G14) = true :=
  all_comb q11_7 p11_8 (by norm_num) (by norm_num)

theorem q11_9 : (List.range' 7174 188).all (C14.nodeOK G14) = true :=
  all_comb q11_8 p11_9 (by norm_num) (by norm_num)

theorem q11_10 : (List.range' 7174 200).all (C14.nodeOK G14) = true :=
  all_comb q11_9 p11_10 (by norm_num) (by norm_num)

theorem q11_11 : (List.range' 7174 214).all (C14.nodeOK G14) = true :=
  all_comb q11_10 p11_11 (by norm_num) (by norm_num)

theorem q11_12 : (List.range' 7174 237).all (C14.nodeOK G14) = true :=
  all_comb q11_11 p11_12 (by norm_num) (by norm_num)

theorem q11_13 : (List.range' 7174 258).all (C14.nodeOK G14) = true :=
  all_comb q11_12 p11_13 (by norm_num) (by norm_num)

theorem q11_14 : (List.range' 7174 270).all (C14.nodeOK G14) = true :=
  all_comb q11_13 p11_14 (by norm_num) (by norm_num)

theorem q11_15 : (List.range' 7174 272).all (C14.nodeOK G14) = true :=
  all_comb q11_14 p11_15 (by norm_num) (by norm_num)

theorem q11_16 : (List.range' 7174 293).all (C14.nodeOK G14) = true :=
  all_comb q11_15 p11_16 (by norm_num) (by norm_num)

theorem q11_17 : (List.range' 7174 309).all (C14.nodeOK G14) = true :=
  all_comb q11_16 p11_17 (by norm_num) (by norm_num)

theorem q11_18 : (List.range' 7174 333).all (C14.nodeOK G14) = true :=
  all_comb q11_17 p11_18 (by norm_num) (by norm_num)

theorem q11_19 : (List.range' 7174 352).all (C14.nodeOK G14) = true :=
  all_comb q11_18 p11_19 (by norm_num) (by norm_num)

theorem q11_20 : (List.range' 7174 366).all (C14.nodeOK G14) = true :=
  all_comb q11_19 p11_20 (by norm_num) (by norm_num)

theorem q11_21 : (List.range' 7174 384).all (C14.nodeOK G14) = true :=
  all_comb q11_20 p11_21 (by norm_num) (by norm_num)

theorem q11_22 : (List.range' 7174 404).all (C14.nodeOK G14) = true :=
  all_comb q11_21 p11_22 (by norm_num) (by norm_num)

theorem q11_23 : (List.range' 7174 410).all (C14.nodeOK G14) = true :=
  all_comb q11_22 p11_23 (by norm_num) (by norm_num)

theorem q11_24 : (List.range' 7174 431).all (C14.nodeOK G14) = true :=
  all_comb q11_23 p11_24 (by norm_num) (by norm_num)

theorem q11_25 : (List.range' 7174 448).all (C14.nodeOK G14) = true :=
  all_comb q11_24 p11_25 (by norm_num) (by norm_num)

theorem q11_26 : (List.range' 7174 482).all (C14.nodeOK G14) = true :=
  all_comb q11_25 p11_26 (by norm_num) (by norm_num)

theorem q11_27 : (List.range' 7174 500).all (C14.nodeOK G14) = true :=
  all_comb q11_26 p11_27 (by norm_num) (by norm_num)

theorem q11_28 : (List.range' 7174 532).all (C14.nodeOK G14) = true :=
  all_comb q11_27 p11_28 (by norm_num) (by norm_num)

theorem q11_29 : (List.range' 7174 559).all (C14.nodeOK G14) = true :=
  all_comb q11_28 p11_29 (by norm_num) (by norm_num)

theorem q11_30 : (List.range' 7174 577).all (C14.nodeOK G14) = true :=
  all_comb q11_29 p11_30 (by norm_num) (by norm_num)

theorem q11_31 : (List.range' 7174 592).all (C14.nodeOK G14) = true :=
  all_comb q11_30 p11_31 (by norm_num) (by norm_num)

theorem q11_32 : (List.range' 7174 614).all (C14.nodeOK G14) = true :=
  all_comb q11_31 p11_32 (by norm_num) (by norm_num)

theorem q11_33 : (List.range' 7174 629).all (C14.nodeOK G14) = true :=
  all_comb q11_32 p11_33 (by norm_num) (by norm_num)

theorem q11_34 : (List.range' 7174 643).all (C14.nodeOK G14) = true :=
  all_comb q11_33 p11_34 (by norm_num) (by norm_num)

theorem q11_35 : (List.range' 7174 665).all (C14.nodeOK G14) = true :=
  all_comb q11_34 p11_35 (by norm_num) (by norm_num)

theorem q11_36 : (List.range' 7174 686).all (C14.nodeOK G14) = true :=
  all_comb q11_35 p11_36 (by norm_num) (by norm_num)

theorem q11_37 : (List.range' 7174 707).all (C14.nodeOK G14) = true :=
  all_comb q11_36 p11_37 (by norm_num) (by norm_num)

theorem q11_38 : (List.range' 7174 724).all (C14.nodeOK G14) = true :=
  all_comb q11_37 p11_38 (by norm_num) (by norm_num)

theorem q11_39 : (List.range' 7174 754).all (C14.nodeOK G14) = true :=
  all_comb q11_38 p11_39 (by norm_num) (by norm_num)

theorem q11_40 : (List.range' 7174 782).all (C14.nodeOK G14) = true :=
  all_comb q11_39 p11_40 (by norm_num) (by norm_num)

theorem q11_41 : (List.range' 7174 790).all (C14.nodeOK G14) = true :=
  all_comb q11_40 p11_41 (by norm_num) (by norm_num)

theorem q11_42 : (List.range' 7174 815).all (C14.nodeOK G14) = true :=
  all_comb q11_41 p11_42 (by norm_num) (by norm_num)

theorem q11_43 : (List.range' 7174 833).all (C14.nodeOK G14) = true :=
  all_comb q11_42 p11_43 (by norm_num) (by norm_num)

theorem q11_44 : (List.range' 7174 845).all (C14.nodeOK G14) = true :=
  all_comb q11_43 p11_44 (by norm_num) (by norm_num)

theorem q11_45 : (List.range' 7174 865).all (C14.nodeOK G14) = true :=
  all_comb q11_44 p11_45 (by norm_num) (by norm_num)

theorem q11_46 : (List.range' 7174 886).all (C14.nodeOK G14) = true :=
  all_comb q11_45 p11_46 (by norm_num) (by norm_num)

theorem q11_47 : (List.range' 7174 909).all (C14.nodeOK G14) = true :=
  all_comb q11_46 p11_47 (by norm_num) (by norm_num)

theorem q11_48 : (List.range' 7174 919).all (C14.nodeOK G14) = true :=
  all_comb q11_47 p11_48 (by norm_num) (by norm_num)

theorem ok11 : (List.range' 7174 919).all (C14.nodeOK G14) = true :=
  q11_48

end NormalNumbers.SqrtTwoRoutes.RunBudget14
