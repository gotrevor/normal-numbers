/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 5130..5930. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p08_0 : (List.range' 5130 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_1 : (List.range' 5137 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_2 : (List.range' 5152 26).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_3 : (List.range' 5178 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_4 : (List.range' 5188 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_5 : (List.range' 5204 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_6 : (List.range' 5215 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_7 : (List.range' 5232 29).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_8 : (List.range' 5261 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_9 : (List.range' 5277 5).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_10 : (List.range' 5282 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_11 : (List.range' 5299 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_12 : (List.range' 5312 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_13 : (List.range' 5326 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_14 : (List.range' 5338 29).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_15 : (List.range' 5367 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_16 : (List.range' 5386 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_17 : (List.range' 5398 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_18 : (List.range' 5413 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_19 : (List.range' 5430 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_20 : (List.range' 5455 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_21 : (List.range' 5475 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_22 : (List.range' 5482 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_23 : (List.range' 5489 27).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_24 : (List.range' 5516 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_25 : (List.range' 5532 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_26 : (List.range' 5548 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_27 : (List.range' 5570 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_28 : (List.range' 5593 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_29 : (List.range' 5612 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_30 : (List.range' 5624 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_31 : (List.range' 5632 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_32 : (List.range' 5640 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_33 : (List.range' 5657 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_34 : (List.range' 5678 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_35 : (List.range' 5695 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_36 : (List.range' 5706 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_37 : (List.range' 5725 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_38 : (List.range' 5738 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_39 : (List.range' 5748 34).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_40 : (List.range' 5782 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_41 : (List.range' 5801 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_42 : (List.range' 5821 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_43 : (List.range' 5838 24).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_44 : (List.range' 5862 27).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_45 : (List.range' 5889 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_46 : (List.range' 5902 22).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p08_47 : (List.range' 5924 7).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q08_0 : (List.range' 5130 7).all (C14.nodeOK G14) = true :=
  p08_0

theorem q08_1 : (List.range' 5130 22).all (C14.nodeOK G14) = true :=
  all_comb q08_0 p08_1 (by norm_num) (by norm_num)

theorem q08_2 : (List.range' 5130 48).all (C14.nodeOK G14) = true :=
  all_comb q08_1 p08_2 (by norm_num) (by norm_num)

theorem q08_3 : (List.range' 5130 58).all (C14.nodeOK G14) = true :=
  all_comb q08_2 p08_3 (by norm_num) (by norm_num)

theorem q08_4 : (List.range' 5130 74).all (C14.nodeOK G14) = true :=
  all_comb q08_3 p08_4 (by norm_num) (by norm_num)

theorem q08_5 : (List.range' 5130 85).all (C14.nodeOK G14) = true :=
  all_comb q08_4 p08_5 (by norm_num) (by norm_num)

theorem q08_6 : (List.range' 5130 102).all (C14.nodeOK G14) = true :=
  all_comb q08_5 p08_6 (by norm_num) (by norm_num)

theorem q08_7 : (List.range' 5130 131).all (C14.nodeOK G14) = true :=
  all_comb q08_6 p08_7 (by norm_num) (by norm_num)

theorem q08_8 : (List.range' 5130 147).all (C14.nodeOK G14) = true :=
  all_comb q08_7 p08_8 (by norm_num) (by norm_num)

theorem q08_9 : (List.range' 5130 152).all (C14.nodeOK G14) = true :=
  all_comb q08_8 p08_9 (by norm_num) (by norm_num)

theorem q08_10 : (List.range' 5130 169).all (C14.nodeOK G14) = true :=
  all_comb q08_9 p08_10 (by norm_num) (by norm_num)

theorem q08_11 : (List.range' 5130 182).all (C14.nodeOK G14) = true :=
  all_comb q08_10 p08_11 (by norm_num) (by norm_num)

theorem q08_12 : (List.range' 5130 196).all (C14.nodeOK G14) = true :=
  all_comb q08_11 p08_12 (by norm_num) (by norm_num)

theorem q08_13 : (List.range' 5130 208).all (C14.nodeOK G14) = true :=
  all_comb q08_12 p08_13 (by norm_num) (by norm_num)

theorem q08_14 : (List.range' 5130 237).all (C14.nodeOK G14) = true :=
  all_comb q08_13 p08_14 (by norm_num) (by norm_num)

theorem q08_15 : (List.range' 5130 256).all (C14.nodeOK G14) = true :=
  all_comb q08_14 p08_15 (by norm_num) (by norm_num)

theorem q08_16 : (List.range' 5130 268).all (C14.nodeOK G14) = true :=
  all_comb q08_15 p08_16 (by norm_num) (by norm_num)

theorem q08_17 : (List.range' 5130 283).all (C14.nodeOK G14) = true :=
  all_comb q08_16 p08_17 (by norm_num) (by norm_num)

theorem q08_18 : (List.range' 5130 300).all (C14.nodeOK G14) = true :=
  all_comb q08_17 p08_18 (by norm_num) (by norm_num)

theorem q08_19 : (List.range' 5130 325).all (C14.nodeOK G14) = true :=
  all_comb q08_18 p08_19 (by norm_num) (by norm_num)

theorem q08_20 : (List.range' 5130 345).all (C14.nodeOK G14) = true :=
  all_comb q08_19 p08_20 (by norm_num) (by norm_num)

theorem q08_21 : (List.range' 5130 352).all (C14.nodeOK G14) = true :=
  all_comb q08_20 p08_21 (by norm_num) (by norm_num)

theorem q08_22 : (List.range' 5130 359).all (C14.nodeOK G14) = true :=
  all_comb q08_21 p08_22 (by norm_num) (by norm_num)

theorem q08_23 : (List.range' 5130 386).all (C14.nodeOK G14) = true :=
  all_comb q08_22 p08_23 (by norm_num) (by norm_num)

theorem q08_24 : (List.range' 5130 402).all (C14.nodeOK G14) = true :=
  all_comb q08_23 p08_24 (by norm_num) (by norm_num)

theorem q08_25 : (List.range' 5130 418).all (C14.nodeOK G14) = true :=
  all_comb q08_24 p08_25 (by norm_num) (by norm_num)

theorem q08_26 : (List.range' 5130 440).all (C14.nodeOK G14) = true :=
  all_comb q08_25 p08_26 (by norm_num) (by norm_num)

theorem q08_27 : (List.range' 5130 463).all (C14.nodeOK G14) = true :=
  all_comb q08_26 p08_27 (by norm_num) (by norm_num)

theorem q08_28 : (List.range' 5130 482).all (C14.nodeOK G14) = true :=
  all_comb q08_27 p08_28 (by norm_num) (by norm_num)

theorem q08_29 : (List.range' 5130 494).all (C14.nodeOK G14) = true :=
  all_comb q08_28 p08_29 (by norm_num) (by norm_num)

theorem q08_30 : (List.range' 5130 502).all (C14.nodeOK G14) = true :=
  all_comb q08_29 p08_30 (by norm_num) (by norm_num)

theorem q08_31 : (List.range' 5130 510).all (C14.nodeOK G14) = true :=
  all_comb q08_30 p08_31 (by norm_num) (by norm_num)

theorem q08_32 : (List.range' 5130 527).all (C14.nodeOK G14) = true :=
  all_comb q08_31 p08_32 (by norm_num) (by norm_num)

theorem q08_33 : (List.range' 5130 548).all (C14.nodeOK G14) = true :=
  all_comb q08_32 p08_33 (by norm_num) (by norm_num)

theorem q08_34 : (List.range' 5130 565).all (C14.nodeOK G14) = true :=
  all_comb q08_33 p08_34 (by norm_num) (by norm_num)

theorem q08_35 : (List.range' 5130 576).all (C14.nodeOK G14) = true :=
  all_comb q08_34 p08_35 (by norm_num) (by norm_num)

theorem q08_36 : (List.range' 5130 595).all (C14.nodeOK G14) = true :=
  all_comb q08_35 p08_36 (by norm_num) (by norm_num)

theorem q08_37 : (List.range' 5130 608).all (C14.nodeOK G14) = true :=
  all_comb q08_36 p08_37 (by norm_num) (by norm_num)

theorem q08_38 : (List.range' 5130 618).all (C14.nodeOK G14) = true :=
  all_comb q08_37 p08_38 (by norm_num) (by norm_num)

theorem q08_39 : (List.range' 5130 652).all (C14.nodeOK G14) = true :=
  all_comb q08_38 p08_39 (by norm_num) (by norm_num)

theorem q08_40 : (List.range' 5130 671).all (C14.nodeOK G14) = true :=
  all_comb q08_39 p08_40 (by norm_num) (by norm_num)

theorem q08_41 : (List.range' 5130 691).all (C14.nodeOK G14) = true :=
  all_comb q08_40 p08_41 (by norm_num) (by norm_num)

theorem q08_42 : (List.range' 5130 708).all (C14.nodeOK G14) = true :=
  all_comb q08_41 p08_42 (by norm_num) (by norm_num)

theorem q08_43 : (List.range' 5130 732).all (C14.nodeOK G14) = true :=
  all_comb q08_42 p08_43 (by norm_num) (by norm_num)

theorem q08_44 : (List.range' 5130 759).all (C14.nodeOK G14) = true :=
  all_comb q08_43 p08_44 (by norm_num) (by norm_num)

theorem q08_45 : (List.range' 5130 772).all (C14.nodeOK G14) = true :=
  all_comb q08_44 p08_45 (by norm_num) (by norm_num)

theorem q08_46 : (List.range' 5130 794).all (C14.nodeOK G14) = true :=
  all_comb q08_45 p08_46 (by norm_num) (by norm_num)

theorem q08_47 : (List.range' 5130 801).all (C14.nodeOK G14) = true :=
  all_comb q08_46 p08_47 (by norm_num) (by norm_num)

theorem ok08 : (List.range' 5130 801).all (C14.nodeOK G14) = true :=
  q08_47

end NormalNumbers.SqrtTwoRoutes.RunBudget14
