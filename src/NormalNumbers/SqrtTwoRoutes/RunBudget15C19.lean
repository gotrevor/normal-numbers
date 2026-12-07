/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 17185..18009. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p19_0 : (List.range' 17185 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_1 : (List.range' 17212 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_2 : (List.range' 17233 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_3 : (List.range' 17249 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_4 : (List.range' 17265 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_5 : (List.range' 17283 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_6 : (List.range' 17297 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_7 : (List.range' 17311 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_8 : (List.range' 17315 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_9 : (List.range' 17324 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_10 : (List.range' 17338 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_11 : (List.range' 17351 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_12 : (List.range' 17372 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_13 : (List.range' 17382 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_14 : (List.range' 17385 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_15 : (List.range' 17387 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_16 : (List.range' 17405 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_17 : (List.range' 17427 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_18 : (List.range' 17454 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_19 : (List.range' 17474 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_20 : (List.range' 17487 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_21 : (List.range' 17502 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_22 : (List.range' 17517 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_23 : (List.range' 17537 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_24 : (List.range' 17550 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_25 : (List.range' 17567 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_26 : (List.range' 17587 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_27 : (List.range' 17603 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_28 : (List.range' 17618 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_29 : (List.range' 17623 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_30 : (List.range' 17642 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_31 : (List.range' 17659 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_32 : (List.range' 17675 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_33 : (List.range' 17691 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_34 : (List.range' 17710 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_35 : (List.range' 17741 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_36 : (List.range' 17770 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_37 : (List.range' 17791 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_38 : (List.range' 17796 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_39 : (List.range' 17815 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_40 : (List.range' 17825 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_41 : (List.range' 17842 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_42 : (List.range' 17860 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_43 : (List.range' 17874 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_44 : (List.range' 17898 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_45 : (List.range' 17910 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_46 : (List.range' 17938 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_47 : (List.range' 17964 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_48 : (List.range' 17976 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_49 : (List.range' 17998 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p19_50 : (List.range' 18001 9).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q19_0 : (List.range' 17185 27).all (C15.nodeOK G15) = true :=
  p19_0

theorem q19_1 : (List.range' 17185 48).all (C15.nodeOK G15) = true :=
  all_comb q19_0 p19_1 (by norm_num) (by norm_num)

theorem q19_2 : (List.range' 17185 64).all (C15.nodeOK G15) = true :=
  all_comb q19_1 p19_2 (by norm_num) (by norm_num)

theorem q19_3 : (List.range' 17185 80).all (C15.nodeOK G15) = true :=
  all_comb q19_2 p19_3 (by norm_num) (by norm_num)

theorem q19_4 : (List.range' 17185 98).all (C15.nodeOK G15) = true :=
  all_comb q19_3 p19_4 (by norm_num) (by norm_num)

theorem q19_5 : (List.range' 17185 112).all (C15.nodeOK G15) = true :=
  all_comb q19_4 p19_5 (by norm_num) (by norm_num)

theorem q19_6 : (List.range' 17185 126).all (C15.nodeOK G15) = true :=
  all_comb q19_5 p19_6 (by norm_num) (by norm_num)

theorem q19_7 : (List.range' 17185 130).all (C15.nodeOK G15) = true :=
  all_comb q19_6 p19_7 (by norm_num) (by norm_num)

theorem q19_8 : (List.range' 17185 139).all (C15.nodeOK G15) = true :=
  all_comb q19_7 p19_8 (by norm_num) (by norm_num)

theorem q19_9 : (List.range' 17185 153).all (C15.nodeOK G15) = true :=
  all_comb q19_8 p19_9 (by norm_num) (by norm_num)

theorem q19_10 : (List.range' 17185 166).all (C15.nodeOK G15) = true :=
  all_comb q19_9 p19_10 (by norm_num) (by norm_num)

theorem q19_11 : (List.range' 17185 187).all (C15.nodeOK G15) = true :=
  all_comb q19_10 p19_11 (by norm_num) (by norm_num)

theorem q19_12 : (List.range' 17185 197).all (C15.nodeOK G15) = true :=
  all_comb q19_11 p19_12 (by norm_num) (by norm_num)

theorem q19_13 : (List.range' 17185 200).all (C15.nodeOK G15) = true :=
  all_comb q19_12 p19_13 (by norm_num) (by norm_num)

theorem q19_14 : (List.range' 17185 202).all (C15.nodeOK G15) = true :=
  all_comb q19_13 p19_14 (by norm_num) (by norm_num)

theorem q19_15 : (List.range' 17185 220).all (C15.nodeOK G15) = true :=
  all_comb q19_14 p19_15 (by norm_num) (by norm_num)

theorem q19_16 : (List.range' 17185 242).all (C15.nodeOK G15) = true :=
  all_comb q19_15 p19_16 (by norm_num) (by norm_num)

theorem q19_17 : (List.range' 17185 269).all (C15.nodeOK G15) = true :=
  all_comb q19_16 p19_17 (by norm_num) (by norm_num)

theorem q19_18 : (List.range' 17185 289).all (C15.nodeOK G15) = true :=
  all_comb q19_17 p19_18 (by norm_num) (by norm_num)

theorem q19_19 : (List.range' 17185 302).all (C15.nodeOK G15) = true :=
  all_comb q19_18 p19_19 (by norm_num) (by norm_num)

theorem q19_20 : (List.range' 17185 317).all (C15.nodeOK G15) = true :=
  all_comb q19_19 p19_20 (by norm_num) (by norm_num)

theorem q19_21 : (List.range' 17185 332).all (C15.nodeOK G15) = true :=
  all_comb q19_20 p19_21 (by norm_num) (by norm_num)

theorem q19_22 : (List.range' 17185 352).all (C15.nodeOK G15) = true :=
  all_comb q19_21 p19_22 (by norm_num) (by norm_num)

theorem q19_23 : (List.range' 17185 365).all (C15.nodeOK G15) = true :=
  all_comb q19_22 p19_23 (by norm_num) (by norm_num)

theorem q19_24 : (List.range' 17185 382).all (C15.nodeOK G15) = true :=
  all_comb q19_23 p19_24 (by norm_num) (by norm_num)

theorem q19_25 : (List.range' 17185 402).all (C15.nodeOK G15) = true :=
  all_comb q19_24 p19_25 (by norm_num) (by norm_num)

theorem q19_26 : (List.range' 17185 418).all (C15.nodeOK G15) = true :=
  all_comb q19_25 p19_26 (by norm_num) (by norm_num)

theorem q19_27 : (List.range' 17185 433).all (C15.nodeOK G15) = true :=
  all_comb q19_26 p19_27 (by norm_num) (by norm_num)

theorem q19_28 : (List.range' 17185 438).all (C15.nodeOK G15) = true :=
  all_comb q19_27 p19_28 (by norm_num) (by norm_num)

theorem q19_29 : (List.range' 17185 457).all (C15.nodeOK G15) = true :=
  all_comb q19_28 p19_29 (by norm_num) (by norm_num)

theorem q19_30 : (List.range' 17185 474).all (C15.nodeOK G15) = true :=
  all_comb q19_29 p19_30 (by norm_num) (by norm_num)

theorem q19_31 : (List.range' 17185 490).all (C15.nodeOK G15) = true :=
  all_comb q19_30 p19_31 (by norm_num) (by norm_num)

theorem q19_32 : (List.range' 17185 506).all (C15.nodeOK G15) = true :=
  all_comb q19_31 p19_32 (by norm_num) (by norm_num)

theorem q19_33 : (List.range' 17185 525).all (C15.nodeOK G15) = true :=
  all_comb q19_32 p19_33 (by norm_num) (by norm_num)

theorem q19_34 : (List.range' 17185 556).all (C15.nodeOK G15) = true :=
  all_comb q19_33 p19_34 (by norm_num) (by norm_num)

theorem q19_35 : (List.range' 17185 585).all (C15.nodeOK G15) = true :=
  all_comb q19_34 p19_35 (by norm_num) (by norm_num)

theorem q19_36 : (List.range' 17185 606).all (C15.nodeOK G15) = true :=
  all_comb q19_35 p19_36 (by norm_num) (by norm_num)

theorem q19_37 : (List.range' 17185 611).all (C15.nodeOK G15) = true :=
  all_comb q19_36 p19_37 (by norm_num) (by norm_num)

theorem q19_38 : (List.range' 17185 630).all (C15.nodeOK G15) = true :=
  all_comb q19_37 p19_38 (by norm_num) (by norm_num)

theorem q19_39 : (List.range' 17185 640).all (C15.nodeOK G15) = true :=
  all_comb q19_38 p19_39 (by norm_num) (by norm_num)

theorem q19_40 : (List.range' 17185 657).all (C15.nodeOK G15) = true :=
  all_comb q19_39 p19_40 (by norm_num) (by norm_num)

theorem q19_41 : (List.range' 17185 675).all (C15.nodeOK G15) = true :=
  all_comb q19_40 p19_41 (by norm_num) (by norm_num)

theorem q19_42 : (List.range' 17185 689).all (C15.nodeOK G15) = true :=
  all_comb q19_41 p19_42 (by norm_num) (by norm_num)

theorem q19_43 : (List.range' 17185 713).all (C15.nodeOK G15) = true :=
  all_comb q19_42 p19_43 (by norm_num) (by norm_num)

theorem q19_44 : (List.range' 17185 725).all (C15.nodeOK G15) = true :=
  all_comb q19_43 p19_44 (by norm_num) (by norm_num)

theorem q19_45 : (List.range' 17185 753).all (C15.nodeOK G15) = true :=
  all_comb q19_44 p19_45 (by norm_num) (by norm_num)

theorem q19_46 : (List.range' 17185 779).all (C15.nodeOK G15) = true :=
  all_comb q19_45 p19_46 (by norm_num) (by norm_num)

theorem q19_47 : (List.range' 17185 791).all (C15.nodeOK G15) = true :=
  all_comb q19_46 p19_47 (by norm_num) (by norm_num)

theorem q19_48 : (List.range' 17185 813).all (C15.nodeOK G15) = true :=
  all_comb q19_47 p19_48 (by norm_num) (by norm_num)

theorem q19_49 : (List.range' 17185 816).all (C15.nodeOK G15) = true :=
  all_comb q19_48 p19_49 (by norm_num) (by norm_num)

theorem q19_50 : (List.range' 17185 825).all (C15.nodeOK G15) = true :=
  all_comb q19_49 p19_50 (by norm_num) (by norm_num)

theorem ok19 : (List.range' 17185 825).all (C15.nodeOK G15) = true :=
  q19_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
