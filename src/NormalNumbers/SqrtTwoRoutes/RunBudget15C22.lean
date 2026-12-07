/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 20130..21043. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p22_0 : (List.range' 20130 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_1 : (List.range' 20152 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_2 : (List.range' 20167 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_3 : (List.range' 20191 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_4 : (List.range' 20221 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_5 : (List.range' 20225 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_6 : (List.range' 20239 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_7 : (List.range' 20260 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_8 : (List.range' 20278 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_9 : (List.range' 20300 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_10 : (List.range' 20323 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_11 : (List.range' 20343 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_12 : (List.range' 20369 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_13 : (List.range' 20377 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_14 : (List.range' 20390 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_15 : (List.range' 20405 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_16 : (List.range' 20414 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_17 : (List.range' 20426 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_18 : (List.range' 20446 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_19 : (List.range' 20469 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_20 : (List.range' 20491 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_21 : (List.range' 20517 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_22 : (List.range' 20527 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_23 : (List.range' 20543 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_24 : (List.range' 20552 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_25 : (List.range' 20575 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_26 : (List.range' 20586 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_27 : (List.range' 20597 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_28 : (List.range' 20615 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_29 : (List.range' 20626 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_30 : (List.range' 20635 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_31 : (List.range' 20653 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_32 : (List.range' 20673 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_33 : (List.range' 20696 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_34 : (List.range' 20726 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_35 : (List.range' 20747 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_36 : (List.range' 20757 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_37 : (List.range' 20776 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_38 : (List.range' 20802 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_39 : (List.range' 20832 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_40 : (List.range' 20850 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_41 : (List.range' 20868 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_42 : (List.range' 20882 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_43 : (List.range' 20898 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_44 : (List.range' 20912 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_45 : (List.range' 20933 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_46 : (List.range' 20945 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_47 : (List.range' 20964 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_48 : (List.range' 20983 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_49 : (List.range' 21004 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_50 : (List.range' 21021 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p22_51 : (List.range' 21039 5).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q22_0 : (List.range' 20130 22).all (C15.nodeOK G15) = true :=
  p22_0

theorem q22_1 : (List.range' 20130 37).all (C15.nodeOK G15) = true :=
  all_comb q22_0 p22_1 (by norm_num) (by norm_num)

theorem q22_2 : (List.range' 20130 61).all (C15.nodeOK G15) = true :=
  all_comb q22_1 p22_2 (by norm_num) (by norm_num)

theorem q22_3 : (List.range' 20130 91).all (C15.nodeOK G15) = true :=
  all_comb q22_2 p22_3 (by norm_num) (by norm_num)

theorem q22_4 : (List.range' 20130 95).all (C15.nodeOK G15) = true :=
  all_comb q22_3 p22_4 (by norm_num) (by norm_num)

theorem q22_5 : (List.range' 20130 109).all (C15.nodeOK G15) = true :=
  all_comb q22_4 p22_5 (by norm_num) (by norm_num)

theorem q22_6 : (List.range' 20130 130).all (C15.nodeOK G15) = true :=
  all_comb q22_5 p22_6 (by norm_num) (by norm_num)

theorem q22_7 : (List.range' 20130 148).all (C15.nodeOK G15) = true :=
  all_comb q22_6 p22_7 (by norm_num) (by norm_num)

theorem q22_8 : (List.range' 20130 170).all (C15.nodeOK G15) = true :=
  all_comb q22_7 p22_8 (by norm_num) (by norm_num)

theorem q22_9 : (List.range' 20130 193).all (C15.nodeOK G15) = true :=
  all_comb q22_8 p22_9 (by norm_num) (by norm_num)

theorem q22_10 : (List.range' 20130 213).all (C15.nodeOK G15) = true :=
  all_comb q22_9 p22_10 (by norm_num) (by norm_num)

theorem q22_11 : (List.range' 20130 239).all (C15.nodeOK G15) = true :=
  all_comb q22_10 p22_11 (by norm_num) (by norm_num)

theorem q22_12 : (List.range' 20130 247).all (C15.nodeOK G15) = true :=
  all_comb q22_11 p22_12 (by norm_num) (by norm_num)

theorem q22_13 : (List.range' 20130 260).all (C15.nodeOK G15) = true :=
  all_comb q22_12 p22_13 (by norm_num) (by norm_num)

theorem q22_14 : (List.range' 20130 275).all (C15.nodeOK G15) = true :=
  all_comb q22_13 p22_14 (by norm_num) (by norm_num)

theorem q22_15 : (List.range' 20130 284).all (C15.nodeOK G15) = true :=
  all_comb q22_14 p22_15 (by norm_num) (by norm_num)

theorem q22_16 : (List.range' 20130 296).all (C15.nodeOK G15) = true :=
  all_comb q22_15 p22_16 (by norm_num) (by norm_num)

theorem q22_17 : (List.range' 20130 316).all (C15.nodeOK G15) = true :=
  all_comb q22_16 p22_17 (by norm_num) (by norm_num)

theorem q22_18 : (List.range' 20130 339).all (C15.nodeOK G15) = true :=
  all_comb q22_17 p22_18 (by norm_num) (by norm_num)

theorem q22_19 : (List.range' 20130 361).all (C15.nodeOK G15) = true :=
  all_comb q22_18 p22_19 (by norm_num) (by norm_num)

theorem q22_20 : (List.range' 20130 387).all (C15.nodeOK G15) = true :=
  all_comb q22_19 p22_20 (by norm_num) (by norm_num)

theorem q22_21 : (List.range' 20130 397).all (C15.nodeOK G15) = true :=
  all_comb q22_20 p22_21 (by norm_num) (by norm_num)

theorem q22_22 : (List.range' 20130 413).all (C15.nodeOK G15) = true :=
  all_comb q22_21 p22_22 (by norm_num) (by norm_num)

theorem q22_23 : (List.range' 20130 422).all (C15.nodeOK G15) = true :=
  all_comb q22_22 p22_23 (by norm_num) (by norm_num)

theorem q22_24 : (List.range' 20130 445).all (C15.nodeOK G15) = true :=
  all_comb q22_23 p22_24 (by norm_num) (by norm_num)

theorem q22_25 : (List.range' 20130 456).all (C15.nodeOK G15) = true :=
  all_comb q22_24 p22_25 (by norm_num) (by norm_num)

theorem q22_26 : (List.range' 20130 467).all (C15.nodeOK G15) = true :=
  all_comb q22_25 p22_26 (by norm_num) (by norm_num)

theorem q22_27 : (List.range' 20130 485).all (C15.nodeOK G15) = true :=
  all_comb q22_26 p22_27 (by norm_num) (by norm_num)

theorem q22_28 : (List.range' 20130 496).all (C15.nodeOK G15) = true :=
  all_comb q22_27 p22_28 (by norm_num) (by norm_num)

theorem q22_29 : (List.range' 20130 505).all (C15.nodeOK G15) = true :=
  all_comb q22_28 p22_29 (by norm_num) (by norm_num)

theorem q22_30 : (List.range' 20130 523).all (C15.nodeOK G15) = true :=
  all_comb q22_29 p22_30 (by norm_num) (by norm_num)

theorem q22_31 : (List.range' 20130 543).all (C15.nodeOK G15) = true :=
  all_comb q22_30 p22_31 (by norm_num) (by norm_num)

theorem q22_32 : (List.range' 20130 566).all (C15.nodeOK G15) = true :=
  all_comb q22_31 p22_32 (by norm_num) (by norm_num)

theorem q22_33 : (List.range' 20130 596).all (C15.nodeOK G15) = true :=
  all_comb q22_32 p22_33 (by norm_num) (by norm_num)

theorem q22_34 : (List.range' 20130 617).all (C15.nodeOK G15) = true :=
  all_comb q22_33 p22_34 (by norm_num) (by norm_num)

theorem q22_35 : (List.range' 20130 627).all (C15.nodeOK G15) = true :=
  all_comb q22_34 p22_35 (by norm_num) (by norm_num)

theorem q22_36 : (List.range' 20130 646).all (C15.nodeOK G15) = true :=
  all_comb q22_35 p22_36 (by norm_num) (by norm_num)

theorem q22_37 : (List.range' 20130 672).all (C15.nodeOK G15) = true :=
  all_comb q22_36 p22_37 (by norm_num) (by norm_num)

theorem q22_38 : (List.range' 20130 702).all (C15.nodeOK G15) = true :=
  all_comb q22_37 p22_38 (by norm_num) (by norm_num)

theorem q22_39 : (List.range' 20130 720).all (C15.nodeOK G15) = true :=
  all_comb q22_38 p22_39 (by norm_num) (by norm_num)

theorem q22_40 : (List.range' 20130 738).all (C15.nodeOK G15) = true :=
  all_comb q22_39 p22_40 (by norm_num) (by norm_num)

theorem q22_41 : (List.range' 20130 752).all (C15.nodeOK G15) = true :=
  all_comb q22_40 p22_41 (by norm_num) (by norm_num)

theorem q22_42 : (List.range' 20130 768).all (C15.nodeOK G15) = true :=
  all_comb q22_41 p22_42 (by norm_num) (by norm_num)

theorem q22_43 : (List.range' 20130 782).all (C15.nodeOK G15) = true :=
  all_comb q22_42 p22_43 (by norm_num) (by norm_num)

theorem q22_44 : (List.range' 20130 803).all (C15.nodeOK G15) = true :=
  all_comb q22_43 p22_44 (by norm_num) (by norm_num)

theorem q22_45 : (List.range' 20130 815).all (C15.nodeOK G15) = true :=
  all_comb q22_44 p22_45 (by norm_num) (by norm_num)

theorem q22_46 : (List.range' 20130 834).all (C15.nodeOK G15) = true :=
  all_comb q22_45 p22_46 (by norm_num) (by norm_num)

theorem q22_47 : (List.range' 20130 853).all (C15.nodeOK G15) = true :=
  all_comb q22_46 p22_47 (by norm_num) (by norm_num)

theorem q22_48 : (List.range' 20130 874).all (C15.nodeOK G15) = true :=
  all_comb q22_47 p22_48 (by norm_num) (by norm_num)

theorem q22_49 : (List.range' 20130 891).all (C15.nodeOK G15) = true :=
  all_comb q22_48 p22_49 (by norm_num) (by norm_num)

theorem q22_50 : (List.range' 20130 909).all (C15.nodeOK G15) = true :=
  all_comb q22_49 p22_50 (by norm_num) (by norm_num)

theorem q22_51 : (List.range' 20130 914).all (C15.nodeOK G15) = true :=
  all_comb q22_50 p22_51 (by norm_num) (by norm_num)

theorem ok22 : (List.range' 20130 914).all (C15.nodeOK G15) = true :=
  q22_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
