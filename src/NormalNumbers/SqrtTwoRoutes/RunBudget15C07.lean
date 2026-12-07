/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 5606..6523. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p07_0 : (List.range' 5606 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_1 : (List.range' 5628 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_2 : (List.range' 5648 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_3 : (List.range' 5665 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_4 : (List.range' 5677 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_5 : (List.range' 5686 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_6 : (List.range' 5698 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_7 : (List.range' 5707 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_8 : (List.range' 5721 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_9 : (List.range' 5742 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_10 : (List.range' 5754 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_11 : (List.range' 5783 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_12 : (List.range' 5806 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_13 : (List.range' 5826 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_14 : (List.range' 5847 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_15 : (List.range' 5858 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_16 : (List.range' 5886 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_17 : (List.range' 5900 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_18 : (List.range' 5919 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_19 : (List.range' 5933 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_20 : (List.range' 5959 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_21 : (List.range' 5979 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_22 : (List.range' 6008 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_23 : (List.range' 6021 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_24 : (List.range' 6033 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_25 : (List.range' 6052 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_26 : (List.range' 6072 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_27 : (List.range' 6090 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_28 : (List.range' 6112 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_29 : (List.range' 6121 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_30 : (List.range' 6153 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_31 : (List.range' 6178 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_32 : (List.range' 6181 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_33 : (List.range' 6196 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_34 : (List.range' 6212 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_35 : (List.range' 6243 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_36 : (List.range' 6261 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_37 : (List.range' 6286 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_38 : (List.range' 6296 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_39 : (List.range' 6310 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_40 : (List.range' 6322 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_41 : (List.range' 6347 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_42 : (List.range' 6370 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_43 : (List.range' 6387 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_44 : (List.range' 6411 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_45 : (List.range' 6439 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_46 : (List.range' 6470 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_47 : (List.range' 6489 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_48 : (List.range' 6495 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_49 : (List.range' 6497 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p07_50 : (List.range' 6515 9).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q07_0 : (List.range' 5606 22).all (C15.nodeOK G15) = true :=
  p07_0

theorem q07_1 : (List.range' 5606 42).all (C15.nodeOK G15) = true :=
  all_comb q07_0 p07_1 (by norm_num) (by norm_num)

theorem q07_2 : (List.range' 5606 59).all (C15.nodeOK G15) = true :=
  all_comb q07_1 p07_2 (by norm_num) (by norm_num)

theorem q07_3 : (List.range' 5606 71).all (C15.nodeOK G15) = true :=
  all_comb q07_2 p07_3 (by norm_num) (by norm_num)

theorem q07_4 : (List.range' 5606 80).all (C15.nodeOK G15) = true :=
  all_comb q07_3 p07_4 (by norm_num) (by norm_num)

theorem q07_5 : (List.range' 5606 92).all (C15.nodeOK G15) = true :=
  all_comb q07_4 p07_5 (by norm_num) (by norm_num)

theorem q07_6 : (List.range' 5606 101).all (C15.nodeOK G15) = true :=
  all_comb q07_5 p07_6 (by norm_num) (by norm_num)

theorem q07_7 : (List.range' 5606 115).all (C15.nodeOK G15) = true :=
  all_comb q07_6 p07_7 (by norm_num) (by norm_num)

theorem q07_8 : (List.range' 5606 136).all (C15.nodeOK G15) = true :=
  all_comb q07_7 p07_8 (by norm_num) (by norm_num)

theorem q07_9 : (List.range' 5606 148).all (C15.nodeOK G15) = true :=
  all_comb q07_8 p07_9 (by norm_num) (by norm_num)

theorem q07_10 : (List.range' 5606 177).all (C15.nodeOK G15) = true :=
  all_comb q07_9 p07_10 (by norm_num) (by norm_num)

theorem q07_11 : (List.range' 5606 200).all (C15.nodeOK G15) = true :=
  all_comb q07_10 p07_11 (by norm_num) (by norm_num)

theorem q07_12 : (List.range' 5606 220).all (C15.nodeOK G15) = true :=
  all_comb q07_11 p07_12 (by norm_num) (by norm_num)

theorem q07_13 : (List.range' 5606 241).all (C15.nodeOK G15) = true :=
  all_comb q07_12 p07_13 (by norm_num) (by norm_num)

theorem q07_14 : (List.range' 5606 252).all (C15.nodeOK G15) = true :=
  all_comb q07_13 p07_14 (by norm_num) (by norm_num)

theorem q07_15 : (List.range' 5606 280).all (C15.nodeOK G15) = true :=
  all_comb q07_14 p07_15 (by norm_num) (by norm_num)

theorem q07_16 : (List.range' 5606 294).all (C15.nodeOK G15) = true :=
  all_comb q07_15 p07_16 (by norm_num) (by norm_num)

theorem q07_17 : (List.range' 5606 313).all (C15.nodeOK G15) = true :=
  all_comb q07_16 p07_17 (by norm_num) (by norm_num)

theorem q07_18 : (List.range' 5606 327).all (C15.nodeOK G15) = true :=
  all_comb q07_17 p07_18 (by norm_num) (by norm_num)

theorem q07_19 : (List.range' 5606 353).all (C15.nodeOK G15) = true :=
  all_comb q07_18 p07_19 (by norm_num) (by norm_num)

theorem q07_20 : (List.range' 5606 373).all (C15.nodeOK G15) = true :=
  all_comb q07_19 p07_20 (by norm_num) (by norm_num)

theorem q07_21 : (List.range' 5606 402).all (C15.nodeOK G15) = true :=
  all_comb q07_20 p07_21 (by norm_num) (by norm_num)

theorem q07_22 : (List.range' 5606 415).all (C15.nodeOK G15) = true :=
  all_comb q07_21 p07_22 (by norm_num) (by norm_num)

theorem q07_23 : (List.range' 5606 427).all (C15.nodeOK G15) = true :=
  all_comb q07_22 p07_23 (by norm_num) (by norm_num)

theorem q07_24 : (List.range' 5606 446).all (C15.nodeOK G15) = true :=
  all_comb q07_23 p07_24 (by norm_num) (by norm_num)

theorem q07_25 : (List.range' 5606 466).all (C15.nodeOK G15) = true :=
  all_comb q07_24 p07_25 (by norm_num) (by norm_num)

theorem q07_26 : (List.range' 5606 484).all (C15.nodeOK G15) = true :=
  all_comb q07_25 p07_26 (by norm_num) (by norm_num)

theorem q07_27 : (List.range' 5606 506).all (C15.nodeOK G15) = true :=
  all_comb q07_26 p07_27 (by norm_num) (by norm_num)

theorem q07_28 : (List.range' 5606 515).all (C15.nodeOK G15) = true :=
  all_comb q07_27 p07_28 (by norm_num) (by norm_num)

theorem q07_29 : (List.range' 5606 547).all (C15.nodeOK G15) = true :=
  all_comb q07_28 p07_29 (by norm_num) (by norm_num)

theorem q07_30 : (List.range' 5606 572).all (C15.nodeOK G15) = true :=
  all_comb q07_29 p07_30 (by norm_num) (by norm_num)

theorem q07_31 : (List.range' 5606 575).all (C15.nodeOK G15) = true :=
  all_comb q07_30 p07_31 (by norm_num) (by norm_num)

theorem q07_32 : (List.range' 5606 590).all (C15.nodeOK G15) = true :=
  all_comb q07_31 p07_32 (by norm_num) (by norm_num)

theorem q07_33 : (List.range' 5606 606).all (C15.nodeOK G15) = true :=
  all_comb q07_32 p07_33 (by norm_num) (by norm_num)

theorem q07_34 : (List.range' 5606 637).all (C15.nodeOK G15) = true :=
  all_comb q07_33 p07_34 (by norm_num) (by norm_num)

theorem q07_35 : (List.range' 5606 655).all (C15.nodeOK G15) = true :=
  all_comb q07_34 p07_35 (by norm_num) (by norm_num)

theorem q07_36 : (List.range' 5606 680).all (C15.nodeOK G15) = true :=
  all_comb q07_35 p07_36 (by norm_num) (by norm_num)

theorem q07_37 : (List.range' 5606 690).all (C15.nodeOK G15) = true :=
  all_comb q07_36 p07_37 (by norm_num) (by norm_num)

theorem q07_38 : (List.range' 5606 704).all (C15.nodeOK G15) = true :=
  all_comb q07_37 p07_38 (by norm_num) (by norm_num)

theorem q07_39 : (List.range' 5606 716).all (C15.nodeOK G15) = true :=
  all_comb q07_38 p07_39 (by norm_num) (by norm_num)

theorem q07_40 : (List.range' 5606 741).all (C15.nodeOK G15) = true :=
  all_comb q07_39 p07_40 (by norm_num) (by norm_num)

theorem q07_41 : (List.range' 5606 764).all (C15.nodeOK G15) = true :=
  all_comb q07_40 p07_41 (by norm_num) (by norm_num)

theorem q07_42 : (List.range' 5606 781).all (C15.nodeOK G15) = true :=
  all_comb q07_41 p07_42 (by norm_num) (by norm_num)

theorem q07_43 : (List.range' 5606 805).all (C15.nodeOK G15) = true :=
  all_comb q07_42 p07_43 (by norm_num) (by norm_num)

theorem q07_44 : (List.range' 5606 833).all (C15.nodeOK G15) = true :=
  all_comb q07_43 p07_44 (by norm_num) (by norm_num)

theorem q07_45 : (List.range' 5606 864).all (C15.nodeOK G15) = true :=
  all_comb q07_44 p07_45 (by norm_num) (by norm_num)

theorem q07_46 : (List.range' 5606 883).all (C15.nodeOK G15) = true :=
  all_comb q07_45 p07_46 (by norm_num) (by norm_num)

theorem q07_47 : (List.range' 5606 889).all (C15.nodeOK G15) = true :=
  all_comb q07_46 p07_47 (by norm_num) (by norm_num)

theorem q07_48 : (List.range' 5606 891).all (C15.nodeOK G15) = true :=
  all_comb q07_47 p07_48 (by norm_num) (by norm_num)

theorem q07_49 : (List.range' 5606 909).all (C15.nodeOK G15) = true :=
  all_comb q07_48 p07_49 (by norm_num) (by norm_num)

theorem q07_50 : (List.range' 5606 918).all (C15.nodeOK G15) = true :=
  all_comb q07_49 p07_50 (by norm_num) (by norm_num)

theorem ok07 : (List.range' 5606 918).all (C15.nodeOK G15) = true :=
  q07_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
