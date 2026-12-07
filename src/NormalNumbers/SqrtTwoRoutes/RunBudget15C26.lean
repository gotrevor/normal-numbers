/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 24205..25338. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p26_0 : (List.range' 24205 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_1 : (List.range' 24225 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_2 : (List.range' 24252 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_3 : (List.range' 24274 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_4 : (List.range' 24292 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_5 : (List.range' 24309 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_6 : (List.range' 24342 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_7 : (List.range' 24363 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_8 : (List.range' 24390 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_9 : (List.range' 24408 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_10 : (List.range' 24418 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_11 : (List.range' 24430 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_12 : (List.range' 24440 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_13 : (List.range' 24466 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_14 : (List.range' 24485 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_15 : (List.range' 24505 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_16 : (List.range' 24529 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_17 : (List.range' 24543 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_18 : (List.range' 24563 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_19 : (List.range' 24586 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_20 : (List.range' 24617 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_21 : (List.range' 24640 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_22 : (List.range' 24653 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_23 : (List.range' 24678 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_24 : (List.range' 24691 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_25 : (List.range' 24731 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_26 : (List.range' 24747 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_27 : (List.range' 24774 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_28 : (List.range' 24792 51).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_29 : (List.range' 24843 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_30 : (List.range' 24862 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_31 : (List.range' 24875 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_32 : (List.range' 24887 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_33 : (List.range' 24910 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_34 : (List.range' 24928 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_35 : (List.range' 24941 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_36 : (List.range' 24974 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_37 : (List.range' 25001 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_38 : (List.range' 25019 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_39 : (List.range' 25039 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_40 : (List.range' 25062 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_41 : (List.range' 25081 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_42 : (List.range' 25103 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_43 : (List.range' 25126 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_44 : (List.range' 25158 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_45 : (List.range' 25179 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_46 : (List.range' 25194 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_47 : (List.range' 25212 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_48 : (List.range' 25243 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_49 : (List.range' 25268 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_50 : (List.range' 25289 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_51 : (List.range' 25312 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p26_52 : (List.range' 25337 2).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q26_0 : (List.range' 24205 20).all (C15.nodeOK G15) = true :=
  p26_0

theorem q26_1 : (List.range' 24205 47).all (C15.nodeOK G15) = true :=
  all_comb q26_0 p26_1 (by norm_num) (by norm_num)

theorem q26_2 : (List.range' 24205 69).all (C15.nodeOK G15) = true :=
  all_comb q26_1 p26_2 (by norm_num) (by norm_num)

theorem q26_3 : (List.range' 24205 87).all (C15.nodeOK G15) = true :=
  all_comb q26_2 p26_3 (by norm_num) (by norm_num)

theorem q26_4 : (List.range' 24205 104).all (C15.nodeOK G15) = true :=
  all_comb q26_3 p26_4 (by norm_num) (by norm_num)

theorem q26_5 : (List.range' 24205 137).all (C15.nodeOK G15) = true :=
  all_comb q26_4 p26_5 (by norm_num) (by norm_num)

theorem q26_6 : (List.range' 24205 158).all (C15.nodeOK G15) = true :=
  all_comb q26_5 p26_6 (by norm_num) (by norm_num)

theorem q26_7 : (List.range' 24205 185).all (C15.nodeOK G15) = true :=
  all_comb q26_6 p26_7 (by norm_num) (by norm_num)

theorem q26_8 : (List.range' 24205 203).all (C15.nodeOK G15) = true :=
  all_comb q26_7 p26_8 (by norm_num) (by norm_num)

theorem q26_9 : (List.range' 24205 213).all (C15.nodeOK G15) = true :=
  all_comb q26_8 p26_9 (by norm_num) (by norm_num)

theorem q26_10 : (List.range' 24205 225).all (C15.nodeOK G15) = true :=
  all_comb q26_9 p26_10 (by norm_num) (by norm_num)

theorem q26_11 : (List.range' 24205 235).all (C15.nodeOK G15) = true :=
  all_comb q26_10 p26_11 (by norm_num) (by norm_num)

theorem q26_12 : (List.range' 24205 261).all (C15.nodeOK G15) = true :=
  all_comb q26_11 p26_12 (by norm_num) (by norm_num)

theorem q26_13 : (List.range' 24205 280).all (C15.nodeOK G15) = true :=
  all_comb q26_12 p26_13 (by norm_num) (by norm_num)

theorem q26_14 : (List.range' 24205 300).all (C15.nodeOK G15) = true :=
  all_comb q26_13 p26_14 (by norm_num) (by norm_num)

theorem q26_15 : (List.range' 24205 324).all (C15.nodeOK G15) = true :=
  all_comb q26_14 p26_15 (by norm_num) (by norm_num)

theorem q26_16 : (List.range' 24205 338).all (C15.nodeOK G15) = true :=
  all_comb q26_15 p26_16 (by norm_num) (by norm_num)

theorem q26_17 : (List.range' 24205 358).all (C15.nodeOK G15) = true :=
  all_comb q26_16 p26_17 (by norm_num) (by norm_num)

theorem q26_18 : (List.range' 24205 381).all (C15.nodeOK G15) = true :=
  all_comb q26_17 p26_18 (by norm_num) (by norm_num)

theorem q26_19 : (List.range' 24205 412).all (C15.nodeOK G15) = true :=
  all_comb q26_18 p26_19 (by norm_num) (by norm_num)

theorem q26_20 : (List.range' 24205 435).all (C15.nodeOK G15) = true :=
  all_comb q26_19 p26_20 (by norm_num) (by norm_num)

theorem q26_21 : (List.range' 24205 448).all (C15.nodeOK G15) = true :=
  all_comb q26_20 p26_21 (by norm_num) (by norm_num)

theorem q26_22 : (List.range' 24205 473).all (C15.nodeOK G15) = true :=
  all_comb q26_21 p26_22 (by norm_num) (by norm_num)

theorem q26_23 : (List.range' 24205 486).all (C15.nodeOK G15) = true :=
  all_comb q26_22 p26_23 (by norm_num) (by norm_num)

theorem q26_24 : (List.range' 24205 526).all (C15.nodeOK G15) = true :=
  all_comb q26_23 p26_24 (by norm_num) (by norm_num)

theorem q26_25 : (List.range' 24205 542).all (C15.nodeOK G15) = true :=
  all_comb q26_24 p26_25 (by norm_num) (by norm_num)

theorem q26_26 : (List.range' 24205 569).all (C15.nodeOK G15) = true :=
  all_comb q26_25 p26_26 (by norm_num) (by norm_num)

theorem q26_27 : (List.range' 24205 587).all (C15.nodeOK G15) = true :=
  all_comb q26_26 p26_27 (by norm_num) (by norm_num)

theorem q26_28 : (List.range' 24205 638).all (C15.nodeOK G15) = true :=
  all_comb q26_27 p26_28 (by norm_num) (by norm_num)

theorem q26_29 : (List.range' 24205 657).all (C15.nodeOK G15) = true :=
  all_comb q26_28 p26_29 (by norm_num) (by norm_num)

theorem q26_30 : (List.range' 24205 670).all (C15.nodeOK G15) = true :=
  all_comb q26_29 p26_30 (by norm_num) (by norm_num)

theorem q26_31 : (List.range' 24205 682).all (C15.nodeOK G15) = true :=
  all_comb q26_30 p26_31 (by norm_num) (by norm_num)

theorem q26_32 : (List.range' 24205 705).all (C15.nodeOK G15) = true :=
  all_comb q26_31 p26_32 (by norm_num) (by norm_num)

theorem q26_33 : (List.range' 24205 723).all (C15.nodeOK G15) = true :=
  all_comb q26_32 p26_33 (by norm_num) (by norm_num)

theorem q26_34 : (List.range' 24205 736).all (C15.nodeOK G15) = true :=
  all_comb q26_33 p26_34 (by norm_num) (by norm_num)

theorem q26_35 : (List.range' 24205 769).all (C15.nodeOK G15) = true :=
  all_comb q26_34 p26_35 (by norm_num) (by norm_num)

theorem q26_36 : (List.range' 24205 796).all (C15.nodeOK G15) = true :=
  all_comb q26_35 p26_36 (by norm_num) (by norm_num)

theorem q26_37 : (List.range' 24205 814).all (C15.nodeOK G15) = true :=
  all_comb q26_36 p26_37 (by norm_num) (by norm_num)

theorem q26_38 : (List.range' 24205 834).all (C15.nodeOK G15) = true :=
  all_comb q26_37 p26_38 (by norm_num) (by norm_num)

theorem q26_39 : (List.range' 24205 857).all (C15.nodeOK G15) = true :=
  all_comb q26_38 p26_39 (by norm_num) (by norm_num)

theorem q26_40 : (List.range' 24205 876).all (C15.nodeOK G15) = true :=
  all_comb q26_39 p26_40 (by norm_num) (by norm_num)

theorem q26_41 : (List.range' 24205 898).all (C15.nodeOK G15) = true :=
  all_comb q26_40 p26_41 (by norm_num) (by norm_num)

theorem q26_42 : (List.range' 24205 921).all (C15.nodeOK G15) = true :=
  all_comb q26_41 p26_42 (by norm_num) (by norm_num)

theorem q26_43 : (List.range' 24205 953).all (C15.nodeOK G15) = true :=
  all_comb q26_42 p26_43 (by norm_num) (by norm_num)

theorem q26_44 : (List.range' 24205 974).all (C15.nodeOK G15) = true :=
  all_comb q26_43 p26_44 (by norm_num) (by norm_num)

theorem q26_45 : (List.range' 24205 989).all (C15.nodeOK G15) = true :=
  all_comb q26_44 p26_45 (by norm_num) (by norm_num)

theorem q26_46 : (List.range' 24205 1007).all (C15.nodeOK G15) = true :=
  all_comb q26_45 p26_46 (by norm_num) (by norm_num)

theorem q26_47 : (List.range' 24205 1038).all (C15.nodeOK G15) = true :=
  all_comb q26_46 p26_47 (by norm_num) (by norm_num)

theorem q26_48 : (List.range' 24205 1063).all (C15.nodeOK G15) = true :=
  all_comb q26_47 p26_48 (by norm_num) (by norm_num)

theorem q26_49 : (List.range' 24205 1084).all (C15.nodeOK G15) = true :=
  all_comb q26_48 p26_49 (by norm_num) (by norm_num)

theorem q26_50 : (List.range' 24205 1107).all (C15.nodeOK G15) = true :=
  all_comb q26_49 p26_50 (by norm_num) (by norm_num)

theorem q26_51 : (List.range' 24205 1132).all (C15.nodeOK G15) = true :=
  all_comb q26_50 p26_51 (by norm_num) (by norm_num)

theorem q26_52 : (List.range' 24205 1134).all (C15.nodeOK G15) = true :=
  all_comb q26_51 p26_52 (by norm_num) (by norm_num)

theorem ok26 : (List.range' 24205 1134).all (C15.nodeOK G15) = true :=
  q26_52

end NormalNumbers.SqrtTwoRoutes.RunBudget15
