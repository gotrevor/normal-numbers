/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 462..1219. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p01_0 : (List.range' 462 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_1 : (List.range' 470 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_2 : (List.range' 484 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_3 : (List.range' 499 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_4 : (List.range' 504 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_5 : (List.range' 517 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_6 : (List.range' 541 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_7 : (List.range' 552 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_8 : (List.range' 572 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_9 : (List.range' 588 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_10 : (List.range' 598 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_11 : (List.range' 620 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_12 : (List.range' 635 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_13 : (List.range' 650 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_14 : (List.range' 661 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_15 : (List.range' 674 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_16 : (List.range' 688 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_17 : (List.range' 697 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_18 : (List.range' 703 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_19 : (List.range' 718 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_20 : (List.range' 729 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_21 : (List.range' 743 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_22 : (List.range' 746 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_23 : (List.range' 769 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_24 : (List.range' 792 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_25 : (List.range' 811 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_26 : (List.range' 822 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_27 : (List.range' 844 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_28 : (List.range' 858 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_29 : (List.range' 878 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_30 : (List.range' 881 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_31 : (List.range' 901 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_32 : (List.range' 917 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_33 : (List.range' 929 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_34 : (List.range' 949 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_35 : (List.range' 966 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_36 : (List.range' 970 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_37 : (List.range' 999 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_38 : (List.range' 1016 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_39 : (List.range' 1039 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_40 : (List.range' 1048 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_41 : (List.range' 1073 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_42 : (List.range' 1084 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_43 : (List.range' 1108 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_44 : (List.range' 1133 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_45 : (List.range' 1156 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_46 : (List.range' 1175 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_47 : (List.range' 1187 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_48 : (List.range' 1205 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p01_49 : (List.range' 1219 1).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q01_0 : (List.range' 462 8).all (C15.nodeOK G15) = true :=
  p01_0

theorem q01_1 : (List.range' 462 22).all (C15.nodeOK G15) = true :=
  all_comb q01_0 p01_1 (by norm_num) (by norm_num)

theorem q01_2 : (List.range' 462 37).all (C15.nodeOK G15) = true :=
  all_comb q01_1 p01_2 (by norm_num) (by norm_num)

theorem q01_3 : (List.range' 462 42).all (C15.nodeOK G15) = true :=
  all_comb q01_2 p01_3 (by norm_num) (by norm_num)

theorem q01_4 : (List.range' 462 55).all (C15.nodeOK G15) = true :=
  all_comb q01_3 p01_4 (by norm_num) (by norm_num)

theorem q01_5 : (List.range' 462 79).all (C15.nodeOK G15) = true :=
  all_comb q01_4 p01_5 (by norm_num) (by norm_num)

theorem q01_6 : (List.range' 462 90).all (C15.nodeOK G15) = true :=
  all_comb q01_5 p01_6 (by norm_num) (by norm_num)

theorem q01_7 : (List.range' 462 110).all (C15.nodeOK G15) = true :=
  all_comb q01_6 p01_7 (by norm_num) (by norm_num)

theorem q01_8 : (List.range' 462 126).all (C15.nodeOK G15) = true :=
  all_comb q01_7 p01_8 (by norm_num) (by norm_num)

theorem q01_9 : (List.range' 462 136).all (C15.nodeOK G15) = true :=
  all_comb q01_8 p01_9 (by norm_num) (by norm_num)

theorem q01_10 : (List.range' 462 158).all (C15.nodeOK G15) = true :=
  all_comb q01_9 p01_10 (by norm_num) (by norm_num)

theorem q01_11 : (List.range' 462 173).all (C15.nodeOK G15) = true :=
  all_comb q01_10 p01_11 (by norm_num) (by norm_num)

theorem q01_12 : (List.range' 462 188).all (C15.nodeOK G15) = true :=
  all_comb q01_11 p01_12 (by norm_num) (by norm_num)

theorem q01_13 : (List.range' 462 199).all (C15.nodeOK G15) = true :=
  all_comb q01_12 p01_13 (by norm_num) (by norm_num)

theorem q01_14 : (List.range' 462 212).all (C15.nodeOK G15) = true :=
  all_comb q01_13 p01_14 (by norm_num) (by norm_num)

theorem q01_15 : (List.range' 462 226).all (C15.nodeOK G15) = true :=
  all_comb q01_14 p01_15 (by norm_num) (by norm_num)

theorem q01_16 : (List.range' 462 235).all (C15.nodeOK G15) = true :=
  all_comb q01_15 p01_16 (by norm_num) (by norm_num)

theorem q01_17 : (List.range' 462 241).all (C15.nodeOK G15) = true :=
  all_comb q01_16 p01_17 (by norm_num) (by norm_num)

theorem q01_18 : (List.range' 462 256).all (C15.nodeOK G15) = true :=
  all_comb q01_17 p01_18 (by norm_num) (by norm_num)

theorem q01_19 : (List.range' 462 267).all (C15.nodeOK G15) = true :=
  all_comb q01_18 p01_19 (by norm_num) (by norm_num)

theorem q01_20 : (List.range' 462 281).all (C15.nodeOK G15) = true :=
  all_comb q01_19 p01_20 (by norm_num) (by norm_num)

theorem q01_21 : (List.range' 462 284).all (C15.nodeOK G15) = true :=
  all_comb q01_20 p01_21 (by norm_num) (by norm_num)

theorem q01_22 : (List.range' 462 307).all (C15.nodeOK G15) = true :=
  all_comb q01_21 p01_22 (by norm_num) (by norm_num)

theorem q01_23 : (List.range' 462 330).all (C15.nodeOK G15) = true :=
  all_comb q01_22 p01_23 (by norm_num) (by norm_num)

theorem q01_24 : (List.range' 462 349).all (C15.nodeOK G15) = true :=
  all_comb q01_23 p01_24 (by norm_num) (by norm_num)

theorem q01_25 : (List.range' 462 360).all (C15.nodeOK G15) = true :=
  all_comb q01_24 p01_25 (by norm_num) (by norm_num)

theorem q01_26 : (List.range' 462 382).all (C15.nodeOK G15) = true :=
  all_comb q01_25 p01_26 (by norm_num) (by norm_num)

theorem q01_27 : (List.range' 462 396).all (C15.nodeOK G15) = true :=
  all_comb q01_26 p01_27 (by norm_num) (by norm_num)

theorem q01_28 : (List.range' 462 416).all (C15.nodeOK G15) = true :=
  all_comb q01_27 p01_28 (by norm_num) (by norm_num)

theorem q01_29 : (List.range' 462 419).all (C15.nodeOK G15) = true :=
  all_comb q01_28 p01_29 (by norm_num) (by norm_num)

theorem q01_30 : (List.range' 462 439).all (C15.nodeOK G15) = true :=
  all_comb q01_29 p01_30 (by norm_num) (by norm_num)

theorem q01_31 : (List.range' 462 455).all (C15.nodeOK G15) = true :=
  all_comb q01_30 p01_31 (by norm_num) (by norm_num)

theorem q01_32 : (List.range' 462 467).all (C15.nodeOK G15) = true :=
  all_comb q01_31 p01_32 (by norm_num) (by norm_num)

theorem q01_33 : (List.range' 462 487).all (C15.nodeOK G15) = true :=
  all_comb q01_32 p01_33 (by norm_num) (by norm_num)

theorem q01_34 : (List.range' 462 504).all (C15.nodeOK G15) = true :=
  all_comb q01_33 p01_34 (by norm_num) (by norm_num)

theorem q01_35 : (List.range' 462 508).all (C15.nodeOK G15) = true :=
  all_comb q01_34 p01_35 (by norm_num) (by norm_num)

theorem q01_36 : (List.range' 462 537).all (C15.nodeOK G15) = true :=
  all_comb q01_35 p01_36 (by norm_num) (by norm_num)

theorem q01_37 : (List.range' 462 554).all (C15.nodeOK G15) = true :=
  all_comb q01_36 p01_37 (by norm_num) (by norm_num)

theorem q01_38 : (List.range' 462 577).all (C15.nodeOK G15) = true :=
  all_comb q01_37 p01_38 (by norm_num) (by norm_num)

theorem q01_39 : (List.range' 462 586).all (C15.nodeOK G15) = true :=
  all_comb q01_38 p01_39 (by norm_num) (by norm_num)

theorem q01_40 : (List.range' 462 611).all (C15.nodeOK G15) = true :=
  all_comb q01_39 p01_40 (by norm_num) (by norm_num)

theorem q01_41 : (List.range' 462 622).all (C15.nodeOK G15) = true :=
  all_comb q01_40 p01_41 (by norm_num) (by norm_num)

theorem q01_42 : (List.range' 462 646).all (C15.nodeOK G15) = true :=
  all_comb q01_41 p01_42 (by norm_num) (by norm_num)

theorem q01_43 : (List.range' 462 671).all (C15.nodeOK G15) = true :=
  all_comb q01_42 p01_43 (by norm_num) (by norm_num)

theorem q01_44 : (List.range' 462 694).all (C15.nodeOK G15) = true :=
  all_comb q01_43 p01_44 (by norm_num) (by norm_num)

theorem q01_45 : (List.range' 462 713).all (C15.nodeOK G15) = true :=
  all_comb q01_44 p01_45 (by norm_num) (by norm_num)

theorem q01_46 : (List.range' 462 725).all (C15.nodeOK G15) = true :=
  all_comb q01_45 p01_46 (by norm_num) (by norm_num)

theorem q01_47 : (List.range' 462 743).all (C15.nodeOK G15) = true :=
  all_comb q01_46 p01_47 (by norm_num) (by norm_num)

theorem q01_48 : (List.range' 462 757).all (C15.nodeOK G15) = true :=
  all_comb q01_47 p01_48 (by norm_num) (by norm_num)

theorem q01_49 : (List.range' 462 758).all (C15.nodeOK G15) = true :=
  all_comb q01_48 p01_49 (by norm_num) (by norm_num)

theorem ok01 : (List.range' 462 758).all (C15.nodeOK G15) = true :=
  q01_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
