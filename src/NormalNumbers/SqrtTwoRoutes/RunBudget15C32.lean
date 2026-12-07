/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 30454..31616. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p32_0 : (List.range' 30454 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_1 : (List.range' 30479 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_2 : (List.range' 30502 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_3 : (List.range' 30525 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_4 : (List.range' 30537 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_5 : (List.range' 30556 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_6 : (List.range' 30581 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_7 : (List.range' 30608 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_8 : (List.range' 30652 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_9 : (List.range' 30674 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_10 : (List.range' 30696 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_11 : (List.range' 30723 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_12 : (List.range' 30735 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_13 : (List.range' 30766 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_14 : (List.range' 30798 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_15 : (List.range' 30818 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_16 : (List.range' 30850 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_17 : (List.range' 30873 42).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_18 : (List.range' 30915 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_19 : (List.range' 30931 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_20 : (List.range' 30959 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_21 : (List.range' 30984 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_22 : (List.range' 30995 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_23 : (List.range' 31021 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_24 : (List.range' 31057 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_25 : (List.range' 31085 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_26 : (List.range' 31113 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_27 : (List.range' 31136 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_28 : (List.range' 31143 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_29 : (List.range' 31161 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_30 : (List.range' 31186 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_31 : (List.range' 31203 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_32 : (List.range' 31218 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_33 : (List.range' 31235 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_34 : (List.range' 31270 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_35 : (List.range' 31302 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_36 : (List.range' 31315 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_37 : (List.range' 31338 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_38 : (List.range' 31350 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_39 : (List.range' 31379 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_40 : (List.range' 31418 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_41 : (List.range' 31440 51).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_42 : (List.range' 31491 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_43 : (List.range' 31492 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_44 : (List.range' 31494 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_45 : (List.range' 31518 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_46 : (List.range' 31544 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_47 : (List.range' 31572 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_48 : (List.range' 31608 9).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q32_0 : (List.range' 30454 25).all (C15.nodeOK G15) = true :=
  p32_0

theorem q32_1 : (List.range' 30454 48).all (C15.nodeOK G15) = true :=
  all_comb q32_0 p32_1 (by norm_num) (by norm_num)

theorem q32_2 : (List.range' 30454 71).all (C15.nodeOK G15) = true :=
  all_comb q32_1 p32_2 (by norm_num) (by norm_num)

theorem q32_3 : (List.range' 30454 83).all (C15.nodeOK G15) = true :=
  all_comb q32_2 p32_3 (by norm_num) (by norm_num)

theorem q32_4 : (List.range' 30454 102).all (C15.nodeOK G15) = true :=
  all_comb q32_3 p32_4 (by norm_num) (by norm_num)

theorem q32_5 : (List.range' 30454 127).all (C15.nodeOK G15) = true :=
  all_comb q32_4 p32_5 (by norm_num) (by norm_num)

theorem q32_6 : (List.range' 30454 154).all (C15.nodeOK G15) = true :=
  all_comb q32_5 p32_6 (by norm_num) (by norm_num)

theorem q32_7 : (List.range' 30454 198).all (C15.nodeOK G15) = true :=
  all_comb q32_6 p32_7 (by norm_num) (by norm_num)

theorem q32_8 : (List.range' 30454 220).all (C15.nodeOK G15) = true :=
  all_comb q32_7 p32_8 (by norm_num) (by norm_num)

theorem q32_9 : (List.range' 30454 242).all (C15.nodeOK G15) = true :=
  all_comb q32_8 p32_9 (by norm_num) (by norm_num)

theorem q32_10 : (List.range' 30454 269).all (C15.nodeOK G15) = true :=
  all_comb q32_9 p32_10 (by norm_num) (by norm_num)

theorem q32_11 : (List.range' 30454 281).all (C15.nodeOK G15) = true :=
  all_comb q32_10 p32_11 (by norm_num) (by norm_num)

theorem q32_12 : (List.range' 30454 312).all (C15.nodeOK G15) = true :=
  all_comb q32_11 p32_12 (by norm_num) (by norm_num)

theorem q32_13 : (List.range' 30454 344).all (C15.nodeOK G15) = true :=
  all_comb q32_12 p32_13 (by norm_num) (by norm_num)

theorem q32_14 : (List.range' 30454 364).all (C15.nodeOK G15) = true :=
  all_comb q32_13 p32_14 (by norm_num) (by norm_num)

theorem q32_15 : (List.range' 30454 396).all (C15.nodeOK G15) = true :=
  all_comb q32_14 p32_15 (by norm_num) (by norm_num)

theorem q32_16 : (List.range' 30454 419).all (C15.nodeOK G15) = true :=
  all_comb q32_15 p32_16 (by norm_num) (by norm_num)

theorem q32_17 : (List.range' 30454 461).all (C15.nodeOK G15) = true :=
  all_comb q32_16 p32_17 (by norm_num) (by norm_num)

theorem q32_18 : (List.range' 30454 477).all (C15.nodeOK G15) = true :=
  all_comb q32_17 p32_18 (by norm_num) (by norm_num)

theorem q32_19 : (List.range' 30454 505).all (C15.nodeOK G15) = true :=
  all_comb q32_18 p32_19 (by norm_num) (by norm_num)

theorem q32_20 : (List.range' 30454 530).all (C15.nodeOK G15) = true :=
  all_comb q32_19 p32_20 (by norm_num) (by norm_num)

theorem q32_21 : (List.range' 30454 541).all (C15.nodeOK G15) = true :=
  all_comb q32_20 p32_21 (by norm_num) (by norm_num)

theorem q32_22 : (List.range' 30454 567).all (C15.nodeOK G15) = true :=
  all_comb q32_21 p32_22 (by norm_num) (by norm_num)

theorem q32_23 : (List.range' 30454 603).all (C15.nodeOK G15) = true :=
  all_comb q32_22 p32_23 (by norm_num) (by norm_num)

theorem q32_24 : (List.range' 30454 631).all (C15.nodeOK G15) = true :=
  all_comb q32_23 p32_24 (by norm_num) (by norm_num)

theorem q32_25 : (List.range' 30454 659).all (C15.nodeOK G15) = true :=
  all_comb q32_24 p32_25 (by norm_num) (by norm_num)

theorem q32_26 : (List.range' 30454 682).all (C15.nodeOK G15) = true :=
  all_comb q32_25 p32_26 (by norm_num) (by norm_num)

theorem q32_27 : (List.range' 30454 689).all (C15.nodeOK G15) = true :=
  all_comb q32_26 p32_27 (by norm_num) (by norm_num)

theorem q32_28 : (List.range' 30454 707).all (C15.nodeOK G15) = true :=
  all_comb q32_27 p32_28 (by norm_num) (by norm_num)

theorem q32_29 : (List.range' 30454 732).all (C15.nodeOK G15) = true :=
  all_comb q32_28 p32_29 (by norm_num) (by norm_num)

theorem q32_30 : (List.range' 30454 749).all (C15.nodeOK G15) = true :=
  all_comb q32_29 p32_30 (by norm_num) (by norm_num)

theorem q32_31 : (List.range' 30454 764).all (C15.nodeOK G15) = true :=
  all_comb q32_30 p32_31 (by norm_num) (by norm_num)

theorem q32_32 : (List.range' 30454 781).all (C15.nodeOK G15) = true :=
  all_comb q32_31 p32_32 (by norm_num) (by norm_num)

theorem q32_33 : (List.range' 30454 816).all (C15.nodeOK G15) = true :=
  all_comb q32_32 p32_33 (by norm_num) (by norm_num)

theorem q32_34 : (List.range' 30454 848).all (C15.nodeOK G15) = true :=
  all_comb q32_33 p32_34 (by norm_num) (by norm_num)

theorem q32_35 : (List.range' 30454 861).all (C15.nodeOK G15) = true :=
  all_comb q32_34 p32_35 (by norm_num) (by norm_num)

theorem q32_36 : (List.range' 30454 884).all (C15.nodeOK G15) = true :=
  all_comb q32_35 p32_36 (by norm_num) (by norm_num)

theorem q32_37 : (List.range' 30454 896).all (C15.nodeOK G15) = true :=
  all_comb q32_36 p32_37 (by norm_num) (by norm_num)

theorem q32_38 : (List.range' 30454 925).all (C15.nodeOK G15) = true :=
  all_comb q32_37 p32_38 (by norm_num) (by norm_num)

theorem q32_39 : (List.range' 30454 964).all (C15.nodeOK G15) = true :=
  all_comb q32_38 p32_39 (by norm_num) (by norm_num)

theorem q32_40 : (List.range' 30454 986).all (C15.nodeOK G15) = true :=
  all_comb q32_39 p32_40 (by norm_num) (by norm_num)

theorem q32_41 : (List.range' 30454 1037).all (C15.nodeOK G15) = true :=
  all_comb q32_40 p32_41 (by norm_num) (by norm_num)

theorem q32_42 : (List.range' 30454 1038).all (C15.nodeOK G15) = true :=
  all_comb q32_41 p32_42 (by norm_num) (by norm_num)

theorem q32_43 : (List.range' 30454 1040).all (C15.nodeOK G15) = true :=
  all_comb q32_42 p32_43 (by norm_num) (by norm_num)

theorem q32_44 : (List.range' 30454 1064).all (C15.nodeOK G15) = true :=
  all_comb q32_43 p32_44 (by norm_num) (by norm_num)

theorem q32_45 : (List.range' 30454 1090).all (C15.nodeOK G15) = true :=
  all_comb q32_44 p32_45 (by norm_num) (by norm_num)

theorem q32_46 : (List.range' 30454 1118).all (C15.nodeOK G15) = true :=
  all_comb q32_45 p32_46 (by norm_num) (by norm_num)

theorem q32_47 : (List.range' 30454 1154).all (C15.nodeOK G15) = true :=
  all_comb q32_46 p32_47 (by norm_num) (by norm_num)

theorem q32_48 : (List.range' 30454 1163).all (C15.nodeOK G15) = true :=
  all_comb q32_47 p32_48 (by norm_num) (by norm_num)

theorem ok32 : (List.range' 30454 1163).all (C15.nodeOK G15) = true :=
  q32_48

end NormalNumbers.SqrtTwoRoutes.RunBudget15
