/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 2118..2920. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p03_0 : (List.range' 2118 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_1 : (List.range' 2142 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_2 : (List.range' 2162 42).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_3 : (List.range' 2204 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_4 : (List.range' 2215 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_5 : (List.range' 2233 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_6 : (List.range' 2242 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_7 : (List.range' 2243 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_8 : (List.range' 2254 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_9 : (List.range' 2273 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_10 : (List.range' 2284 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_11 : (List.range' 2310 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_12 : (List.range' 2337 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_13 : (List.range' 2350 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_14 : (List.range' 2376 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_15 : (List.range' 2394 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_16 : (List.range' 2401 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_17 : (List.range' 2422 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_18 : (List.range' 2435 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_19 : (List.range' 2462 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_20 : (List.range' 2476 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_21 : (List.range' 2491 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_22 : (List.range' 2498 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_23 : (List.range' 2506 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_24 : (List.range' 2531 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_25 : (List.range' 2546 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_26 : (List.range' 2565 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_27 : (List.range' 2581 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_28 : (List.range' 2586 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_29 : (List.range' 2606 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_30 : (List.range' 2626 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_31 : (List.range' 2645 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_32 : (List.range' 2650 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_33 : (List.range' 2658 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_34 : (List.range' 2683 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_35 : (List.range' 2700 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_36 : (List.range' 2711 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_37 : (List.range' 2732 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_38 : (List.range' 2753 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_39 : (List.range' 2766 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_40 : (List.range' 2784 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_41 : (List.range' 2803 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_42 : (List.range' 2810 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_43 : (List.range' 2823 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_44 : (List.range' 2855 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_45 : (List.range' 2877 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_46 : (List.range' 2889 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_47 : (List.range' 2896 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p03_48 : (List.range' 2912 9).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q03_0 : (List.range' 2118 24).all (C15.nodeOK G15) = true :=
  p03_0

theorem q03_1 : (List.range' 2118 44).all (C15.nodeOK G15) = true :=
  all_comb q03_0 p03_1 (by norm_num) (by norm_num)

theorem q03_2 : (List.range' 2118 86).all (C15.nodeOK G15) = true :=
  all_comb q03_1 p03_2 (by norm_num) (by norm_num)

theorem q03_3 : (List.range' 2118 97).all (C15.nodeOK G15) = true :=
  all_comb q03_2 p03_3 (by norm_num) (by norm_num)

theorem q03_4 : (List.range' 2118 115).all (C15.nodeOK G15) = true :=
  all_comb q03_3 p03_4 (by norm_num) (by norm_num)

theorem q03_5 : (List.range' 2118 124).all (C15.nodeOK G15) = true :=
  all_comb q03_4 p03_5 (by norm_num) (by norm_num)

theorem q03_6 : (List.range' 2118 125).all (C15.nodeOK G15) = true :=
  all_comb q03_5 p03_6 (by norm_num) (by norm_num)

theorem q03_7 : (List.range' 2118 136).all (C15.nodeOK G15) = true :=
  all_comb q03_6 p03_7 (by norm_num) (by norm_num)

theorem q03_8 : (List.range' 2118 155).all (C15.nodeOK G15) = true :=
  all_comb q03_7 p03_8 (by norm_num) (by norm_num)

theorem q03_9 : (List.range' 2118 166).all (C15.nodeOK G15) = true :=
  all_comb q03_8 p03_9 (by norm_num) (by norm_num)

theorem q03_10 : (List.range' 2118 192).all (C15.nodeOK G15) = true :=
  all_comb q03_9 p03_10 (by norm_num) (by norm_num)

theorem q03_11 : (List.range' 2118 219).all (C15.nodeOK G15) = true :=
  all_comb q03_10 p03_11 (by norm_num) (by norm_num)

theorem q03_12 : (List.range' 2118 232).all (C15.nodeOK G15) = true :=
  all_comb q03_11 p03_12 (by norm_num) (by norm_num)

theorem q03_13 : (List.range' 2118 258).all (C15.nodeOK G15) = true :=
  all_comb q03_12 p03_13 (by norm_num) (by norm_num)

theorem q03_14 : (List.range' 2118 276).all (C15.nodeOK G15) = true :=
  all_comb q03_13 p03_14 (by norm_num) (by norm_num)

theorem q03_15 : (List.range' 2118 283).all (C15.nodeOK G15) = true :=
  all_comb q03_14 p03_15 (by norm_num) (by norm_num)

theorem q03_16 : (List.range' 2118 304).all (C15.nodeOK G15) = true :=
  all_comb q03_15 p03_16 (by norm_num) (by norm_num)

theorem q03_17 : (List.range' 2118 317).all (C15.nodeOK G15) = true :=
  all_comb q03_16 p03_17 (by norm_num) (by norm_num)

theorem q03_18 : (List.range' 2118 344).all (C15.nodeOK G15) = true :=
  all_comb q03_17 p03_18 (by norm_num) (by norm_num)

theorem q03_19 : (List.range' 2118 358).all (C15.nodeOK G15) = true :=
  all_comb q03_18 p03_19 (by norm_num) (by norm_num)

theorem q03_20 : (List.range' 2118 373).all (C15.nodeOK G15) = true :=
  all_comb q03_19 p03_20 (by norm_num) (by norm_num)

theorem q03_21 : (List.range' 2118 380).all (C15.nodeOK G15) = true :=
  all_comb q03_20 p03_21 (by norm_num) (by norm_num)

theorem q03_22 : (List.range' 2118 388).all (C15.nodeOK G15) = true :=
  all_comb q03_21 p03_22 (by norm_num) (by norm_num)

theorem q03_23 : (List.range' 2118 413).all (C15.nodeOK G15) = true :=
  all_comb q03_22 p03_23 (by norm_num) (by norm_num)

theorem q03_24 : (List.range' 2118 428).all (C15.nodeOK G15) = true :=
  all_comb q03_23 p03_24 (by norm_num) (by norm_num)

theorem q03_25 : (List.range' 2118 447).all (C15.nodeOK G15) = true :=
  all_comb q03_24 p03_25 (by norm_num) (by norm_num)

theorem q03_26 : (List.range' 2118 463).all (C15.nodeOK G15) = true :=
  all_comb q03_25 p03_26 (by norm_num) (by norm_num)

theorem q03_27 : (List.range' 2118 468).all (C15.nodeOK G15) = true :=
  all_comb q03_26 p03_27 (by norm_num) (by norm_num)

theorem q03_28 : (List.range' 2118 488).all (C15.nodeOK G15) = true :=
  all_comb q03_27 p03_28 (by norm_num) (by norm_num)

theorem q03_29 : (List.range' 2118 508).all (C15.nodeOK G15) = true :=
  all_comb q03_28 p03_29 (by norm_num) (by norm_num)

theorem q03_30 : (List.range' 2118 527).all (C15.nodeOK G15) = true :=
  all_comb q03_29 p03_30 (by norm_num) (by norm_num)

theorem q03_31 : (List.range' 2118 532).all (C15.nodeOK G15) = true :=
  all_comb q03_30 p03_31 (by norm_num) (by norm_num)

theorem q03_32 : (List.range' 2118 540).all (C15.nodeOK G15) = true :=
  all_comb q03_31 p03_32 (by norm_num) (by norm_num)

theorem q03_33 : (List.range' 2118 565).all (C15.nodeOK G15) = true :=
  all_comb q03_32 p03_33 (by norm_num) (by norm_num)

theorem q03_34 : (List.range' 2118 582).all (C15.nodeOK G15) = true :=
  all_comb q03_33 p03_34 (by norm_num) (by norm_num)

theorem q03_35 : (List.range' 2118 593).all (C15.nodeOK G15) = true :=
  all_comb q03_34 p03_35 (by norm_num) (by norm_num)

theorem q03_36 : (List.range' 2118 614).all (C15.nodeOK G15) = true :=
  all_comb q03_35 p03_36 (by norm_num) (by norm_num)

theorem q03_37 : (List.range' 2118 635).all (C15.nodeOK G15) = true :=
  all_comb q03_36 p03_37 (by norm_num) (by norm_num)

theorem q03_38 : (List.range' 2118 648).all (C15.nodeOK G15) = true :=
  all_comb q03_37 p03_38 (by norm_num) (by norm_num)

theorem q03_39 : (List.range' 2118 666).all (C15.nodeOK G15) = true :=
  all_comb q03_38 p03_39 (by norm_num) (by norm_num)

theorem q03_40 : (List.range' 2118 685).all (C15.nodeOK G15) = true :=
  all_comb q03_39 p03_40 (by norm_num) (by norm_num)

theorem q03_41 : (List.range' 2118 692).all (C15.nodeOK G15) = true :=
  all_comb q03_40 p03_41 (by norm_num) (by norm_num)

theorem q03_42 : (List.range' 2118 705).all (C15.nodeOK G15) = true :=
  all_comb q03_41 p03_42 (by norm_num) (by norm_num)

theorem q03_43 : (List.range' 2118 737).all (C15.nodeOK G15) = true :=
  all_comb q03_42 p03_43 (by norm_num) (by norm_num)

theorem q03_44 : (List.range' 2118 759).all (C15.nodeOK G15) = true :=
  all_comb q03_43 p03_44 (by norm_num) (by norm_num)

theorem q03_45 : (List.range' 2118 771).all (C15.nodeOK G15) = true :=
  all_comb q03_44 p03_45 (by norm_num) (by norm_num)

theorem q03_46 : (List.range' 2118 778).all (C15.nodeOK G15) = true :=
  all_comb q03_45 p03_46 (by norm_num) (by norm_num)

theorem q03_47 : (List.range' 2118 794).all (C15.nodeOK G15) = true :=
  all_comb q03_46 p03_47 (by norm_num) (by norm_num)

theorem q03_48 : (List.range' 2118 803).all (C15.nodeOK G15) = true :=
  all_comb q03_47 p03_48 (by norm_num) (by norm_num)

theorem ok03 : (List.range' 2118 803).all (C15.nodeOK G15) = true :=
  q03_48

end NormalNumbers.SqrtTwoRoutes.RunBudget15
