/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 7551..8538. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p09_0 : (List.range' 7551 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_1 : (List.range' 7569 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_2 : (List.range' 7581 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_3 : (List.range' 7597 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_4 : (List.range' 7609 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_5 : (List.range' 7627 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_6 : (List.range' 7645 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_7 : (List.range' 7673 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_8 : (List.range' 7677 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_9 : (List.range' 7680 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_10 : (List.range' 7704 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_11 : (List.range' 7718 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_12 : (List.range' 7749 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_13 : (List.range' 7768 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_14 : (List.range' 7783 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_15 : (List.range' 7806 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_16 : (List.range' 7821 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_17 : (List.range' 7834 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_18 : (List.range' 7858 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_19 : (List.range' 7882 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_20 : (List.range' 7907 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_21 : (List.range' 7919 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_22 : (List.range' 7928 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_23 : (List.range' 7972 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_24 : (List.range' 8001 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_25 : (List.range' 8025 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_26 : (List.range' 8041 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_27 : (List.range' 8067 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_28 : (List.range' 8077 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_29 : (List.range' 8090 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_30 : (List.range' 8100 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_31 : (List.range' 8126 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_32 : (List.range' 8138 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_33 : (List.range' 8177 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_34 : (List.range' 8196 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_35 : (List.range' 8224 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_36 : (List.range' 8240 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_37 : (List.range' 8267 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_38 : (List.range' 8286 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_39 : (List.range' 8306 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_40 : (List.range' 8329 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_41 : (List.range' 8356 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_42 : (List.range' 8379 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_43 : (List.range' 8415 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_44 : (List.range' 8448 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_45 : (List.range' 8476 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_46 : (List.range' 8484 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_47 : (List.range' 8490 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_48 : (List.range' 8502 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_49 : (List.range' 8514 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_50 : (List.range' 8528 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p09_51 : (List.range' 8538 1).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q09_0 : (List.range' 7551 18).all (C15.nodeOK G15) = true :=
  p09_0

theorem q09_1 : (List.range' 7551 30).all (C15.nodeOK G15) = true :=
  all_comb q09_0 p09_1 (by norm_num) (by norm_num)

theorem q09_2 : (List.range' 7551 46).all (C15.nodeOK G15) = true :=
  all_comb q09_1 p09_2 (by norm_num) (by norm_num)

theorem q09_3 : (List.range' 7551 58).all (C15.nodeOK G15) = true :=
  all_comb q09_2 p09_3 (by norm_num) (by norm_num)

theorem q09_4 : (List.range' 7551 76).all (C15.nodeOK G15) = true :=
  all_comb q09_3 p09_4 (by norm_num) (by norm_num)

theorem q09_5 : (List.range' 7551 94).all (C15.nodeOK G15) = true :=
  all_comb q09_4 p09_5 (by norm_num) (by norm_num)

theorem q09_6 : (List.range' 7551 122).all (C15.nodeOK G15) = true :=
  all_comb q09_5 p09_6 (by norm_num) (by norm_num)

theorem q09_7 : (List.range' 7551 126).all (C15.nodeOK G15) = true :=
  all_comb q09_6 p09_7 (by norm_num) (by norm_num)

theorem q09_8 : (List.range' 7551 129).all (C15.nodeOK G15) = true :=
  all_comb q09_7 p09_8 (by norm_num) (by norm_num)

theorem q09_9 : (List.range' 7551 153).all (C15.nodeOK G15) = true :=
  all_comb q09_8 p09_9 (by norm_num) (by norm_num)

theorem q09_10 : (List.range' 7551 167).all (C15.nodeOK G15) = true :=
  all_comb q09_9 p09_10 (by norm_num) (by norm_num)

theorem q09_11 : (List.range' 7551 198).all (C15.nodeOK G15) = true :=
  all_comb q09_10 p09_11 (by norm_num) (by norm_num)

theorem q09_12 : (List.range' 7551 217).all (C15.nodeOK G15) = true :=
  all_comb q09_11 p09_12 (by norm_num) (by norm_num)

theorem q09_13 : (List.range' 7551 232).all (C15.nodeOK G15) = true :=
  all_comb q09_12 p09_13 (by norm_num) (by norm_num)

theorem q09_14 : (List.range' 7551 255).all (C15.nodeOK G15) = true :=
  all_comb q09_13 p09_14 (by norm_num) (by norm_num)

theorem q09_15 : (List.range' 7551 270).all (C15.nodeOK G15) = true :=
  all_comb q09_14 p09_15 (by norm_num) (by norm_num)

theorem q09_16 : (List.range' 7551 283).all (C15.nodeOK G15) = true :=
  all_comb q09_15 p09_16 (by norm_num) (by norm_num)

theorem q09_17 : (List.range' 7551 307).all (C15.nodeOK G15) = true :=
  all_comb q09_16 p09_17 (by norm_num) (by norm_num)

theorem q09_18 : (List.range' 7551 331).all (C15.nodeOK G15) = true :=
  all_comb q09_17 p09_18 (by norm_num) (by norm_num)

theorem q09_19 : (List.range' 7551 356).all (C15.nodeOK G15) = true :=
  all_comb q09_18 p09_19 (by norm_num) (by norm_num)

theorem q09_20 : (List.range' 7551 368).all (C15.nodeOK G15) = true :=
  all_comb q09_19 p09_20 (by norm_num) (by norm_num)

theorem q09_21 : (List.range' 7551 377).all (C15.nodeOK G15) = true :=
  all_comb q09_20 p09_21 (by norm_num) (by norm_num)

theorem q09_22 : (List.range' 7551 421).all (C15.nodeOK G15) = true :=
  all_comb q09_21 p09_22 (by norm_num) (by norm_num)

theorem q09_23 : (List.range' 7551 450).all (C15.nodeOK G15) = true :=
  all_comb q09_22 p09_23 (by norm_num) (by norm_num)

theorem q09_24 : (List.range' 7551 474).all (C15.nodeOK G15) = true :=
  all_comb q09_23 p09_24 (by norm_num) (by norm_num)

theorem q09_25 : (List.range' 7551 490).all (C15.nodeOK G15) = true :=
  all_comb q09_24 p09_25 (by norm_num) (by norm_num)

theorem q09_26 : (List.range' 7551 516).all (C15.nodeOK G15) = true :=
  all_comb q09_25 p09_26 (by norm_num) (by norm_num)

theorem q09_27 : (List.range' 7551 526).all (C15.nodeOK G15) = true :=
  all_comb q09_26 p09_27 (by norm_num) (by norm_num)

theorem q09_28 : (List.range' 7551 539).all (C15.nodeOK G15) = true :=
  all_comb q09_27 p09_28 (by norm_num) (by norm_num)

theorem q09_29 : (List.range' 7551 549).all (C15.nodeOK G15) = true :=
  all_comb q09_28 p09_29 (by norm_num) (by norm_num)

theorem q09_30 : (List.range' 7551 575).all (C15.nodeOK G15) = true :=
  all_comb q09_29 p09_30 (by norm_num) (by norm_num)

theorem q09_31 : (List.range' 7551 587).all (C15.nodeOK G15) = true :=
  all_comb q09_30 p09_31 (by norm_num) (by norm_num)

theorem q09_32 : (List.range' 7551 626).all (C15.nodeOK G15) = true :=
  all_comb q09_31 p09_32 (by norm_num) (by norm_num)

theorem q09_33 : (List.range' 7551 645).all (C15.nodeOK G15) = true :=
  all_comb q09_32 p09_33 (by norm_num) (by norm_num)

theorem q09_34 : (List.range' 7551 673).all (C15.nodeOK G15) = true :=
  all_comb q09_33 p09_34 (by norm_num) (by norm_num)

theorem q09_35 : (List.range' 7551 689).all (C15.nodeOK G15) = true :=
  all_comb q09_34 p09_35 (by norm_num) (by norm_num)

theorem q09_36 : (List.range' 7551 716).all (C15.nodeOK G15) = true :=
  all_comb q09_35 p09_36 (by norm_num) (by norm_num)

theorem q09_37 : (List.range' 7551 735).all (C15.nodeOK G15) = true :=
  all_comb q09_36 p09_37 (by norm_num) (by norm_num)

theorem q09_38 : (List.range' 7551 755).all (C15.nodeOK G15) = true :=
  all_comb q09_37 p09_38 (by norm_num) (by norm_num)

theorem q09_39 : (List.range' 7551 778).all (C15.nodeOK G15) = true :=
  all_comb q09_38 p09_39 (by norm_num) (by norm_num)

theorem q09_40 : (List.range' 7551 805).all (C15.nodeOK G15) = true :=
  all_comb q09_39 p09_40 (by norm_num) (by norm_num)

theorem q09_41 : (List.range' 7551 828).all (C15.nodeOK G15) = true :=
  all_comb q09_40 p09_41 (by norm_num) (by norm_num)

theorem q09_42 : (List.range' 7551 864).all (C15.nodeOK G15) = true :=
  all_comb q09_41 p09_42 (by norm_num) (by norm_num)

theorem q09_43 : (List.range' 7551 897).all (C15.nodeOK G15) = true :=
  all_comb q09_42 p09_43 (by norm_num) (by norm_num)

theorem q09_44 : (List.range' 7551 925).all (C15.nodeOK G15) = true :=
  all_comb q09_43 p09_44 (by norm_num) (by norm_num)

theorem q09_45 : (List.range' 7551 933).all (C15.nodeOK G15) = true :=
  all_comb q09_44 p09_45 (by norm_num) (by norm_num)

theorem q09_46 : (List.range' 7551 939).all (C15.nodeOK G15) = true :=
  all_comb q09_45 p09_46 (by norm_num) (by norm_num)

theorem q09_47 : (List.range' 7551 951).all (C15.nodeOK G15) = true :=
  all_comb q09_46 p09_47 (by norm_num) (by norm_num)

theorem q09_48 : (List.range' 7551 963).all (C15.nodeOK G15) = true :=
  all_comb q09_47 p09_48 (by norm_num) (by norm_num)

theorem q09_49 : (List.range' 7551 977).all (C15.nodeOK G15) = true :=
  all_comb q09_48 p09_49 (by norm_num) (by norm_num)

theorem q09_50 : (List.range' 7551 987).all (C15.nodeOK G15) = true :=
  all_comb q09_49 p09_50 (by norm_num) (by norm_num)

theorem q09_51 : (List.range' 7551 988).all (C15.nodeOK G15) = true :=
  all_comb q09_50 p09_51 (by norm_num) (by norm_num)

theorem ok09 : (List.range' 7551 988).all (C15.nodeOK G15) = true :=
  q09_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
