/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 4707..5605. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p06_0 : (List.range' 4707 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_1 : (List.range' 4723 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_2 : (List.range' 4748 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_3 : (List.range' 4773 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_4 : (List.range' 4803 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_5 : (List.range' 4826 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_6 : (List.range' 4855 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_7 : (List.range' 4885 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_8 : (List.range' 4906 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_9 : (List.range' 4937 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_10 : (List.range' 4967 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_11 : (List.range' 4968 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_12 : (List.range' 4977 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_13 : (List.range' 5012 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_14 : (List.range' 5042 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_15 : (List.range' 5061 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_16 : (List.range' 5092 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_17 : (List.range' 5099 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_18 : (List.range' 5112 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_19 : (List.range' 5130 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_20 : (List.range' 5156 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_21 : (List.range' 5167 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_22 : (List.range' 5177 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_23 : (List.range' 5198 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_24 : (List.range' 5217 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_25 : (List.range' 5234 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_26 : (List.range' 5249 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_27 : (List.range' 5267 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_28 : (List.range' 5279 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_29 : (List.range' 5300 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_30 : (List.range' 5306 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_31 : (List.range' 5326 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_32 : (List.range' 5343 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_33 : (List.range' 5350 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_34 : (List.range' 5363 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_35 : (List.range' 5386 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_36 : (List.range' 5407 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_37 : (List.range' 5421 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_38 : (List.range' 5442 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_39 : (List.range' 5456 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_40 : (List.range' 5473 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_41 : (List.range' 5488 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_42 : (List.range' 5505 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_43 : (List.range' 5522 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_44 : (List.range' 5531 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_45 : (List.range' 5550 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_46 : (List.range' 5564 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p06_47 : (List.range' 5585 21).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q06_0 : (List.range' 4707 16).all (C15.nodeOK G15) = true :=
  p06_0

theorem q06_1 : (List.range' 4707 41).all (C15.nodeOK G15) = true :=
  all_comb q06_0 p06_1 (by norm_num) (by norm_num)

theorem q06_2 : (List.range' 4707 66).all (C15.nodeOK G15) = true :=
  all_comb q06_1 p06_2 (by norm_num) (by norm_num)

theorem q06_3 : (List.range' 4707 96).all (C15.nodeOK G15) = true :=
  all_comb q06_2 p06_3 (by norm_num) (by norm_num)

theorem q06_4 : (List.range' 4707 119).all (C15.nodeOK G15) = true :=
  all_comb q06_3 p06_4 (by norm_num) (by norm_num)

theorem q06_5 : (List.range' 4707 148).all (C15.nodeOK G15) = true :=
  all_comb q06_4 p06_5 (by norm_num) (by norm_num)

theorem q06_6 : (List.range' 4707 178).all (C15.nodeOK G15) = true :=
  all_comb q06_5 p06_6 (by norm_num) (by norm_num)

theorem q06_7 : (List.range' 4707 199).all (C15.nodeOK G15) = true :=
  all_comb q06_6 p06_7 (by norm_num) (by norm_num)

theorem q06_8 : (List.range' 4707 230).all (C15.nodeOK G15) = true :=
  all_comb q06_7 p06_8 (by norm_num) (by norm_num)

theorem q06_9 : (List.range' 4707 260).all (C15.nodeOK G15) = true :=
  all_comb q06_8 p06_9 (by norm_num) (by norm_num)

theorem q06_10 : (List.range' 4707 261).all (C15.nodeOK G15) = true :=
  all_comb q06_9 p06_10 (by norm_num) (by norm_num)

theorem q06_11 : (List.range' 4707 270).all (C15.nodeOK G15) = true :=
  all_comb q06_10 p06_11 (by norm_num) (by norm_num)

theorem q06_12 : (List.range' 4707 305).all (C15.nodeOK G15) = true :=
  all_comb q06_11 p06_12 (by norm_num) (by norm_num)

theorem q06_13 : (List.range' 4707 335).all (C15.nodeOK G15) = true :=
  all_comb q06_12 p06_13 (by norm_num) (by norm_num)

theorem q06_14 : (List.range' 4707 354).all (C15.nodeOK G15) = true :=
  all_comb q06_13 p06_14 (by norm_num) (by norm_num)

theorem q06_15 : (List.range' 4707 385).all (C15.nodeOK G15) = true :=
  all_comb q06_14 p06_15 (by norm_num) (by norm_num)

theorem q06_16 : (List.range' 4707 392).all (C15.nodeOK G15) = true :=
  all_comb q06_15 p06_16 (by norm_num) (by norm_num)

theorem q06_17 : (List.range' 4707 405).all (C15.nodeOK G15) = true :=
  all_comb q06_16 p06_17 (by norm_num) (by norm_num)

theorem q06_18 : (List.range' 4707 423).all (C15.nodeOK G15) = true :=
  all_comb q06_17 p06_18 (by norm_num) (by norm_num)

theorem q06_19 : (List.range' 4707 449).all (C15.nodeOK G15) = true :=
  all_comb q06_18 p06_19 (by norm_num) (by norm_num)

theorem q06_20 : (List.range' 4707 460).all (C15.nodeOK G15) = true :=
  all_comb q06_19 p06_20 (by norm_num) (by norm_num)

theorem q06_21 : (List.range' 4707 470).all (C15.nodeOK G15) = true :=
  all_comb q06_20 p06_21 (by norm_num) (by norm_num)

theorem q06_22 : (List.range' 4707 491).all (C15.nodeOK G15) = true :=
  all_comb q06_21 p06_22 (by norm_num) (by norm_num)

theorem q06_23 : (List.range' 4707 510).all (C15.nodeOK G15) = true :=
  all_comb q06_22 p06_23 (by norm_num) (by norm_num)

theorem q06_24 : (List.range' 4707 527).all (C15.nodeOK G15) = true :=
  all_comb q06_23 p06_24 (by norm_num) (by norm_num)

theorem q06_25 : (List.range' 4707 542).all (C15.nodeOK G15) = true :=
  all_comb q06_24 p06_25 (by norm_num) (by norm_num)

theorem q06_26 : (List.range' 4707 560).all (C15.nodeOK G15) = true :=
  all_comb q06_25 p06_26 (by norm_num) (by norm_num)

theorem q06_27 : (List.range' 4707 572).all (C15.nodeOK G15) = true :=
  all_comb q06_26 p06_27 (by norm_num) (by norm_num)

theorem q06_28 : (List.range' 4707 593).all (C15.nodeOK G15) = true :=
  all_comb q06_27 p06_28 (by norm_num) (by norm_num)

theorem q06_29 : (List.range' 4707 599).all (C15.nodeOK G15) = true :=
  all_comb q06_28 p06_29 (by norm_num) (by norm_num)

theorem q06_30 : (List.range' 4707 619).all (C15.nodeOK G15) = true :=
  all_comb q06_29 p06_30 (by norm_num) (by norm_num)

theorem q06_31 : (List.range' 4707 636).all (C15.nodeOK G15) = true :=
  all_comb q06_30 p06_31 (by norm_num) (by norm_num)

theorem q06_32 : (List.range' 4707 643).all (C15.nodeOK G15) = true :=
  all_comb q06_31 p06_32 (by norm_num) (by norm_num)

theorem q06_33 : (List.range' 4707 656).all (C15.nodeOK G15) = true :=
  all_comb q06_32 p06_33 (by norm_num) (by norm_num)

theorem q06_34 : (List.range' 4707 679).all (C15.nodeOK G15) = true :=
  all_comb q06_33 p06_34 (by norm_num) (by norm_num)

theorem q06_35 : (List.range' 4707 700).all (C15.nodeOK G15) = true :=
  all_comb q06_34 p06_35 (by norm_num) (by norm_num)

theorem q06_36 : (List.range' 4707 714).all (C15.nodeOK G15) = true :=
  all_comb q06_35 p06_36 (by norm_num) (by norm_num)

theorem q06_37 : (List.range' 4707 735).all (C15.nodeOK G15) = true :=
  all_comb q06_36 p06_37 (by norm_num) (by norm_num)

theorem q06_38 : (List.range' 4707 749).all (C15.nodeOK G15) = true :=
  all_comb q06_37 p06_38 (by norm_num) (by norm_num)

theorem q06_39 : (List.range' 4707 766).all (C15.nodeOK G15) = true :=
  all_comb q06_38 p06_39 (by norm_num) (by norm_num)

theorem q06_40 : (List.range' 4707 781).all (C15.nodeOK G15) = true :=
  all_comb q06_39 p06_40 (by norm_num) (by norm_num)

theorem q06_41 : (List.range' 4707 798).all (C15.nodeOK G15) = true :=
  all_comb q06_40 p06_41 (by norm_num) (by norm_num)

theorem q06_42 : (List.range' 4707 815).all (C15.nodeOK G15) = true :=
  all_comb q06_41 p06_42 (by norm_num) (by norm_num)

theorem q06_43 : (List.range' 4707 824).all (C15.nodeOK G15) = true :=
  all_comb q06_42 p06_43 (by norm_num) (by norm_num)

theorem q06_44 : (List.range' 4707 843).all (C15.nodeOK G15) = true :=
  all_comb q06_43 p06_44 (by norm_num) (by norm_num)

theorem q06_45 : (List.range' 4707 857).all (C15.nodeOK G15) = true :=
  all_comb q06_44 p06_45 (by norm_num) (by norm_num)

theorem q06_46 : (List.range' 4707 878).all (C15.nodeOK G15) = true :=
  all_comb q06_45 p06_46 (by norm_num) (by norm_num)

theorem q06_47 : (List.range' 4707 899).all (C15.nodeOK G15) = true :=
  all_comb q06_46 p06_47 (by norm_num) (by norm_num)

theorem ok06 : (List.range' 4707 899).all (C15.nodeOK G15) = true :=
  q06_47

end NormalNumbers.SqrtTwoRoutes.RunBudget15
