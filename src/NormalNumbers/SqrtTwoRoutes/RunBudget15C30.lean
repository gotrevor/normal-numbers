/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 28637..29506. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p30_0 : (List.range' 28637 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_1 : (List.range' 28662 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_2 : (List.range' 28695 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_3 : (List.range' 28705 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_4 : (List.range' 28724 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_5 : (List.range' 28735 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_6 : (List.range' 28765 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_7 : (List.range' 28778 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_8 : (List.range' 28801 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_9 : (List.range' 28825 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_10 : (List.range' 28850 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_11 : (List.range' 28870 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_12 : (List.range' 28884 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_13 : (List.range' 28898 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_14 : (List.range' 28926 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_15 : (List.range' 28945 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_16 : (List.range' 28970 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_17 : (List.range' 28991 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_18 : (List.range' 29001 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_19 : (List.range' 29023 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_20 : (List.range' 29053 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_21 : (List.range' 29073 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_22 : (List.range' 29087 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_23 : (List.range' 29094 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_24 : (List.range' 29110 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_25 : (List.range' 29133 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_26 : (List.range' 29147 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_27 : (List.range' 29165 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_28 : (List.range' 29181 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_29 : (List.range' 29192 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_30 : (List.range' 29197 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_31 : (List.range' 29212 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_32 : (List.range' 29226 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_33 : (List.range' 29232 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_34 : (List.range' 29245 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_35 : (List.range' 29253 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_36 : (List.range' 29263 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_37 : (List.range' 29279 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_38 : (List.range' 29296 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_39 : (List.range' 29318 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_40 : (List.range' 29340 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_41 : (List.range' 29368 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_42 : (List.range' 29371 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_43 : (List.range' 29389 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_44 : (List.range' 29410 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_45 : (List.range' 29431 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_46 : (List.range' 29453 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_47 : (List.range' 29469 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_48 : (List.range' 29482 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p30_49 : (List.range' 29499 8).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q30_0 : (List.range' 28637 25).all (C15.nodeOK G15) = true :=
  p30_0

theorem q30_1 : (List.range' 28637 58).all (C15.nodeOK G15) = true :=
  all_comb q30_0 p30_1 (by norm_num) (by norm_num)

theorem q30_2 : (List.range' 28637 68).all (C15.nodeOK G15) = true :=
  all_comb q30_1 p30_2 (by norm_num) (by norm_num)

theorem q30_3 : (List.range' 28637 87).all (C15.nodeOK G15) = true :=
  all_comb q30_2 p30_3 (by norm_num) (by norm_num)

theorem q30_4 : (List.range' 28637 98).all (C15.nodeOK G15) = true :=
  all_comb q30_3 p30_4 (by norm_num) (by norm_num)

theorem q30_5 : (List.range' 28637 128).all (C15.nodeOK G15) = true :=
  all_comb q30_4 p30_5 (by norm_num) (by norm_num)

theorem q30_6 : (List.range' 28637 141).all (C15.nodeOK G15) = true :=
  all_comb q30_5 p30_6 (by norm_num) (by norm_num)

theorem q30_7 : (List.range' 28637 164).all (C15.nodeOK G15) = true :=
  all_comb q30_6 p30_7 (by norm_num) (by norm_num)

theorem q30_8 : (List.range' 28637 188).all (C15.nodeOK G15) = true :=
  all_comb q30_7 p30_8 (by norm_num) (by norm_num)

theorem q30_9 : (List.range' 28637 213).all (C15.nodeOK G15) = true :=
  all_comb q30_8 p30_9 (by norm_num) (by norm_num)

theorem q30_10 : (List.range' 28637 233).all (C15.nodeOK G15) = true :=
  all_comb q30_9 p30_10 (by norm_num) (by norm_num)

theorem q30_11 : (List.range' 28637 247).all (C15.nodeOK G15) = true :=
  all_comb q30_10 p30_11 (by norm_num) (by norm_num)

theorem q30_12 : (List.range' 28637 261).all (C15.nodeOK G15) = true :=
  all_comb q30_11 p30_12 (by norm_num) (by norm_num)

theorem q30_13 : (List.range' 28637 289).all (C15.nodeOK G15) = true :=
  all_comb q30_12 p30_13 (by norm_num) (by norm_num)

theorem q30_14 : (List.range' 28637 308).all (C15.nodeOK G15) = true :=
  all_comb q30_13 p30_14 (by norm_num) (by norm_num)

theorem q30_15 : (List.range' 28637 333).all (C15.nodeOK G15) = true :=
  all_comb q30_14 p30_15 (by norm_num) (by norm_num)

theorem q30_16 : (List.range' 28637 354).all (C15.nodeOK G15) = true :=
  all_comb q30_15 p30_16 (by norm_num) (by norm_num)

theorem q30_17 : (List.range' 28637 364).all (C15.nodeOK G15) = true :=
  all_comb q30_16 p30_17 (by norm_num) (by norm_num)

theorem q30_18 : (List.range' 28637 386).all (C15.nodeOK G15) = true :=
  all_comb q30_17 p30_18 (by norm_num) (by norm_num)

theorem q30_19 : (List.range' 28637 416).all (C15.nodeOK G15) = true :=
  all_comb q30_18 p30_19 (by norm_num) (by norm_num)

theorem q30_20 : (List.range' 28637 436).all (C15.nodeOK G15) = true :=
  all_comb q30_19 p30_20 (by norm_num) (by norm_num)

theorem q30_21 : (List.range' 28637 450).all (C15.nodeOK G15) = true :=
  all_comb q30_20 p30_21 (by norm_num) (by norm_num)

theorem q30_22 : (List.range' 28637 457).all (C15.nodeOK G15) = true :=
  all_comb q30_21 p30_22 (by norm_num) (by norm_num)

theorem q30_23 : (List.range' 28637 473).all (C15.nodeOK G15) = true :=
  all_comb q30_22 p30_23 (by norm_num) (by norm_num)

theorem q30_24 : (List.range' 28637 496).all (C15.nodeOK G15) = true :=
  all_comb q30_23 p30_24 (by norm_num) (by norm_num)

theorem q30_25 : (List.range' 28637 510).all (C15.nodeOK G15) = true :=
  all_comb q30_24 p30_25 (by norm_num) (by norm_num)

theorem q30_26 : (List.range' 28637 528).all (C15.nodeOK G15) = true :=
  all_comb q30_25 p30_26 (by norm_num) (by norm_num)

theorem q30_27 : (List.range' 28637 544).all (C15.nodeOK G15) = true :=
  all_comb q30_26 p30_27 (by norm_num) (by norm_num)

theorem q30_28 : (List.range' 28637 555).all (C15.nodeOK G15) = true :=
  all_comb q30_27 p30_28 (by norm_num) (by norm_num)

theorem q30_29 : (List.range' 28637 560).all (C15.nodeOK G15) = true :=
  all_comb q30_28 p30_29 (by norm_num) (by norm_num)

theorem q30_30 : (List.range' 28637 575).all (C15.nodeOK G15) = true :=
  all_comb q30_29 p30_30 (by norm_num) (by norm_num)

theorem q30_31 : (List.range' 28637 589).all (C15.nodeOK G15) = true :=
  all_comb q30_30 p30_31 (by norm_num) (by norm_num)

theorem q30_32 : (List.range' 28637 595).all (C15.nodeOK G15) = true :=
  all_comb q30_31 p30_32 (by norm_num) (by norm_num)

theorem q30_33 : (List.range' 28637 608).all (C15.nodeOK G15) = true :=
  all_comb q30_32 p30_33 (by norm_num) (by norm_num)

theorem q30_34 : (List.range' 28637 616).all (C15.nodeOK G15) = true :=
  all_comb q30_33 p30_34 (by norm_num) (by norm_num)

theorem q30_35 : (List.range' 28637 626).all (C15.nodeOK G15) = true :=
  all_comb q30_34 p30_35 (by norm_num) (by norm_num)

theorem q30_36 : (List.range' 28637 642).all (C15.nodeOK G15) = true :=
  all_comb q30_35 p30_36 (by norm_num) (by norm_num)

theorem q30_37 : (List.range' 28637 659).all (C15.nodeOK G15) = true :=
  all_comb q30_36 p30_37 (by norm_num) (by norm_num)

theorem q30_38 : (List.range' 28637 681).all (C15.nodeOK G15) = true :=
  all_comb q30_37 p30_38 (by norm_num) (by norm_num)

theorem q30_39 : (List.range' 28637 703).all (C15.nodeOK G15) = true :=
  all_comb q30_38 p30_39 (by norm_num) (by norm_num)

theorem q30_40 : (List.range' 28637 731).all (C15.nodeOK G15) = true :=
  all_comb q30_39 p30_40 (by norm_num) (by norm_num)

theorem q30_41 : (List.range' 28637 734).all (C15.nodeOK G15) = true :=
  all_comb q30_40 p30_41 (by norm_num) (by norm_num)

theorem q30_42 : (List.range' 28637 752).all (C15.nodeOK G15) = true :=
  all_comb q30_41 p30_42 (by norm_num) (by norm_num)

theorem q30_43 : (List.range' 28637 773).all (C15.nodeOK G15) = true :=
  all_comb q30_42 p30_43 (by norm_num) (by norm_num)

theorem q30_44 : (List.range' 28637 794).all (C15.nodeOK G15) = true :=
  all_comb q30_43 p30_44 (by norm_num) (by norm_num)

theorem q30_45 : (List.range' 28637 816).all (C15.nodeOK G15) = true :=
  all_comb q30_44 p30_45 (by norm_num) (by norm_num)

theorem q30_46 : (List.range' 28637 832).all (C15.nodeOK G15) = true :=
  all_comb q30_45 p30_46 (by norm_num) (by norm_num)

theorem q30_47 : (List.range' 28637 845).all (C15.nodeOK G15) = true :=
  all_comb q30_46 p30_47 (by norm_num) (by norm_num)

theorem q30_48 : (List.range' 28637 862).all (C15.nodeOK G15) = true :=
  all_comb q30_47 p30_48 (by norm_num) (by norm_num)

theorem q30_49 : (List.range' 28637 870).all (C15.nodeOK G15) = true :=
  all_comb q30_48 p30_49 (by norm_num) (by norm_num)

theorem ok30 : (List.range' 28637 870).all (C15.nodeOK G15) = true :=
  q30_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
