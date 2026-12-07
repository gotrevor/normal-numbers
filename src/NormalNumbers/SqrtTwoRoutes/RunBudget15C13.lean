/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 11197..12035. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p13_0 : (List.range' 11197 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_1 : (List.range' 11205 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_2 : (List.range' 11232 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_3 : (List.range' 11263 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_4 : (List.range' 11290 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_5 : (List.range' 11312 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_6 : (List.range' 11326 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_7 : (List.range' 11351 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_8 : (List.range' 11368 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_9 : (List.range' 11385 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_10 : (List.range' 11401 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_11 : (List.range' 11403 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_12 : (List.range' 11424 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_13 : (List.range' 11449 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_14 : (List.range' 11465 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_15 : (List.range' 11488 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_16 : (List.range' 11509 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_17 : (List.range' 11535 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_18 : (List.range' 11559 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_19 : (List.range' 11575 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_20 : (List.range' 11593 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_21 : (List.range' 11621 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_22 : (List.range' 11639 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_23 : (List.range' 11662 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_24 : (List.range' 11680 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_25 : (List.range' 11691 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_26 : (List.range' 11700 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_27 : (List.range' 11713 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_28 : (List.range' 11734 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_29 : (List.range' 11755 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_30 : (List.range' 11774 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_31 : (List.range' 11784 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_32 : (List.range' 11798 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_33 : (List.range' 11809 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_34 : (List.range' 11824 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_35 : (List.range' 11836 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_36 : (List.range' 11846 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_37 : (List.range' 11854 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_38 : (List.range' 11863 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_39 : (List.range' 11874 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_40 : (List.range' 11888 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_41 : (List.range' 11909 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_42 : (List.range' 11915 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_43 : (List.range' 11917 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_44 : (List.range' 11931 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_45 : (List.range' 11963 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_46 : (List.range' 11983 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_47 : (List.range' 12001 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_48 : (List.range' 12013 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p13_49 : (List.range' 12034 2).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q13_0 : (List.range' 11197 8).all (C15.nodeOK G15) = true :=
  p13_0

theorem q13_1 : (List.range' 11197 35).all (C15.nodeOK G15) = true :=
  all_comb q13_0 p13_1 (by norm_num) (by norm_num)

theorem q13_2 : (List.range' 11197 66).all (C15.nodeOK G15) = true :=
  all_comb q13_1 p13_2 (by norm_num) (by norm_num)

theorem q13_3 : (List.range' 11197 93).all (C15.nodeOK G15) = true :=
  all_comb q13_2 p13_3 (by norm_num) (by norm_num)

theorem q13_4 : (List.range' 11197 115).all (C15.nodeOK G15) = true :=
  all_comb q13_3 p13_4 (by norm_num) (by norm_num)

theorem q13_5 : (List.range' 11197 129).all (C15.nodeOK G15) = true :=
  all_comb q13_4 p13_5 (by norm_num) (by norm_num)

theorem q13_6 : (List.range' 11197 154).all (C15.nodeOK G15) = true :=
  all_comb q13_5 p13_6 (by norm_num) (by norm_num)

theorem q13_7 : (List.range' 11197 171).all (C15.nodeOK G15) = true :=
  all_comb q13_6 p13_7 (by norm_num) (by norm_num)

theorem q13_8 : (List.range' 11197 188).all (C15.nodeOK G15) = true :=
  all_comb q13_7 p13_8 (by norm_num) (by norm_num)

theorem q13_9 : (List.range' 11197 204).all (C15.nodeOK G15) = true :=
  all_comb q13_8 p13_9 (by norm_num) (by norm_num)

theorem q13_10 : (List.range' 11197 206).all (C15.nodeOK G15) = true :=
  all_comb q13_9 p13_10 (by norm_num) (by norm_num)

theorem q13_11 : (List.range' 11197 227).all (C15.nodeOK G15) = true :=
  all_comb q13_10 p13_11 (by norm_num) (by norm_num)

theorem q13_12 : (List.range' 11197 252).all (C15.nodeOK G15) = true :=
  all_comb q13_11 p13_12 (by norm_num) (by norm_num)

theorem q13_13 : (List.range' 11197 268).all (C15.nodeOK G15) = true :=
  all_comb q13_12 p13_13 (by norm_num) (by norm_num)

theorem q13_14 : (List.range' 11197 291).all (C15.nodeOK G15) = true :=
  all_comb q13_13 p13_14 (by norm_num) (by norm_num)

theorem q13_15 : (List.range' 11197 312).all (C15.nodeOK G15) = true :=
  all_comb q13_14 p13_15 (by norm_num) (by norm_num)

theorem q13_16 : (List.range' 11197 338).all (C15.nodeOK G15) = true :=
  all_comb q13_15 p13_16 (by norm_num) (by norm_num)

theorem q13_17 : (List.range' 11197 362).all (C15.nodeOK G15) = true :=
  all_comb q13_16 p13_17 (by norm_num) (by norm_num)

theorem q13_18 : (List.range' 11197 378).all (C15.nodeOK G15) = true :=
  all_comb q13_17 p13_18 (by norm_num) (by norm_num)

theorem q13_19 : (List.range' 11197 396).all (C15.nodeOK G15) = true :=
  all_comb q13_18 p13_19 (by norm_num) (by norm_num)

theorem q13_20 : (List.range' 11197 424).all (C15.nodeOK G15) = true :=
  all_comb q13_19 p13_20 (by norm_num) (by norm_num)

theorem q13_21 : (List.range' 11197 442).all (C15.nodeOK G15) = true :=
  all_comb q13_20 p13_21 (by norm_num) (by norm_num)

theorem q13_22 : (List.range' 11197 465).all (C15.nodeOK G15) = true :=
  all_comb q13_21 p13_22 (by norm_num) (by norm_num)

theorem q13_23 : (List.range' 11197 483).all (C15.nodeOK G15) = true :=
  all_comb q13_22 p13_23 (by norm_num) (by norm_num)

theorem q13_24 : (List.range' 11197 494).all (C15.nodeOK G15) = true :=
  all_comb q13_23 p13_24 (by norm_num) (by norm_num)

theorem q13_25 : (List.range' 11197 503).all (C15.nodeOK G15) = true :=
  all_comb q13_24 p13_25 (by norm_num) (by norm_num)

theorem q13_26 : (List.range' 11197 516).all (C15.nodeOK G15) = true :=
  all_comb q13_25 p13_26 (by norm_num) (by norm_num)

theorem q13_27 : (List.range' 11197 537).all (C15.nodeOK G15) = true :=
  all_comb q13_26 p13_27 (by norm_num) (by norm_num)

theorem q13_28 : (List.range' 11197 558).all (C15.nodeOK G15) = true :=
  all_comb q13_27 p13_28 (by norm_num) (by norm_num)

theorem q13_29 : (List.range' 11197 577).all (C15.nodeOK G15) = true :=
  all_comb q13_28 p13_29 (by norm_num) (by norm_num)

theorem q13_30 : (List.range' 11197 587).all (C15.nodeOK G15) = true :=
  all_comb q13_29 p13_30 (by norm_num) (by norm_num)

theorem q13_31 : (List.range' 11197 601).all (C15.nodeOK G15) = true :=
  all_comb q13_30 p13_31 (by norm_num) (by norm_num)

theorem q13_32 : (List.range' 11197 612).all (C15.nodeOK G15) = true :=
  all_comb q13_31 p13_32 (by norm_num) (by norm_num)

theorem q13_33 : (List.range' 11197 627).all (C15.nodeOK G15) = true :=
  all_comb q13_32 p13_33 (by norm_num) (by norm_num)

theorem q13_34 : (List.range' 11197 639).all (C15.nodeOK G15) = true :=
  all_comb q13_33 p13_34 (by norm_num) (by norm_num)

theorem q13_35 : (List.range' 11197 649).all (C15.nodeOK G15) = true :=
  all_comb q13_34 p13_35 (by norm_num) (by norm_num)

theorem q13_36 : (List.range' 11197 657).all (C15.nodeOK G15) = true :=
  all_comb q13_35 p13_36 (by norm_num) (by norm_num)

theorem q13_37 : (List.range' 11197 666).all (C15.nodeOK G15) = true :=
  all_comb q13_36 p13_37 (by norm_num) (by norm_num)

theorem q13_38 : (List.range' 11197 677).all (C15.nodeOK G15) = true :=
  all_comb q13_37 p13_38 (by norm_num) (by norm_num)

theorem q13_39 : (List.range' 11197 691).all (C15.nodeOK G15) = true :=
  all_comb q13_38 p13_39 (by norm_num) (by norm_num)

theorem q13_40 : (List.range' 11197 712).all (C15.nodeOK G15) = true :=
  all_comb q13_39 p13_40 (by norm_num) (by norm_num)

theorem q13_41 : (List.range' 11197 718).all (C15.nodeOK G15) = true :=
  all_comb q13_40 p13_41 (by norm_num) (by norm_num)

theorem q13_42 : (List.range' 11197 720).all (C15.nodeOK G15) = true :=
  all_comb q13_41 p13_42 (by norm_num) (by norm_num)

theorem q13_43 : (List.range' 11197 734).all (C15.nodeOK G15) = true :=
  all_comb q13_42 p13_43 (by norm_num) (by norm_num)

theorem q13_44 : (List.range' 11197 766).all (C15.nodeOK G15) = true :=
  all_comb q13_43 p13_44 (by norm_num) (by norm_num)

theorem q13_45 : (List.range' 11197 786).all (C15.nodeOK G15) = true :=
  all_comb q13_44 p13_45 (by norm_num) (by norm_num)

theorem q13_46 : (List.range' 11197 804).all (C15.nodeOK G15) = true :=
  all_comb q13_45 p13_46 (by norm_num) (by norm_num)

theorem q13_47 : (List.range' 11197 816).all (C15.nodeOK G15) = true :=
  all_comb q13_46 p13_47 (by norm_num) (by norm_num)

theorem q13_48 : (List.range' 11197 837).all (C15.nodeOK G15) = true :=
  all_comb q13_47 p13_48 (by norm_num) (by norm_num)

theorem q13_49 : (List.range' 11197 839).all (C15.nodeOK G15) = true :=
  all_comb q13_48 p13_49 (by norm_num) (by norm_num)

theorem ok13 : (List.range' 11197 839).all (C15.nodeOK G15) = true :=
  q13_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
