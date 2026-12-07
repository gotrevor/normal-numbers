/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 21044..22098. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p23_0 : (List.range' 21044 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_1 : (List.range' 21060 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_2 : (List.range' 21062 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_3 : (List.range' 21082 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_4 : (List.range' 21106 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_5 : (List.range' 21128 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_6 : (List.range' 21152 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_7 : (List.range' 21167 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_8 : (List.range' 21192 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_9 : (List.range' 21206 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_10 : (List.range' 21215 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_11 : (List.range' 21228 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_12 : (List.range' 21251 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_13 : (List.range' 21259 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_14 : (List.range' 21271 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_15 : (List.range' 21290 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_16 : (List.range' 21304 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_17 : (List.range' 21316 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_18 : (List.range' 21333 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_19 : (List.range' 21356 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_20 : (List.range' 21376 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_21 : (List.range' 21398 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_22 : (List.range' 21429 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_23 : (List.range' 21448 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_24 : (List.range' 21462 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_25 : (List.range' 21494 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_26 : (List.range' 21517 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_27 : (List.range' 21551 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_28 : (List.range' 21562 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_29 : (List.range' 21587 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_30 : (List.range' 21617 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_31 : (List.range' 21638 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_32 : (List.range' 21640 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_33 : (List.range' 21663 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_34 : (List.range' 21683 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_35 : (List.range' 21696 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_36 : (List.range' 21717 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_37 : (List.range' 21740 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_38 : (List.range' 21777 49).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_39 : (List.range' 21826 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_40 : (List.range' 21861 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_41 : (List.range' 21894 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_42 : (List.range' 21935 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_43 : (List.range' 21952 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_44 : (List.range' 21984 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_45 : (List.range' 21986 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_46 : (List.range' 22005 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_47 : (List.range' 22046 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_48 : (List.range' 22076 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p23_49 : (List.range' 22093 6).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q23_0 : (List.range' 21044 16).all (C15.nodeOK G15) = true :=
  p23_0

theorem q23_1 : (List.range' 21044 18).all (C15.nodeOK G15) = true :=
  all_comb q23_0 p23_1 (by norm_num) (by norm_num)

theorem q23_2 : (List.range' 21044 38).all (C15.nodeOK G15) = true :=
  all_comb q23_1 p23_2 (by norm_num) (by norm_num)

theorem q23_3 : (List.range' 21044 62).all (C15.nodeOK G15) = true :=
  all_comb q23_2 p23_3 (by norm_num) (by norm_num)

theorem q23_4 : (List.range' 21044 84).all (C15.nodeOK G15) = true :=
  all_comb q23_3 p23_4 (by norm_num) (by norm_num)

theorem q23_5 : (List.range' 21044 108).all (C15.nodeOK G15) = true :=
  all_comb q23_4 p23_5 (by norm_num) (by norm_num)

theorem q23_6 : (List.range' 21044 123).all (C15.nodeOK G15) = true :=
  all_comb q23_5 p23_6 (by norm_num) (by norm_num)

theorem q23_7 : (List.range' 21044 148).all (C15.nodeOK G15) = true :=
  all_comb q23_6 p23_7 (by norm_num) (by norm_num)

theorem q23_8 : (List.range' 21044 162).all (C15.nodeOK G15) = true :=
  all_comb q23_7 p23_8 (by norm_num) (by norm_num)

theorem q23_9 : (List.range' 21044 171).all (C15.nodeOK G15) = true :=
  all_comb q23_8 p23_9 (by norm_num) (by norm_num)

theorem q23_10 : (List.range' 21044 184).all (C15.nodeOK G15) = true :=
  all_comb q23_9 p23_10 (by norm_num) (by norm_num)

theorem q23_11 : (List.range' 21044 207).all (C15.nodeOK G15) = true :=
  all_comb q23_10 p23_11 (by norm_num) (by norm_num)

theorem q23_12 : (List.range' 21044 215).all (C15.nodeOK G15) = true :=
  all_comb q23_11 p23_12 (by norm_num) (by norm_num)

theorem q23_13 : (List.range' 21044 227).all (C15.nodeOK G15) = true :=
  all_comb q23_12 p23_13 (by norm_num) (by norm_num)

theorem q23_14 : (List.range' 21044 246).all (C15.nodeOK G15) = true :=
  all_comb q23_13 p23_14 (by norm_num) (by norm_num)

theorem q23_15 : (List.range' 21044 260).all (C15.nodeOK G15) = true :=
  all_comb q23_14 p23_15 (by norm_num) (by norm_num)

theorem q23_16 : (List.range' 21044 272).all (C15.nodeOK G15) = true :=
  all_comb q23_15 p23_16 (by norm_num) (by norm_num)

theorem q23_17 : (List.range' 21044 289).all (C15.nodeOK G15) = true :=
  all_comb q23_16 p23_17 (by norm_num) (by norm_num)

theorem q23_18 : (List.range' 21044 312).all (C15.nodeOK G15) = true :=
  all_comb q23_17 p23_18 (by norm_num) (by norm_num)

theorem q23_19 : (List.range' 21044 332).all (C15.nodeOK G15) = true :=
  all_comb q23_18 p23_19 (by norm_num) (by norm_num)

theorem q23_20 : (List.range' 21044 354).all (C15.nodeOK G15) = true :=
  all_comb q23_19 p23_20 (by norm_num) (by norm_num)

theorem q23_21 : (List.range' 21044 385).all (C15.nodeOK G15) = true :=
  all_comb q23_20 p23_21 (by norm_num) (by norm_num)

theorem q23_22 : (List.range' 21044 404).all (C15.nodeOK G15) = true :=
  all_comb q23_21 p23_22 (by norm_num) (by norm_num)

theorem q23_23 : (List.range' 21044 418).all (C15.nodeOK G15) = true :=
  all_comb q23_22 p23_23 (by norm_num) (by norm_num)

theorem q23_24 : (List.range' 21044 450).all (C15.nodeOK G15) = true :=
  all_comb q23_23 p23_24 (by norm_num) (by norm_num)

theorem q23_25 : (List.range' 21044 473).all (C15.nodeOK G15) = true :=
  all_comb q23_24 p23_25 (by norm_num) (by norm_num)

theorem q23_26 : (List.range' 21044 507).all (C15.nodeOK G15) = true :=
  all_comb q23_25 p23_26 (by norm_num) (by norm_num)

theorem q23_27 : (List.range' 21044 518).all (C15.nodeOK G15) = true :=
  all_comb q23_26 p23_27 (by norm_num) (by norm_num)

theorem q23_28 : (List.range' 21044 543).all (C15.nodeOK G15) = true :=
  all_comb q23_27 p23_28 (by norm_num) (by norm_num)

theorem q23_29 : (List.range' 21044 573).all (C15.nodeOK G15) = true :=
  all_comb q23_28 p23_29 (by norm_num) (by norm_num)

theorem q23_30 : (List.range' 21044 594).all (C15.nodeOK G15) = true :=
  all_comb q23_29 p23_30 (by norm_num) (by norm_num)

theorem q23_31 : (List.range' 21044 596).all (C15.nodeOK G15) = true :=
  all_comb q23_30 p23_31 (by norm_num) (by norm_num)

theorem q23_32 : (List.range' 21044 619).all (C15.nodeOK G15) = true :=
  all_comb q23_31 p23_32 (by norm_num) (by norm_num)

theorem q23_33 : (List.range' 21044 639).all (C15.nodeOK G15) = true :=
  all_comb q23_32 p23_33 (by norm_num) (by norm_num)

theorem q23_34 : (List.range' 21044 652).all (C15.nodeOK G15) = true :=
  all_comb q23_33 p23_34 (by norm_num) (by norm_num)

theorem q23_35 : (List.range' 21044 673).all (C15.nodeOK G15) = true :=
  all_comb q23_34 p23_35 (by norm_num) (by norm_num)

theorem q23_36 : (List.range' 21044 696).all (C15.nodeOK G15) = true :=
  all_comb q23_35 p23_36 (by norm_num) (by norm_num)

theorem q23_37 : (List.range' 21044 733).all (C15.nodeOK G15) = true :=
  all_comb q23_36 p23_37 (by norm_num) (by norm_num)

theorem q23_38 : (List.range' 21044 782).all (C15.nodeOK G15) = true :=
  all_comb q23_37 p23_38 (by norm_num) (by norm_num)

theorem q23_39 : (List.range' 21044 817).all (C15.nodeOK G15) = true :=
  all_comb q23_38 p23_39 (by norm_num) (by norm_num)

theorem q23_40 : (List.range' 21044 850).all (C15.nodeOK G15) = true :=
  all_comb q23_39 p23_40 (by norm_num) (by norm_num)

theorem q23_41 : (List.range' 21044 891).all (C15.nodeOK G15) = true :=
  all_comb q23_40 p23_41 (by norm_num) (by norm_num)

theorem q23_42 : (List.range' 21044 908).all (C15.nodeOK G15) = true :=
  all_comb q23_41 p23_42 (by norm_num) (by norm_num)

theorem q23_43 : (List.range' 21044 940).all (C15.nodeOK G15) = true :=
  all_comb q23_42 p23_43 (by norm_num) (by norm_num)

theorem q23_44 : (List.range' 21044 942).all (C15.nodeOK G15) = true :=
  all_comb q23_43 p23_44 (by norm_num) (by norm_num)

theorem q23_45 : (List.range' 21044 961).all (C15.nodeOK G15) = true :=
  all_comb q23_44 p23_45 (by norm_num) (by norm_num)

theorem q23_46 : (List.range' 21044 1002).all (C15.nodeOK G15) = true :=
  all_comb q23_45 p23_46 (by norm_num) (by norm_num)

theorem q23_47 : (List.range' 21044 1032).all (C15.nodeOK G15) = true :=
  all_comb q23_46 p23_47 (by norm_num) (by norm_num)

theorem q23_48 : (List.range' 21044 1049).all (C15.nodeOK G15) = true :=
  all_comb q23_47 p23_48 (by norm_num) (by norm_num)

theorem q23_49 : (List.range' 21044 1055).all (C15.nodeOK G15) = true :=
  all_comb q23_48 p23_49 (by norm_num) (by norm_num)

theorem ok23 : (List.range' 21044 1055).all (C15.nodeOK G15) = true :=
  q23_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
