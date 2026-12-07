/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 29507..30453. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p31_0 : (List.range' 29507 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_1 : (List.range' 29531 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_2 : (List.range' 29542 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_3 : (List.range' 29558 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_4 : (List.range' 29566 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_5 : (List.range' 29596 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_6 : (List.range' 29612 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_7 : (List.range' 29628 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_8 : (List.range' 29635 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_9 : (List.range' 29649 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_10 : (List.range' 29669 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_11 : (List.range' 29691 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_12 : (List.range' 29707 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_13 : (List.range' 29725 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_14 : (List.range' 29753 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_15 : (List.range' 29780 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_16 : (List.range' 29793 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_17 : (List.range' 29819 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_18 : (List.range' 29838 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_19 : (List.range' 29848 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_20 : (List.range' 29865 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_21 : (List.range' 29886 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_22 : (List.range' 29898 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_23 : (List.range' 29912 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_24 : (List.range' 29938 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_25 : (List.range' 29959 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_26 : (List.range' 29977 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_27 : (List.range' 29988 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_28 : (List.range' 30015 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_29 : (List.range' 30041 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_30 : (List.range' 30073 44).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_31 : (List.range' 30117 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_32 : (List.range' 30121 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_33 : (List.range' 30123 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_34 : (List.range' 30137 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_35 : (List.range' 30159 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_36 : (List.range' 30183 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_37 : (List.range' 30213 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_38 : (List.range' 30224 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_39 : (List.range' 30252 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_40 : (List.range' 30263 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_41 : (List.range' 30283 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_42 : (List.range' 30307 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_43 : (List.range' 30329 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_44 : (List.range' 30342 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_45 : (List.range' 30350 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_46 : (List.range' 30365 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_47 : (List.range' 30385 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_48 : (List.range' 30410 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_49 : (List.range' 30432 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p31_50 : (List.range' 30452 2).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q31_0 : (List.range' 29507 24).all (C15.nodeOK G15) = true :=
  p31_0

theorem q31_1 : (List.range' 29507 35).all (C15.nodeOK G15) = true :=
  all_comb q31_0 p31_1 (by norm_num) (by norm_num)

theorem q31_2 : (List.range' 29507 51).all (C15.nodeOK G15) = true :=
  all_comb q31_1 p31_2 (by norm_num) (by norm_num)

theorem q31_3 : (List.range' 29507 59).all (C15.nodeOK G15) = true :=
  all_comb q31_2 p31_3 (by norm_num) (by norm_num)

theorem q31_4 : (List.range' 29507 89).all (C15.nodeOK G15) = true :=
  all_comb q31_3 p31_4 (by norm_num) (by norm_num)

theorem q31_5 : (List.range' 29507 105).all (C15.nodeOK G15) = true :=
  all_comb q31_4 p31_5 (by norm_num) (by norm_num)

theorem q31_6 : (List.range' 29507 121).all (C15.nodeOK G15) = true :=
  all_comb q31_5 p31_6 (by norm_num) (by norm_num)

theorem q31_7 : (List.range' 29507 128).all (C15.nodeOK G15) = true :=
  all_comb q31_6 p31_7 (by norm_num) (by norm_num)

theorem q31_8 : (List.range' 29507 142).all (C15.nodeOK G15) = true :=
  all_comb q31_7 p31_8 (by norm_num) (by norm_num)

theorem q31_9 : (List.range' 29507 162).all (C15.nodeOK G15) = true :=
  all_comb q31_8 p31_9 (by norm_num) (by norm_num)

theorem q31_10 : (List.range' 29507 184).all (C15.nodeOK G15) = true :=
  all_comb q31_9 p31_10 (by norm_num) (by norm_num)

theorem q31_11 : (List.range' 29507 200).all (C15.nodeOK G15) = true :=
  all_comb q31_10 p31_11 (by norm_num) (by norm_num)

theorem q31_12 : (List.range' 29507 218).all (C15.nodeOK G15) = true :=
  all_comb q31_11 p31_12 (by norm_num) (by norm_num)

theorem q31_13 : (List.range' 29507 246).all (C15.nodeOK G15) = true :=
  all_comb q31_12 p31_13 (by norm_num) (by norm_num)

theorem q31_14 : (List.range' 29507 273).all (C15.nodeOK G15) = true :=
  all_comb q31_13 p31_14 (by norm_num) (by norm_num)

theorem q31_15 : (List.range' 29507 286).all (C15.nodeOK G15) = true :=
  all_comb q31_14 p31_15 (by norm_num) (by norm_num)

theorem q31_16 : (List.range' 29507 312).all (C15.nodeOK G15) = true :=
  all_comb q31_15 p31_16 (by norm_num) (by norm_num)

theorem q31_17 : (List.range' 29507 331).all (C15.nodeOK G15) = true :=
  all_comb q31_16 p31_17 (by norm_num) (by norm_num)

theorem q31_18 : (List.range' 29507 341).all (C15.nodeOK G15) = true :=
  all_comb q31_17 p31_18 (by norm_num) (by norm_num)

theorem q31_19 : (List.range' 29507 358).all (C15.nodeOK G15) = true :=
  all_comb q31_18 p31_19 (by norm_num) (by norm_num)

theorem q31_20 : (List.range' 29507 379).all (C15.nodeOK G15) = true :=
  all_comb q31_19 p31_20 (by norm_num) (by norm_num)

theorem q31_21 : (List.range' 29507 391).all (C15.nodeOK G15) = true :=
  all_comb q31_20 p31_21 (by norm_num) (by norm_num)

theorem q31_22 : (List.range' 29507 405).all (C15.nodeOK G15) = true :=
  all_comb q31_21 p31_22 (by norm_num) (by norm_num)

theorem q31_23 : (List.range' 29507 431).all (C15.nodeOK G15) = true :=
  all_comb q31_22 p31_23 (by norm_num) (by norm_num)

theorem q31_24 : (List.range' 29507 452).all (C15.nodeOK G15) = true :=
  all_comb q31_23 p31_24 (by norm_num) (by norm_num)

theorem q31_25 : (List.range' 29507 470).all (C15.nodeOK G15) = true :=
  all_comb q31_24 p31_25 (by norm_num) (by norm_num)

theorem q31_26 : (List.range' 29507 481).all (C15.nodeOK G15) = true :=
  all_comb q31_25 p31_26 (by norm_num) (by norm_num)

theorem q31_27 : (List.range' 29507 508).all (C15.nodeOK G15) = true :=
  all_comb q31_26 p31_27 (by norm_num) (by norm_num)

theorem q31_28 : (List.range' 29507 534).all (C15.nodeOK G15) = true :=
  all_comb q31_27 p31_28 (by norm_num) (by norm_num)

theorem q31_29 : (List.range' 29507 566).all (C15.nodeOK G15) = true :=
  all_comb q31_28 p31_29 (by norm_num) (by norm_num)

theorem q31_30 : (List.range' 29507 610).all (C15.nodeOK G15) = true :=
  all_comb q31_29 p31_30 (by norm_num) (by norm_num)

theorem q31_31 : (List.range' 29507 614).all (C15.nodeOK G15) = true :=
  all_comb q31_30 p31_31 (by norm_num) (by norm_num)

theorem q31_32 : (List.range' 29507 616).all (C15.nodeOK G15) = true :=
  all_comb q31_31 p31_32 (by norm_num) (by norm_num)

theorem q31_33 : (List.range' 29507 630).all (C15.nodeOK G15) = true :=
  all_comb q31_32 p31_33 (by norm_num) (by norm_num)

theorem q31_34 : (List.range' 29507 652).all (C15.nodeOK G15) = true :=
  all_comb q31_33 p31_34 (by norm_num) (by norm_num)

theorem q31_35 : (List.range' 29507 676).all (C15.nodeOK G15) = true :=
  all_comb q31_34 p31_35 (by norm_num) (by norm_num)

theorem q31_36 : (List.range' 29507 706).all (C15.nodeOK G15) = true :=
  all_comb q31_35 p31_36 (by norm_num) (by norm_num)

theorem q31_37 : (List.range' 29507 717).all (C15.nodeOK G15) = true :=
  all_comb q31_36 p31_37 (by norm_num) (by norm_num)

theorem q31_38 : (List.range' 29507 745).all (C15.nodeOK G15) = true :=
  all_comb q31_37 p31_38 (by norm_num) (by norm_num)

theorem q31_39 : (List.range' 29507 756).all (C15.nodeOK G15) = true :=
  all_comb q31_38 p31_39 (by norm_num) (by norm_num)

theorem q31_40 : (List.range' 29507 776).all (C15.nodeOK G15) = true :=
  all_comb q31_39 p31_40 (by norm_num) (by norm_num)

theorem q31_41 : (List.range' 29507 800).all (C15.nodeOK G15) = true :=
  all_comb q31_40 p31_41 (by norm_num) (by norm_num)

theorem q31_42 : (List.range' 29507 822).all (C15.nodeOK G15) = true :=
  all_comb q31_41 p31_42 (by norm_num) (by norm_num)

theorem q31_43 : (List.range' 29507 835).all (C15.nodeOK G15) = true :=
  all_comb q31_42 p31_43 (by norm_num) (by norm_num)

theorem q31_44 : (List.range' 29507 843).all (C15.nodeOK G15) = true :=
  all_comb q31_43 p31_44 (by norm_num) (by norm_num)

theorem q31_45 : (List.range' 29507 858).all (C15.nodeOK G15) = true :=
  all_comb q31_44 p31_45 (by norm_num) (by norm_num)

theorem q31_46 : (List.range' 29507 878).all (C15.nodeOK G15) = true :=
  all_comb q31_45 p31_46 (by norm_num) (by norm_num)

theorem q31_47 : (List.range' 29507 903).all (C15.nodeOK G15) = true :=
  all_comb q31_46 p31_47 (by norm_num) (by norm_num)

theorem q31_48 : (List.range' 29507 925).all (C15.nodeOK G15) = true :=
  all_comb q31_47 p31_48 (by norm_num) (by norm_num)

theorem q31_49 : (List.range' 29507 945).all (C15.nodeOK G15) = true :=
  all_comb q31_48 p31_49 (by norm_num) (by norm_num)

theorem q31_50 : (List.range' 29507 947).all (C15.nodeOK G15) = true :=
  all_comb q31_49 p31_50 (by norm_num) (by norm_num)

theorem ok31 : (List.range' 29507 947).all (C15.nodeOK G15) = true :=
  q31_50

end NormalNumbers.SqrtTwoRoutes.RunBudget15
