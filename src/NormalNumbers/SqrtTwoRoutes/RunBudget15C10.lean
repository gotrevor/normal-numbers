/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 8539..9224. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p10_0 : (List.range' 8539 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_1 : (List.range' 8552 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_2 : (List.range' 8566 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_3 : (List.range' 8581 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_4 : (List.range' 8587 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_5 : (List.range' 8594 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_6 : (List.range' 8606 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_7 : (List.range' 8630 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_8 : (List.range' 8642 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_9 : (List.range' 8673 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_10 : (List.range' 8690 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_11 : (List.range' 8713 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_12 : (List.range' 8730 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_13 : (List.range' 8764 4).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_14 : (List.range' 8768 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_15 : (List.range' 8780 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_16 : (List.range' 8804 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_17 : (List.range' 8805 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_18 : (List.range' 8806 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_19 : (List.range' 8808 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_20 : (List.range' 8827 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_21 : (List.range' 8843 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_22 : (List.range' 8858 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_23 : (List.range' 8874 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_24 : (List.range' 8891 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_25 : (List.range' 8912 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_26 : (List.range' 8927 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_27 : (List.range' 8940 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_28 : (List.range' 8959 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_29 : (List.range' 8971 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_30 : (List.range' 8982 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_31 : (List.range' 8994 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_32 : (List.range' 9009 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_33 : (List.range' 9027 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_34 : (List.range' 9047 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_35 : (List.range' 9060 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_36 : (List.range' 9069 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_37 : (List.range' 9080 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_38 : (List.range' 9089 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_39 : (List.range' 9105 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_40 : (List.range' 9118 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_41 : (List.range' 9138 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_42 : (List.range' 9161 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_43 : (List.range' 9171 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_44 : (List.range' 9185 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_45 : (List.range' 9200 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_46 : (List.range' 9211 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p10_47 : (List.range' 9223 2).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q10_0 : (List.range' 8539 13).all (C15.nodeOK G15) = true :=
  p10_0

theorem q10_1 : (List.range' 8539 27).all (C15.nodeOK G15) = true :=
  all_comb q10_0 p10_1 (by norm_num) (by norm_num)

theorem q10_2 : (List.range' 8539 42).all (C15.nodeOK G15) = true :=
  all_comb q10_1 p10_2 (by norm_num) (by norm_num)

theorem q10_3 : (List.range' 8539 48).all (C15.nodeOK G15) = true :=
  all_comb q10_2 p10_3 (by norm_num) (by norm_num)

theorem q10_4 : (List.range' 8539 55).all (C15.nodeOK G15) = true :=
  all_comb q10_3 p10_4 (by norm_num) (by norm_num)

theorem q10_5 : (List.range' 8539 67).all (C15.nodeOK G15) = true :=
  all_comb q10_4 p10_5 (by norm_num) (by norm_num)

theorem q10_6 : (List.range' 8539 91).all (C15.nodeOK G15) = true :=
  all_comb q10_5 p10_6 (by norm_num) (by norm_num)

theorem q10_7 : (List.range' 8539 103).all (C15.nodeOK G15) = true :=
  all_comb q10_6 p10_7 (by norm_num) (by norm_num)

theorem q10_8 : (List.range' 8539 134).all (C15.nodeOK G15) = true :=
  all_comb q10_7 p10_8 (by norm_num) (by norm_num)

theorem q10_9 : (List.range' 8539 151).all (C15.nodeOK G15) = true :=
  all_comb q10_8 p10_9 (by norm_num) (by norm_num)

theorem q10_10 : (List.range' 8539 174).all (C15.nodeOK G15) = true :=
  all_comb q10_9 p10_10 (by norm_num) (by norm_num)

theorem q10_11 : (List.range' 8539 191).all (C15.nodeOK G15) = true :=
  all_comb q10_10 p10_11 (by norm_num) (by norm_num)

theorem q10_12 : (List.range' 8539 225).all (C15.nodeOK G15) = true :=
  all_comb q10_11 p10_12 (by norm_num) (by norm_num)

theorem q10_13 : (List.range' 8539 229).all (C15.nodeOK G15) = true :=
  all_comb q10_12 p10_13 (by norm_num) (by norm_num)

theorem q10_14 : (List.range' 8539 241).all (C15.nodeOK G15) = true :=
  all_comb q10_13 p10_14 (by norm_num) (by norm_num)

theorem q10_15 : (List.range' 8539 265).all (C15.nodeOK G15) = true :=
  all_comb q10_14 p10_15 (by norm_num) (by norm_num)

theorem q10_16 : (List.range' 8539 266).all (C15.nodeOK G15) = true :=
  all_comb q10_15 p10_16 (by norm_num) (by norm_num)

theorem q10_17 : (List.range' 8539 267).all (C15.nodeOK G15) = true :=
  all_comb q10_16 p10_17 (by norm_num) (by norm_num)

theorem q10_18 : (List.range' 8539 269).all (C15.nodeOK G15) = true :=
  all_comb q10_17 p10_18 (by norm_num) (by norm_num)

theorem q10_19 : (List.range' 8539 288).all (C15.nodeOK G15) = true :=
  all_comb q10_18 p10_19 (by norm_num) (by norm_num)

theorem q10_20 : (List.range' 8539 304).all (C15.nodeOK G15) = true :=
  all_comb q10_19 p10_20 (by norm_num) (by norm_num)

theorem q10_21 : (List.range' 8539 319).all (C15.nodeOK G15) = true :=
  all_comb q10_20 p10_21 (by norm_num) (by norm_num)

theorem q10_22 : (List.range' 8539 335).all (C15.nodeOK G15) = true :=
  all_comb q10_21 p10_22 (by norm_num) (by norm_num)

theorem q10_23 : (List.range' 8539 352).all (C15.nodeOK G15) = true :=
  all_comb q10_22 p10_23 (by norm_num) (by norm_num)

theorem q10_24 : (List.range' 8539 373).all (C15.nodeOK G15) = true :=
  all_comb q10_23 p10_24 (by norm_num) (by norm_num)

theorem q10_25 : (List.range' 8539 388).all (C15.nodeOK G15) = true :=
  all_comb q10_24 p10_25 (by norm_num) (by norm_num)

theorem q10_26 : (List.range' 8539 401).all (C15.nodeOK G15) = true :=
  all_comb q10_25 p10_26 (by norm_num) (by norm_num)

theorem q10_27 : (List.range' 8539 420).all (C15.nodeOK G15) = true :=
  all_comb q10_26 p10_27 (by norm_num) (by norm_num)

theorem q10_28 : (List.range' 8539 432).all (C15.nodeOK G15) = true :=
  all_comb q10_27 p10_28 (by norm_num) (by norm_num)

theorem q10_29 : (List.range' 8539 443).all (C15.nodeOK G15) = true :=
  all_comb q10_28 p10_29 (by norm_num) (by norm_num)

theorem q10_30 : (List.range' 8539 455).all (C15.nodeOK G15) = true :=
  all_comb q10_29 p10_30 (by norm_num) (by norm_num)

theorem q10_31 : (List.range' 8539 470).all (C15.nodeOK G15) = true :=
  all_comb q10_30 p10_31 (by norm_num) (by norm_num)

theorem q10_32 : (List.range' 8539 488).all (C15.nodeOK G15) = true :=
  all_comb q10_31 p10_32 (by norm_num) (by norm_num)

theorem q10_33 : (List.range' 8539 508).all (C15.nodeOK G15) = true :=
  all_comb q10_32 p10_33 (by norm_num) (by norm_num)

theorem q10_34 : (List.range' 8539 521).all (C15.nodeOK G15) = true :=
  all_comb q10_33 p10_34 (by norm_num) (by norm_num)

theorem q10_35 : (List.range' 8539 530).all (C15.nodeOK G15) = true :=
  all_comb q10_34 p10_35 (by norm_num) (by norm_num)

theorem q10_36 : (List.range' 8539 541).all (C15.nodeOK G15) = true :=
  all_comb q10_35 p10_36 (by norm_num) (by norm_num)

theorem q10_37 : (List.range' 8539 550).all (C15.nodeOK G15) = true :=
  all_comb q10_36 p10_37 (by norm_num) (by norm_num)

theorem q10_38 : (List.range' 8539 566).all (C15.nodeOK G15) = true :=
  all_comb q10_37 p10_38 (by norm_num) (by norm_num)

theorem q10_39 : (List.range' 8539 579).all (C15.nodeOK G15) = true :=
  all_comb q10_38 p10_39 (by norm_num) (by norm_num)

theorem q10_40 : (List.range' 8539 599).all (C15.nodeOK G15) = true :=
  all_comb q10_39 p10_40 (by norm_num) (by norm_num)

theorem q10_41 : (List.range' 8539 622).all (C15.nodeOK G15) = true :=
  all_comb q10_40 p10_41 (by norm_num) (by norm_num)

theorem q10_42 : (List.range' 8539 632).all (C15.nodeOK G15) = true :=
  all_comb q10_41 p10_42 (by norm_num) (by norm_num)

theorem q10_43 : (List.range' 8539 646).all (C15.nodeOK G15) = true :=
  all_comb q10_42 p10_43 (by norm_num) (by norm_num)

theorem q10_44 : (List.range' 8539 661).all (C15.nodeOK G15) = true :=
  all_comb q10_43 p10_44 (by norm_num) (by norm_num)

theorem q10_45 : (List.range' 8539 672).all (C15.nodeOK G15) = true :=
  all_comb q10_44 p10_45 (by norm_num) (by norm_num)

theorem q10_46 : (List.range' 8539 684).all (C15.nodeOK G15) = true :=
  all_comb q10_45 p10_46 (by norm_num) (by norm_num)

theorem q10_47 : (List.range' 8539 686).all (C15.nodeOK G15) = true :=
  all_comb q10_46 p10_47 (by norm_num) (by norm_num)

theorem ok10 : (List.range' 8539 686).all (C15.nodeOK G15) = true :=
  q10_47

end NormalNumbers.SqrtTwoRoutes.RunBudget15
