/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 12959..13792. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p15_0 : (List.range' 12959 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_1 : (List.range' 12979 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_2 : (List.range' 12988 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_3 : (List.range' 13006 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_4 : (List.range' 13031 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_5 : (List.range' 13047 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_6 : (List.range' 13060 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_7 : (List.range' 13079 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_8 : (List.range' 13100 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_9 : (List.range' 13126 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_10 : (List.range' 13137 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_11 : (List.range' 13146 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_12 : (List.range' 13155 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_13 : (List.range' 13177 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_14 : (List.range' 13193 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_15 : (List.range' 13205 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_16 : (List.range' 13222 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_17 : (List.range' 13239 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_18 : (List.range' 13262 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_19 : (List.range' 13288 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_20 : (List.range' 13303 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_21 : (List.range' 13311 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_22 : (List.range' 13340 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_23 : (List.range' 13367 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_24 : (List.range' 13388 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_25 : (List.range' 13416 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_26 : (List.range' 13433 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_27 : (List.range' 13460 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_28 : (List.range' 13490 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_29 : (List.range' 13496 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_30 : (List.range' 13498 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_31 : (List.range' 13509 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_32 : (List.range' 13524 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_33 : (List.range' 13535 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_34 : (List.range' 13566 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_35 : (List.range' 13587 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_36 : (List.range' 13606 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_37 : (List.range' 13618 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_38 : (List.range' 13636 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_39 : (List.range' 13643 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_40 : (List.range' 13645 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_41 : (List.range' 13665 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_42 : (List.range' 13676 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_43 : (List.range' 13695 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_44 : (List.range' 13713 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_45 : (List.range' 13724 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_46 : (List.range' 13742 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_47 : (List.range' 13762 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p15_48 : (List.range' 13777 16).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q15_0 : (List.range' 12959 20).all (C15.nodeOK G15) = true :=
  p15_0

theorem q15_1 : (List.range' 12959 29).all (C15.nodeOK G15) = true :=
  all_comb q15_0 p15_1 (by norm_num) (by norm_num)

theorem q15_2 : (List.range' 12959 47).all (C15.nodeOK G15) = true :=
  all_comb q15_1 p15_2 (by norm_num) (by norm_num)

theorem q15_3 : (List.range' 12959 72).all (C15.nodeOK G15) = true :=
  all_comb q15_2 p15_3 (by norm_num) (by norm_num)

theorem q15_4 : (List.range' 12959 88).all (C15.nodeOK G15) = true :=
  all_comb q15_3 p15_4 (by norm_num) (by norm_num)

theorem q15_5 : (List.range' 12959 101).all (C15.nodeOK G15) = true :=
  all_comb q15_4 p15_5 (by norm_num) (by norm_num)

theorem q15_6 : (List.range' 12959 120).all (C15.nodeOK G15) = true :=
  all_comb q15_5 p15_6 (by norm_num) (by norm_num)

theorem q15_7 : (List.range' 12959 141).all (C15.nodeOK G15) = true :=
  all_comb q15_6 p15_7 (by norm_num) (by norm_num)

theorem q15_8 : (List.range' 12959 167).all (C15.nodeOK G15) = true :=
  all_comb q15_7 p15_8 (by norm_num) (by norm_num)

theorem q15_9 : (List.range' 12959 178).all (C15.nodeOK G15) = true :=
  all_comb q15_8 p15_9 (by norm_num) (by norm_num)

theorem q15_10 : (List.range' 12959 187).all (C15.nodeOK G15) = true :=
  all_comb q15_9 p15_10 (by norm_num) (by norm_num)

theorem q15_11 : (List.range' 12959 196).all (C15.nodeOK G15) = true :=
  all_comb q15_10 p15_11 (by norm_num) (by norm_num)

theorem q15_12 : (List.range' 12959 218).all (C15.nodeOK G15) = true :=
  all_comb q15_11 p15_12 (by norm_num) (by norm_num)

theorem q15_13 : (List.range' 12959 234).all (C15.nodeOK G15) = true :=
  all_comb q15_12 p15_13 (by norm_num) (by norm_num)

theorem q15_14 : (List.range' 12959 246).all (C15.nodeOK G15) = true :=
  all_comb q15_13 p15_14 (by norm_num) (by norm_num)

theorem q15_15 : (List.range' 12959 263).all (C15.nodeOK G15) = true :=
  all_comb q15_14 p15_15 (by norm_num) (by norm_num)

theorem q15_16 : (List.range' 12959 280).all (C15.nodeOK G15) = true :=
  all_comb q15_15 p15_16 (by norm_num) (by norm_num)

theorem q15_17 : (List.range' 12959 303).all (C15.nodeOK G15) = true :=
  all_comb q15_16 p15_17 (by norm_num) (by norm_num)

theorem q15_18 : (List.range' 12959 329).all (C15.nodeOK G15) = true :=
  all_comb q15_17 p15_18 (by norm_num) (by norm_num)

theorem q15_19 : (List.range' 12959 344).all (C15.nodeOK G15) = true :=
  all_comb q15_18 p15_19 (by norm_num) (by norm_num)

theorem q15_20 : (List.range' 12959 352).all (C15.nodeOK G15) = true :=
  all_comb q15_19 p15_20 (by norm_num) (by norm_num)

theorem q15_21 : (List.range' 12959 381).all (C15.nodeOK G15) = true :=
  all_comb q15_20 p15_21 (by norm_num) (by norm_num)

theorem q15_22 : (List.range' 12959 408).all (C15.nodeOK G15) = true :=
  all_comb q15_21 p15_22 (by norm_num) (by norm_num)

theorem q15_23 : (List.range' 12959 429).all (C15.nodeOK G15) = true :=
  all_comb q15_22 p15_23 (by norm_num) (by norm_num)

theorem q15_24 : (List.range' 12959 457).all (C15.nodeOK G15) = true :=
  all_comb q15_23 p15_24 (by norm_num) (by norm_num)

theorem q15_25 : (List.range' 12959 474).all (C15.nodeOK G15) = true :=
  all_comb q15_24 p15_25 (by norm_num) (by norm_num)

theorem q15_26 : (List.range' 12959 501).all (C15.nodeOK G15) = true :=
  all_comb q15_25 p15_26 (by norm_num) (by norm_num)

theorem q15_27 : (List.range' 12959 531).all (C15.nodeOK G15) = true :=
  all_comb q15_26 p15_27 (by norm_num) (by norm_num)

theorem q15_28 : (List.range' 12959 537).all (C15.nodeOK G15) = true :=
  all_comb q15_27 p15_28 (by norm_num) (by norm_num)

theorem q15_29 : (List.range' 12959 539).all (C15.nodeOK G15) = true :=
  all_comb q15_28 p15_29 (by norm_num) (by norm_num)

theorem q15_30 : (List.range' 12959 550).all (C15.nodeOK G15) = true :=
  all_comb q15_29 p15_30 (by norm_num) (by norm_num)

theorem q15_31 : (List.range' 12959 565).all (C15.nodeOK G15) = true :=
  all_comb q15_30 p15_31 (by norm_num) (by norm_num)

theorem q15_32 : (List.range' 12959 576).all (C15.nodeOK G15) = true :=
  all_comb q15_31 p15_32 (by norm_num) (by norm_num)

theorem q15_33 : (List.range' 12959 607).all (C15.nodeOK G15) = true :=
  all_comb q15_32 p15_33 (by norm_num) (by norm_num)

theorem q15_34 : (List.range' 12959 628).all (C15.nodeOK G15) = true :=
  all_comb q15_33 p15_34 (by norm_num) (by norm_num)

theorem q15_35 : (List.range' 12959 647).all (C15.nodeOK G15) = true :=
  all_comb q15_34 p15_35 (by norm_num) (by norm_num)

theorem q15_36 : (List.range' 12959 659).all (C15.nodeOK G15) = true :=
  all_comb q15_35 p15_36 (by norm_num) (by norm_num)

theorem q15_37 : (List.range' 12959 677).all (C15.nodeOK G15) = true :=
  all_comb q15_36 p15_37 (by norm_num) (by norm_num)

theorem q15_38 : (List.range' 12959 684).all (C15.nodeOK G15) = true :=
  all_comb q15_37 p15_38 (by norm_num) (by norm_num)

theorem q15_39 : (List.range' 12959 686).all (C15.nodeOK G15) = true :=
  all_comb q15_38 p15_39 (by norm_num) (by norm_num)

theorem q15_40 : (List.range' 12959 706).all (C15.nodeOK G15) = true :=
  all_comb q15_39 p15_40 (by norm_num) (by norm_num)

theorem q15_41 : (List.range' 12959 717).all (C15.nodeOK G15) = true :=
  all_comb q15_40 p15_41 (by norm_num) (by norm_num)

theorem q15_42 : (List.range' 12959 736).all (C15.nodeOK G15) = true :=
  all_comb q15_41 p15_42 (by norm_num) (by norm_num)

theorem q15_43 : (List.range' 12959 754).all (C15.nodeOK G15) = true :=
  all_comb q15_42 p15_43 (by norm_num) (by norm_num)

theorem q15_44 : (List.range' 12959 765).all (C15.nodeOK G15) = true :=
  all_comb q15_43 p15_44 (by norm_num) (by norm_num)

theorem q15_45 : (List.range' 12959 783).all (C15.nodeOK G15) = true :=
  all_comb q15_44 p15_45 (by norm_num) (by norm_num)

theorem q15_46 : (List.range' 12959 803).all (C15.nodeOK G15) = true :=
  all_comb q15_45 p15_46 (by norm_num) (by norm_num)

theorem q15_47 : (List.range' 12959 818).all (C15.nodeOK G15) = true :=
  all_comb q15_46 p15_47 (by norm_num) (by norm_num)

theorem q15_48 : (List.range' 12959 834).all (C15.nodeOK G15) = true :=
  all_comb q15_47 p15_48 (by norm_num) (by norm_num)

theorem ok15 : (List.range' 12959 834).all (C15.nodeOK G15) = true :=
  q15_48

end NormalNumbers.SqrtTwoRoutes.RunBudget15
