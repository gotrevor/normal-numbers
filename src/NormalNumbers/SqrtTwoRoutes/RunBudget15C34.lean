/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 32635..33782. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p34_0 : (List.range' 32635 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_1 : (List.range' 32660 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_2 : (List.range' 32682 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_3 : (List.range' 32701 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_4 : (List.range' 32714 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_5 : (List.range' 32743 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_6 : (List.range' 32763 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_7 : (List.range' 32782 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_8 : (List.range' 32809 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_9 : (List.range' 32838 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_10 : (List.range' 32861 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_11 : (List.range' 32890 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_12 : (List.range' 32906 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_13 : (List.range' 32928 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_14 : (List.range' 32945 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_15 : (List.range' 32962 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_16 : (List.range' 32986 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_17 : (List.range' 33010 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_18 : (List.range' 33035 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_19 : (List.range' 33056 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_20 : (List.range' 33067 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_21 : (List.range' 33081 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_22 : (List.range' 33096 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_23 : (List.range' 33115 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_24 : (List.range' 33125 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_25 : (List.range' 33142 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_26 : (List.range' 33155 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_27 : (List.range' 33158 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_28 : (List.range' 33187 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_29 : (List.range' 33224 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_30 : (List.range' 33241 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_31 : (List.range' 33272 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_32 : (List.range' 33286 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_33 : (List.range' 33311 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_34 : (List.range' 33333 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_35 : (List.range' 33363 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_36 : (List.range' 33375 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_37 : (List.range' 33397 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_38 : (List.range' 33409 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_39 : (List.range' 33441 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_40 : (List.range' 33467 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_41 : (List.range' 33498 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_42 : (List.range' 33523 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_43 : (List.range' 33556 36).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_44 : (List.range' 33592 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_45 : (List.range' 33620 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_46 : (List.range' 33636 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_47 : (List.range' 33662 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_48 : (List.range' 33695 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_49 : (List.range' 33698 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_50 : (List.range' 33721 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_51 : (List.range' 33751 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_52 : (List.range' 33776 7).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q34_0 : (List.range' 32635 25).all (C15.nodeOK G15) = true :=
  p34_0

theorem q34_1 : (List.range' 32635 47).all (C15.nodeOK G15) = true :=
  all_comb q34_0 p34_1 (by norm_num) (by norm_num)

theorem q34_2 : (List.range' 32635 66).all (C15.nodeOK G15) = true :=
  all_comb q34_1 p34_2 (by norm_num) (by norm_num)

theorem q34_3 : (List.range' 32635 79).all (C15.nodeOK G15) = true :=
  all_comb q34_2 p34_3 (by norm_num) (by norm_num)

theorem q34_4 : (List.range' 32635 108).all (C15.nodeOK G15) = true :=
  all_comb q34_3 p34_4 (by norm_num) (by norm_num)

theorem q34_5 : (List.range' 32635 128).all (C15.nodeOK G15) = true :=
  all_comb q34_4 p34_5 (by norm_num) (by norm_num)

theorem q34_6 : (List.range' 32635 147).all (C15.nodeOK G15) = true :=
  all_comb q34_5 p34_6 (by norm_num) (by norm_num)

theorem q34_7 : (List.range' 32635 174).all (C15.nodeOK G15) = true :=
  all_comb q34_6 p34_7 (by norm_num) (by norm_num)

theorem q34_8 : (List.range' 32635 203).all (C15.nodeOK G15) = true :=
  all_comb q34_7 p34_8 (by norm_num) (by norm_num)

theorem q34_9 : (List.range' 32635 226).all (C15.nodeOK G15) = true :=
  all_comb q34_8 p34_9 (by norm_num) (by norm_num)

theorem q34_10 : (List.range' 32635 255).all (C15.nodeOK G15) = true :=
  all_comb q34_9 p34_10 (by norm_num) (by norm_num)

theorem q34_11 : (List.range' 32635 271).all (C15.nodeOK G15) = true :=
  all_comb q34_10 p34_11 (by norm_num) (by norm_num)

theorem q34_12 : (List.range' 32635 293).all (C15.nodeOK G15) = true :=
  all_comb q34_11 p34_12 (by norm_num) (by norm_num)

theorem q34_13 : (List.range' 32635 310).all (C15.nodeOK G15) = true :=
  all_comb q34_12 p34_13 (by norm_num) (by norm_num)

theorem q34_14 : (List.range' 32635 327).all (C15.nodeOK G15) = true :=
  all_comb q34_13 p34_14 (by norm_num) (by norm_num)

theorem q34_15 : (List.range' 32635 351).all (C15.nodeOK G15) = true :=
  all_comb q34_14 p34_15 (by norm_num) (by norm_num)

theorem q34_16 : (List.range' 32635 375).all (C15.nodeOK G15) = true :=
  all_comb q34_15 p34_16 (by norm_num) (by norm_num)

theorem q34_17 : (List.range' 32635 400).all (C15.nodeOK G15) = true :=
  all_comb q34_16 p34_17 (by norm_num) (by norm_num)

theorem q34_18 : (List.range' 32635 421).all (C15.nodeOK G15) = true :=
  all_comb q34_17 p34_18 (by norm_num) (by norm_num)

theorem q34_19 : (List.range' 32635 432).all (C15.nodeOK G15) = true :=
  all_comb q34_18 p34_19 (by norm_num) (by norm_num)

theorem q34_20 : (List.range' 32635 446).all (C15.nodeOK G15) = true :=
  all_comb q34_19 p34_20 (by norm_num) (by norm_num)

theorem q34_21 : (List.range' 32635 461).all (C15.nodeOK G15) = true :=
  all_comb q34_20 p34_21 (by norm_num) (by norm_num)

theorem q34_22 : (List.range' 32635 480).all (C15.nodeOK G15) = true :=
  all_comb q34_21 p34_22 (by norm_num) (by norm_num)

theorem q34_23 : (List.range' 32635 490).all (C15.nodeOK G15) = true :=
  all_comb q34_22 p34_23 (by norm_num) (by norm_num)

theorem q34_24 : (List.range' 32635 507).all (C15.nodeOK G15) = true :=
  all_comb q34_23 p34_24 (by norm_num) (by norm_num)

theorem q34_25 : (List.range' 32635 520).all (C15.nodeOK G15) = true :=
  all_comb q34_24 p34_25 (by norm_num) (by norm_num)

theorem q34_26 : (List.range' 32635 523).all (C15.nodeOK G15) = true :=
  all_comb q34_25 p34_26 (by norm_num) (by norm_num)

theorem q34_27 : (List.range' 32635 552).all (C15.nodeOK G15) = true :=
  all_comb q34_26 p34_27 (by norm_num) (by norm_num)

theorem q34_28 : (List.range' 32635 589).all (C15.nodeOK G15) = true :=
  all_comb q34_27 p34_28 (by norm_num) (by norm_num)

theorem q34_29 : (List.range' 32635 606).all (C15.nodeOK G15) = true :=
  all_comb q34_28 p34_29 (by norm_num) (by norm_num)

theorem q34_30 : (List.range' 32635 637).all (C15.nodeOK G15) = true :=
  all_comb q34_29 p34_30 (by norm_num) (by norm_num)

theorem q34_31 : (List.range' 32635 651).all (C15.nodeOK G15) = true :=
  all_comb q34_30 p34_31 (by norm_num) (by norm_num)

theorem q34_32 : (List.range' 32635 676).all (C15.nodeOK G15) = true :=
  all_comb q34_31 p34_32 (by norm_num) (by norm_num)

theorem q34_33 : (List.range' 32635 698).all (C15.nodeOK G15) = true :=
  all_comb q34_32 p34_33 (by norm_num) (by norm_num)

theorem q34_34 : (List.range' 32635 728).all (C15.nodeOK G15) = true :=
  all_comb q34_33 p34_34 (by norm_num) (by norm_num)

theorem q34_35 : (List.range' 32635 740).all (C15.nodeOK G15) = true :=
  all_comb q34_34 p34_35 (by norm_num) (by norm_num)

theorem q34_36 : (List.range' 32635 762).all (C15.nodeOK G15) = true :=
  all_comb q34_35 p34_36 (by norm_num) (by norm_num)

theorem q34_37 : (List.range' 32635 774).all (C15.nodeOK G15) = true :=
  all_comb q34_36 p34_37 (by norm_num) (by norm_num)

theorem q34_38 : (List.range' 32635 806).all (C15.nodeOK G15) = true :=
  all_comb q34_37 p34_38 (by norm_num) (by norm_num)

theorem q34_39 : (List.range' 32635 832).all (C15.nodeOK G15) = true :=
  all_comb q34_38 p34_39 (by norm_num) (by norm_num)

theorem q34_40 : (List.range' 32635 863).all (C15.nodeOK G15) = true :=
  all_comb q34_39 p34_40 (by norm_num) (by norm_num)

theorem q34_41 : (List.range' 32635 888).all (C15.nodeOK G15) = true :=
  all_comb q34_40 p34_41 (by norm_num) (by norm_num)

theorem q34_42 : (List.range' 32635 921).all (C15.nodeOK G15) = true :=
  all_comb q34_41 p34_42 (by norm_num) (by norm_num)

theorem q34_43 : (List.range' 32635 957).all (C15.nodeOK G15) = true :=
  all_comb q34_42 p34_43 (by norm_num) (by norm_num)

theorem q34_44 : (List.range' 32635 985).all (C15.nodeOK G15) = true :=
  all_comb q34_43 p34_44 (by norm_num) (by norm_num)

theorem q34_45 : (List.range' 32635 1001).all (C15.nodeOK G15) = true :=
  all_comb q34_44 p34_45 (by norm_num) (by norm_num)

theorem q34_46 : (List.range' 32635 1027).all (C15.nodeOK G15) = true :=
  all_comb q34_45 p34_46 (by norm_num) (by norm_num)

theorem q34_47 : (List.range' 32635 1060).all (C15.nodeOK G15) = true :=
  all_comb q34_46 p34_47 (by norm_num) (by norm_num)

theorem q34_48 : (List.range' 32635 1063).all (C15.nodeOK G15) = true :=
  all_comb q34_47 p34_48 (by norm_num) (by norm_num)

theorem q34_49 : (List.range' 32635 1086).all (C15.nodeOK G15) = true :=
  all_comb q34_48 p34_49 (by norm_num) (by norm_num)

theorem q34_50 : (List.range' 32635 1116).all (C15.nodeOK G15) = true :=
  all_comb q34_49 p34_50 (by norm_num) (by norm_num)

theorem q34_51 : (List.range' 32635 1141).all (C15.nodeOK G15) = true :=
  all_comb q34_50 p34_51 (by norm_num) (by norm_num)

theorem q34_52 : (List.range' 32635 1148).all (C15.nodeOK G15) = true :=
  all_comb q34_51 p34_52 (by norm_num) (by norm_num)

theorem ok34 : (List.range' 32635 1148).all (C15.nodeOK G15) = true :=
  q34_52

end NormalNumbers.SqrtTwoRoutes.RunBudget15
