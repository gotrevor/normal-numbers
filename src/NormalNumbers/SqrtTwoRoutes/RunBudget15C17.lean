/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 14877..16306. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p17_0 : (List.range' 14877 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_1 : (List.range' 14903 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_2 : (List.range' 14916 38).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_3 : (List.range' 14954 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_4 : (List.range' 14994 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_5 : (List.range' 15016 38).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_6 : (List.range' 15054 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_7 : (List.range' 15071 35).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_8 : (List.range' 15106 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_9 : (List.range' 15128 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_10 : (List.range' 15160 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_11 : (List.range' 15180 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_12 : (List.range' 15206 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_13 : (List.range' 15221 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_14 : (List.range' 15247 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_15 : (List.range' 15277 52).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_16 : (List.range' 15329 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_17 : (List.range' 15354 43).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_18 : (List.range' 15397 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_19 : (List.range' 15428 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_20 : (List.range' 15453 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_21 : (List.range' 15486 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_22 : (List.range' 15518 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_23 : (List.range' 15529 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_24 : (List.range' 15568 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_25 : (List.range' 15602 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_26 : (List.range' 15621 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_27 : (List.range' 15633 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_28 : (List.range' 15651 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_29 : (List.range' 15683 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_30 : (List.range' 15705 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_31 : (List.range' 15723 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_32 : (List.range' 15751 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_33 : (List.range' 15765 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_34 : (List.range' 15785 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_35 : (List.range' 15819 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_36 : (List.range' 15844 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_37 : (List.range' 15866 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_38 : (List.range' 15889 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_39 : (List.range' 15916 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_40 : (List.range' 15943 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_41 : (List.range' 15984 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_42 : (List.range' 16008 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_43 : (List.range' 16030 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_44 : (List.range' 16063 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_45 : (List.range' 16094 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_46 : (List.range' 16114 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_47 : (List.range' 16147 43).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_48 : (List.range' 16190 50).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_49 : (List.range' 16240 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_50 : (List.range' 16264 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_51 : (List.range' 16295 12).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q17_0 : (List.range' 14877 26).all (C15.nodeOK G15) = true :=
  p17_0

theorem q17_1 : (List.range' 14877 39).all (C15.nodeOK G15) = true :=
  all_comb q17_0 p17_1 (by norm_num) (by norm_num)

theorem q17_2 : (List.range' 14877 77).all (C15.nodeOK G15) = true :=
  all_comb q17_1 p17_2 (by norm_num) (by norm_num)

theorem q17_3 : (List.range' 14877 117).all (C15.nodeOK G15) = true :=
  all_comb q17_2 p17_3 (by norm_num) (by norm_num)

theorem q17_4 : (List.range' 14877 139).all (C15.nodeOK G15) = true :=
  all_comb q17_3 p17_4 (by norm_num) (by norm_num)

theorem q17_5 : (List.range' 14877 177).all (C15.nodeOK G15) = true :=
  all_comb q17_4 p17_5 (by norm_num) (by norm_num)

theorem q17_6 : (List.range' 14877 194).all (C15.nodeOK G15) = true :=
  all_comb q17_5 p17_6 (by norm_num) (by norm_num)

theorem q17_7 : (List.range' 14877 229).all (C15.nodeOK G15) = true :=
  all_comb q17_6 p17_7 (by norm_num) (by norm_num)

theorem q17_8 : (List.range' 14877 251).all (C15.nodeOK G15) = true :=
  all_comb q17_7 p17_8 (by norm_num) (by norm_num)

theorem q17_9 : (List.range' 14877 283).all (C15.nodeOK G15) = true :=
  all_comb q17_8 p17_9 (by norm_num) (by norm_num)

theorem q17_10 : (List.range' 14877 303).all (C15.nodeOK G15) = true :=
  all_comb q17_9 p17_10 (by norm_num) (by norm_num)

theorem q17_11 : (List.range' 14877 329).all (C15.nodeOK G15) = true :=
  all_comb q17_10 p17_11 (by norm_num) (by norm_num)

theorem q17_12 : (List.range' 14877 344).all (C15.nodeOK G15) = true :=
  all_comb q17_11 p17_12 (by norm_num) (by norm_num)

theorem q17_13 : (List.range' 14877 370).all (C15.nodeOK G15) = true :=
  all_comb q17_12 p17_13 (by norm_num) (by norm_num)

theorem q17_14 : (List.range' 14877 400).all (C15.nodeOK G15) = true :=
  all_comb q17_13 p17_14 (by norm_num) (by norm_num)

theorem q17_15 : (List.range' 14877 452).all (C15.nodeOK G15) = true :=
  all_comb q17_14 p17_15 (by norm_num) (by norm_num)

theorem q17_16 : (List.range' 14877 477).all (C15.nodeOK G15) = true :=
  all_comb q17_15 p17_16 (by norm_num) (by norm_num)

theorem q17_17 : (List.range' 14877 520).all (C15.nodeOK G15) = true :=
  all_comb q17_16 p17_17 (by norm_num) (by norm_num)

theorem q17_18 : (List.range' 14877 551).all (C15.nodeOK G15) = true :=
  all_comb q17_17 p17_18 (by norm_num) (by norm_num)

theorem q17_19 : (List.range' 14877 576).all (C15.nodeOK G15) = true :=
  all_comb q17_18 p17_19 (by norm_num) (by norm_num)

theorem q17_20 : (List.range' 14877 609).all (C15.nodeOK G15) = true :=
  all_comb q17_19 p17_20 (by norm_num) (by norm_num)

theorem q17_21 : (List.range' 14877 641).all (C15.nodeOK G15) = true :=
  all_comb q17_20 p17_21 (by norm_num) (by norm_num)

theorem q17_22 : (List.range' 14877 652).all (C15.nodeOK G15) = true :=
  all_comb q17_21 p17_22 (by norm_num) (by norm_num)

theorem q17_23 : (List.range' 14877 691).all (C15.nodeOK G15) = true :=
  all_comb q17_22 p17_23 (by norm_num) (by norm_num)

theorem q17_24 : (List.range' 14877 725).all (C15.nodeOK G15) = true :=
  all_comb q17_23 p17_24 (by norm_num) (by norm_num)

theorem q17_25 : (List.range' 14877 744).all (C15.nodeOK G15) = true :=
  all_comb q17_24 p17_25 (by norm_num) (by norm_num)

theorem q17_26 : (List.range' 14877 756).all (C15.nodeOK G15) = true :=
  all_comb q17_25 p17_26 (by norm_num) (by norm_num)

theorem q17_27 : (List.range' 14877 774).all (C15.nodeOK G15) = true :=
  all_comb q17_26 p17_27 (by norm_num) (by norm_num)

theorem q17_28 : (List.range' 14877 806).all (C15.nodeOK G15) = true :=
  all_comb q17_27 p17_28 (by norm_num) (by norm_num)

theorem q17_29 : (List.range' 14877 828).all (C15.nodeOK G15) = true :=
  all_comb q17_28 p17_29 (by norm_num) (by norm_num)

theorem q17_30 : (List.range' 14877 846).all (C15.nodeOK G15) = true :=
  all_comb q17_29 p17_30 (by norm_num) (by norm_num)

theorem q17_31 : (List.range' 14877 874).all (C15.nodeOK G15) = true :=
  all_comb q17_30 p17_31 (by norm_num) (by norm_num)

theorem q17_32 : (List.range' 14877 888).all (C15.nodeOK G15) = true :=
  all_comb q17_31 p17_32 (by norm_num) (by norm_num)

theorem q17_33 : (List.range' 14877 908).all (C15.nodeOK G15) = true :=
  all_comb q17_32 p17_33 (by norm_num) (by norm_num)

theorem q17_34 : (List.range' 14877 942).all (C15.nodeOK G15) = true :=
  all_comb q17_33 p17_34 (by norm_num) (by norm_num)

theorem q17_35 : (List.range' 14877 967).all (C15.nodeOK G15) = true :=
  all_comb q17_34 p17_35 (by norm_num) (by norm_num)

theorem q17_36 : (List.range' 14877 989).all (C15.nodeOK G15) = true :=
  all_comb q17_35 p17_36 (by norm_num) (by norm_num)

theorem q17_37 : (List.range' 14877 1012).all (C15.nodeOK G15) = true :=
  all_comb q17_36 p17_37 (by norm_num) (by norm_num)

theorem q17_38 : (List.range' 14877 1039).all (C15.nodeOK G15) = true :=
  all_comb q17_37 p17_38 (by norm_num) (by norm_num)

theorem q17_39 : (List.range' 14877 1066).all (C15.nodeOK G15) = true :=
  all_comb q17_38 p17_39 (by norm_num) (by norm_num)

theorem q17_40 : (List.range' 14877 1107).all (C15.nodeOK G15) = true :=
  all_comb q17_39 p17_40 (by norm_num) (by norm_num)

theorem q17_41 : (List.range' 14877 1131).all (C15.nodeOK G15) = true :=
  all_comb q17_40 p17_41 (by norm_num) (by norm_num)

theorem q17_42 : (List.range' 14877 1153).all (C15.nodeOK G15) = true :=
  all_comb q17_41 p17_42 (by norm_num) (by norm_num)

theorem q17_43 : (List.range' 14877 1186).all (C15.nodeOK G15) = true :=
  all_comb q17_42 p17_43 (by norm_num) (by norm_num)

theorem q17_44 : (List.range' 14877 1217).all (C15.nodeOK G15) = true :=
  all_comb q17_43 p17_44 (by norm_num) (by norm_num)

theorem q17_45 : (List.range' 14877 1237).all (C15.nodeOK G15) = true :=
  all_comb q17_44 p17_45 (by norm_num) (by norm_num)

theorem q17_46 : (List.range' 14877 1270).all (C15.nodeOK G15) = true :=
  all_comb q17_45 p17_46 (by norm_num) (by norm_num)

theorem q17_47 : (List.range' 14877 1313).all (C15.nodeOK G15) = true :=
  all_comb q17_46 p17_47 (by norm_num) (by norm_num)

theorem q17_48 : (List.range' 14877 1363).all (C15.nodeOK G15) = true :=
  all_comb q17_47 p17_48 (by norm_num) (by norm_num)

theorem q17_49 : (List.range' 14877 1387).all (C15.nodeOK G15) = true :=
  all_comb q17_48 p17_49 (by norm_num) (by norm_num)

theorem q17_50 : (List.range' 14877 1418).all (C15.nodeOK G15) = true :=
  all_comb q17_49 p17_50 (by norm_num) (by norm_num)

theorem q17_51 : (List.range' 14877 1430).all (C15.nodeOK G15) = true :=
  all_comb q17_50 p17_51 (by norm_num) (by norm_num)

theorem ok17 : (List.range' 14877 1430).all (C15.nodeOK G15) = true :=
  q17_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
