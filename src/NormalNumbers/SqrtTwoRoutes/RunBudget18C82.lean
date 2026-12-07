/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 55482..57867. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p82_0 : (List.range' 55482 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_1 : (List.range' 55535 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_2 : (List.range' 55601 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_3 : (List.range' 55640 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_4 : (List.range' 55686 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_5 : (List.range' 55737 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_6 : (List.range' 55799 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_7 : (List.range' 55843 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_8 : (List.range' 55887 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_9 : (List.range' 55920 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_10 : (List.range' 55973 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_11 : (List.range' 55996 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_12 : (List.range' 56038 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_13 : (List.range' 56082 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_14 : (List.range' 56117 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_15 : (List.range' 56153 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_16 : (List.range' 56209 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_17 : (List.range' 56250 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_18 : (List.range' 56292 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_19 : (List.range' 56339 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_20 : (List.range' 56372 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_21 : (List.range' 56446 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_22 : (List.range' 56495 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_23 : (List.range' 56536 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_24 : (List.range' 56569 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_25 : (List.range' 56625 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_26 : (List.range' 56687 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_27 : (List.range' 56725 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_28 : (List.range' 56757 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_29 : (List.range' 56798 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_30 : (List.range' 56838 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_31 : (List.range' 56895 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_32 : (List.range' 56953 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_33 : (List.range' 57017 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_34 : (List.range' 57058 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_35 : (List.range' 57105 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_36 : (List.range' 57175 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_37 : (List.range' 57231 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_38 : (List.range' 57285 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_39 : (List.range' 57354 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_40 : (List.range' 57423 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_41 : (List.range' 57480 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_42 : (List.range' 57537 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_43 : (List.range' 57574 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_44 : (List.range' 57646 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_45 : (List.range' 57703 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_46 : (List.range' 57767 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_47 : (List.range' 57800 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p82_48 : (List.range' 57862 6).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q82_0 : (List.range' 55482 53).all (C18.nodeOK G18) = true :=
  p82_0

theorem q82_1 : (List.range' 55482 119).all (C18.nodeOK G18) = true :=
  all_comb q82_0 p82_1 (by norm_num) (by norm_num)

theorem q82_2 : (List.range' 55482 158).all (C18.nodeOK G18) = true :=
  all_comb q82_1 p82_2 (by norm_num) (by norm_num)

theorem q82_3 : (List.range' 55482 204).all (C18.nodeOK G18) = true :=
  all_comb q82_2 p82_3 (by norm_num) (by norm_num)

theorem q82_4 : (List.range' 55482 255).all (C18.nodeOK G18) = true :=
  all_comb q82_3 p82_4 (by norm_num) (by norm_num)

theorem q82_5 : (List.range' 55482 317).all (C18.nodeOK G18) = true :=
  all_comb q82_4 p82_5 (by norm_num) (by norm_num)

theorem q82_6 : (List.range' 55482 361).all (C18.nodeOK G18) = true :=
  all_comb q82_5 p82_6 (by norm_num) (by norm_num)

theorem q82_7 : (List.range' 55482 405).all (C18.nodeOK G18) = true :=
  all_comb q82_6 p82_7 (by norm_num) (by norm_num)

theorem q82_8 : (List.range' 55482 438).all (C18.nodeOK G18) = true :=
  all_comb q82_7 p82_8 (by norm_num) (by norm_num)

theorem q82_9 : (List.range' 55482 491).all (C18.nodeOK G18) = true :=
  all_comb q82_8 p82_9 (by norm_num) (by norm_num)

theorem q82_10 : (List.range' 55482 514).all (C18.nodeOK G18) = true :=
  all_comb q82_9 p82_10 (by norm_num) (by norm_num)

theorem q82_11 : (List.range' 55482 556).all (C18.nodeOK G18) = true :=
  all_comb q82_10 p82_11 (by norm_num) (by norm_num)

theorem q82_12 : (List.range' 55482 600).all (C18.nodeOK G18) = true :=
  all_comb q82_11 p82_12 (by norm_num) (by norm_num)

theorem q82_13 : (List.range' 55482 635).all (C18.nodeOK G18) = true :=
  all_comb q82_12 p82_13 (by norm_num) (by norm_num)

theorem q82_14 : (List.range' 55482 671).all (C18.nodeOK G18) = true :=
  all_comb q82_13 p82_14 (by norm_num) (by norm_num)

theorem q82_15 : (List.range' 55482 727).all (C18.nodeOK G18) = true :=
  all_comb q82_14 p82_15 (by norm_num) (by norm_num)

theorem q82_16 : (List.range' 55482 768).all (C18.nodeOK G18) = true :=
  all_comb q82_15 p82_16 (by norm_num) (by norm_num)

theorem q82_17 : (List.range' 55482 810).all (C18.nodeOK G18) = true :=
  all_comb q82_16 p82_17 (by norm_num) (by norm_num)

theorem q82_18 : (List.range' 55482 857).all (C18.nodeOK G18) = true :=
  all_comb q82_17 p82_18 (by norm_num) (by norm_num)

theorem q82_19 : (List.range' 55482 890).all (C18.nodeOK G18) = true :=
  all_comb q82_18 p82_19 (by norm_num) (by norm_num)

theorem q82_20 : (List.range' 55482 964).all (C18.nodeOK G18) = true :=
  all_comb q82_19 p82_20 (by norm_num) (by norm_num)

theorem q82_21 : (List.range' 55482 1013).all (C18.nodeOK G18) = true :=
  all_comb q82_20 p82_21 (by norm_num) (by norm_num)

theorem q82_22 : (List.range' 55482 1054).all (C18.nodeOK G18) = true :=
  all_comb q82_21 p82_22 (by norm_num) (by norm_num)

theorem q82_23 : (List.range' 55482 1087).all (C18.nodeOK G18) = true :=
  all_comb q82_22 p82_23 (by norm_num) (by norm_num)

theorem q82_24 : (List.range' 55482 1143).all (C18.nodeOK G18) = true :=
  all_comb q82_23 p82_24 (by norm_num) (by norm_num)

theorem q82_25 : (List.range' 55482 1205).all (C18.nodeOK G18) = true :=
  all_comb q82_24 p82_25 (by norm_num) (by norm_num)

theorem q82_26 : (List.range' 55482 1243).all (C18.nodeOK G18) = true :=
  all_comb q82_25 p82_26 (by norm_num) (by norm_num)

theorem q82_27 : (List.range' 55482 1275).all (C18.nodeOK G18) = true :=
  all_comb q82_26 p82_27 (by norm_num) (by norm_num)

theorem q82_28 : (List.range' 55482 1316).all (C18.nodeOK G18) = true :=
  all_comb q82_27 p82_28 (by norm_num) (by norm_num)

theorem q82_29 : (List.range' 55482 1356).all (C18.nodeOK G18) = true :=
  all_comb q82_28 p82_29 (by norm_num) (by norm_num)

theorem q82_30 : (List.range' 55482 1413).all (C18.nodeOK G18) = true :=
  all_comb q82_29 p82_30 (by norm_num) (by norm_num)

theorem q82_31 : (List.range' 55482 1471).all (C18.nodeOK G18) = true :=
  all_comb q82_30 p82_31 (by norm_num) (by norm_num)

theorem q82_32 : (List.range' 55482 1535).all (C18.nodeOK G18) = true :=
  all_comb q82_31 p82_32 (by norm_num) (by norm_num)

theorem q82_33 : (List.range' 55482 1576).all (C18.nodeOK G18) = true :=
  all_comb q82_32 p82_33 (by norm_num) (by norm_num)

theorem q82_34 : (List.range' 55482 1623).all (C18.nodeOK G18) = true :=
  all_comb q82_33 p82_34 (by norm_num) (by norm_num)

theorem q82_35 : (List.range' 55482 1693).all (C18.nodeOK G18) = true :=
  all_comb q82_34 p82_35 (by norm_num) (by norm_num)

theorem q82_36 : (List.range' 55482 1749).all (C18.nodeOK G18) = true :=
  all_comb q82_35 p82_36 (by norm_num) (by norm_num)

theorem q82_37 : (List.range' 55482 1803).all (C18.nodeOK G18) = true :=
  all_comb q82_36 p82_37 (by norm_num) (by norm_num)

theorem q82_38 : (List.range' 55482 1872).all (C18.nodeOK G18) = true :=
  all_comb q82_37 p82_38 (by norm_num) (by norm_num)

theorem q82_39 : (List.range' 55482 1941).all (C18.nodeOK G18) = true :=
  all_comb q82_38 p82_39 (by norm_num) (by norm_num)

theorem q82_40 : (List.range' 55482 1998).all (C18.nodeOK G18) = true :=
  all_comb q82_39 p82_40 (by norm_num) (by norm_num)

theorem q82_41 : (List.range' 55482 2055).all (C18.nodeOK G18) = true :=
  all_comb q82_40 p82_41 (by norm_num) (by norm_num)

theorem q82_42 : (List.range' 55482 2092).all (C18.nodeOK G18) = true :=
  all_comb q82_41 p82_42 (by norm_num) (by norm_num)

theorem q82_43 : (List.range' 55482 2164).all (C18.nodeOK G18) = true :=
  all_comb q82_42 p82_43 (by norm_num) (by norm_num)

theorem q82_44 : (List.range' 55482 2221).all (C18.nodeOK G18) = true :=
  all_comb q82_43 p82_44 (by norm_num) (by norm_num)

theorem q82_45 : (List.range' 55482 2285).all (C18.nodeOK G18) = true :=
  all_comb q82_44 p82_45 (by norm_num) (by norm_num)

theorem q82_46 : (List.range' 55482 2318).all (C18.nodeOK G18) = true :=
  all_comb q82_45 p82_46 (by norm_num) (by norm_num)

theorem q82_47 : (List.range' 55482 2380).all (C18.nodeOK G18) = true :=
  all_comb q82_46 p82_47 (by norm_num) (by norm_num)

theorem q82_48 : (List.range' 55482 2386).all (C18.nodeOK G18) = true :=
  all_comb q82_47 p82_48 (by norm_num) (by norm_num)

theorem ok82 : (List.range' 55482 2386).all (C18.nodeOK G18) = true :=
  q82_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
