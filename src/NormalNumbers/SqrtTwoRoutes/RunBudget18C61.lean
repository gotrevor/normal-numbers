/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 7248..9770. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p61_0 : (List.range' 7248 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_1 : (List.range' 7298 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_2 : (List.range' 7339 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_3 : (List.range' 7377 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_4 : (List.range' 7440 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_5 : (List.range' 7494 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_6 : (List.range' 7553 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_7 : (List.range' 7615 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_8 : (List.range' 7665 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_9 : (List.range' 7720 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_10 : (List.range' 7775 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_11 : (List.range' 7843 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_12 : (List.range' 7879 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_13 : (List.range' 7946 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_14 : (List.range' 7995 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_15 : (List.range' 8023 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_16 : (List.range' 8078 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_17 : (List.range' 8122 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_18 : (List.range' 8164 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_19 : (List.range' 8234 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_20 : (List.range' 8282 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_21 : (List.range' 8337 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_22 : (List.range' 8399 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_23 : (List.range' 8455 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_24 : (List.range' 8511 85).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_25 : (List.range' 8596 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_26 : (List.range' 8642 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_27 : (List.range' 8693 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_28 : (List.range' 8723 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_29 : (List.range' 8773 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_30 : (List.range' 8824 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_31 : (List.range' 8876 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_32 : (List.range' 8941 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_33 : (List.range' 9013 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_34 : (List.range' 9077 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_35 : (List.range' 9116 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_36 : (List.range' 9170 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_37 : (List.range' 9216 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_38 : (List.range' 9266 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_39 : (List.range' 9317 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_40 : (List.range' 9369 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_41 : (List.range' 9407 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_42 : (List.range' 9463 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_43 : (List.range' 9502 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_44 : (List.range' 9551 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_45 : (List.range' 9608 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_46 : (List.range' 9670 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_47 : (List.range' 9715 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p61_48 : (List.range' 9770 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q61_0 : (List.range' 7248 50).all (C18.nodeOK G18) = true :=
  p61_0

theorem q61_1 : (List.range' 7248 91).all (C18.nodeOK G18) = true :=
  all_comb q61_0 p61_1 (by norm_num) (by norm_num)

theorem q61_2 : (List.range' 7248 129).all (C18.nodeOK G18) = true :=
  all_comb q61_1 p61_2 (by norm_num) (by norm_num)

theorem q61_3 : (List.range' 7248 192).all (C18.nodeOK G18) = true :=
  all_comb q61_2 p61_3 (by norm_num) (by norm_num)

theorem q61_4 : (List.range' 7248 246).all (C18.nodeOK G18) = true :=
  all_comb q61_3 p61_4 (by norm_num) (by norm_num)

theorem q61_5 : (List.range' 7248 305).all (C18.nodeOK G18) = true :=
  all_comb q61_4 p61_5 (by norm_num) (by norm_num)

theorem q61_6 : (List.range' 7248 367).all (C18.nodeOK G18) = true :=
  all_comb q61_5 p61_6 (by norm_num) (by norm_num)

theorem q61_7 : (List.range' 7248 417).all (C18.nodeOK G18) = true :=
  all_comb q61_6 p61_7 (by norm_num) (by norm_num)

theorem q61_8 : (List.range' 7248 472).all (C18.nodeOK G18) = true :=
  all_comb q61_7 p61_8 (by norm_num) (by norm_num)

theorem q61_9 : (List.range' 7248 527).all (C18.nodeOK G18) = true :=
  all_comb q61_8 p61_9 (by norm_num) (by norm_num)

theorem q61_10 : (List.range' 7248 595).all (C18.nodeOK G18) = true :=
  all_comb q61_9 p61_10 (by norm_num) (by norm_num)

theorem q61_11 : (List.range' 7248 631).all (C18.nodeOK G18) = true :=
  all_comb q61_10 p61_11 (by norm_num) (by norm_num)

theorem q61_12 : (List.range' 7248 698).all (C18.nodeOK G18) = true :=
  all_comb q61_11 p61_12 (by norm_num) (by norm_num)

theorem q61_13 : (List.range' 7248 747).all (C18.nodeOK G18) = true :=
  all_comb q61_12 p61_13 (by norm_num) (by norm_num)

theorem q61_14 : (List.range' 7248 775).all (C18.nodeOK G18) = true :=
  all_comb q61_13 p61_14 (by norm_num) (by norm_num)

theorem q61_15 : (List.range' 7248 830).all (C18.nodeOK G18) = true :=
  all_comb q61_14 p61_15 (by norm_num) (by norm_num)

theorem q61_16 : (List.range' 7248 874).all (C18.nodeOK G18) = true :=
  all_comb q61_15 p61_16 (by norm_num) (by norm_num)

theorem q61_17 : (List.range' 7248 916).all (C18.nodeOK G18) = true :=
  all_comb q61_16 p61_17 (by norm_num) (by norm_num)

theorem q61_18 : (List.range' 7248 986).all (C18.nodeOK G18) = true :=
  all_comb q61_17 p61_18 (by norm_num) (by norm_num)

theorem q61_19 : (List.range' 7248 1034).all (C18.nodeOK G18) = true :=
  all_comb q61_18 p61_19 (by norm_num) (by norm_num)

theorem q61_20 : (List.range' 7248 1089).all (C18.nodeOK G18) = true :=
  all_comb q61_19 p61_20 (by norm_num) (by norm_num)

theorem q61_21 : (List.range' 7248 1151).all (C18.nodeOK G18) = true :=
  all_comb q61_20 p61_21 (by norm_num) (by norm_num)

theorem q61_22 : (List.range' 7248 1207).all (C18.nodeOK G18) = true :=
  all_comb q61_21 p61_22 (by norm_num) (by norm_num)

theorem q61_23 : (List.range' 7248 1263).all (C18.nodeOK G18) = true :=
  all_comb q61_22 p61_23 (by norm_num) (by norm_num)

theorem q61_24 : (List.range' 7248 1348).all (C18.nodeOK G18) = true :=
  all_comb q61_23 p61_24 (by norm_num) (by norm_num)

theorem q61_25 : (List.range' 7248 1394).all (C18.nodeOK G18) = true :=
  all_comb q61_24 p61_25 (by norm_num) (by norm_num)

theorem q61_26 : (List.range' 7248 1445).all (C18.nodeOK G18) = true :=
  all_comb q61_25 p61_26 (by norm_num) (by norm_num)

theorem q61_27 : (List.range' 7248 1475).all (C18.nodeOK G18) = true :=
  all_comb q61_26 p61_27 (by norm_num) (by norm_num)

theorem q61_28 : (List.range' 7248 1525).all (C18.nodeOK G18) = true :=
  all_comb q61_27 p61_28 (by norm_num) (by norm_num)

theorem q61_29 : (List.range' 7248 1576).all (C18.nodeOK G18) = true :=
  all_comb q61_28 p61_29 (by norm_num) (by norm_num)

theorem q61_30 : (List.range' 7248 1628).all (C18.nodeOK G18) = true :=
  all_comb q61_29 p61_30 (by norm_num) (by norm_num)

theorem q61_31 : (List.range' 7248 1693).all (C18.nodeOK G18) = true :=
  all_comb q61_30 p61_31 (by norm_num) (by norm_num)

theorem q61_32 : (List.range' 7248 1765).all (C18.nodeOK G18) = true :=
  all_comb q61_31 p61_32 (by norm_num) (by norm_num)

theorem q61_33 : (List.range' 7248 1829).all (C18.nodeOK G18) = true :=
  all_comb q61_32 p61_33 (by norm_num) (by norm_num)

theorem q61_34 : (List.range' 7248 1868).all (C18.nodeOK G18) = true :=
  all_comb q61_33 p61_34 (by norm_num) (by norm_num)

theorem q61_35 : (List.range' 7248 1922).all (C18.nodeOK G18) = true :=
  all_comb q61_34 p61_35 (by norm_num) (by norm_num)

theorem q61_36 : (List.range' 7248 1968).all (C18.nodeOK G18) = true :=
  all_comb q61_35 p61_36 (by norm_num) (by norm_num)

theorem q61_37 : (List.range' 7248 2018).all (C18.nodeOK G18) = true :=
  all_comb q61_36 p61_37 (by norm_num) (by norm_num)

theorem q61_38 : (List.range' 7248 2069).all (C18.nodeOK G18) = true :=
  all_comb q61_37 p61_38 (by norm_num) (by norm_num)

theorem q61_39 : (List.range' 7248 2121).all (C18.nodeOK G18) = true :=
  all_comb q61_38 p61_39 (by norm_num) (by norm_num)

theorem q61_40 : (List.range' 7248 2159).all (C18.nodeOK G18) = true :=
  all_comb q61_39 p61_40 (by norm_num) (by norm_num)

theorem q61_41 : (List.range' 7248 2215).all (C18.nodeOK G18) = true :=
  all_comb q61_40 p61_41 (by norm_num) (by norm_num)

theorem q61_42 : (List.range' 7248 2254).all (C18.nodeOK G18) = true :=
  all_comb q61_41 p61_42 (by norm_num) (by norm_num)

theorem q61_43 : (List.range' 7248 2303).all (C18.nodeOK G18) = true :=
  all_comb q61_42 p61_43 (by norm_num) (by norm_num)

theorem q61_44 : (List.range' 7248 2360).all (C18.nodeOK G18) = true :=
  all_comb q61_43 p61_44 (by norm_num) (by norm_num)

theorem q61_45 : (List.range' 7248 2422).all (C18.nodeOK G18) = true :=
  all_comb q61_44 p61_45 (by norm_num) (by norm_num)

theorem q61_46 : (List.range' 7248 2467).all (C18.nodeOK G18) = true :=
  all_comb q61_45 p61_46 (by norm_num) (by norm_num)

theorem q61_47 : (List.range' 7248 2522).all (C18.nodeOK G18) = true :=
  all_comb q61_46 p61_47 (by norm_num) (by norm_num)

theorem q61_48 : (List.range' 7248 2523).all (C18.nodeOK G18) = true :=
  all_comb q61_47 p61_48 (by norm_num) (by norm_num)

theorem ok61 : (List.range' 7248 2523).all (C18.nodeOK G18) = true :=
  q61_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
