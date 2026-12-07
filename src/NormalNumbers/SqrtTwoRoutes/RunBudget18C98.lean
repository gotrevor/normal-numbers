/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 91657..94088. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p98_0 : (List.range' 91657 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_1 : (List.range' 91724 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_2 : (List.range' 91785 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_3 : (List.range' 91826 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_4 : (List.range' 91888 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_5 : (List.range' 91948 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_6 : (List.range' 91987 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_7 : (List.range' 92035 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_8 : (List.range' 92084 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_9 : (List.range' 92148 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_10 : (List.range' 92193 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_11 : (List.range' 92234 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_12 : (List.range' 92291 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_13 : (List.range' 92350 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_14 : (List.range' 92416 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_15 : (List.range' 92474 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_16 : (List.range' 92544 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_17 : (List.range' 92582 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_18 : (List.range' 92643 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_19 : (List.range' 92684 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_20 : (List.range' 92722 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_21 : (List.range' 92766 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_22 : (List.range' 92810 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_23 : (List.range' 92864 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_24 : (List.range' 92883 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_25 : (List.range' 92925 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_26 : (List.range' 92988 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_27 : (List.range' 93028 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_28 : (List.range' 93072 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_29 : (List.range' 93119 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_30 : (List.range' 93171 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_31 : (List.range' 93217 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_32 : (List.range' 93258 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_33 : (List.range' 93298 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_34 : (List.range' 93352 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_35 : (List.range' 93401 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_36 : (List.range' 93456 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_37 : (List.range' 93488 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_38 : (List.range' 93556 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_39 : (List.range' 93602 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_40 : (List.range' 93639 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_41 : (List.range' 93683 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_42 : (List.range' 93748 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_43 : (List.range' 93803 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_44 : (List.range' 93850 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_45 : (List.range' 93902 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_46 : (List.range' 93959 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_47 : (List.range' 94005 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p98_48 : (List.range' 94059 30).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q98_0 : (List.range' 91657 67).all (C18.nodeOK G18) = true :=
  p98_0

theorem q98_1 : (List.range' 91657 128).all (C18.nodeOK G18) = true :=
  all_comb q98_0 p98_1 (by norm_num) (by norm_num)

theorem q98_2 : (List.range' 91657 169).all (C18.nodeOK G18) = true :=
  all_comb q98_1 p98_2 (by norm_num) (by norm_num)

theorem q98_3 : (List.range' 91657 231).all (C18.nodeOK G18) = true :=
  all_comb q98_2 p98_3 (by norm_num) (by norm_num)

theorem q98_4 : (List.range' 91657 291).all (C18.nodeOK G18) = true :=
  all_comb q98_3 p98_4 (by norm_num) (by norm_num)

theorem q98_5 : (List.range' 91657 330).all (C18.nodeOK G18) = true :=
  all_comb q98_4 p98_5 (by norm_num) (by norm_num)

theorem q98_6 : (List.range' 91657 378).all (C18.nodeOK G18) = true :=
  all_comb q98_5 p98_6 (by norm_num) (by norm_num)

theorem q98_7 : (List.range' 91657 427).all (C18.nodeOK G18) = true :=
  all_comb q98_6 p98_7 (by norm_num) (by norm_num)

theorem q98_8 : (List.range' 91657 491).all (C18.nodeOK G18) = true :=
  all_comb q98_7 p98_8 (by norm_num) (by norm_num)

theorem q98_9 : (List.range' 91657 536).all (C18.nodeOK G18) = true :=
  all_comb q98_8 p98_9 (by norm_num) (by norm_num)

theorem q98_10 : (List.range' 91657 577).all (C18.nodeOK G18) = true :=
  all_comb q98_9 p98_10 (by norm_num) (by norm_num)

theorem q98_11 : (List.range' 91657 634).all (C18.nodeOK G18) = true :=
  all_comb q98_10 p98_11 (by norm_num) (by norm_num)

theorem q98_12 : (List.range' 91657 693).all (C18.nodeOK G18) = true :=
  all_comb q98_11 p98_12 (by norm_num) (by norm_num)

theorem q98_13 : (List.range' 91657 759).all (C18.nodeOK G18) = true :=
  all_comb q98_12 p98_13 (by norm_num) (by norm_num)

theorem q98_14 : (List.range' 91657 817).all (C18.nodeOK G18) = true :=
  all_comb q98_13 p98_14 (by norm_num) (by norm_num)

theorem q98_15 : (List.range' 91657 887).all (C18.nodeOK G18) = true :=
  all_comb q98_14 p98_15 (by norm_num) (by norm_num)

theorem q98_16 : (List.range' 91657 925).all (C18.nodeOK G18) = true :=
  all_comb q98_15 p98_16 (by norm_num) (by norm_num)

theorem q98_17 : (List.range' 91657 986).all (C18.nodeOK G18) = true :=
  all_comb q98_16 p98_17 (by norm_num) (by norm_num)

theorem q98_18 : (List.range' 91657 1027).all (C18.nodeOK G18) = true :=
  all_comb q98_17 p98_18 (by norm_num) (by norm_num)

theorem q98_19 : (List.range' 91657 1065).all (C18.nodeOK G18) = true :=
  all_comb q98_18 p98_19 (by norm_num) (by norm_num)

theorem q98_20 : (List.range' 91657 1109).all (C18.nodeOK G18) = true :=
  all_comb q98_19 p98_20 (by norm_num) (by norm_num)

theorem q98_21 : (List.range' 91657 1153).all (C18.nodeOK G18) = true :=
  all_comb q98_20 p98_21 (by norm_num) (by norm_num)

theorem q98_22 : (List.range' 91657 1207).all (C18.nodeOK G18) = true :=
  all_comb q98_21 p98_22 (by norm_num) (by norm_num)

theorem q98_23 : (List.range' 91657 1226).all (C18.nodeOK G18) = true :=
  all_comb q98_22 p98_23 (by norm_num) (by norm_num)

theorem q98_24 : (List.range' 91657 1268).all (C18.nodeOK G18) = true :=
  all_comb q98_23 p98_24 (by norm_num) (by norm_num)

theorem q98_25 : (List.range' 91657 1331).all (C18.nodeOK G18) = true :=
  all_comb q98_24 p98_25 (by norm_num) (by norm_num)

theorem q98_26 : (List.range' 91657 1371).all (C18.nodeOK G18) = true :=
  all_comb q98_25 p98_26 (by norm_num) (by norm_num)

theorem q98_27 : (List.range' 91657 1415).all (C18.nodeOK G18) = true :=
  all_comb q98_26 p98_27 (by norm_num) (by norm_num)

theorem q98_28 : (List.range' 91657 1462).all (C18.nodeOK G18) = true :=
  all_comb q98_27 p98_28 (by norm_num) (by norm_num)

theorem q98_29 : (List.range' 91657 1514).all (C18.nodeOK G18) = true :=
  all_comb q98_28 p98_29 (by norm_num) (by norm_num)

theorem q98_30 : (List.range' 91657 1560).all (C18.nodeOK G18) = true :=
  all_comb q98_29 p98_30 (by norm_num) (by norm_num)

theorem q98_31 : (List.range' 91657 1601).all (C18.nodeOK G18) = true :=
  all_comb q98_30 p98_31 (by norm_num) (by norm_num)

theorem q98_32 : (List.range' 91657 1641).all (C18.nodeOK G18) = true :=
  all_comb q98_31 p98_32 (by norm_num) (by norm_num)

theorem q98_33 : (List.range' 91657 1695).all (C18.nodeOK G18) = true :=
  all_comb q98_32 p98_33 (by norm_num) (by norm_num)

theorem q98_34 : (List.range' 91657 1744).all (C18.nodeOK G18) = true :=
  all_comb q98_33 p98_34 (by norm_num) (by norm_num)

theorem q98_35 : (List.range' 91657 1799).all (C18.nodeOK G18) = true :=
  all_comb q98_34 p98_35 (by norm_num) (by norm_num)

theorem q98_36 : (List.range' 91657 1831).all (C18.nodeOK G18) = true :=
  all_comb q98_35 p98_36 (by norm_num) (by norm_num)

theorem q98_37 : (List.range' 91657 1899).all (C18.nodeOK G18) = true :=
  all_comb q98_36 p98_37 (by norm_num) (by norm_num)

theorem q98_38 : (List.range' 91657 1945).all (C18.nodeOK G18) = true :=
  all_comb q98_37 p98_38 (by norm_num) (by norm_num)

theorem q98_39 : (List.range' 91657 1982).all (C18.nodeOK G18) = true :=
  all_comb q98_38 p98_39 (by norm_num) (by norm_num)

theorem q98_40 : (List.range' 91657 2026).all (C18.nodeOK G18) = true :=
  all_comb q98_39 p98_40 (by norm_num) (by norm_num)

theorem q98_41 : (List.range' 91657 2091).all (C18.nodeOK G18) = true :=
  all_comb q98_40 p98_41 (by norm_num) (by norm_num)

theorem q98_42 : (List.range' 91657 2146).all (C18.nodeOK G18) = true :=
  all_comb q98_41 p98_42 (by norm_num) (by norm_num)

theorem q98_43 : (List.range' 91657 2193).all (C18.nodeOK G18) = true :=
  all_comb q98_42 p98_43 (by norm_num) (by norm_num)

theorem q98_44 : (List.range' 91657 2245).all (C18.nodeOK G18) = true :=
  all_comb q98_43 p98_44 (by norm_num) (by norm_num)

theorem q98_45 : (List.range' 91657 2302).all (C18.nodeOK G18) = true :=
  all_comb q98_44 p98_45 (by norm_num) (by norm_num)

theorem q98_46 : (List.range' 91657 2348).all (C18.nodeOK G18) = true :=
  all_comb q98_45 p98_46 (by norm_num) (by norm_num)

theorem q98_47 : (List.range' 91657 2402).all (C18.nodeOK G18) = true :=
  all_comb q98_46 p98_47 (by norm_num) (by norm_num)

theorem q98_48 : (List.range' 91657 2432).all (C18.nodeOK G18) = true :=
  all_comb q98_47 p98_48 (by norm_num) (by norm_num)

theorem ok98 : (List.range' 91657 2432).all (C18.nodeOK G18) = true :=
  q98_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
