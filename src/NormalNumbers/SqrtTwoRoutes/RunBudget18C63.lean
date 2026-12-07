/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 12079..14664. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p63_0 : (List.range' 12079 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_1 : (List.range' 12119 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_2 : (List.range' 12157 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_3 : (List.range' 12204 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_4 : (List.range' 12245 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_5 : (List.range' 12305 76).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_6 : (List.range' 12381 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_7 : (List.range' 12427 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_8 : (List.range' 12465 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_9 : (List.range' 12522 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_10 : (List.range' 12578 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_11 : (List.range' 12635 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_12 : (List.range' 12672 84).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_13 : (List.range' 12756 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_14 : (List.range' 12800 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_15 : (List.range' 12840 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_16 : (List.range' 12894 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_17 : (List.range' 12946 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_18 : (List.range' 13005 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_19 : (List.range' 13071 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_20 : (List.range' 13118 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_21 : (List.range' 13182 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_22 : (List.range' 13238 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_23 : (List.range' 13290 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_24 : (List.range' 13360 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_25 : (List.range' 13426 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_26 : (List.range' 13472 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_27 : (List.range' 13540 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_28 : (List.range' 13598 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_29 : (List.range' 13665 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_30 : (List.range' 13717 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_31 : (List.range' 13777 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_32 : (List.range' 13825 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_33 : (List.range' 13874 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_34 : (List.range' 13923 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_35 : (List.range' 13983 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_36 : (List.range' 14035 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_37 : (List.range' 14077 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_38 : (List.range' 14120 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_39 : (List.range' 14169 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_40 : (List.range' 14205 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_41 : (List.range' 14260 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_42 : (List.range' 14309 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_43 : (List.range' 14345 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_44 : (List.range' 14403 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_45 : (List.range' 14462 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_46 : (List.range' 14510 95).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_47 : (List.range' 14605 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p63_48 : (List.range' 14643 22).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q63_0 : (List.range' 12079 40).all (C18.nodeOK G18) = true :=
  p63_0

theorem q63_1 : (List.range' 12079 78).all (C18.nodeOK G18) = true :=
  all_comb q63_0 p63_1 (by norm_num) (by norm_num)

theorem q63_2 : (List.range' 12079 125).all (C18.nodeOK G18) = true :=
  all_comb q63_1 p63_2 (by norm_num) (by norm_num)

theorem q63_3 : (List.range' 12079 166).all (C18.nodeOK G18) = true :=
  all_comb q63_2 p63_3 (by norm_num) (by norm_num)

theorem q63_4 : (List.range' 12079 226).all (C18.nodeOK G18) = true :=
  all_comb q63_3 p63_4 (by norm_num) (by norm_num)

theorem q63_5 : (List.range' 12079 302).all (C18.nodeOK G18) = true :=
  all_comb q63_4 p63_5 (by norm_num) (by norm_num)

theorem q63_6 : (List.range' 12079 348).all (C18.nodeOK G18) = true :=
  all_comb q63_5 p63_6 (by norm_num) (by norm_num)

theorem q63_7 : (List.range' 12079 386).all (C18.nodeOK G18) = true :=
  all_comb q63_6 p63_7 (by norm_num) (by norm_num)

theorem q63_8 : (List.range' 12079 443).all (C18.nodeOK G18) = true :=
  all_comb q63_7 p63_8 (by norm_num) (by norm_num)

theorem q63_9 : (List.range' 12079 499).all (C18.nodeOK G18) = true :=
  all_comb q63_8 p63_9 (by norm_num) (by norm_num)

theorem q63_10 : (List.range' 12079 556).all (C18.nodeOK G18) = true :=
  all_comb q63_9 p63_10 (by norm_num) (by norm_num)

theorem q63_11 : (List.range' 12079 593).all (C18.nodeOK G18) = true :=
  all_comb q63_10 p63_11 (by norm_num) (by norm_num)

theorem q63_12 : (List.range' 12079 677).all (C18.nodeOK G18) = true :=
  all_comb q63_11 p63_12 (by norm_num) (by norm_num)

theorem q63_13 : (List.range' 12079 721).all (C18.nodeOK G18) = true :=
  all_comb q63_12 p63_13 (by norm_num) (by norm_num)

theorem q63_14 : (List.range' 12079 761).all (C18.nodeOK G18) = true :=
  all_comb q63_13 p63_14 (by norm_num) (by norm_num)

theorem q63_15 : (List.range' 12079 815).all (C18.nodeOK G18) = true :=
  all_comb q63_14 p63_15 (by norm_num) (by norm_num)

theorem q63_16 : (List.range' 12079 867).all (C18.nodeOK G18) = true :=
  all_comb q63_15 p63_16 (by norm_num) (by norm_num)

theorem q63_17 : (List.range' 12079 926).all (C18.nodeOK G18) = true :=
  all_comb q63_16 p63_17 (by norm_num) (by norm_num)

theorem q63_18 : (List.range' 12079 992).all (C18.nodeOK G18) = true :=
  all_comb q63_17 p63_18 (by norm_num) (by norm_num)

theorem q63_19 : (List.range' 12079 1039).all (C18.nodeOK G18) = true :=
  all_comb q63_18 p63_19 (by norm_num) (by norm_num)

theorem q63_20 : (List.range' 12079 1103).all (C18.nodeOK G18) = true :=
  all_comb q63_19 p63_20 (by norm_num) (by norm_num)

theorem q63_21 : (List.range' 12079 1159).all (C18.nodeOK G18) = true :=
  all_comb q63_20 p63_21 (by norm_num) (by norm_num)

theorem q63_22 : (List.range' 12079 1211).all (C18.nodeOK G18) = true :=
  all_comb q63_21 p63_22 (by norm_num) (by norm_num)

theorem q63_23 : (List.range' 12079 1281).all (C18.nodeOK G18) = true :=
  all_comb q63_22 p63_23 (by norm_num) (by norm_num)

theorem q63_24 : (List.range' 12079 1347).all (C18.nodeOK G18) = true :=
  all_comb q63_23 p63_24 (by norm_num) (by norm_num)

theorem q63_25 : (List.range' 12079 1393).all (C18.nodeOK G18) = true :=
  all_comb q63_24 p63_25 (by norm_num) (by norm_num)

theorem q63_26 : (List.range' 12079 1461).all (C18.nodeOK G18) = true :=
  all_comb q63_25 p63_26 (by norm_num) (by norm_num)

theorem q63_27 : (List.range' 12079 1519).all (C18.nodeOK G18) = true :=
  all_comb q63_26 p63_27 (by norm_num) (by norm_num)

theorem q63_28 : (List.range' 12079 1586).all (C18.nodeOK G18) = true :=
  all_comb q63_27 p63_28 (by norm_num) (by norm_num)

theorem q63_29 : (List.range' 12079 1638).all (C18.nodeOK G18) = true :=
  all_comb q63_28 p63_29 (by norm_num) (by norm_num)

theorem q63_30 : (List.range' 12079 1698).all (C18.nodeOK G18) = true :=
  all_comb q63_29 p63_30 (by norm_num) (by norm_num)

theorem q63_31 : (List.range' 12079 1746).all (C18.nodeOK G18) = true :=
  all_comb q63_30 p63_31 (by norm_num) (by norm_num)

theorem q63_32 : (List.range' 12079 1795).all (C18.nodeOK G18) = true :=
  all_comb q63_31 p63_32 (by norm_num) (by norm_num)

theorem q63_33 : (List.range' 12079 1844).all (C18.nodeOK G18) = true :=
  all_comb q63_32 p63_33 (by norm_num) (by norm_num)

theorem q63_34 : (List.range' 12079 1904).all (C18.nodeOK G18) = true :=
  all_comb q63_33 p63_34 (by norm_num) (by norm_num)

theorem q63_35 : (List.range' 12079 1956).all (C18.nodeOK G18) = true :=
  all_comb q63_34 p63_35 (by norm_num) (by norm_num)

theorem q63_36 : (List.range' 12079 1998).all (C18.nodeOK G18) = true :=
  all_comb q63_35 p63_36 (by norm_num) (by norm_num)

theorem q63_37 : (List.range' 12079 2041).all (C18.nodeOK G18) = true :=
  all_comb q63_36 p63_37 (by norm_num) (by norm_num)

theorem q63_38 : (List.range' 12079 2090).all (C18.nodeOK G18) = true :=
  all_comb q63_37 p63_38 (by norm_num) (by norm_num)

theorem q63_39 : (List.range' 12079 2126).all (C18.nodeOK G18) = true :=
  all_comb q63_38 p63_39 (by norm_num) (by norm_num)

theorem q63_40 : (List.range' 12079 2181).all (C18.nodeOK G18) = true :=
  all_comb q63_39 p63_40 (by norm_num) (by norm_num)

theorem q63_41 : (List.range' 12079 2230).all (C18.nodeOK G18) = true :=
  all_comb q63_40 p63_41 (by norm_num) (by norm_num)

theorem q63_42 : (List.range' 12079 2266).all (C18.nodeOK G18) = true :=
  all_comb q63_41 p63_42 (by norm_num) (by norm_num)

theorem q63_43 : (List.range' 12079 2324).all (C18.nodeOK G18) = true :=
  all_comb q63_42 p63_43 (by norm_num) (by norm_num)

theorem q63_44 : (List.range' 12079 2383).all (C18.nodeOK G18) = true :=
  all_comb q63_43 p63_44 (by norm_num) (by norm_num)

theorem q63_45 : (List.range' 12079 2431).all (C18.nodeOK G18) = true :=
  all_comb q63_44 p63_45 (by norm_num) (by norm_num)

theorem q63_46 : (List.range' 12079 2526).all (C18.nodeOK G18) = true :=
  all_comb q63_45 p63_46 (by norm_num) (by norm_num)

theorem q63_47 : (List.range' 12079 2564).all (C18.nodeOK G18) = true :=
  all_comb q63_46 p63_47 (by norm_num) (by norm_num)

theorem q63_48 : (List.range' 12079 2586).all (C18.nodeOK G18) = true :=
  all_comb q63_47 p63_48 (by norm_num) (by norm_num)

theorem ok63 : (List.range' 12079 2586).all (C18.nodeOK G18) = true :=
  q63_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
