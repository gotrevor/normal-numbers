/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 100831..103216. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p102_0 : (List.range' 100831 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_1 : (List.range' 100895 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_2 : (List.range' 100957 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_3 : (List.range' 101022 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_4 : (List.range' 101090 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_5 : (List.range' 101143 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_6 : (List.range' 101191 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_7 : (List.range' 101246 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_8 : (List.range' 101289 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_9 : (List.range' 101341 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_10 : (List.range' 101401 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_11 : (List.range' 101428 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_12 : (List.range' 101485 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_13 : (List.range' 101537 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_14 : (List.range' 101577 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_15 : (List.range' 101648 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_16 : (List.range' 101712 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_17 : (List.range' 101763 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_18 : (List.range' 101831 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_19 : (List.range' 101868 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_20 : (List.range' 101930 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_21 : (List.range' 101977 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_22 : (List.range' 102033 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_23 : (List.range' 102086 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_24 : (List.range' 102127 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_25 : (List.range' 102177 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_26 : (List.range' 102228 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_27 : (List.range' 102274 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_28 : (List.range' 102323 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_29 : (List.range' 102373 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_30 : (List.range' 102417 81).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_31 : (List.range' 102498 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_32 : (List.range' 102561 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_33 : (List.range' 102623 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_34 : (List.range' 102677 80).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_35 : (List.range' 102757 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_36 : (List.range' 102789 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_37 : (List.range' 102816 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_38 : (List.range' 102841 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_39 : (List.range' 102874 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_40 : (List.range' 102908 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_41 : (List.range' 102952 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_42 : (List.range' 102988 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_43 : (List.range' 103036 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_44 : (List.range' 103082 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_45 : (List.range' 103111 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_46 : (List.range' 103146 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_47 : (List.range' 103169 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p102_48 : (List.range' 103210 7).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q102_0 : (List.range' 100831 64).all (C18.nodeOK G18) = true :=
  p102_0

theorem q102_1 : (List.range' 100831 126).all (C18.nodeOK G18) = true :=
  all_comb q102_0 p102_1 (by norm_num) (by norm_num)

theorem q102_2 : (List.range' 100831 191).all (C18.nodeOK G18) = true :=
  all_comb q102_1 p102_2 (by norm_num) (by norm_num)

theorem q102_3 : (List.range' 100831 259).all (C18.nodeOK G18) = true :=
  all_comb q102_2 p102_3 (by norm_num) (by norm_num)

theorem q102_4 : (List.range' 100831 312).all (C18.nodeOK G18) = true :=
  all_comb q102_3 p102_4 (by norm_num) (by norm_num)

theorem q102_5 : (List.range' 100831 360).all (C18.nodeOK G18) = true :=
  all_comb q102_4 p102_5 (by norm_num) (by norm_num)

theorem q102_6 : (List.range' 100831 415).all (C18.nodeOK G18) = true :=
  all_comb q102_5 p102_6 (by norm_num) (by norm_num)

theorem q102_7 : (List.range' 100831 458).all (C18.nodeOK G18) = true :=
  all_comb q102_6 p102_7 (by norm_num) (by norm_num)

theorem q102_8 : (List.range' 100831 510).all (C18.nodeOK G18) = true :=
  all_comb q102_7 p102_8 (by norm_num) (by norm_num)

theorem q102_9 : (List.range' 100831 570).all (C18.nodeOK G18) = true :=
  all_comb q102_8 p102_9 (by norm_num) (by norm_num)

theorem q102_10 : (List.range' 100831 597).all (C18.nodeOK G18) = true :=
  all_comb q102_9 p102_10 (by norm_num) (by norm_num)

theorem q102_11 : (List.range' 100831 654).all (C18.nodeOK G18) = true :=
  all_comb q102_10 p102_11 (by norm_num) (by norm_num)

theorem q102_12 : (List.range' 100831 706).all (C18.nodeOK G18) = true :=
  all_comb q102_11 p102_12 (by norm_num) (by norm_num)

theorem q102_13 : (List.range' 100831 746).all (C18.nodeOK G18) = true :=
  all_comb q102_12 p102_13 (by norm_num) (by norm_num)

theorem q102_14 : (List.range' 100831 817).all (C18.nodeOK G18) = true :=
  all_comb q102_13 p102_14 (by norm_num) (by norm_num)

theorem q102_15 : (List.range' 100831 881).all (C18.nodeOK G18) = true :=
  all_comb q102_14 p102_15 (by norm_num) (by norm_num)

theorem q102_16 : (List.range' 100831 932).all (C18.nodeOK G18) = true :=
  all_comb q102_15 p102_16 (by norm_num) (by norm_num)

theorem q102_17 : (List.range' 100831 1000).all (C18.nodeOK G18) = true :=
  all_comb q102_16 p102_17 (by norm_num) (by norm_num)

theorem q102_18 : (List.range' 100831 1037).all (C18.nodeOK G18) = true :=
  all_comb q102_17 p102_18 (by norm_num) (by norm_num)

theorem q102_19 : (List.range' 100831 1099).all (C18.nodeOK G18) = true :=
  all_comb q102_18 p102_19 (by norm_num) (by norm_num)

theorem q102_20 : (List.range' 100831 1146).all (C18.nodeOK G18) = true :=
  all_comb q102_19 p102_20 (by norm_num) (by norm_num)

theorem q102_21 : (List.range' 100831 1202).all (C18.nodeOK G18) = true :=
  all_comb q102_20 p102_21 (by norm_num) (by norm_num)

theorem q102_22 : (List.range' 100831 1255).all (C18.nodeOK G18) = true :=
  all_comb q102_21 p102_22 (by norm_num) (by norm_num)

theorem q102_23 : (List.range' 100831 1296).all (C18.nodeOK G18) = true :=
  all_comb q102_22 p102_23 (by norm_num) (by norm_num)

theorem q102_24 : (List.range' 100831 1346).all (C18.nodeOK G18) = true :=
  all_comb q102_23 p102_24 (by norm_num) (by norm_num)

theorem q102_25 : (List.range' 100831 1397).all (C18.nodeOK G18) = true :=
  all_comb q102_24 p102_25 (by norm_num) (by norm_num)

theorem q102_26 : (List.range' 100831 1443).all (C18.nodeOK G18) = true :=
  all_comb q102_25 p102_26 (by norm_num) (by norm_num)

theorem q102_27 : (List.range' 100831 1492).all (C18.nodeOK G18) = true :=
  all_comb q102_26 p102_27 (by norm_num) (by norm_num)

theorem q102_28 : (List.range' 100831 1542).all (C18.nodeOK G18) = true :=
  all_comb q102_27 p102_28 (by norm_num) (by norm_num)

theorem q102_29 : (List.range' 100831 1586).all (C18.nodeOK G18) = true :=
  all_comb q102_28 p102_29 (by norm_num) (by norm_num)

theorem q102_30 : (List.range' 100831 1667).all (C18.nodeOK G18) = true :=
  all_comb q102_29 p102_30 (by norm_num) (by norm_num)

theorem q102_31 : (List.range' 100831 1730).all (C18.nodeOK G18) = true :=
  all_comb q102_30 p102_31 (by norm_num) (by norm_num)

theorem q102_32 : (List.range' 100831 1792).all (C18.nodeOK G18) = true :=
  all_comb q102_31 p102_32 (by norm_num) (by norm_num)

theorem q102_33 : (List.range' 100831 1846).all (C18.nodeOK G18) = true :=
  all_comb q102_32 p102_33 (by norm_num) (by norm_num)

theorem q102_34 : (List.range' 100831 1926).all (C18.nodeOK G18) = true :=
  all_comb q102_33 p102_34 (by norm_num) (by norm_num)

theorem q102_35 : (List.range' 100831 1958).all (C18.nodeOK G18) = true :=
  all_comb q102_34 p102_35 (by norm_num) (by norm_num)

theorem q102_36 : (List.range' 100831 1985).all (C18.nodeOK G18) = true :=
  all_comb q102_35 p102_36 (by norm_num) (by norm_num)

theorem q102_37 : (List.range' 100831 2010).all (C18.nodeOK G18) = true :=
  all_comb q102_36 p102_37 (by norm_num) (by norm_num)

theorem q102_38 : (List.range' 100831 2043).all (C18.nodeOK G18) = true :=
  all_comb q102_37 p102_38 (by norm_num) (by norm_num)

theorem q102_39 : (List.range' 100831 2077).all (C18.nodeOK G18) = true :=
  all_comb q102_38 p102_39 (by norm_num) (by norm_num)

theorem q102_40 : (List.range' 100831 2121).all (C18.nodeOK G18) = true :=
  all_comb q102_39 p102_40 (by norm_num) (by norm_num)

theorem q102_41 : (List.range' 100831 2157).all (C18.nodeOK G18) = true :=
  all_comb q102_40 p102_41 (by norm_num) (by norm_num)

theorem q102_42 : (List.range' 100831 2205).all (C18.nodeOK G18) = true :=
  all_comb q102_41 p102_42 (by norm_num) (by norm_num)

theorem q102_43 : (List.range' 100831 2251).all (C18.nodeOK G18) = true :=
  all_comb q102_42 p102_43 (by norm_num) (by norm_num)

theorem q102_44 : (List.range' 100831 2280).all (C18.nodeOK G18) = true :=
  all_comb q102_43 p102_44 (by norm_num) (by norm_num)

theorem q102_45 : (List.range' 100831 2315).all (C18.nodeOK G18) = true :=
  all_comb q102_44 p102_45 (by norm_num) (by norm_num)

theorem q102_46 : (List.range' 100831 2338).all (C18.nodeOK G18) = true :=
  all_comb q102_45 p102_46 (by norm_num) (by norm_num)

theorem q102_47 : (List.range' 100831 2379).all (C18.nodeOK G18) = true :=
  all_comb q102_46 p102_47 (by norm_num) (by norm_num)

theorem q102_48 : (List.range' 100831 2386).all (C18.nodeOK G18) = true :=
  all_comb q102_47 p102_48 (by norm_num) (by norm_num)

theorem ok102 : (List.range' 100831 2386).all (C18.nodeOK G18) = true :=
  q102_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
