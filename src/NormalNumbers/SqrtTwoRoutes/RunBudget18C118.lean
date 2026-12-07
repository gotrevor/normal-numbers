/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 137372..139694. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p118_0 : (List.range' 137372 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_1 : (List.range' 137410 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_2 : (List.range' 137461 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_3 : (List.range' 137494 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_4 : (List.range' 137555 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_5 : (List.range' 137601 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_6 : (List.range' 137638 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_7 : (List.range' 137687 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_8 : (List.range' 137718 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_9 : (List.range' 137751 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_10 : (List.range' 137788 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_11 : (List.range' 137843 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_12 : (List.range' 137894 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_13 : (List.range' 137952 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_14 : (List.range' 138014 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_15 : (List.range' 138050 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_16 : (List.range' 138091 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_17 : (List.range' 138129 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_18 : (List.range' 138184 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_19 : (List.range' 138233 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_20 : (List.range' 138291 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_21 : (List.range' 138361 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_22 : (List.range' 138411 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_23 : (List.range' 138473 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_24 : (List.range' 138529 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_25 : (List.range' 138586 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_26 : (List.range' 138635 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_27 : (List.range' 138689 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_28 : (List.range' 138711 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_29 : (List.range' 138738 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_30 : (List.range' 138762 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_31 : (List.range' 138799 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_32 : (List.range' 138839 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_33 : (List.range' 138888 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_34 : (List.range' 138944 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_35 : (List.range' 138987 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_36 : (List.range' 139041 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_37 : (List.range' 139106 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_38 : (List.range' 139149 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_39 : (List.range' 139187 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_40 : (List.range' 139225 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_41 : (List.range' 139274 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_42 : (List.range' 139322 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_43 : (List.range' 139383 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_44 : (List.range' 139433 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_45 : (List.range' 139488 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_46 : (List.range' 139560 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_47 : (List.range' 139619 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p118_48 : (List.range' 139677 18).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q118_0 : (List.range' 137372 38).all (C18.nodeOK G18) = true :=
  p118_0

theorem q118_1 : (List.range' 137372 89).all (C18.nodeOK G18) = true :=
  all_comb q118_0 p118_1 (by norm_num) (by norm_num)

theorem q118_2 : (List.range' 137372 122).all (C18.nodeOK G18) = true :=
  all_comb q118_1 p118_2 (by norm_num) (by norm_num)

theorem q118_3 : (List.range' 137372 183).all (C18.nodeOK G18) = true :=
  all_comb q118_2 p118_3 (by norm_num) (by norm_num)

theorem q118_4 : (List.range' 137372 229).all (C18.nodeOK G18) = true :=
  all_comb q118_3 p118_4 (by norm_num) (by norm_num)

theorem q118_5 : (List.range' 137372 266).all (C18.nodeOK G18) = true :=
  all_comb q118_4 p118_5 (by norm_num) (by norm_num)

theorem q118_6 : (List.range' 137372 315).all (C18.nodeOK G18) = true :=
  all_comb q118_5 p118_6 (by norm_num) (by norm_num)

theorem q118_7 : (List.range' 137372 346).all (C18.nodeOK G18) = true :=
  all_comb q118_6 p118_7 (by norm_num) (by norm_num)

theorem q118_8 : (List.range' 137372 379).all (C18.nodeOK G18) = true :=
  all_comb q118_7 p118_8 (by norm_num) (by norm_num)

theorem q118_9 : (List.range' 137372 416).all (C18.nodeOK G18) = true :=
  all_comb q118_8 p118_9 (by norm_num) (by norm_num)

theorem q118_10 : (List.range' 137372 471).all (C18.nodeOK G18) = true :=
  all_comb q118_9 p118_10 (by norm_num) (by norm_num)

theorem q118_11 : (List.range' 137372 522).all (C18.nodeOK G18) = true :=
  all_comb q118_10 p118_11 (by norm_num) (by norm_num)

theorem q118_12 : (List.range' 137372 580).all (C18.nodeOK G18) = true :=
  all_comb q118_11 p118_12 (by norm_num) (by norm_num)

theorem q118_13 : (List.range' 137372 642).all (C18.nodeOK G18) = true :=
  all_comb q118_12 p118_13 (by norm_num) (by norm_num)

theorem q118_14 : (List.range' 137372 678).all (C18.nodeOK G18) = true :=
  all_comb q118_13 p118_14 (by norm_num) (by norm_num)

theorem q118_15 : (List.range' 137372 719).all (C18.nodeOK G18) = true :=
  all_comb q118_14 p118_15 (by norm_num) (by norm_num)

theorem q118_16 : (List.range' 137372 757).all (C18.nodeOK G18) = true :=
  all_comb q118_15 p118_16 (by norm_num) (by norm_num)

theorem q118_17 : (List.range' 137372 812).all (C18.nodeOK G18) = true :=
  all_comb q118_16 p118_17 (by norm_num) (by norm_num)

theorem q118_18 : (List.range' 137372 861).all (C18.nodeOK G18) = true :=
  all_comb q118_17 p118_18 (by norm_num) (by norm_num)

theorem q118_19 : (List.range' 137372 919).all (C18.nodeOK G18) = true :=
  all_comb q118_18 p118_19 (by norm_num) (by norm_num)

theorem q118_20 : (List.range' 137372 989).all (C18.nodeOK G18) = true :=
  all_comb q118_19 p118_20 (by norm_num) (by norm_num)

theorem q118_21 : (List.range' 137372 1039).all (C18.nodeOK G18) = true :=
  all_comb q118_20 p118_21 (by norm_num) (by norm_num)

theorem q118_22 : (List.range' 137372 1101).all (C18.nodeOK G18) = true :=
  all_comb q118_21 p118_22 (by norm_num) (by norm_num)

theorem q118_23 : (List.range' 137372 1157).all (C18.nodeOK G18) = true :=
  all_comb q118_22 p118_23 (by norm_num) (by norm_num)

theorem q118_24 : (List.range' 137372 1214).all (C18.nodeOK G18) = true :=
  all_comb q118_23 p118_24 (by norm_num) (by norm_num)

theorem q118_25 : (List.range' 137372 1263).all (C18.nodeOK G18) = true :=
  all_comb q118_24 p118_25 (by norm_num) (by norm_num)

theorem q118_26 : (List.range' 137372 1317).all (C18.nodeOK G18) = true :=
  all_comb q118_25 p118_26 (by norm_num) (by norm_num)

theorem q118_27 : (List.range' 137372 1339).all (C18.nodeOK G18) = true :=
  all_comb q118_26 p118_27 (by norm_num) (by norm_num)

theorem q118_28 : (List.range' 137372 1366).all (C18.nodeOK G18) = true :=
  all_comb q118_27 p118_28 (by norm_num) (by norm_num)

theorem q118_29 : (List.range' 137372 1390).all (C18.nodeOK G18) = true :=
  all_comb q118_28 p118_29 (by norm_num) (by norm_num)

theorem q118_30 : (List.range' 137372 1427).all (C18.nodeOK G18) = true :=
  all_comb q118_29 p118_30 (by norm_num) (by norm_num)

theorem q118_31 : (List.range' 137372 1467).all (C18.nodeOK G18) = true :=
  all_comb q118_30 p118_31 (by norm_num) (by norm_num)

theorem q118_32 : (List.range' 137372 1516).all (C18.nodeOK G18) = true :=
  all_comb q118_31 p118_32 (by norm_num) (by norm_num)

theorem q118_33 : (List.range' 137372 1572).all (C18.nodeOK G18) = true :=
  all_comb q118_32 p118_33 (by norm_num) (by norm_num)

theorem q118_34 : (List.range' 137372 1615).all (C18.nodeOK G18) = true :=
  all_comb q118_33 p118_34 (by norm_num) (by norm_num)

theorem q118_35 : (List.range' 137372 1669).all (C18.nodeOK G18) = true :=
  all_comb q118_34 p118_35 (by norm_num) (by norm_num)

theorem q118_36 : (List.range' 137372 1734).all (C18.nodeOK G18) = true :=
  all_comb q118_35 p118_36 (by norm_num) (by norm_num)

theorem q118_37 : (List.range' 137372 1777).all (C18.nodeOK G18) = true :=
  all_comb q118_36 p118_37 (by norm_num) (by norm_num)

theorem q118_38 : (List.range' 137372 1815).all (C18.nodeOK G18) = true :=
  all_comb q118_37 p118_38 (by norm_num) (by norm_num)

theorem q118_39 : (List.range' 137372 1853).all (C18.nodeOK G18) = true :=
  all_comb q118_38 p118_39 (by norm_num) (by norm_num)

theorem q118_40 : (List.range' 137372 1902).all (C18.nodeOK G18) = true :=
  all_comb q118_39 p118_40 (by norm_num) (by norm_num)

theorem q118_41 : (List.range' 137372 1950).all (C18.nodeOK G18) = true :=
  all_comb q118_40 p118_41 (by norm_num) (by norm_num)

theorem q118_42 : (List.range' 137372 2011).all (C18.nodeOK G18) = true :=
  all_comb q118_41 p118_42 (by norm_num) (by norm_num)

theorem q118_43 : (List.range' 137372 2061).all (C18.nodeOK G18) = true :=
  all_comb q118_42 p118_43 (by norm_num) (by norm_num)

theorem q118_44 : (List.range' 137372 2116).all (C18.nodeOK G18) = true :=
  all_comb q118_43 p118_44 (by norm_num) (by norm_num)

theorem q118_45 : (List.range' 137372 2188).all (C18.nodeOK G18) = true :=
  all_comb q118_44 p118_45 (by norm_num) (by norm_num)

theorem q118_46 : (List.range' 137372 2247).all (C18.nodeOK G18) = true :=
  all_comb q118_45 p118_46 (by norm_num) (by norm_num)

theorem q118_47 : (List.range' 137372 2305).all (C18.nodeOK G18) = true :=
  all_comb q118_46 p118_47 (by norm_num) (by norm_num)

theorem q118_48 : (List.range' 137372 2323).all (C18.nodeOK G18) = true :=
  all_comb q118_47 p118_48 (by norm_num) (by norm_num)

theorem ok118 : (List.range' 137372 2323).all (C18.nodeOK G18) = true :=
  q118_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
