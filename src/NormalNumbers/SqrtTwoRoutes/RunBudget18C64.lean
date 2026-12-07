/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 14665..17064. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p64_0 : (List.range' 14665 84).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_1 : (List.range' 14749 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_2 : (List.range' 14782 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_3 : (List.range' 14822 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_4 : (List.range' 14868 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_5 : (List.range' 14916 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_6 : (List.range' 14990 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_7 : (List.range' 15058 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_8 : (List.range' 15112 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_9 : (List.range' 15164 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_10 : (List.range' 15226 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_11 : (List.range' 15281 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_12 : (List.range' 15338 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_13 : (List.range' 15367 79).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_14 : (List.range' 15446 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_15 : (List.range' 15496 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_16 : (List.range' 15548 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_17 : (List.range' 15602 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_18 : (List.range' 15628 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_19 : (List.range' 15685 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_20 : (List.range' 15733 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_21 : (List.range' 15797 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_22 : (List.range' 15845 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_23 : (List.range' 15895 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_24 : (List.range' 15955 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_25 : (List.range' 16005 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_26 : (List.range' 16051 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_27 : (List.range' 16082 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_28 : (List.range' 16122 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_29 : (List.range' 16170 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_30 : (List.range' 16218 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_31 : (List.range' 16251 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_32 : (List.range' 16305 20).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_33 : (List.range' 16325 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_34 : (List.range' 16379 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_35 : (List.range' 16413 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_36 : (List.range' 16477 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_37 : (List.range' 16545 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_38 : (List.range' 16601 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_39 : (List.range' 16652 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_40 : (List.range' 16707 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_41 : (List.range' 16754 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_42 : (List.range' 16806 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_43 : (List.range' 16847 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_44 : (List.range' 16873 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_45 : (List.range' 16936 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_46 : (List.range' 16981 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p64_47 : (List.range' 17023 42).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q64_0 : (List.range' 14665 84).all (C18.nodeOK G18) = true :=
  p64_0

theorem q64_1 : (List.range' 14665 117).all (C18.nodeOK G18) = true :=
  all_comb q64_0 p64_1 (by norm_num) (by norm_num)

theorem q64_2 : (List.range' 14665 157).all (C18.nodeOK G18) = true :=
  all_comb q64_1 p64_2 (by norm_num) (by norm_num)

theorem q64_3 : (List.range' 14665 203).all (C18.nodeOK G18) = true :=
  all_comb q64_2 p64_3 (by norm_num) (by norm_num)

theorem q64_4 : (List.range' 14665 251).all (C18.nodeOK G18) = true :=
  all_comb q64_3 p64_4 (by norm_num) (by norm_num)

theorem q64_5 : (List.range' 14665 325).all (C18.nodeOK G18) = true :=
  all_comb q64_4 p64_5 (by norm_num) (by norm_num)

theorem q64_6 : (List.range' 14665 393).all (C18.nodeOK G18) = true :=
  all_comb q64_5 p64_6 (by norm_num) (by norm_num)

theorem q64_7 : (List.range' 14665 447).all (C18.nodeOK G18) = true :=
  all_comb q64_6 p64_7 (by norm_num) (by norm_num)

theorem q64_8 : (List.range' 14665 499).all (C18.nodeOK G18) = true :=
  all_comb q64_7 p64_8 (by norm_num) (by norm_num)

theorem q64_9 : (List.range' 14665 561).all (C18.nodeOK G18) = true :=
  all_comb q64_8 p64_9 (by norm_num) (by norm_num)

theorem q64_10 : (List.range' 14665 616).all (C18.nodeOK G18) = true :=
  all_comb q64_9 p64_10 (by norm_num) (by norm_num)

theorem q64_11 : (List.range' 14665 673).all (C18.nodeOK G18) = true :=
  all_comb q64_10 p64_11 (by norm_num) (by norm_num)

theorem q64_12 : (List.range' 14665 702).all (C18.nodeOK G18) = true :=
  all_comb q64_11 p64_12 (by norm_num) (by norm_num)

theorem q64_13 : (List.range' 14665 781).all (C18.nodeOK G18) = true :=
  all_comb q64_12 p64_13 (by norm_num) (by norm_num)

theorem q64_14 : (List.range' 14665 831).all (C18.nodeOK G18) = true :=
  all_comb q64_13 p64_14 (by norm_num) (by norm_num)

theorem q64_15 : (List.range' 14665 883).all (C18.nodeOK G18) = true :=
  all_comb q64_14 p64_15 (by norm_num) (by norm_num)

theorem q64_16 : (List.range' 14665 937).all (C18.nodeOK G18) = true :=
  all_comb q64_15 p64_16 (by norm_num) (by norm_num)

theorem q64_17 : (List.range' 14665 963).all (C18.nodeOK G18) = true :=
  all_comb q64_16 p64_17 (by norm_num) (by norm_num)

theorem q64_18 : (List.range' 14665 1020).all (C18.nodeOK G18) = true :=
  all_comb q64_17 p64_18 (by norm_num) (by norm_num)

theorem q64_19 : (List.range' 14665 1068).all (C18.nodeOK G18) = true :=
  all_comb q64_18 p64_19 (by norm_num) (by norm_num)

theorem q64_20 : (List.range' 14665 1132).all (C18.nodeOK G18) = true :=
  all_comb q64_19 p64_20 (by norm_num) (by norm_num)

theorem q64_21 : (List.range' 14665 1180).all (C18.nodeOK G18) = true :=
  all_comb q64_20 p64_21 (by norm_num) (by norm_num)

theorem q64_22 : (List.range' 14665 1230).all (C18.nodeOK G18) = true :=
  all_comb q64_21 p64_22 (by norm_num) (by norm_num)

theorem q64_23 : (List.range' 14665 1290).all (C18.nodeOK G18) = true :=
  all_comb q64_22 p64_23 (by norm_num) (by norm_num)

theorem q64_24 : (List.range' 14665 1340).all (C18.nodeOK G18) = true :=
  all_comb q64_23 p64_24 (by norm_num) (by norm_num)

theorem q64_25 : (List.range' 14665 1386).all (C18.nodeOK G18) = true :=
  all_comb q64_24 p64_25 (by norm_num) (by norm_num)

theorem q64_26 : (List.range' 14665 1417).all (C18.nodeOK G18) = true :=
  all_comb q64_25 p64_26 (by norm_num) (by norm_num)

theorem q64_27 : (List.range' 14665 1457).all (C18.nodeOK G18) = true :=
  all_comb q64_26 p64_27 (by norm_num) (by norm_num)

theorem q64_28 : (List.range' 14665 1505).all (C18.nodeOK G18) = true :=
  all_comb q64_27 p64_28 (by norm_num) (by norm_num)

theorem q64_29 : (List.range' 14665 1553).all (C18.nodeOK G18) = true :=
  all_comb q64_28 p64_29 (by norm_num) (by norm_num)

theorem q64_30 : (List.range' 14665 1586).all (C18.nodeOK G18) = true :=
  all_comb q64_29 p64_30 (by norm_num) (by norm_num)

theorem q64_31 : (List.range' 14665 1640).all (C18.nodeOK G18) = true :=
  all_comb q64_30 p64_31 (by norm_num) (by norm_num)

theorem q64_32 : (List.range' 14665 1660).all (C18.nodeOK G18) = true :=
  all_comb q64_31 p64_32 (by norm_num) (by norm_num)

theorem q64_33 : (List.range' 14665 1714).all (C18.nodeOK G18) = true :=
  all_comb q64_32 p64_33 (by norm_num) (by norm_num)

theorem q64_34 : (List.range' 14665 1748).all (C18.nodeOK G18) = true :=
  all_comb q64_33 p64_34 (by norm_num) (by norm_num)

theorem q64_35 : (List.range' 14665 1812).all (C18.nodeOK G18) = true :=
  all_comb q64_34 p64_35 (by norm_num) (by norm_num)

theorem q64_36 : (List.range' 14665 1880).all (C18.nodeOK G18) = true :=
  all_comb q64_35 p64_36 (by norm_num) (by norm_num)

theorem q64_37 : (List.range' 14665 1936).all (C18.nodeOK G18) = true :=
  all_comb q64_36 p64_37 (by norm_num) (by norm_num)

theorem q64_38 : (List.range' 14665 1987).all (C18.nodeOK G18) = true :=
  all_comb q64_37 p64_38 (by norm_num) (by norm_num)

theorem q64_39 : (List.range' 14665 2042).all (C18.nodeOK G18) = true :=
  all_comb q64_38 p64_39 (by norm_num) (by norm_num)

theorem q64_40 : (List.range' 14665 2089).all (C18.nodeOK G18) = true :=
  all_comb q64_39 p64_40 (by norm_num) (by norm_num)

theorem q64_41 : (List.range' 14665 2141).all (C18.nodeOK G18) = true :=
  all_comb q64_40 p64_41 (by norm_num) (by norm_num)

theorem q64_42 : (List.range' 14665 2182).all (C18.nodeOK G18) = true :=
  all_comb q64_41 p64_42 (by norm_num) (by norm_num)

theorem q64_43 : (List.range' 14665 2208).all (C18.nodeOK G18) = true :=
  all_comb q64_42 p64_43 (by norm_num) (by norm_num)

theorem q64_44 : (List.range' 14665 2271).all (C18.nodeOK G18) = true :=
  all_comb q64_43 p64_44 (by norm_num) (by norm_num)

theorem q64_45 : (List.range' 14665 2316).all (C18.nodeOK G18) = true :=
  all_comb q64_44 p64_45 (by norm_num) (by norm_num)

theorem q64_46 : (List.range' 14665 2358).all (C18.nodeOK G18) = true :=
  all_comb q64_45 p64_46 (by norm_num) (by norm_num)

theorem q64_47 : (List.range' 14665 2400).all (C18.nodeOK G18) = true :=
  all_comb q64_46 p64_47 (by norm_num) (by norm_num)

theorem ok64 : (List.range' 14665 2400).all (C18.nodeOK G18) = true :=
  q64_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
