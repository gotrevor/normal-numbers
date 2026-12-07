/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1900..1968. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p35_0 : (List.range' 1900 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_1 : (List.range' 1902 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_2 : (List.range' 1905 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_3 : (List.range' 1908 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_4 : (List.range' 1910 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_5 : (List.range' 1913 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_6 : (List.range' 1915 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_7 : (List.range' 1917 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_8 : (List.range' 1919 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_9 : (List.range' 1922 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_10 : (List.range' 1924 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_11 : (List.range' 1926 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_12 : (List.range' 1928 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_13 : (List.range' 1930 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_14 : (List.range' 1932 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_15 : (List.range' 1934 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_16 : (List.range' 1937 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_17 : (List.range' 1938 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_18 : (List.range' 1940 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_19 : (List.range' 1943 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_20 : (List.range' 1944 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_21 : (List.range' 1945 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_22 : (List.range' 1947 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_23 : (List.range' 1949 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_24 : (List.range' 1951 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_25 : (List.range' 1954 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_26 : (List.range' 1955 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_27 : (List.range' 1957 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_28 : (List.range' 1960 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_29 : (List.range' 1963 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_30 : (List.range' 1965 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p35_31 : (List.range' 1967 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q35_0 : (List.range' 1900 2).all (C18.nodeOK G18) = true :=
  p35_0

theorem q35_1 : (List.range' 1900 5).all (C18.nodeOK G18) = true :=
  all_comb q35_0 p35_1 (by norm_num) (by norm_num)

theorem q35_2 : (List.range' 1900 8).all (C18.nodeOK G18) = true :=
  all_comb q35_1 p35_2 (by norm_num) (by norm_num)

theorem q35_3 : (List.range' 1900 10).all (C18.nodeOK G18) = true :=
  all_comb q35_2 p35_3 (by norm_num) (by norm_num)

theorem q35_4 : (List.range' 1900 13).all (C18.nodeOK G18) = true :=
  all_comb q35_3 p35_4 (by norm_num) (by norm_num)

theorem q35_5 : (List.range' 1900 15).all (C18.nodeOK G18) = true :=
  all_comb q35_4 p35_5 (by norm_num) (by norm_num)

theorem q35_6 : (List.range' 1900 17).all (C18.nodeOK G18) = true :=
  all_comb q35_5 p35_6 (by norm_num) (by norm_num)

theorem q35_7 : (List.range' 1900 19).all (C18.nodeOK G18) = true :=
  all_comb q35_6 p35_7 (by norm_num) (by norm_num)

theorem q35_8 : (List.range' 1900 22).all (C18.nodeOK G18) = true :=
  all_comb q35_7 p35_8 (by norm_num) (by norm_num)

theorem q35_9 : (List.range' 1900 24).all (C18.nodeOK G18) = true :=
  all_comb q35_8 p35_9 (by norm_num) (by norm_num)

theorem q35_10 : (List.range' 1900 26).all (C18.nodeOK G18) = true :=
  all_comb q35_9 p35_10 (by norm_num) (by norm_num)

theorem q35_11 : (List.range' 1900 28).all (C18.nodeOK G18) = true :=
  all_comb q35_10 p35_11 (by norm_num) (by norm_num)

theorem q35_12 : (List.range' 1900 30).all (C18.nodeOK G18) = true :=
  all_comb q35_11 p35_12 (by norm_num) (by norm_num)

theorem q35_13 : (List.range' 1900 32).all (C18.nodeOK G18) = true :=
  all_comb q35_12 p35_13 (by norm_num) (by norm_num)

theorem q35_14 : (List.range' 1900 34).all (C18.nodeOK G18) = true :=
  all_comb q35_13 p35_14 (by norm_num) (by norm_num)

theorem q35_15 : (List.range' 1900 37).all (C18.nodeOK G18) = true :=
  all_comb q35_14 p35_15 (by norm_num) (by norm_num)

theorem q35_16 : (List.range' 1900 38).all (C18.nodeOK G18) = true :=
  all_comb q35_15 p35_16 (by norm_num) (by norm_num)

theorem q35_17 : (List.range' 1900 40).all (C18.nodeOK G18) = true :=
  all_comb q35_16 p35_17 (by norm_num) (by norm_num)

theorem q35_18 : (List.range' 1900 43).all (C18.nodeOK G18) = true :=
  all_comb q35_17 p35_18 (by norm_num) (by norm_num)

theorem q35_19 : (List.range' 1900 44).all (C18.nodeOK G18) = true :=
  all_comb q35_18 p35_19 (by norm_num) (by norm_num)

theorem q35_20 : (List.range' 1900 45).all (C18.nodeOK G18) = true :=
  all_comb q35_19 p35_20 (by norm_num) (by norm_num)

theorem q35_21 : (List.range' 1900 47).all (C18.nodeOK G18) = true :=
  all_comb q35_20 p35_21 (by norm_num) (by norm_num)

theorem q35_22 : (List.range' 1900 49).all (C18.nodeOK G18) = true :=
  all_comb q35_21 p35_22 (by norm_num) (by norm_num)

theorem q35_23 : (List.range' 1900 51).all (C18.nodeOK G18) = true :=
  all_comb q35_22 p35_23 (by norm_num) (by norm_num)

theorem q35_24 : (List.range' 1900 54).all (C18.nodeOK G18) = true :=
  all_comb q35_23 p35_24 (by norm_num) (by norm_num)

theorem q35_25 : (List.range' 1900 55).all (C18.nodeOK G18) = true :=
  all_comb q35_24 p35_25 (by norm_num) (by norm_num)

theorem q35_26 : (List.range' 1900 57).all (C18.nodeOK G18) = true :=
  all_comb q35_25 p35_26 (by norm_num) (by norm_num)

theorem q35_27 : (List.range' 1900 60).all (C18.nodeOK G18) = true :=
  all_comb q35_26 p35_27 (by norm_num) (by norm_num)

theorem q35_28 : (List.range' 1900 63).all (C18.nodeOK G18) = true :=
  all_comb q35_27 p35_28 (by norm_num) (by norm_num)

theorem q35_29 : (List.range' 1900 65).all (C18.nodeOK G18) = true :=
  all_comb q35_28 p35_29 (by norm_num) (by norm_num)

theorem q35_30 : (List.range' 1900 67).all (C18.nodeOK G18) = true :=
  all_comb q35_29 p35_30 (by norm_num) (by norm_num)

theorem q35_31 : (List.range' 1900 69).all (C18.nodeOK G18) = true :=
  all_comb q35_30 p35_31 (by norm_num) (by norm_num)

theorem ok35 : (List.range' 1900 69).all (C18.nodeOK G18) = true :=
  q35_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
