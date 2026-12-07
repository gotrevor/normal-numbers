/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1969..2034. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p36_0 : (List.range' 1969 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_1 : (List.range' 1971 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_2 : (List.range' 1973 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_3 : (List.range' 1975 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_4 : (List.range' 1977 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_5 : (List.range' 1979 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_6 : (List.range' 1981 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_7 : (List.range' 1984 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_8 : (List.range' 1986 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_9 : (List.range' 1988 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_10 : (List.range' 1990 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_11 : (List.range' 1992 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_12 : (List.range' 1995 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_13 : (List.range' 1998 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_14 : (List.range' 1999 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_15 : (List.range' 2001 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_16 : (List.range' 2003 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_17 : (List.range' 2006 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_18 : (List.range' 2008 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_19 : (List.range' 2010 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_20 : (List.range' 2012 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_21 : (List.range' 2014 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_22 : (List.range' 2015 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_23 : (List.range' 2016 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_24 : (List.range' 2017 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_25 : (List.range' 2019 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_26 : (List.range' 2021 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_27 : (List.range' 2024 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_28 : (List.range' 2025 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_29 : (List.range' 2027 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_30 : (List.range' 2030 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p36_31 : (List.range' 2033 2).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q36_0 : (List.range' 1969 2).all (C18.nodeOK G18) = true :=
  p36_0

theorem q36_1 : (List.range' 1969 4).all (C18.nodeOK G18) = true :=
  all_comb q36_0 p36_1 (by norm_num) (by norm_num)

theorem q36_2 : (List.range' 1969 6).all (C18.nodeOK G18) = true :=
  all_comb q36_1 p36_2 (by norm_num) (by norm_num)

theorem q36_3 : (List.range' 1969 8).all (C18.nodeOK G18) = true :=
  all_comb q36_2 p36_3 (by norm_num) (by norm_num)

theorem q36_4 : (List.range' 1969 10).all (C18.nodeOK G18) = true :=
  all_comb q36_3 p36_4 (by norm_num) (by norm_num)

theorem q36_5 : (List.range' 1969 12).all (C18.nodeOK G18) = true :=
  all_comb q36_4 p36_5 (by norm_num) (by norm_num)

theorem q36_6 : (List.range' 1969 15).all (C18.nodeOK G18) = true :=
  all_comb q36_5 p36_6 (by norm_num) (by norm_num)

theorem q36_7 : (List.range' 1969 17).all (C18.nodeOK G18) = true :=
  all_comb q36_6 p36_7 (by norm_num) (by norm_num)

theorem q36_8 : (List.range' 1969 19).all (C18.nodeOK G18) = true :=
  all_comb q36_7 p36_8 (by norm_num) (by norm_num)

theorem q36_9 : (List.range' 1969 21).all (C18.nodeOK G18) = true :=
  all_comb q36_8 p36_9 (by norm_num) (by norm_num)

theorem q36_10 : (List.range' 1969 23).all (C18.nodeOK G18) = true :=
  all_comb q36_9 p36_10 (by norm_num) (by norm_num)

theorem q36_11 : (List.range' 1969 26).all (C18.nodeOK G18) = true :=
  all_comb q36_10 p36_11 (by norm_num) (by norm_num)

theorem q36_12 : (List.range' 1969 29).all (C18.nodeOK G18) = true :=
  all_comb q36_11 p36_12 (by norm_num) (by norm_num)

theorem q36_13 : (List.range' 1969 30).all (C18.nodeOK G18) = true :=
  all_comb q36_12 p36_13 (by norm_num) (by norm_num)

theorem q36_14 : (List.range' 1969 32).all (C18.nodeOK G18) = true :=
  all_comb q36_13 p36_14 (by norm_num) (by norm_num)

theorem q36_15 : (List.range' 1969 34).all (C18.nodeOK G18) = true :=
  all_comb q36_14 p36_15 (by norm_num) (by norm_num)

theorem q36_16 : (List.range' 1969 37).all (C18.nodeOK G18) = true :=
  all_comb q36_15 p36_16 (by norm_num) (by norm_num)

theorem q36_17 : (List.range' 1969 39).all (C18.nodeOK G18) = true :=
  all_comb q36_16 p36_17 (by norm_num) (by norm_num)

theorem q36_18 : (List.range' 1969 41).all (C18.nodeOK G18) = true :=
  all_comb q36_17 p36_18 (by norm_num) (by norm_num)

theorem q36_19 : (List.range' 1969 43).all (C18.nodeOK G18) = true :=
  all_comb q36_18 p36_19 (by norm_num) (by norm_num)

theorem q36_20 : (List.range' 1969 45).all (C18.nodeOK G18) = true :=
  all_comb q36_19 p36_20 (by norm_num) (by norm_num)

theorem q36_21 : (List.range' 1969 46).all (C18.nodeOK G18) = true :=
  all_comb q36_20 p36_21 (by norm_num) (by norm_num)

theorem q36_22 : (List.range' 1969 47).all (C18.nodeOK G18) = true :=
  all_comb q36_21 p36_22 (by norm_num) (by norm_num)

theorem q36_23 : (List.range' 1969 48).all (C18.nodeOK G18) = true :=
  all_comb q36_22 p36_23 (by norm_num) (by norm_num)

theorem q36_24 : (List.range' 1969 50).all (C18.nodeOK G18) = true :=
  all_comb q36_23 p36_24 (by norm_num) (by norm_num)

theorem q36_25 : (List.range' 1969 52).all (C18.nodeOK G18) = true :=
  all_comb q36_24 p36_25 (by norm_num) (by norm_num)

theorem q36_26 : (List.range' 1969 55).all (C18.nodeOK G18) = true :=
  all_comb q36_25 p36_26 (by norm_num) (by norm_num)

theorem q36_27 : (List.range' 1969 56).all (C18.nodeOK G18) = true :=
  all_comb q36_26 p36_27 (by norm_num) (by norm_num)

theorem q36_28 : (List.range' 1969 58).all (C18.nodeOK G18) = true :=
  all_comb q36_27 p36_28 (by norm_num) (by norm_num)

theorem q36_29 : (List.range' 1969 61).all (C18.nodeOK G18) = true :=
  all_comb q36_28 p36_29 (by norm_num) (by norm_num)

theorem q36_30 : (List.range' 1969 64).all (C18.nodeOK G18) = true :=
  all_comb q36_29 p36_30 (by norm_num) (by norm_num)

theorem q36_31 : (List.range' 1969 66).all (C18.nodeOK G18) = true :=
  all_comb q36_30 p36_31 (by norm_num) (by norm_num)

theorem ok36 : (List.range' 1969 66).all (C18.nodeOK G18) = true :=
  q36_31

end NormalNumbers.SqrtTwoRoutes.RunBudget18
