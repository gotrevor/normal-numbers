/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1839..1899. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p34_0 : (List.range' 1839 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_1 : (List.range' 1841 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_2 : (List.range' 1842 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_3 : (List.range' 1843 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_4 : (List.range' 1845 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_5 : (List.range' 1847 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_6 : (List.range' 1849 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_7 : (List.range' 1852 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_8 : (List.range' 1854 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_9 : (List.range' 1856 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_10 : (List.range' 1859 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_11 : (List.range' 1862 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_12 : (List.range' 1864 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_13 : (List.range' 1866 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_14 : (List.range' 1868 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_15 : (List.range' 1870 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_16 : (List.range' 1871 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_17 : (List.range' 1873 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_18 : (List.range' 1875 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_19 : (List.range' 1876 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_20 : (List.range' 1877 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_21 : (List.range' 1880 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_22 : (List.range' 1882 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_23 : (List.range' 1884 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_24 : (List.range' 1885 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_25 : (List.range' 1887 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_26 : (List.range' 1888 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_27 : (List.range' 1890 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_28 : (List.range' 1891 3).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_29 : (List.range' 1894 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_30 : (List.range' 1896 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_31 : (List.range' 1897 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p34_32 : (List.range' 1899 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q34_0 : (List.range' 1839 2).all (C18.nodeOK G18) = true :=
  p34_0

theorem q34_1 : (List.range' 1839 3).all (C18.nodeOK G18) = true :=
  all_comb q34_0 p34_1 (by norm_num) (by norm_num)

theorem q34_2 : (List.range' 1839 4).all (C18.nodeOK G18) = true :=
  all_comb q34_1 p34_2 (by norm_num) (by norm_num)

theorem q34_3 : (List.range' 1839 6).all (C18.nodeOK G18) = true :=
  all_comb q34_2 p34_3 (by norm_num) (by norm_num)

theorem q34_4 : (List.range' 1839 8).all (C18.nodeOK G18) = true :=
  all_comb q34_3 p34_4 (by norm_num) (by norm_num)

theorem q34_5 : (List.range' 1839 10).all (C18.nodeOK G18) = true :=
  all_comb q34_4 p34_5 (by norm_num) (by norm_num)

theorem q34_6 : (List.range' 1839 13).all (C18.nodeOK G18) = true :=
  all_comb q34_5 p34_6 (by norm_num) (by norm_num)

theorem q34_7 : (List.range' 1839 15).all (C18.nodeOK G18) = true :=
  all_comb q34_6 p34_7 (by norm_num) (by norm_num)

theorem q34_8 : (List.range' 1839 17).all (C18.nodeOK G18) = true :=
  all_comb q34_7 p34_8 (by norm_num) (by norm_num)

theorem q34_9 : (List.range' 1839 20).all (C18.nodeOK G18) = true :=
  all_comb q34_8 p34_9 (by norm_num) (by norm_num)

theorem q34_10 : (List.range' 1839 23).all (C18.nodeOK G18) = true :=
  all_comb q34_9 p34_10 (by norm_num) (by norm_num)

theorem q34_11 : (List.range' 1839 25).all (C18.nodeOK G18) = true :=
  all_comb q34_10 p34_11 (by norm_num) (by norm_num)

theorem q34_12 : (List.range' 1839 27).all (C18.nodeOK G18) = true :=
  all_comb q34_11 p34_12 (by norm_num) (by norm_num)

theorem q34_13 : (List.range' 1839 29).all (C18.nodeOK G18) = true :=
  all_comb q34_12 p34_13 (by norm_num) (by norm_num)

theorem q34_14 : (List.range' 1839 31).all (C18.nodeOK G18) = true :=
  all_comb q34_13 p34_14 (by norm_num) (by norm_num)

theorem q34_15 : (List.range' 1839 32).all (C18.nodeOK G18) = true :=
  all_comb q34_14 p34_15 (by norm_num) (by norm_num)

theorem q34_16 : (List.range' 1839 34).all (C18.nodeOK G18) = true :=
  all_comb q34_15 p34_16 (by norm_num) (by norm_num)

theorem q34_17 : (List.range' 1839 36).all (C18.nodeOK G18) = true :=
  all_comb q34_16 p34_17 (by norm_num) (by norm_num)

theorem q34_18 : (List.range' 1839 37).all (C18.nodeOK G18) = true :=
  all_comb q34_17 p34_18 (by norm_num) (by norm_num)

theorem q34_19 : (List.range' 1839 38).all (C18.nodeOK G18) = true :=
  all_comb q34_18 p34_19 (by norm_num) (by norm_num)

theorem q34_20 : (List.range' 1839 41).all (C18.nodeOK G18) = true :=
  all_comb q34_19 p34_20 (by norm_num) (by norm_num)

theorem q34_21 : (List.range' 1839 43).all (C18.nodeOK G18) = true :=
  all_comb q34_20 p34_21 (by norm_num) (by norm_num)

theorem q34_22 : (List.range' 1839 45).all (C18.nodeOK G18) = true :=
  all_comb q34_21 p34_22 (by norm_num) (by norm_num)

theorem q34_23 : (List.range' 1839 46).all (C18.nodeOK G18) = true :=
  all_comb q34_22 p34_23 (by norm_num) (by norm_num)

theorem q34_24 : (List.range' 1839 48).all (C18.nodeOK G18) = true :=
  all_comb q34_23 p34_24 (by norm_num) (by norm_num)

theorem q34_25 : (List.range' 1839 49).all (C18.nodeOK G18) = true :=
  all_comb q34_24 p34_25 (by norm_num) (by norm_num)

theorem q34_26 : (List.range' 1839 51).all (C18.nodeOK G18) = true :=
  all_comb q34_25 p34_26 (by norm_num) (by norm_num)

theorem q34_27 : (List.range' 1839 52).all (C18.nodeOK G18) = true :=
  all_comb q34_26 p34_27 (by norm_num) (by norm_num)

theorem q34_28 : (List.range' 1839 55).all (C18.nodeOK G18) = true :=
  all_comb q34_27 p34_28 (by norm_num) (by norm_num)

theorem q34_29 : (List.range' 1839 57).all (C18.nodeOK G18) = true :=
  all_comb q34_28 p34_29 (by norm_num) (by norm_num)

theorem q34_30 : (List.range' 1839 58).all (C18.nodeOK G18) = true :=
  all_comb q34_29 p34_30 (by norm_num) (by norm_num)

theorem q34_31 : (List.range' 1839 60).all (C18.nodeOK G18) = true :=
  all_comb q34_30 p34_31 (by norm_num) (by norm_num)

theorem q34_32 : (List.range' 1839 61).all (C18.nodeOK G18) = true :=
  all_comb q34_31 p34_32 (by norm_num) (by norm_num)

theorem ok34 : (List.range' 1839 61).all (C18.nodeOK G18) = true :=
  q34_32

end NormalNumbers.SqrtTwoRoutes.RunBudget18
