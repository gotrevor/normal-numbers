/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 1726..1780. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p32_0 : (List.range' 1726 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_1 : (List.range' 1728 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_2 : (List.range' 1730 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_3 : (List.range' 1731 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_4 : (List.range' 1732 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_5 : (List.range' 1733 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_6 : (List.range' 1735 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_7 : (List.range' 1737 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_8 : (List.range' 1739 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_9 : (List.range' 1741 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_10 : (List.range' 1742 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_11 : (List.range' 1743 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_12 : (List.range' 1745 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_13 : (List.range' 1747 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_14 : (List.range' 1748 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_15 : (List.range' 1750 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_16 : (List.range' 1751 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_17 : (List.range' 1752 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_18 : (List.range' 1754 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_19 : (List.range' 1756 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_20 : (List.range' 1757 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_21 : (List.range' 1759 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_22 : (List.range' 1761 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_23 : (List.range' 1763 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_24 : (List.range' 1765 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_25 : (List.range' 1767 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_26 : (List.range' 1768 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_27 : (List.range' 1769 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_28 : (List.range' 1771 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_29 : (List.range' 1773 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_30 : (List.range' 1775 1).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_31 : (List.range' 1776 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_32 : (List.range' 1778 2).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p32_33 : (List.range' 1780 1).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q32_0 : (List.range' 1726 2).all (C18.nodeOK G18) = true :=
  p32_0

theorem q32_1 : (List.range' 1726 4).all (C18.nodeOK G18) = true :=
  all_comb q32_0 p32_1 (by norm_num) (by norm_num)

theorem q32_2 : (List.range' 1726 5).all (C18.nodeOK G18) = true :=
  all_comb q32_1 p32_2 (by norm_num) (by norm_num)

theorem q32_3 : (List.range' 1726 6).all (C18.nodeOK G18) = true :=
  all_comb q32_2 p32_3 (by norm_num) (by norm_num)

theorem q32_4 : (List.range' 1726 7).all (C18.nodeOK G18) = true :=
  all_comb q32_3 p32_4 (by norm_num) (by norm_num)

theorem q32_5 : (List.range' 1726 9).all (C18.nodeOK G18) = true :=
  all_comb q32_4 p32_5 (by norm_num) (by norm_num)

theorem q32_6 : (List.range' 1726 11).all (C18.nodeOK G18) = true :=
  all_comb q32_5 p32_6 (by norm_num) (by norm_num)

theorem q32_7 : (List.range' 1726 13).all (C18.nodeOK G18) = true :=
  all_comb q32_6 p32_7 (by norm_num) (by norm_num)

theorem q32_8 : (List.range' 1726 15).all (C18.nodeOK G18) = true :=
  all_comb q32_7 p32_8 (by norm_num) (by norm_num)

theorem q32_9 : (List.range' 1726 16).all (C18.nodeOK G18) = true :=
  all_comb q32_8 p32_9 (by norm_num) (by norm_num)

theorem q32_10 : (List.range' 1726 17).all (C18.nodeOK G18) = true :=
  all_comb q32_9 p32_10 (by norm_num) (by norm_num)

theorem q32_11 : (List.range' 1726 19).all (C18.nodeOK G18) = true :=
  all_comb q32_10 p32_11 (by norm_num) (by norm_num)

theorem q32_12 : (List.range' 1726 21).all (C18.nodeOK G18) = true :=
  all_comb q32_11 p32_12 (by norm_num) (by norm_num)

theorem q32_13 : (List.range' 1726 22).all (C18.nodeOK G18) = true :=
  all_comb q32_12 p32_13 (by norm_num) (by norm_num)

theorem q32_14 : (List.range' 1726 24).all (C18.nodeOK G18) = true :=
  all_comb q32_13 p32_14 (by norm_num) (by norm_num)

theorem q32_15 : (List.range' 1726 25).all (C18.nodeOK G18) = true :=
  all_comb q32_14 p32_15 (by norm_num) (by norm_num)

theorem q32_16 : (List.range' 1726 26).all (C18.nodeOK G18) = true :=
  all_comb q32_15 p32_16 (by norm_num) (by norm_num)

theorem q32_17 : (List.range' 1726 28).all (C18.nodeOK G18) = true :=
  all_comb q32_16 p32_17 (by norm_num) (by norm_num)

theorem q32_18 : (List.range' 1726 30).all (C18.nodeOK G18) = true :=
  all_comb q32_17 p32_18 (by norm_num) (by norm_num)

theorem q32_19 : (List.range' 1726 31).all (C18.nodeOK G18) = true :=
  all_comb q32_18 p32_19 (by norm_num) (by norm_num)

theorem q32_20 : (List.range' 1726 33).all (C18.nodeOK G18) = true :=
  all_comb q32_19 p32_20 (by norm_num) (by norm_num)

theorem q32_21 : (List.range' 1726 35).all (C18.nodeOK G18) = true :=
  all_comb q32_20 p32_21 (by norm_num) (by norm_num)

theorem q32_22 : (List.range' 1726 37).all (C18.nodeOK G18) = true :=
  all_comb q32_21 p32_22 (by norm_num) (by norm_num)

theorem q32_23 : (List.range' 1726 39).all (C18.nodeOK G18) = true :=
  all_comb q32_22 p32_23 (by norm_num) (by norm_num)

theorem q32_24 : (List.range' 1726 41).all (C18.nodeOK G18) = true :=
  all_comb q32_23 p32_24 (by norm_num) (by norm_num)

theorem q32_25 : (List.range' 1726 42).all (C18.nodeOK G18) = true :=
  all_comb q32_24 p32_25 (by norm_num) (by norm_num)

theorem q32_26 : (List.range' 1726 43).all (C18.nodeOK G18) = true :=
  all_comb q32_25 p32_26 (by norm_num) (by norm_num)

theorem q32_27 : (List.range' 1726 45).all (C18.nodeOK G18) = true :=
  all_comb q32_26 p32_27 (by norm_num) (by norm_num)

theorem q32_28 : (List.range' 1726 47).all (C18.nodeOK G18) = true :=
  all_comb q32_27 p32_28 (by norm_num) (by norm_num)

theorem q32_29 : (List.range' 1726 49).all (C18.nodeOK G18) = true :=
  all_comb q32_28 p32_29 (by norm_num) (by norm_num)

theorem q32_30 : (List.range' 1726 50).all (C18.nodeOK G18) = true :=
  all_comb q32_29 p32_30 (by norm_num) (by norm_num)

theorem q32_31 : (List.range' 1726 52).all (C18.nodeOK G18) = true :=
  all_comb q32_30 p32_31 (by norm_num) (by norm_num)

theorem q32_32 : (List.range' 1726 54).all (C18.nodeOK G18) = true :=
  all_comb q32_31 p32_32 (by norm_num) (by norm_num)

theorem q32_33 : (List.range' 1726 55).all (C18.nodeOK G18) = true :=
  all_comb q32_32 p32_33 (by norm_num) (by norm_num)

theorem ok32 : (List.range' 1726 55).all (C18.nodeOK G18) = true :=
  q32_33

end NormalNumbers.SqrtTwoRoutes.RunBudget18
