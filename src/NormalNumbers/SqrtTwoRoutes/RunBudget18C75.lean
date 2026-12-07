/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 39515..41714. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p75_0 : (List.range' 39515 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_1 : (List.range' 39566 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_2 : (List.range' 39630 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_3 : (List.range' 39687 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_4 : (List.range' 39744 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_5 : (List.range' 39780 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_6 : (List.range' 39825 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_7 : (List.range' 39871 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_8 : (List.range' 39922 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_9 : (List.range' 39988 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_10 : (List.range' 40025 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_11 : (List.range' 40072 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_12 : (List.range' 40124 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_13 : (List.range' 40181 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_14 : (List.range' 40218 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_15 : (List.range' 40278 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_16 : (List.range' 40327 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_17 : (List.range' 40387 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_18 : (List.range' 40432 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_19 : (List.range' 40490 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_20 : (List.range' 40549 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_21 : (List.range' 40607 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_22 : (List.range' 40667 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_23 : (List.range' 40712 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_24 : (List.range' 40739 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_25 : (List.range' 40791 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_26 : (List.range' 40818 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_27 : (List.range' 40853 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_28 : (List.range' 40899 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_29 : (List.range' 40939 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_30 : (List.range' 40982 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_31 : (List.range' 41031 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_32 : (List.range' 41084 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_33 : (List.range' 41131 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_34 : (List.range' 41180 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_35 : (List.range' 41205 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_36 : (List.range' 41244 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_37 : (List.range' 41275 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_38 : (List.range' 41312 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_39 : (List.range' 41358 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_40 : (List.range' 41385 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_41 : (List.range' 41417 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_42 : (List.range' 41463 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_43 : (List.range' 41500 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_44 : (List.range' 41539 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_45 : (List.range' 41593 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_46 : (List.range' 41616 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_47 : (List.range' 41657 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p75_48 : (List.range' 41703 12).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q75_0 : (List.range' 39515 51).all (C18.nodeOK G18) = true :=
  p75_0

theorem q75_1 : (List.range' 39515 115).all (C18.nodeOK G18) = true :=
  all_comb q75_0 p75_1 (by norm_num) (by norm_num)

theorem q75_2 : (List.range' 39515 172).all (C18.nodeOK G18) = true :=
  all_comb q75_1 p75_2 (by norm_num) (by norm_num)

theorem q75_3 : (List.range' 39515 229).all (C18.nodeOK G18) = true :=
  all_comb q75_2 p75_3 (by norm_num) (by norm_num)

theorem q75_4 : (List.range' 39515 265).all (C18.nodeOK G18) = true :=
  all_comb q75_3 p75_4 (by norm_num) (by norm_num)

theorem q75_5 : (List.range' 39515 310).all (C18.nodeOK G18) = true :=
  all_comb q75_4 p75_5 (by norm_num) (by norm_num)

theorem q75_6 : (List.range' 39515 356).all (C18.nodeOK G18) = true :=
  all_comb q75_5 p75_6 (by norm_num) (by norm_num)

theorem q75_7 : (List.range' 39515 407).all (C18.nodeOK G18) = true :=
  all_comb q75_6 p75_7 (by norm_num) (by norm_num)

theorem q75_8 : (List.range' 39515 473).all (C18.nodeOK G18) = true :=
  all_comb q75_7 p75_8 (by norm_num) (by norm_num)

theorem q75_9 : (List.range' 39515 510).all (C18.nodeOK G18) = true :=
  all_comb q75_8 p75_9 (by norm_num) (by norm_num)

theorem q75_10 : (List.range' 39515 557).all (C18.nodeOK G18) = true :=
  all_comb q75_9 p75_10 (by norm_num) (by norm_num)

theorem q75_11 : (List.range' 39515 609).all (C18.nodeOK G18) = true :=
  all_comb q75_10 p75_11 (by norm_num) (by norm_num)

theorem q75_12 : (List.range' 39515 666).all (C18.nodeOK G18) = true :=
  all_comb q75_11 p75_12 (by norm_num) (by norm_num)

theorem q75_13 : (List.range' 39515 703).all (C18.nodeOK G18) = true :=
  all_comb q75_12 p75_13 (by norm_num) (by norm_num)

theorem q75_14 : (List.range' 39515 763).all (C18.nodeOK G18) = true :=
  all_comb q75_13 p75_14 (by norm_num) (by norm_num)

theorem q75_15 : (List.range' 39515 812).all (C18.nodeOK G18) = true :=
  all_comb q75_14 p75_15 (by norm_num) (by norm_num)

theorem q75_16 : (List.range' 39515 872).all (C18.nodeOK G18) = true :=
  all_comb q75_15 p75_16 (by norm_num) (by norm_num)

theorem q75_17 : (List.range' 39515 917).all (C18.nodeOK G18) = true :=
  all_comb q75_16 p75_17 (by norm_num) (by norm_num)

theorem q75_18 : (List.range' 39515 975).all (C18.nodeOK G18) = true :=
  all_comb q75_17 p75_18 (by norm_num) (by norm_num)

theorem q75_19 : (List.range' 39515 1034).all (C18.nodeOK G18) = true :=
  all_comb q75_18 p75_19 (by norm_num) (by norm_num)

theorem q75_20 : (List.range' 39515 1092).all (C18.nodeOK G18) = true :=
  all_comb q75_19 p75_20 (by norm_num) (by norm_num)

theorem q75_21 : (List.range' 39515 1152).all (C18.nodeOK G18) = true :=
  all_comb q75_20 p75_21 (by norm_num) (by norm_num)

theorem q75_22 : (List.range' 39515 1197).all (C18.nodeOK G18) = true :=
  all_comb q75_21 p75_22 (by norm_num) (by norm_num)

theorem q75_23 : (List.range' 39515 1224).all (C18.nodeOK G18) = true :=
  all_comb q75_22 p75_23 (by norm_num) (by norm_num)

theorem q75_24 : (List.range' 39515 1276).all (C18.nodeOK G18) = true :=
  all_comb q75_23 p75_24 (by norm_num) (by norm_num)

theorem q75_25 : (List.range' 39515 1303).all (C18.nodeOK G18) = true :=
  all_comb q75_24 p75_25 (by norm_num) (by norm_num)

theorem q75_26 : (List.range' 39515 1338).all (C18.nodeOK G18) = true :=
  all_comb q75_25 p75_26 (by norm_num) (by norm_num)

theorem q75_27 : (List.range' 39515 1384).all (C18.nodeOK G18) = true :=
  all_comb q75_26 p75_27 (by norm_num) (by norm_num)

theorem q75_28 : (List.range' 39515 1424).all (C18.nodeOK G18) = true :=
  all_comb q75_27 p75_28 (by norm_num) (by norm_num)

theorem q75_29 : (List.range' 39515 1467).all (C18.nodeOK G18) = true :=
  all_comb q75_28 p75_29 (by norm_num) (by norm_num)

theorem q75_30 : (List.range' 39515 1516).all (C18.nodeOK G18) = true :=
  all_comb q75_29 p75_30 (by norm_num) (by norm_num)

theorem q75_31 : (List.range' 39515 1569).all (C18.nodeOK G18) = true :=
  all_comb q75_30 p75_31 (by norm_num) (by norm_num)

theorem q75_32 : (List.range' 39515 1616).all (C18.nodeOK G18) = true :=
  all_comb q75_31 p75_32 (by norm_num) (by norm_num)

theorem q75_33 : (List.range' 39515 1665).all (C18.nodeOK G18) = true :=
  all_comb q75_32 p75_33 (by norm_num) (by norm_num)

theorem q75_34 : (List.range' 39515 1690).all (C18.nodeOK G18) = true :=
  all_comb q75_33 p75_34 (by norm_num) (by norm_num)

theorem q75_35 : (List.range' 39515 1729).all (C18.nodeOK G18) = true :=
  all_comb q75_34 p75_35 (by norm_num) (by norm_num)

theorem q75_36 : (List.range' 39515 1760).all (C18.nodeOK G18) = true :=
  all_comb q75_35 p75_36 (by norm_num) (by norm_num)

theorem q75_37 : (List.range' 39515 1797).all (C18.nodeOK G18) = true :=
  all_comb q75_36 p75_37 (by norm_num) (by norm_num)

theorem q75_38 : (List.range' 39515 1843).all (C18.nodeOK G18) = true :=
  all_comb q75_37 p75_38 (by norm_num) (by norm_num)

theorem q75_39 : (List.range' 39515 1870).all (C18.nodeOK G18) = true :=
  all_comb q75_38 p75_39 (by norm_num) (by norm_num)

theorem q75_40 : (List.range' 39515 1902).all (C18.nodeOK G18) = true :=
  all_comb q75_39 p75_40 (by norm_num) (by norm_num)

theorem q75_41 : (List.range' 39515 1948).all (C18.nodeOK G18) = true :=
  all_comb q75_40 p75_41 (by norm_num) (by norm_num)

theorem q75_42 : (List.range' 39515 1985).all (C18.nodeOK G18) = true :=
  all_comb q75_41 p75_42 (by norm_num) (by norm_num)

theorem q75_43 : (List.range' 39515 2024).all (C18.nodeOK G18) = true :=
  all_comb q75_42 p75_43 (by norm_num) (by norm_num)

theorem q75_44 : (List.range' 39515 2078).all (C18.nodeOK G18) = true :=
  all_comb q75_43 p75_44 (by norm_num) (by norm_num)

theorem q75_45 : (List.range' 39515 2101).all (C18.nodeOK G18) = true :=
  all_comb q75_44 p75_45 (by norm_num) (by norm_num)

theorem q75_46 : (List.range' 39515 2142).all (C18.nodeOK G18) = true :=
  all_comb q75_45 p75_46 (by norm_num) (by norm_num)

theorem q75_47 : (List.range' 39515 2188).all (C18.nodeOK G18) = true :=
  all_comb q75_46 p75_47 (by norm_num) (by norm_num)

theorem q75_48 : (List.range' 39515 2200).all (C18.nodeOK G18) = true :=
  all_comb q75_47 p75_48 (by norm_num) (by norm_num)

theorem ok75 : (List.range' 39515 2200).all (C18.nodeOK G18) = true :=
  q75_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
