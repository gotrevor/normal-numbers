/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 50687..53071. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p80_0 : (List.range' 50687 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_1 : (List.range' 50734 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_2 : (List.range' 50779 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_3 : (List.range' 50818 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_4 : (List.range' 50862 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_5 : (List.range' 50905 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_6 : (List.range' 50977 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_7 : (List.range' 51024 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_8 : (List.range' 51087 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_9 : (List.range' 51145 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_10 : (List.range' 51184 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_11 : (List.range' 51229 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_12 : (List.range' 51276 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_13 : (List.range' 51349 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_14 : (List.range' 51371 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_15 : (List.range' 51425 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_16 : (List.range' 51457 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_17 : (List.range' 51489 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_18 : (List.range' 51539 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_19 : (List.range' 51587 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_20 : (List.range' 51633 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_21 : (List.range' 51678 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_22 : (List.range' 51714 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_23 : (List.range' 51768 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_24 : (List.range' 51816 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_25 : (List.range' 51883 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_26 : (List.range' 51938 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_27 : (List.range' 51991 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_28 : (List.range' 52047 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_29 : (List.range' 52089 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_30 : (List.range' 52122 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_31 : (List.range' 52171 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_32 : (List.range' 52221 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_33 : (List.range' 52261 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_34 : (List.range' 52318 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_35 : (List.range' 52377 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_36 : (List.range' 52429 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_37 : (List.range' 52490 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_38 : (List.range' 52548 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_39 : (List.range' 52606 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_40 : (List.range' 52666 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_41 : (List.range' 52720 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_42 : (List.range' 52783 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_43 : (List.range' 52830 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_44 : (List.range' 52869 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_45 : (List.range' 52931 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_46 : (List.range' 52986 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p80_47 : (List.range' 53023 49).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q80_0 : (List.range' 50687 47).all (C18.nodeOK G18) = true :=
  p80_0

theorem q80_1 : (List.range' 50687 92).all (C18.nodeOK G18) = true :=
  all_comb q80_0 p80_1 (by norm_num) (by norm_num)

theorem q80_2 : (List.range' 50687 131).all (C18.nodeOK G18) = true :=
  all_comb q80_1 p80_2 (by norm_num) (by norm_num)

theorem q80_3 : (List.range' 50687 175).all (C18.nodeOK G18) = true :=
  all_comb q80_2 p80_3 (by norm_num) (by norm_num)

theorem q80_4 : (List.range' 50687 218).all (C18.nodeOK G18) = true :=
  all_comb q80_3 p80_4 (by norm_num) (by norm_num)

theorem q80_5 : (List.range' 50687 290).all (C18.nodeOK G18) = true :=
  all_comb q80_4 p80_5 (by norm_num) (by norm_num)

theorem q80_6 : (List.range' 50687 337).all (C18.nodeOK G18) = true :=
  all_comb q80_5 p80_6 (by norm_num) (by norm_num)

theorem q80_7 : (List.range' 50687 400).all (C18.nodeOK G18) = true :=
  all_comb q80_6 p80_7 (by norm_num) (by norm_num)

theorem q80_8 : (List.range' 50687 458).all (C18.nodeOK G18) = true :=
  all_comb q80_7 p80_8 (by norm_num) (by norm_num)

theorem q80_9 : (List.range' 50687 497).all (C18.nodeOK G18) = true :=
  all_comb q80_8 p80_9 (by norm_num) (by norm_num)

theorem q80_10 : (List.range' 50687 542).all (C18.nodeOK G18) = true :=
  all_comb q80_9 p80_10 (by norm_num) (by norm_num)

theorem q80_11 : (List.range' 50687 589).all (C18.nodeOK G18) = true :=
  all_comb q80_10 p80_11 (by norm_num) (by norm_num)

theorem q80_12 : (List.range' 50687 662).all (C18.nodeOK G18) = true :=
  all_comb q80_11 p80_12 (by norm_num) (by norm_num)

theorem q80_13 : (List.range' 50687 684).all (C18.nodeOK G18) = true :=
  all_comb q80_12 p80_13 (by norm_num) (by norm_num)

theorem q80_14 : (List.range' 50687 738).all (C18.nodeOK G18) = true :=
  all_comb q80_13 p80_14 (by norm_num) (by norm_num)

theorem q80_15 : (List.range' 50687 770).all (C18.nodeOK G18) = true :=
  all_comb q80_14 p80_15 (by norm_num) (by norm_num)

theorem q80_16 : (List.range' 50687 802).all (C18.nodeOK G18) = true :=
  all_comb q80_15 p80_16 (by norm_num) (by norm_num)

theorem q80_17 : (List.range' 50687 852).all (C18.nodeOK G18) = true :=
  all_comb q80_16 p80_17 (by norm_num) (by norm_num)

theorem q80_18 : (List.range' 50687 900).all (C18.nodeOK G18) = true :=
  all_comb q80_17 p80_18 (by norm_num) (by norm_num)

theorem q80_19 : (List.range' 50687 946).all (C18.nodeOK G18) = true :=
  all_comb q80_18 p80_19 (by norm_num) (by norm_num)

theorem q80_20 : (List.range' 50687 991).all (C18.nodeOK G18) = true :=
  all_comb q80_19 p80_20 (by norm_num) (by norm_num)

theorem q80_21 : (List.range' 50687 1027).all (C18.nodeOK G18) = true :=
  all_comb q80_20 p80_21 (by norm_num) (by norm_num)

theorem q80_22 : (List.range' 50687 1081).all (C18.nodeOK G18) = true :=
  all_comb q80_21 p80_22 (by norm_num) (by norm_num)

theorem q80_23 : (List.range' 50687 1129).all (C18.nodeOK G18) = true :=
  all_comb q80_22 p80_23 (by norm_num) (by norm_num)

theorem q80_24 : (List.range' 50687 1196).all (C18.nodeOK G18) = true :=
  all_comb q80_23 p80_24 (by norm_num) (by norm_num)

theorem q80_25 : (List.range' 50687 1251).all (C18.nodeOK G18) = true :=
  all_comb q80_24 p80_25 (by norm_num) (by norm_num)

theorem q80_26 : (List.range' 50687 1304).all (C18.nodeOK G18) = true :=
  all_comb q80_25 p80_26 (by norm_num) (by norm_num)

theorem q80_27 : (List.range' 50687 1360).all (C18.nodeOK G18) = true :=
  all_comb q80_26 p80_27 (by norm_num) (by norm_num)

theorem q80_28 : (List.range' 50687 1402).all (C18.nodeOK G18) = true :=
  all_comb q80_27 p80_28 (by norm_num) (by norm_num)

theorem q80_29 : (List.range' 50687 1435).all (C18.nodeOK G18) = true :=
  all_comb q80_28 p80_29 (by norm_num) (by norm_num)

theorem q80_30 : (List.range' 50687 1484).all (C18.nodeOK G18) = true :=
  all_comb q80_29 p80_30 (by norm_num) (by norm_num)

theorem q80_31 : (List.range' 50687 1534).all (C18.nodeOK G18) = true :=
  all_comb q80_30 p80_31 (by norm_num) (by norm_num)

theorem q80_32 : (List.range' 50687 1574).all (C18.nodeOK G18) = true :=
  all_comb q80_31 p80_32 (by norm_num) (by norm_num)

theorem q80_33 : (List.range' 50687 1631).all (C18.nodeOK G18) = true :=
  all_comb q80_32 p80_33 (by norm_num) (by norm_num)

theorem q80_34 : (List.range' 50687 1690).all (C18.nodeOK G18) = true :=
  all_comb q80_33 p80_34 (by norm_num) (by norm_num)

theorem q80_35 : (List.range' 50687 1742).all (C18.nodeOK G18) = true :=
  all_comb q80_34 p80_35 (by norm_num) (by norm_num)

theorem q80_36 : (List.range' 50687 1803).all (C18.nodeOK G18) = true :=
  all_comb q80_35 p80_36 (by norm_num) (by norm_num)

theorem q80_37 : (List.range' 50687 1861).all (C18.nodeOK G18) = true :=
  all_comb q80_36 p80_37 (by norm_num) (by norm_num)

theorem q80_38 : (List.range' 50687 1919).all (C18.nodeOK G18) = true :=
  all_comb q80_37 p80_38 (by norm_num) (by norm_num)

theorem q80_39 : (List.range' 50687 1979).all (C18.nodeOK G18) = true :=
  all_comb q80_38 p80_39 (by norm_num) (by norm_num)

theorem q80_40 : (List.range' 50687 2033).all (C18.nodeOK G18) = true :=
  all_comb q80_39 p80_40 (by norm_num) (by norm_num)

theorem q80_41 : (List.range' 50687 2096).all (C18.nodeOK G18) = true :=
  all_comb q80_40 p80_41 (by norm_num) (by norm_num)

theorem q80_42 : (List.range' 50687 2143).all (C18.nodeOK G18) = true :=
  all_comb q80_41 p80_42 (by norm_num) (by norm_num)

theorem q80_43 : (List.range' 50687 2182).all (C18.nodeOK G18) = true :=
  all_comb q80_42 p80_43 (by norm_num) (by norm_num)

theorem q80_44 : (List.range' 50687 2244).all (C18.nodeOK G18) = true :=
  all_comb q80_43 p80_44 (by norm_num) (by norm_num)

theorem q80_45 : (List.range' 50687 2299).all (C18.nodeOK G18) = true :=
  all_comb q80_44 p80_45 (by norm_num) (by norm_num)

theorem q80_46 : (List.range' 50687 2336).all (C18.nodeOK G18) = true :=
  all_comb q80_45 p80_46 (by norm_num) (by norm_num)

theorem q80_47 : (List.range' 50687 2385).all (C18.nodeOK G18) = true :=
  all_comb q80_46 p80_47 (by norm_num) (by norm_num)

theorem ok80 : (List.range' 50687 2385).all (C18.nodeOK G18) = true :=
  q80_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
