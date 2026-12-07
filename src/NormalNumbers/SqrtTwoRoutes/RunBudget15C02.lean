/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 1220..2117. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p02_0 : (List.range' 1220 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_1 : (List.range' 1240 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_2 : (List.range' 1264 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_3 : (List.range' 1284 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_4 : (List.range' 1298 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_5 : (List.range' 1315 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_6 : (List.range' 1341 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_7 : (List.range' 1356 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_8 : (List.range' 1372 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_9 : (List.range' 1384 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_10 : (List.range' 1405 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_11 : (List.range' 1423 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_12 : (List.range' 1437 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_13 : (List.range' 1460 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_14 : (List.range' 1478 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_15 : (List.range' 1494 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_16 : (List.range' 1523 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_17 : (List.range' 1533 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_18 : (List.range' 1557 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_19 : (List.range' 1582 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_20 : (List.range' 1606 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_21 : (List.range' 1623 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_22 : (List.range' 1639 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_23 : (List.range' 1649 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_24 : (List.range' 1667 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_25 : (List.range' 1691 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_26 : (List.range' 1705 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_27 : (List.range' 1722 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_28 : (List.range' 1741 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_29 : (List.range' 1753 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_30 : (List.range' 1770 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_31 : (List.range' 1791 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_32 : (List.range' 1817 2).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_33 : (List.range' 1819 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_34 : (List.range' 1834 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_35 : (List.range' 1858 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_36 : (List.range' 1872 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_37 : (List.range' 1887 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_38 : (List.range' 1900 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_39 : (List.range' 1918 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_40 : (List.range' 1932 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_41 : (List.range' 1955 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_42 : (List.range' 1974 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_43 : (List.range' 1995 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_44 : (List.range' 2015 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_45 : (List.range' 2032 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_46 : (List.range' 2048 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_47 : (List.range' 2061 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_48 : (List.range' 2102 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_49 : (List.range' 2110 8).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q02_0 : (List.range' 1220 20).all (C15.nodeOK G15) = true :=
  p02_0

theorem q02_1 : (List.range' 1220 44).all (C15.nodeOK G15) = true :=
  all_comb q02_0 p02_1 (by norm_num) (by norm_num)

theorem q02_2 : (List.range' 1220 64).all (C15.nodeOK G15) = true :=
  all_comb q02_1 p02_2 (by norm_num) (by norm_num)

theorem q02_3 : (List.range' 1220 78).all (C15.nodeOK G15) = true :=
  all_comb q02_2 p02_3 (by norm_num) (by norm_num)

theorem q02_4 : (List.range' 1220 95).all (C15.nodeOK G15) = true :=
  all_comb q02_3 p02_4 (by norm_num) (by norm_num)

theorem q02_5 : (List.range' 1220 121).all (C15.nodeOK G15) = true :=
  all_comb q02_4 p02_5 (by norm_num) (by norm_num)

theorem q02_6 : (List.range' 1220 136).all (C15.nodeOK G15) = true :=
  all_comb q02_5 p02_6 (by norm_num) (by norm_num)

theorem q02_7 : (List.range' 1220 152).all (C15.nodeOK G15) = true :=
  all_comb q02_6 p02_7 (by norm_num) (by norm_num)

theorem q02_8 : (List.range' 1220 164).all (C15.nodeOK G15) = true :=
  all_comb q02_7 p02_8 (by norm_num) (by norm_num)

theorem q02_9 : (List.range' 1220 185).all (C15.nodeOK G15) = true :=
  all_comb q02_8 p02_9 (by norm_num) (by norm_num)

theorem q02_10 : (List.range' 1220 203).all (C15.nodeOK G15) = true :=
  all_comb q02_9 p02_10 (by norm_num) (by norm_num)

theorem q02_11 : (List.range' 1220 217).all (C15.nodeOK G15) = true :=
  all_comb q02_10 p02_11 (by norm_num) (by norm_num)

theorem q02_12 : (List.range' 1220 240).all (C15.nodeOK G15) = true :=
  all_comb q02_11 p02_12 (by norm_num) (by norm_num)

theorem q02_13 : (List.range' 1220 258).all (C15.nodeOK G15) = true :=
  all_comb q02_12 p02_13 (by norm_num) (by norm_num)

theorem q02_14 : (List.range' 1220 274).all (C15.nodeOK G15) = true :=
  all_comb q02_13 p02_14 (by norm_num) (by norm_num)

theorem q02_15 : (List.range' 1220 303).all (C15.nodeOK G15) = true :=
  all_comb q02_14 p02_15 (by norm_num) (by norm_num)

theorem q02_16 : (List.range' 1220 313).all (C15.nodeOK G15) = true :=
  all_comb q02_15 p02_16 (by norm_num) (by norm_num)

theorem q02_17 : (List.range' 1220 337).all (C15.nodeOK G15) = true :=
  all_comb q02_16 p02_17 (by norm_num) (by norm_num)

theorem q02_18 : (List.range' 1220 362).all (C15.nodeOK G15) = true :=
  all_comb q02_17 p02_18 (by norm_num) (by norm_num)

theorem q02_19 : (List.range' 1220 386).all (C15.nodeOK G15) = true :=
  all_comb q02_18 p02_19 (by norm_num) (by norm_num)

theorem q02_20 : (List.range' 1220 403).all (C15.nodeOK G15) = true :=
  all_comb q02_19 p02_20 (by norm_num) (by norm_num)

theorem q02_21 : (List.range' 1220 419).all (C15.nodeOK G15) = true :=
  all_comb q02_20 p02_21 (by norm_num) (by norm_num)

theorem q02_22 : (List.range' 1220 429).all (C15.nodeOK G15) = true :=
  all_comb q02_21 p02_22 (by norm_num) (by norm_num)

theorem q02_23 : (List.range' 1220 447).all (C15.nodeOK G15) = true :=
  all_comb q02_22 p02_23 (by norm_num) (by norm_num)

theorem q02_24 : (List.range' 1220 471).all (C15.nodeOK G15) = true :=
  all_comb q02_23 p02_24 (by norm_num) (by norm_num)

theorem q02_25 : (List.range' 1220 485).all (C15.nodeOK G15) = true :=
  all_comb q02_24 p02_25 (by norm_num) (by norm_num)

theorem q02_26 : (List.range' 1220 502).all (C15.nodeOK G15) = true :=
  all_comb q02_25 p02_26 (by norm_num) (by norm_num)

theorem q02_27 : (List.range' 1220 521).all (C15.nodeOK G15) = true :=
  all_comb q02_26 p02_27 (by norm_num) (by norm_num)

theorem q02_28 : (List.range' 1220 533).all (C15.nodeOK G15) = true :=
  all_comb q02_27 p02_28 (by norm_num) (by norm_num)

theorem q02_29 : (List.range' 1220 550).all (C15.nodeOK G15) = true :=
  all_comb q02_28 p02_29 (by norm_num) (by norm_num)

theorem q02_30 : (List.range' 1220 571).all (C15.nodeOK G15) = true :=
  all_comb q02_29 p02_30 (by norm_num) (by norm_num)

theorem q02_31 : (List.range' 1220 597).all (C15.nodeOK G15) = true :=
  all_comb q02_30 p02_31 (by norm_num) (by norm_num)

theorem q02_32 : (List.range' 1220 599).all (C15.nodeOK G15) = true :=
  all_comb q02_31 p02_32 (by norm_num) (by norm_num)

theorem q02_33 : (List.range' 1220 614).all (C15.nodeOK G15) = true :=
  all_comb q02_32 p02_33 (by norm_num) (by norm_num)

theorem q02_34 : (List.range' 1220 638).all (C15.nodeOK G15) = true :=
  all_comb q02_33 p02_34 (by norm_num) (by norm_num)

theorem q02_35 : (List.range' 1220 652).all (C15.nodeOK G15) = true :=
  all_comb q02_34 p02_35 (by norm_num) (by norm_num)

theorem q02_36 : (List.range' 1220 667).all (C15.nodeOK G15) = true :=
  all_comb q02_35 p02_36 (by norm_num) (by norm_num)

theorem q02_37 : (List.range' 1220 680).all (C15.nodeOK G15) = true :=
  all_comb q02_36 p02_37 (by norm_num) (by norm_num)

theorem q02_38 : (List.range' 1220 698).all (C15.nodeOK G15) = true :=
  all_comb q02_37 p02_38 (by norm_num) (by norm_num)

theorem q02_39 : (List.range' 1220 712).all (C15.nodeOK G15) = true :=
  all_comb q02_38 p02_39 (by norm_num) (by norm_num)

theorem q02_40 : (List.range' 1220 735).all (C15.nodeOK G15) = true :=
  all_comb q02_39 p02_40 (by norm_num) (by norm_num)

theorem q02_41 : (List.range' 1220 754).all (C15.nodeOK G15) = true :=
  all_comb q02_40 p02_41 (by norm_num) (by norm_num)

theorem q02_42 : (List.range' 1220 775).all (C15.nodeOK G15) = true :=
  all_comb q02_41 p02_42 (by norm_num) (by norm_num)

theorem q02_43 : (List.range' 1220 795).all (C15.nodeOK G15) = true :=
  all_comb q02_42 p02_43 (by norm_num) (by norm_num)

theorem q02_44 : (List.range' 1220 812).all (C15.nodeOK G15) = true :=
  all_comb q02_43 p02_44 (by norm_num) (by norm_num)

theorem q02_45 : (List.range' 1220 828).all (C15.nodeOK G15) = true :=
  all_comb q02_44 p02_45 (by norm_num) (by norm_num)

theorem q02_46 : (List.range' 1220 841).all (C15.nodeOK G15) = true :=
  all_comb q02_45 p02_46 (by norm_num) (by norm_num)

theorem q02_47 : (List.range' 1220 882).all (C15.nodeOK G15) = true :=
  all_comb q02_46 p02_47 (by norm_num) (by norm_num)

theorem q02_48 : (List.range' 1220 890).all (C15.nodeOK G15) = true :=
  all_comb q02_47 p02_48 (by norm_num) (by norm_num)

theorem q02_49 : (List.range' 1220 898).all (C15.nodeOK G15) = true :=
  all_comb q02_48 p02_49 (by norm_num) (by norm_num)

theorem ok02 : (List.range' 1220 898).all (C15.nodeOK G15) = true :=
  q02_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
