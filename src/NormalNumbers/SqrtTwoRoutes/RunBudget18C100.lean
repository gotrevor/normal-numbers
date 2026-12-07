/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 96474..98466. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p100_0 : (List.range' 96474 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_1 : (List.range' 96519 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_2 : (List.range' 96567 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_3 : (List.range' 96602 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_4 : (List.range' 96651 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_5 : (List.range' 96698 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_6 : (List.range' 96725 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_7 : (List.range' 96761 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_8 : (List.range' 96802 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_9 : (List.range' 96843 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_10 : (List.range' 96874 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_11 : (List.range' 96914 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_12 : (List.range' 96944 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_13 : (List.range' 96991 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_14 : (List.range' 97033 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_15 : (List.range' 97076 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_16 : (List.range' 97122 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_17 : (List.range' 97168 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_18 : (List.range' 97207 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_19 : (List.range' 97242 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_20 : (List.range' 97296 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_21 : (List.range' 97347 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_22 : (List.range' 97400 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_23 : (List.range' 97452 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_24 : (List.range' 97497 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_25 : (List.range' 97528 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_26 : (List.range' 97571 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_27 : (List.range' 97603 17).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_28 : (List.range' 97620 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_29 : (List.range' 97643 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_30 : (List.range' 97686 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_31 : (List.range' 97715 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_32 : (List.range' 97760 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_33 : (List.range' 97805 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_34 : (List.range' 97842 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_35 : (List.range' 97887 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_36 : (List.range' 97917 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_37 : (List.range' 97948 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_38 : (List.range' 98004 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_39 : (List.range' 98042 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_40 : (List.range' 98081 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_41 : (List.range' 98126 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_42 : (List.range' 98167 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_43 : (List.range' 98207 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_44 : (List.range' 98268 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_45 : (List.range' 98322 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_46 : (List.range' 98366 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p100_47 : (List.range' 98408 59).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q100_0 : (List.range' 96474 45).all (C18.nodeOK G18) = true :=
  p100_0

theorem q100_1 : (List.range' 96474 93).all (C18.nodeOK G18) = true :=
  all_comb q100_0 p100_1 (by norm_num) (by norm_num)

theorem q100_2 : (List.range' 96474 128).all (C18.nodeOK G18) = true :=
  all_comb q100_1 p100_2 (by norm_num) (by norm_num)

theorem q100_3 : (List.range' 96474 177).all (C18.nodeOK G18) = true :=
  all_comb q100_2 p100_3 (by norm_num) (by norm_num)

theorem q100_4 : (List.range' 96474 224).all (C18.nodeOK G18) = true :=
  all_comb q100_3 p100_4 (by norm_num) (by norm_num)

theorem q100_5 : (List.range' 96474 251).all (C18.nodeOK G18) = true :=
  all_comb q100_4 p100_5 (by norm_num) (by norm_num)

theorem q100_6 : (List.range' 96474 287).all (C18.nodeOK G18) = true :=
  all_comb q100_5 p100_6 (by norm_num) (by norm_num)

theorem q100_7 : (List.range' 96474 328).all (C18.nodeOK G18) = true :=
  all_comb q100_6 p100_7 (by norm_num) (by norm_num)

theorem q100_8 : (List.range' 96474 369).all (C18.nodeOK G18) = true :=
  all_comb q100_7 p100_8 (by norm_num) (by norm_num)

theorem q100_9 : (List.range' 96474 400).all (C18.nodeOK G18) = true :=
  all_comb q100_8 p100_9 (by norm_num) (by norm_num)

theorem q100_10 : (List.range' 96474 440).all (C18.nodeOK G18) = true :=
  all_comb q100_9 p100_10 (by norm_num) (by norm_num)

theorem q100_11 : (List.range' 96474 470).all (C18.nodeOK G18) = true :=
  all_comb q100_10 p100_11 (by norm_num) (by norm_num)

theorem q100_12 : (List.range' 96474 517).all (C18.nodeOK G18) = true :=
  all_comb q100_11 p100_12 (by norm_num) (by norm_num)

theorem q100_13 : (List.range' 96474 559).all (C18.nodeOK G18) = true :=
  all_comb q100_12 p100_13 (by norm_num) (by norm_num)

theorem q100_14 : (List.range' 96474 602).all (C18.nodeOK G18) = true :=
  all_comb q100_13 p100_14 (by norm_num) (by norm_num)

theorem q100_15 : (List.range' 96474 648).all (C18.nodeOK G18) = true :=
  all_comb q100_14 p100_15 (by norm_num) (by norm_num)

theorem q100_16 : (List.range' 96474 694).all (C18.nodeOK G18) = true :=
  all_comb q100_15 p100_16 (by norm_num) (by norm_num)

theorem q100_17 : (List.range' 96474 733).all (C18.nodeOK G18) = true :=
  all_comb q100_16 p100_17 (by norm_num) (by norm_num)

theorem q100_18 : (List.range' 96474 768).all (C18.nodeOK G18) = true :=
  all_comb q100_17 p100_18 (by norm_num) (by norm_num)

theorem q100_19 : (List.range' 96474 822).all (C18.nodeOK G18) = true :=
  all_comb q100_18 p100_19 (by norm_num) (by norm_num)

theorem q100_20 : (List.range' 96474 873).all (C18.nodeOK G18) = true :=
  all_comb q100_19 p100_20 (by norm_num) (by norm_num)

theorem q100_21 : (List.range' 96474 926).all (C18.nodeOK G18) = true :=
  all_comb q100_20 p100_21 (by norm_num) (by norm_num)

theorem q100_22 : (List.range' 96474 978).all (C18.nodeOK G18) = true :=
  all_comb q100_21 p100_22 (by norm_num) (by norm_num)

theorem q100_23 : (List.range' 96474 1023).all (C18.nodeOK G18) = true :=
  all_comb q100_22 p100_23 (by norm_num) (by norm_num)

theorem q100_24 : (List.range' 96474 1054).all (C18.nodeOK G18) = true :=
  all_comb q100_23 p100_24 (by norm_num) (by norm_num)

theorem q100_25 : (List.range' 96474 1097).all (C18.nodeOK G18) = true :=
  all_comb q100_24 p100_25 (by norm_num) (by norm_num)

theorem q100_26 : (List.range' 96474 1129).all (C18.nodeOK G18) = true :=
  all_comb q100_25 p100_26 (by norm_num) (by norm_num)

theorem q100_27 : (List.range' 96474 1146).all (C18.nodeOK G18) = true :=
  all_comb q100_26 p100_27 (by norm_num) (by norm_num)

theorem q100_28 : (List.range' 96474 1169).all (C18.nodeOK G18) = true :=
  all_comb q100_27 p100_28 (by norm_num) (by norm_num)

theorem q100_29 : (List.range' 96474 1212).all (C18.nodeOK G18) = true :=
  all_comb q100_28 p100_29 (by norm_num) (by norm_num)

theorem q100_30 : (List.range' 96474 1241).all (C18.nodeOK G18) = true :=
  all_comb q100_29 p100_30 (by norm_num) (by norm_num)

theorem q100_31 : (List.range' 96474 1286).all (C18.nodeOK G18) = true :=
  all_comb q100_30 p100_31 (by norm_num) (by norm_num)

theorem q100_32 : (List.range' 96474 1331).all (C18.nodeOK G18) = true :=
  all_comb q100_31 p100_32 (by norm_num) (by norm_num)

theorem q100_33 : (List.range' 96474 1368).all (C18.nodeOK G18) = true :=
  all_comb q100_32 p100_33 (by norm_num) (by norm_num)

theorem q100_34 : (List.range' 96474 1413).all (C18.nodeOK G18) = true :=
  all_comb q100_33 p100_34 (by norm_num) (by norm_num)

theorem q100_35 : (List.range' 96474 1443).all (C18.nodeOK G18) = true :=
  all_comb q100_34 p100_35 (by norm_num) (by norm_num)

theorem q100_36 : (List.range' 96474 1474).all (C18.nodeOK G18) = true :=
  all_comb q100_35 p100_36 (by norm_num) (by norm_num)

theorem q100_37 : (List.range' 96474 1530).all (C18.nodeOK G18) = true :=
  all_comb q100_36 p100_37 (by norm_num) (by norm_num)

theorem q100_38 : (List.range' 96474 1568).all (C18.nodeOK G18) = true :=
  all_comb q100_37 p100_38 (by norm_num) (by norm_num)

theorem q100_39 : (List.range' 96474 1607).all (C18.nodeOK G18) = true :=
  all_comb q100_38 p100_39 (by norm_num) (by norm_num)

theorem q100_40 : (List.range' 96474 1652).all (C18.nodeOK G18) = true :=
  all_comb q100_39 p100_40 (by norm_num) (by norm_num)

theorem q100_41 : (List.range' 96474 1693).all (C18.nodeOK G18) = true :=
  all_comb q100_40 p100_41 (by norm_num) (by norm_num)

theorem q100_42 : (List.range' 96474 1733).all (C18.nodeOK G18) = true :=
  all_comb q100_41 p100_42 (by norm_num) (by norm_num)

theorem q100_43 : (List.range' 96474 1794).all (C18.nodeOK G18) = true :=
  all_comb q100_42 p100_43 (by norm_num) (by norm_num)

theorem q100_44 : (List.range' 96474 1848).all (C18.nodeOK G18) = true :=
  all_comb q100_43 p100_44 (by norm_num) (by norm_num)

theorem q100_45 : (List.range' 96474 1892).all (C18.nodeOK G18) = true :=
  all_comb q100_44 p100_45 (by norm_num) (by norm_num)

theorem q100_46 : (List.range' 96474 1934).all (C18.nodeOK G18) = true :=
  all_comb q100_45 p100_46 (by norm_num) (by norm_num)

theorem q100_47 : (List.range' 96474 1993).all (C18.nodeOK G18) = true :=
  all_comb q100_46 p100_47 (by norm_num) (by norm_num)

theorem ok100 : (List.range' 96474 1993).all (C18.nodeOK G18) = true :=
  q100_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
