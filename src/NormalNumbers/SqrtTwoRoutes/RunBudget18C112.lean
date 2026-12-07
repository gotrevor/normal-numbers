/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 124731..127119. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p112_0 : (List.range' 124731 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_1 : (List.range' 124800 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_2 : (List.range' 124841 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_3 : (List.range' 124907 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_4 : (List.range' 124955 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_5 : (List.range' 125001 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_6 : (List.range' 125058 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_7 : (List.range' 125110 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_8 : (List.range' 125165 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_9 : (List.range' 125226 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_10 : (List.range' 125265 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_11 : (List.range' 125294 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_12 : (List.range' 125356 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_13 : (List.range' 125425 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_14 : (List.range' 125483 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_15 : (List.range' 125552 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_16 : (List.range' 125615 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_17 : (List.range' 125676 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_18 : (List.range' 125741 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_19 : (List.range' 125778 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_20 : (List.range' 125840 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_21 : (List.range' 125906 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_22 : (List.range' 125978 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_23 : (List.range' 126033 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_24 : (List.range' 126108 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_25 : (List.range' 126176 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_26 : (List.range' 126242 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_27 : (List.range' 126285 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_28 : (List.range' 126333 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_29 : (List.range' 126390 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_30 : (List.range' 126415 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_31 : (List.range' 126437 16).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_32 : (List.range' 126453 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_33 : (List.range' 126499 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_34 : (List.range' 126521 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_35 : (List.range' 126565 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_36 : (List.range' 126602 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_37 : (List.range' 126632 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_38 : (List.range' 126686 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_39 : (List.range' 126751 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_40 : (List.range' 126822 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_41 : (List.range' 126879 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_42 : (List.range' 126914 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_43 : (List.range' 126961 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_44 : (List.range' 126991 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_45 : (List.range' 127035 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_46 : (List.range' 127061 19).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p112_47 : (List.range' 127080 40).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q112_0 : (List.range' 124731 69).all (C18.nodeOK G18) = true :=
  p112_0

theorem q112_1 : (List.range' 124731 110).all (C18.nodeOK G18) = true :=
  all_comb q112_0 p112_1 (by norm_num) (by norm_num)

theorem q112_2 : (List.range' 124731 176).all (C18.nodeOK G18) = true :=
  all_comb q112_1 p112_2 (by norm_num) (by norm_num)

theorem q112_3 : (List.range' 124731 224).all (C18.nodeOK G18) = true :=
  all_comb q112_2 p112_3 (by norm_num) (by norm_num)

theorem q112_4 : (List.range' 124731 270).all (C18.nodeOK G18) = true :=
  all_comb q112_3 p112_4 (by norm_num) (by norm_num)

theorem q112_5 : (List.range' 124731 327).all (C18.nodeOK G18) = true :=
  all_comb q112_4 p112_5 (by norm_num) (by norm_num)

theorem q112_6 : (List.range' 124731 379).all (C18.nodeOK G18) = true :=
  all_comb q112_5 p112_6 (by norm_num) (by norm_num)

theorem q112_7 : (List.range' 124731 434).all (C18.nodeOK G18) = true :=
  all_comb q112_6 p112_7 (by norm_num) (by norm_num)

theorem q112_8 : (List.range' 124731 495).all (C18.nodeOK G18) = true :=
  all_comb q112_7 p112_8 (by norm_num) (by norm_num)

theorem q112_9 : (List.range' 124731 534).all (C18.nodeOK G18) = true :=
  all_comb q112_8 p112_9 (by norm_num) (by norm_num)

theorem q112_10 : (List.range' 124731 563).all (C18.nodeOK G18) = true :=
  all_comb q112_9 p112_10 (by norm_num) (by norm_num)

theorem q112_11 : (List.range' 124731 625).all (C18.nodeOK G18) = true :=
  all_comb q112_10 p112_11 (by norm_num) (by norm_num)

theorem q112_12 : (List.range' 124731 694).all (C18.nodeOK G18) = true :=
  all_comb q112_11 p112_12 (by norm_num) (by norm_num)

theorem q112_13 : (List.range' 124731 752).all (C18.nodeOK G18) = true :=
  all_comb q112_12 p112_13 (by norm_num) (by norm_num)

theorem q112_14 : (List.range' 124731 821).all (C18.nodeOK G18) = true :=
  all_comb q112_13 p112_14 (by norm_num) (by norm_num)

theorem q112_15 : (List.range' 124731 884).all (C18.nodeOK G18) = true :=
  all_comb q112_14 p112_15 (by norm_num) (by norm_num)

theorem q112_16 : (List.range' 124731 945).all (C18.nodeOK G18) = true :=
  all_comb q112_15 p112_16 (by norm_num) (by norm_num)

theorem q112_17 : (List.range' 124731 1010).all (C18.nodeOK G18) = true :=
  all_comb q112_16 p112_17 (by norm_num) (by norm_num)

theorem q112_18 : (List.range' 124731 1047).all (C18.nodeOK G18) = true :=
  all_comb q112_17 p112_18 (by norm_num) (by norm_num)

theorem q112_19 : (List.range' 124731 1109).all (C18.nodeOK G18) = true :=
  all_comb q112_18 p112_19 (by norm_num) (by norm_num)

theorem q112_20 : (List.range' 124731 1175).all (C18.nodeOK G18) = true :=
  all_comb q112_19 p112_20 (by norm_num) (by norm_num)

theorem q112_21 : (List.range' 124731 1247).all (C18.nodeOK G18) = true :=
  all_comb q112_20 p112_21 (by norm_num) (by norm_num)

theorem q112_22 : (List.range' 124731 1302).all (C18.nodeOK G18) = true :=
  all_comb q112_21 p112_22 (by norm_num) (by norm_num)

theorem q112_23 : (List.range' 124731 1377).all (C18.nodeOK G18) = true :=
  all_comb q112_22 p112_23 (by norm_num) (by norm_num)

theorem q112_24 : (List.range' 124731 1445).all (C18.nodeOK G18) = true :=
  all_comb q112_23 p112_24 (by norm_num) (by norm_num)

theorem q112_25 : (List.range' 124731 1511).all (C18.nodeOK G18) = true :=
  all_comb q112_24 p112_25 (by norm_num) (by norm_num)

theorem q112_26 : (List.range' 124731 1554).all (C18.nodeOK G18) = true :=
  all_comb q112_25 p112_26 (by norm_num) (by norm_num)

theorem q112_27 : (List.range' 124731 1602).all (C18.nodeOK G18) = true :=
  all_comb q112_26 p112_27 (by norm_num) (by norm_num)

theorem q112_28 : (List.range' 124731 1659).all (C18.nodeOK G18) = true :=
  all_comb q112_27 p112_28 (by norm_num) (by norm_num)

theorem q112_29 : (List.range' 124731 1684).all (C18.nodeOK G18) = true :=
  all_comb q112_28 p112_29 (by norm_num) (by norm_num)

theorem q112_30 : (List.range' 124731 1706).all (C18.nodeOK G18) = true :=
  all_comb q112_29 p112_30 (by norm_num) (by norm_num)

theorem q112_31 : (List.range' 124731 1722).all (C18.nodeOK G18) = true :=
  all_comb q112_30 p112_31 (by norm_num) (by norm_num)

theorem q112_32 : (List.range' 124731 1768).all (C18.nodeOK G18) = true :=
  all_comb q112_31 p112_32 (by norm_num) (by norm_num)

theorem q112_33 : (List.range' 124731 1790).all (C18.nodeOK G18) = true :=
  all_comb q112_32 p112_33 (by norm_num) (by norm_num)

theorem q112_34 : (List.range' 124731 1834).all (C18.nodeOK G18) = true :=
  all_comb q112_33 p112_34 (by norm_num) (by norm_num)

theorem q112_35 : (List.range' 124731 1871).all (C18.nodeOK G18) = true :=
  all_comb q112_34 p112_35 (by norm_num) (by norm_num)

theorem q112_36 : (List.range' 124731 1901).all (C18.nodeOK G18) = true :=
  all_comb q112_35 p112_36 (by norm_num) (by norm_num)

theorem q112_37 : (List.range' 124731 1955).all (C18.nodeOK G18) = true :=
  all_comb q112_36 p112_37 (by norm_num) (by norm_num)

theorem q112_38 : (List.range' 124731 2020).all (C18.nodeOK G18) = true :=
  all_comb q112_37 p112_38 (by norm_num) (by norm_num)

theorem q112_39 : (List.range' 124731 2091).all (C18.nodeOK G18) = true :=
  all_comb q112_38 p112_39 (by norm_num) (by norm_num)

theorem q112_40 : (List.range' 124731 2148).all (C18.nodeOK G18) = true :=
  all_comb q112_39 p112_40 (by norm_num) (by norm_num)

theorem q112_41 : (List.range' 124731 2183).all (C18.nodeOK G18) = true :=
  all_comb q112_40 p112_41 (by norm_num) (by norm_num)

theorem q112_42 : (List.range' 124731 2230).all (C18.nodeOK G18) = true :=
  all_comb q112_41 p112_42 (by norm_num) (by norm_num)

theorem q112_43 : (List.range' 124731 2260).all (C18.nodeOK G18) = true :=
  all_comb q112_42 p112_43 (by norm_num) (by norm_num)

theorem q112_44 : (List.range' 124731 2304).all (C18.nodeOK G18) = true :=
  all_comb q112_43 p112_44 (by norm_num) (by norm_num)

theorem q112_45 : (List.range' 124731 2330).all (C18.nodeOK G18) = true :=
  all_comb q112_44 p112_45 (by norm_num) (by norm_num)

theorem q112_46 : (List.range' 124731 2349).all (C18.nodeOK G18) = true :=
  all_comb q112_45 p112_46 (by norm_num) (by norm_num)

theorem q112_47 : (List.range' 124731 2389).all (C18.nodeOK G18) = true :=
  all_comb q112_46 p112_47 (by norm_num) (by norm_num)

theorem ok112 : (List.range' 124731 2389).all (C18.nodeOK G18) = true :=
  q112_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
