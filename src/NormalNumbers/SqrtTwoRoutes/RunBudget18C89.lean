/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 71207..73523. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p89_0 : (List.range' 71207 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_1 : (List.range' 71251 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_2 : (List.range' 71301 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_3 : (List.range' 71362 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_4 : (List.range' 71412 28).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_5 : (List.range' 71440 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_6 : (List.range' 71491 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_7 : (List.range' 71523 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_8 : (List.range' 71550 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_9 : (List.range' 71589 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_10 : (List.range' 71623 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_11 : (List.range' 71652 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_12 : (List.range' 71691 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_13 : (List.range' 71721 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_14 : (List.range' 71759 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_15 : (List.range' 71815 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_16 : (List.range' 71880 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_17 : (List.range' 71920 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_18 : (List.range' 71964 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_19 : (List.range' 72004 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_20 : (List.range' 72054 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_21 : (List.range' 72113 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_22 : (List.range' 72157 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_23 : (List.range' 72221 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_24 : (List.range' 72286 82).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_25 : (List.range' 72368 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_26 : (List.range' 72402 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_27 : (List.range' 72468 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_28 : (List.range' 72533 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_29 : (List.range' 72589 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_30 : (List.range' 72661 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_31 : (List.range' 72707 26).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_32 : (List.range' 72733 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_33 : (List.range' 72799 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_34 : (List.range' 72843 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_35 : (List.range' 72890 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_36 : (List.range' 72945 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_37 : (List.range' 72989 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_38 : (List.range' 73024 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_39 : (List.range' 73079 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_40 : (List.range' 73117 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_41 : (List.range' 73151 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_42 : (List.range' 73188 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_43 : (List.range' 73247 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_44 : (List.range' 73288 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_45 : (List.range' 73339 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_46 : (List.range' 73392 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_47 : (List.range' 73449 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p89_48 : (List.range' 73506 18).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q89_0 : (List.range' 71207 44).all (C18.nodeOK G18) = true :=
  p89_0

theorem q89_1 : (List.range' 71207 94).all (C18.nodeOK G18) = true :=
  all_comb q89_0 p89_1 (by norm_num) (by norm_num)

theorem q89_2 : (List.range' 71207 155).all (C18.nodeOK G18) = true :=
  all_comb q89_1 p89_2 (by norm_num) (by norm_num)

theorem q89_3 : (List.range' 71207 205).all (C18.nodeOK G18) = true :=
  all_comb q89_2 p89_3 (by norm_num) (by norm_num)

theorem q89_4 : (List.range' 71207 233).all (C18.nodeOK G18) = true :=
  all_comb q89_3 p89_4 (by norm_num) (by norm_num)

theorem q89_5 : (List.range' 71207 284).all (C18.nodeOK G18) = true :=
  all_comb q89_4 p89_5 (by norm_num) (by norm_num)

theorem q89_6 : (List.range' 71207 316).all (C18.nodeOK G18) = true :=
  all_comb q89_5 p89_6 (by norm_num) (by norm_num)

theorem q89_7 : (List.range' 71207 343).all (C18.nodeOK G18) = true :=
  all_comb q89_6 p89_7 (by norm_num) (by norm_num)

theorem q89_8 : (List.range' 71207 382).all (C18.nodeOK G18) = true :=
  all_comb q89_7 p89_8 (by norm_num) (by norm_num)

theorem q89_9 : (List.range' 71207 416).all (C18.nodeOK G18) = true :=
  all_comb q89_8 p89_9 (by norm_num) (by norm_num)

theorem q89_10 : (List.range' 71207 445).all (C18.nodeOK G18) = true :=
  all_comb q89_9 p89_10 (by norm_num) (by norm_num)

theorem q89_11 : (List.range' 71207 484).all (C18.nodeOK G18) = true :=
  all_comb q89_10 p89_11 (by norm_num) (by norm_num)

theorem q89_12 : (List.range' 71207 514).all (C18.nodeOK G18) = true :=
  all_comb q89_11 p89_12 (by norm_num) (by norm_num)

theorem q89_13 : (List.range' 71207 552).all (C18.nodeOK G18) = true :=
  all_comb q89_12 p89_13 (by norm_num) (by norm_num)

theorem q89_14 : (List.range' 71207 608).all (C18.nodeOK G18) = true :=
  all_comb q89_13 p89_14 (by norm_num) (by norm_num)

theorem q89_15 : (List.range' 71207 673).all (C18.nodeOK G18) = true :=
  all_comb q89_14 p89_15 (by norm_num) (by norm_num)

theorem q89_16 : (List.range' 71207 713).all (C18.nodeOK G18) = true :=
  all_comb q89_15 p89_16 (by norm_num) (by norm_num)

theorem q89_17 : (List.range' 71207 757).all (C18.nodeOK G18) = true :=
  all_comb q89_16 p89_17 (by norm_num) (by norm_num)

theorem q89_18 : (List.range' 71207 797).all (C18.nodeOK G18) = true :=
  all_comb q89_17 p89_18 (by norm_num) (by norm_num)

theorem q89_19 : (List.range' 71207 847).all (C18.nodeOK G18) = true :=
  all_comb q89_18 p89_19 (by norm_num) (by norm_num)

theorem q89_20 : (List.range' 71207 906).all (C18.nodeOK G18) = true :=
  all_comb q89_19 p89_20 (by norm_num) (by norm_num)

theorem q89_21 : (List.range' 71207 950).all (C18.nodeOK G18) = true :=
  all_comb q89_20 p89_21 (by norm_num) (by norm_num)

theorem q89_22 : (List.range' 71207 1014).all (C18.nodeOK G18) = true :=
  all_comb q89_21 p89_22 (by norm_num) (by norm_num)

theorem q89_23 : (List.range' 71207 1079).all (C18.nodeOK G18) = true :=
  all_comb q89_22 p89_23 (by norm_num) (by norm_num)

theorem q89_24 : (List.range' 71207 1161).all (C18.nodeOK G18) = true :=
  all_comb q89_23 p89_24 (by norm_num) (by norm_num)

theorem q89_25 : (List.range' 71207 1195).all (C18.nodeOK G18) = true :=
  all_comb q89_24 p89_25 (by norm_num) (by norm_num)

theorem q89_26 : (List.range' 71207 1261).all (C18.nodeOK G18) = true :=
  all_comb q89_25 p89_26 (by norm_num) (by norm_num)

theorem q89_27 : (List.range' 71207 1326).all (C18.nodeOK G18) = true :=
  all_comb q89_26 p89_27 (by norm_num) (by norm_num)

theorem q89_28 : (List.range' 71207 1382).all (C18.nodeOK G18) = true :=
  all_comb q89_27 p89_28 (by norm_num) (by norm_num)

theorem q89_29 : (List.range' 71207 1454).all (C18.nodeOK G18) = true :=
  all_comb q89_28 p89_29 (by norm_num) (by norm_num)

theorem q89_30 : (List.range' 71207 1500).all (C18.nodeOK G18) = true :=
  all_comb q89_29 p89_30 (by norm_num) (by norm_num)

theorem q89_31 : (List.range' 71207 1526).all (C18.nodeOK G18) = true :=
  all_comb q89_30 p89_31 (by norm_num) (by norm_num)

theorem q89_32 : (List.range' 71207 1592).all (C18.nodeOK G18) = true :=
  all_comb q89_31 p89_32 (by norm_num) (by norm_num)

theorem q89_33 : (List.range' 71207 1636).all (C18.nodeOK G18) = true :=
  all_comb q89_32 p89_33 (by norm_num) (by norm_num)

theorem q89_34 : (List.range' 71207 1683).all (C18.nodeOK G18) = true :=
  all_comb q89_33 p89_34 (by norm_num) (by norm_num)

theorem q89_35 : (List.range' 71207 1738).all (C18.nodeOK G18) = true :=
  all_comb q89_34 p89_35 (by norm_num) (by norm_num)

theorem q89_36 : (List.range' 71207 1782).all (C18.nodeOK G18) = true :=
  all_comb q89_35 p89_36 (by norm_num) (by norm_num)

theorem q89_37 : (List.range' 71207 1817).all (C18.nodeOK G18) = true :=
  all_comb q89_36 p89_37 (by norm_num) (by norm_num)

theorem q89_38 : (List.range' 71207 1872).all (C18.nodeOK G18) = true :=
  all_comb q89_37 p89_38 (by norm_num) (by norm_num)

theorem q89_39 : (List.range' 71207 1910).all (C18.nodeOK G18) = true :=
  all_comb q89_38 p89_39 (by norm_num) (by norm_num)

theorem q89_40 : (List.range' 71207 1944).all (C18.nodeOK G18) = true :=
  all_comb q89_39 p89_40 (by norm_num) (by norm_num)

theorem q89_41 : (List.range' 71207 1981).all (C18.nodeOK G18) = true :=
  all_comb q89_40 p89_41 (by norm_num) (by norm_num)

theorem q89_42 : (List.range' 71207 2040).all (C18.nodeOK G18) = true :=
  all_comb q89_41 p89_42 (by norm_num) (by norm_num)

theorem q89_43 : (List.range' 71207 2081).all (C18.nodeOK G18) = true :=
  all_comb q89_42 p89_43 (by norm_num) (by norm_num)

theorem q89_44 : (List.range' 71207 2132).all (C18.nodeOK G18) = true :=
  all_comb q89_43 p89_44 (by norm_num) (by norm_num)

theorem q89_45 : (List.range' 71207 2185).all (C18.nodeOK G18) = true :=
  all_comb q89_44 p89_45 (by norm_num) (by norm_num)

theorem q89_46 : (List.range' 71207 2242).all (C18.nodeOK G18) = true :=
  all_comb q89_45 p89_46 (by norm_num) (by norm_num)

theorem q89_47 : (List.range' 71207 2299).all (C18.nodeOK G18) = true :=
  all_comb q89_46 p89_47 (by norm_num) (by norm_num)

theorem q89_48 : (List.range' 71207 2317).all (C18.nodeOK G18) = true :=
  all_comb q89_47 p89_48 (by norm_num) (by norm_num)

theorem ok89 : (List.range' 71207 2317).all (C18.nodeOK G18) = true :=
  q89_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
