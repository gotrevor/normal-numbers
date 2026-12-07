/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 23179..24204. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p25_0 : (List.range' 23179 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_1 : (List.range' 23199 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_2 : (List.range' 23212 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_3 : (List.range' 23222 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_4 : (List.range' 23246 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_5 : (List.range' 23260 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_6 : (List.range' 23280 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_7 : (List.range' 23297 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_8 : (List.range' 23318 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_9 : (List.range' 23351 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_10 : (List.range' 23392 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_11 : (List.range' 23413 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_12 : (List.range' 23436 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_13 : (List.range' 23468 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_14 : (List.range' 23502 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_15 : (List.range' 23541 43).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_16 : (List.range' 23584 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_17 : (List.range' 23585 1).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_18 : (List.range' 23586 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_19 : (List.range' 23589 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_20 : (List.range' 23619 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_21 : (List.range' 23636 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_22 : (List.range' 23675 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_23 : (List.range' 23695 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_24 : (List.range' 23710 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_25 : (List.range' 23736 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_26 : (List.range' 23757 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_27 : (List.range' 23774 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_28 : (List.range' 23780 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_29 : (List.range' 23811 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_30 : (List.range' 23831 34).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_31 : (List.range' 23865 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_32 : (List.range' 23880 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_33 : (List.range' 23889 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_34 : (List.range' 23904 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_35 : (List.range' 23925 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_36 : (List.range' 23944 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_37 : (List.range' 23960 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_38 : (List.range' 23981 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_39 : (List.range' 24010 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_40 : (List.range' 24030 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_41 : (List.range' 24063 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_42 : (List.range' 24091 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_43 : (List.range' 24123 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_44 : (List.range' 24134 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_45 : (List.range' 24157 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p25_46 : (List.range' 24182 23).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q25_0 : (List.range' 23179 20).all (C15.nodeOK G15) = true :=
  p25_0

theorem q25_1 : (List.range' 23179 33).all (C15.nodeOK G15) = true :=
  all_comb q25_0 p25_1 (by norm_num) (by norm_num)

theorem q25_2 : (List.range' 23179 43).all (C15.nodeOK G15) = true :=
  all_comb q25_1 p25_2 (by norm_num) (by norm_num)

theorem q25_3 : (List.range' 23179 67).all (C15.nodeOK G15) = true :=
  all_comb q25_2 p25_3 (by norm_num) (by norm_num)

theorem q25_4 : (List.range' 23179 81).all (C15.nodeOK G15) = true :=
  all_comb q25_3 p25_4 (by norm_num) (by norm_num)

theorem q25_5 : (List.range' 23179 101).all (C15.nodeOK G15) = true :=
  all_comb q25_4 p25_5 (by norm_num) (by norm_num)

theorem q25_6 : (List.range' 23179 118).all (C15.nodeOK G15) = true :=
  all_comb q25_5 p25_6 (by norm_num) (by norm_num)

theorem q25_7 : (List.range' 23179 139).all (C15.nodeOK G15) = true :=
  all_comb q25_6 p25_7 (by norm_num) (by norm_num)

theorem q25_8 : (List.range' 23179 172).all (C15.nodeOK G15) = true :=
  all_comb q25_7 p25_8 (by norm_num) (by norm_num)

theorem q25_9 : (List.range' 23179 213).all (C15.nodeOK G15) = true :=
  all_comb q25_8 p25_9 (by norm_num) (by norm_num)

theorem q25_10 : (List.range' 23179 234).all (C15.nodeOK G15) = true :=
  all_comb q25_9 p25_10 (by norm_num) (by norm_num)

theorem q25_11 : (List.range' 23179 257).all (C15.nodeOK G15) = true :=
  all_comb q25_10 p25_11 (by norm_num) (by norm_num)

theorem q25_12 : (List.range' 23179 289).all (C15.nodeOK G15) = true :=
  all_comb q25_11 p25_12 (by norm_num) (by norm_num)

theorem q25_13 : (List.range' 23179 323).all (C15.nodeOK G15) = true :=
  all_comb q25_12 p25_13 (by norm_num) (by norm_num)

theorem q25_14 : (List.range' 23179 362).all (C15.nodeOK G15) = true :=
  all_comb q25_13 p25_14 (by norm_num) (by norm_num)

theorem q25_15 : (List.range' 23179 405).all (C15.nodeOK G15) = true :=
  all_comb q25_14 p25_15 (by norm_num) (by norm_num)

theorem q25_16 : (List.range' 23179 406).all (C15.nodeOK G15) = true :=
  all_comb q25_15 p25_16 (by norm_num) (by norm_num)

theorem q25_17 : (List.range' 23179 407).all (C15.nodeOK G15) = true :=
  all_comb q25_16 p25_17 (by norm_num) (by norm_num)

theorem q25_18 : (List.range' 23179 410).all (C15.nodeOK G15) = true :=
  all_comb q25_17 p25_18 (by norm_num) (by norm_num)

theorem q25_19 : (List.range' 23179 440).all (C15.nodeOK G15) = true :=
  all_comb q25_18 p25_19 (by norm_num) (by norm_num)

theorem q25_20 : (List.range' 23179 457).all (C15.nodeOK G15) = true :=
  all_comb q25_19 p25_20 (by norm_num) (by norm_num)

theorem q25_21 : (List.range' 23179 496).all (C15.nodeOK G15) = true :=
  all_comb q25_20 p25_21 (by norm_num) (by norm_num)

theorem q25_22 : (List.range' 23179 516).all (C15.nodeOK G15) = true :=
  all_comb q25_21 p25_22 (by norm_num) (by norm_num)

theorem q25_23 : (List.range' 23179 531).all (C15.nodeOK G15) = true :=
  all_comb q25_22 p25_23 (by norm_num) (by norm_num)

theorem q25_24 : (List.range' 23179 557).all (C15.nodeOK G15) = true :=
  all_comb q25_23 p25_24 (by norm_num) (by norm_num)

theorem q25_25 : (List.range' 23179 578).all (C15.nodeOK G15) = true :=
  all_comb q25_24 p25_25 (by norm_num) (by norm_num)

theorem q25_26 : (List.range' 23179 595).all (C15.nodeOK G15) = true :=
  all_comb q25_25 p25_26 (by norm_num) (by norm_num)

theorem q25_27 : (List.range' 23179 601).all (C15.nodeOK G15) = true :=
  all_comb q25_26 p25_27 (by norm_num) (by norm_num)

theorem q25_28 : (List.range' 23179 632).all (C15.nodeOK G15) = true :=
  all_comb q25_27 p25_28 (by norm_num) (by norm_num)

theorem q25_29 : (List.range' 23179 652).all (C15.nodeOK G15) = true :=
  all_comb q25_28 p25_29 (by norm_num) (by norm_num)

theorem q25_30 : (List.range' 23179 686).all (C15.nodeOK G15) = true :=
  all_comb q25_29 p25_30 (by norm_num) (by norm_num)

theorem q25_31 : (List.range' 23179 701).all (C15.nodeOK G15) = true :=
  all_comb q25_30 p25_31 (by norm_num) (by norm_num)

theorem q25_32 : (List.range' 23179 710).all (C15.nodeOK G15) = true :=
  all_comb q25_31 p25_32 (by norm_num) (by norm_num)

theorem q25_33 : (List.range' 23179 725).all (C15.nodeOK G15) = true :=
  all_comb q25_32 p25_33 (by norm_num) (by norm_num)

theorem q25_34 : (List.range' 23179 746).all (C15.nodeOK G15) = true :=
  all_comb q25_33 p25_34 (by norm_num) (by norm_num)

theorem q25_35 : (List.range' 23179 765).all (C15.nodeOK G15) = true :=
  all_comb q25_34 p25_35 (by norm_num) (by norm_num)

theorem q25_36 : (List.range' 23179 781).all (C15.nodeOK G15) = true :=
  all_comb q25_35 p25_36 (by norm_num) (by norm_num)

theorem q25_37 : (List.range' 23179 802).all (C15.nodeOK G15) = true :=
  all_comb q25_36 p25_37 (by norm_num) (by norm_num)

theorem q25_38 : (List.range' 23179 831).all (C15.nodeOK G15) = true :=
  all_comb q25_37 p25_38 (by norm_num) (by norm_num)

theorem q25_39 : (List.range' 23179 851).all (C15.nodeOK G15) = true :=
  all_comb q25_38 p25_39 (by norm_num) (by norm_num)

theorem q25_40 : (List.range' 23179 884).all (C15.nodeOK G15) = true :=
  all_comb q25_39 p25_40 (by norm_num) (by norm_num)

theorem q25_41 : (List.range' 23179 912).all (C15.nodeOK G15) = true :=
  all_comb q25_40 p25_41 (by norm_num) (by norm_num)

theorem q25_42 : (List.range' 23179 944).all (C15.nodeOK G15) = true :=
  all_comb q25_41 p25_42 (by norm_num) (by norm_num)

theorem q25_43 : (List.range' 23179 955).all (C15.nodeOK G15) = true :=
  all_comb q25_42 p25_43 (by norm_num) (by norm_num)

theorem q25_44 : (List.range' 23179 978).all (C15.nodeOK G15) = true :=
  all_comb q25_43 p25_44 (by norm_num) (by norm_num)

theorem q25_45 : (List.range' 23179 1003).all (C15.nodeOK G15) = true :=
  all_comb q25_44 p25_45 (by norm_num) (by norm_num)

theorem q25_46 : (List.range' 23179 1026).all (C15.nodeOK G15) = true :=
  all_comb q25_45 p25_46 (by norm_num) (by norm_num)

theorem ok25 : (List.range' 23179 1026).all (C15.nodeOK G15) = true :=
  q25_46

end NormalNumbers.SqrtTwoRoutes.RunBudget15
