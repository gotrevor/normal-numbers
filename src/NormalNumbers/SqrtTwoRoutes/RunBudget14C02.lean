/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 1131..1720. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p02_0 : (List.range' 1131 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_1 : (List.range' 1133 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_2 : (List.range' 1148 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_3 : (List.range' 1162 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_4 : (List.range' 1182 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_5 : (List.range' 1197 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_6 : (List.range' 1210 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_7 : (List.range' 1218 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_8 : (List.range' 1232 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_9 : (List.range' 1248 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_10 : (List.range' 1259 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_11 : (List.range' 1274 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_12 : (List.range' 1286 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_13 : (List.range' 1300 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_14 : (List.range' 1312 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_15 : (List.range' 1323 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_16 : (List.range' 1339 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_17 : (List.range' 1357 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_18 : (List.range' 1370 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_19 : (List.range' 1388 9).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_20 : (List.range' 1397 9).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_21 : (List.range' 1406 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_22 : (List.range' 1419 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_23 : (List.range' 1438 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_24 : (List.range' 1448 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_25 : (List.range' 1464 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_26 : (List.range' 1477 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_27 : (List.range' 1487 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_28 : (List.range' 1501 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_29 : (List.range' 1503 9).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_30 : (List.range' 1512 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_31 : (List.range' 1522 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_32 : (List.range' 1529 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_33 : (List.range' 1548 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_34 : (List.range' 1560 3).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_35 : (List.range' 1563 3).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_36 : (List.range' 1566 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_37 : (List.range' 1586 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_38 : (List.range' 1602 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_39 : (List.range' 1622 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_40 : (List.range' 1632 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_41 : (List.range' 1646 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_42 : (List.range' 1661 7).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_43 : (List.range' 1668 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_44 : (List.range' 1687 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_45 : (List.range' 1702 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p02_46 : (List.range' 1718 3).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q02_0 : (List.range' 1131 2).all (C14.nodeOK G14) = true :=
  p02_0

theorem q02_1 : (List.range' 1131 17).all (C14.nodeOK G14) = true :=
  all_comb q02_0 p02_1 (by norm_num) (by norm_num)

theorem q02_2 : (List.range' 1131 31).all (C14.nodeOK G14) = true :=
  all_comb q02_1 p02_2 (by norm_num) (by norm_num)

theorem q02_3 : (List.range' 1131 51).all (C14.nodeOK G14) = true :=
  all_comb q02_2 p02_3 (by norm_num) (by norm_num)

theorem q02_4 : (List.range' 1131 66).all (C14.nodeOK G14) = true :=
  all_comb q02_3 p02_4 (by norm_num) (by norm_num)

theorem q02_5 : (List.range' 1131 79).all (C14.nodeOK G14) = true :=
  all_comb q02_4 p02_5 (by norm_num) (by norm_num)

theorem q02_6 : (List.range' 1131 87).all (C14.nodeOK G14) = true :=
  all_comb q02_5 p02_6 (by norm_num) (by norm_num)

theorem q02_7 : (List.range' 1131 101).all (C14.nodeOK G14) = true :=
  all_comb q02_6 p02_7 (by norm_num) (by norm_num)

theorem q02_8 : (List.range' 1131 117).all (C14.nodeOK G14) = true :=
  all_comb q02_7 p02_8 (by norm_num) (by norm_num)

theorem q02_9 : (List.range' 1131 128).all (C14.nodeOK G14) = true :=
  all_comb q02_8 p02_9 (by norm_num) (by norm_num)

theorem q02_10 : (List.range' 1131 143).all (C14.nodeOK G14) = true :=
  all_comb q02_9 p02_10 (by norm_num) (by norm_num)

theorem q02_11 : (List.range' 1131 155).all (C14.nodeOK G14) = true :=
  all_comb q02_10 p02_11 (by norm_num) (by norm_num)

theorem q02_12 : (List.range' 1131 169).all (C14.nodeOK G14) = true :=
  all_comb q02_11 p02_12 (by norm_num) (by norm_num)

theorem q02_13 : (List.range' 1131 181).all (C14.nodeOK G14) = true :=
  all_comb q02_12 p02_13 (by norm_num) (by norm_num)

theorem q02_14 : (List.range' 1131 192).all (C14.nodeOK G14) = true :=
  all_comb q02_13 p02_14 (by norm_num) (by norm_num)

theorem q02_15 : (List.range' 1131 208).all (C14.nodeOK G14) = true :=
  all_comb q02_14 p02_15 (by norm_num) (by norm_num)

theorem q02_16 : (List.range' 1131 226).all (C14.nodeOK G14) = true :=
  all_comb q02_15 p02_16 (by norm_num) (by norm_num)

theorem q02_17 : (List.range' 1131 239).all (C14.nodeOK G14) = true :=
  all_comb q02_16 p02_17 (by norm_num) (by norm_num)

theorem q02_18 : (List.range' 1131 257).all (C14.nodeOK G14) = true :=
  all_comb q02_17 p02_18 (by norm_num) (by norm_num)

theorem q02_19 : (List.range' 1131 266).all (C14.nodeOK G14) = true :=
  all_comb q02_18 p02_19 (by norm_num) (by norm_num)

theorem q02_20 : (List.range' 1131 275).all (C14.nodeOK G14) = true :=
  all_comb q02_19 p02_20 (by norm_num) (by norm_num)

theorem q02_21 : (List.range' 1131 288).all (C14.nodeOK G14) = true :=
  all_comb q02_20 p02_21 (by norm_num) (by norm_num)

theorem q02_22 : (List.range' 1131 307).all (C14.nodeOK G14) = true :=
  all_comb q02_21 p02_22 (by norm_num) (by norm_num)

theorem q02_23 : (List.range' 1131 317).all (C14.nodeOK G14) = true :=
  all_comb q02_22 p02_23 (by norm_num) (by norm_num)

theorem q02_24 : (List.range' 1131 333).all (C14.nodeOK G14) = true :=
  all_comb q02_23 p02_24 (by norm_num) (by norm_num)

theorem q02_25 : (List.range' 1131 346).all (C14.nodeOK G14) = true :=
  all_comb q02_24 p02_25 (by norm_num) (by norm_num)

theorem q02_26 : (List.range' 1131 356).all (C14.nodeOK G14) = true :=
  all_comb q02_25 p02_26 (by norm_num) (by norm_num)

theorem q02_27 : (List.range' 1131 370).all (C14.nodeOK G14) = true :=
  all_comb q02_26 p02_27 (by norm_num) (by norm_num)

theorem q02_28 : (List.range' 1131 372).all (C14.nodeOK G14) = true :=
  all_comb q02_27 p02_28 (by norm_num) (by norm_num)

theorem q02_29 : (List.range' 1131 381).all (C14.nodeOK G14) = true :=
  all_comb q02_28 p02_29 (by norm_num) (by norm_num)

theorem q02_30 : (List.range' 1131 391).all (C14.nodeOK G14) = true :=
  all_comb q02_29 p02_30 (by norm_num) (by norm_num)

theorem q02_31 : (List.range' 1131 398).all (C14.nodeOK G14) = true :=
  all_comb q02_30 p02_31 (by norm_num) (by norm_num)

theorem q02_32 : (List.range' 1131 417).all (C14.nodeOK G14) = true :=
  all_comb q02_31 p02_32 (by norm_num) (by norm_num)

theorem q02_33 : (List.range' 1131 429).all (C14.nodeOK G14) = true :=
  all_comb q02_32 p02_33 (by norm_num) (by norm_num)

theorem q02_34 : (List.range' 1131 432).all (C14.nodeOK G14) = true :=
  all_comb q02_33 p02_34 (by norm_num) (by norm_num)

theorem q02_35 : (List.range' 1131 435).all (C14.nodeOK G14) = true :=
  all_comb q02_34 p02_35 (by norm_num) (by norm_num)

theorem q02_36 : (List.range' 1131 455).all (C14.nodeOK G14) = true :=
  all_comb q02_35 p02_36 (by norm_num) (by norm_num)

theorem q02_37 : (List.range' 1131 471).all (C14.nodeOK G14) = true :=
  all_comb q02_36 p02_37 (by norm_num) (by norm_num)

theorem q02_38 : (List.range' 1131 491).all (C14.nodeOK G14) = true :=
  all_comb q02_37 p02_38 (by norm_num) (by norm_num)

theorem q02_39 : (List.range' 1131 501).all (C14.nodeOK G14) = true :=
  all_comb q02_38 p02_39 (by norm_num) (by norm_num)

theorem q02_40 : (List.range' 1131 515).all (C14.nodeOK G14) = true :=
  all_comb q02_39 p02_40 (by norm_num) (by norm_num)

theorem q02_41 : (List.range' 1131 530).all (C14.nodeOK G14) = true :=
  all_comb q02_40 p02_41 (by norm_num) (by norm_num)

theorem q02_42 : (List.range' 1131 537).all (C14.nodeOK G14) = true :=
  all_comb q02_41 p02_42 (by norm_num) (by norm_num)

theorem q02_43 : (List.range' 1131 556).all (C14.nodeOK G14) = true :=
  all_comb q02_42 p02_43 (by norm_num) (by norm_num)

theorem q02_44 : (List.range' 1131 571).all (C14.nodeOK G14) = true :=
  all_comb q02_43 p02_44 (by norm_num) (by norm_num)

theorem q02_45 : (List.range' 1131 587).all (C14.nodeOK G14) = true :=
  all_comb q02_44 p02_45 (by norm_num) (by norm_num)

theorem q02_46 : (List.range' 1131 590).all (C14.nodeOK G14) = true :=
  all_comb q02_45 p02_46 (by norm_num) (by norm_num)

theorem ok02 : (List.range' 1131 590).all (C14.nodeOK G14) = true :=
  q02_46

end NormalNumbers.SqrtTwoRoutes.RunBudget14
