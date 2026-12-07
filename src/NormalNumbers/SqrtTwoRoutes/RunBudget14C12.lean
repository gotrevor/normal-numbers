/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 8093..8796. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p12_0 : (List.range' 8093 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_1 : (List.range' 8111 33).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_2 : (List.range' 8144 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_3 : (List.range' 8164 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_4 : (List.range' 8189 27).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_5 : (List.range' 8216 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_6 : (List.range' 8227 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_7 : (List.range' 8240 26).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_8 : (List.range' 8266 4).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_9 : (List.range' 8270 39).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_10 : (List.range' 8309 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_11 : (List.range' 8322 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_12 : (List.range' 8345 38).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_13 : (List.range' 8383 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_14 : (List.range' 8394 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_15 : (List.range' 8415 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_16 : (List.range' 8433 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_17 : (List.range' 8434 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_18 : (List.range' 8435 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_19 : (List.range' 8437 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_20 : (List.range' 8456 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_21 : (List.range' 8472 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_22 : (List.range' 8486 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_23 : (List.range' 8505 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_24 : (List.range' 8523 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_25 : (List.range' 8542 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_26 : (List.range' 8550 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_27 : (List.range' 8565 5).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_28 : (List.range' 8570 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_29 : (List.range' 8595 4).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_30 : (List.range' 8599 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_31 : (List.range' 8614 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_32 : (List.range' 8630 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_33 : (List.range' 8643 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_34 : (List.range' 8660 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_35 : (List.range' 8677 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_36 : (List.range' 8690 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_37 : (List.range' 8711 6).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_38 : (List.range' 8717 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_39 : (List.range' 8738 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_40 : (List.range' 8753 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_41 : (List.range' 8768 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_42 : (List.range' 8776 9).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p12_43 : (List.range' 8785 12).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q12_0 : (List.range' 8093 18).all (C14.nodeOK G14) = true :=
  p12_0

theorem q12_1 : (List.range' 8093 51).all (C14.nodeOK G14) = true :=
  all_comb q12_0 p12_1 (by norm_num) (by norm_num)

theorem q12_2 : (List.range' 8093 71).all (C14.nodeOK G14) = true :=
  all_comb q12_1 p12_2 (by norm_num) (by norm_num)

theorem q12_3 : (List.range' 8093 96).all (C14.nodeOK G14) = true :=
  all_comb q12_2 p12_3 (by norm_num) (by norm_num)

theorem q12_4 : (List.range' 8093 123).all (C14.nodeOK G14) = true :=
  all_comb q12_3 p12_4 (by norm_num) (by norm_num)

theorem q12_5 : (List.range' 8093 134).all (C14.nodeOK G14) = true :=
  all_comb q12_4 p12_5 (by norm_num) (by norm_num)

theorem q12_6 : (List.range' 8093 147).all (C14.nodeOK G14) = true :=
  all_comb q12_5 p12_6 (by norm_num) (by norm_num)

theorem q12_7 : (List.range' 8093 173).all (C14.nodeOK G14) = true :=
  all_comb q12_6 p12_7 (by norm_num) (by norm_num)

theorem q12_8 : (List.range' 8093 177).all (C14.nodeOK G14) = true :=
  all_comb q12_7 p12_8 (by norm_num) (by norm_num)

theorem q12_9 : (List.range' 8093 216).all (C14.nodeOK G14) = true :=
  all_comb q12_8 p12_9 (by norm_num) (by norm_num)

theorem q12_10 : (List.range' 8093 229).all (C14.nodeOK G14) = true :=
  all_comb q12_9 p12_10 (by norm_num) (by norm_num)

theorem q12_11 : (List.range' 8093 252).all (C14.nodeOK G14) = true :=
  all_comb q12_10 p12_11 (by norm_num) (by norm_num)

theorem q12_12 : (List.range' 8093 290).all (C14.nodeOK G14) = true :=
  all_comb q12_11 p12_12 (by norm_num) (by norm_num)

theorem q12_13 : (List.range' 8093 301).all (C14.nodeOK G14) = true :=
  all_comb q12_12 p12_13 (by norm_num) (by norm_num)

theorem q12_14 : (List.range' 8093 322).all (C14.nodeOK G14) = true :=
  all_comb q12_13 p12_14 (by norm_num) (by norm_num)

theorem q12_15 : (List.range' 8093 340).all (C14.nodeOK G14) = true :=
  all_comb q12_14 p12_15 (by norm_num) (by norm_num)

theorem q12_16 : (List.range' 8093 341).all (C14.nodeOK G14) = true :=
  all_comb q12_15 p12_16 (by norm_num) (by norm_num)

theorem q12_17 : (List.range' 8093 342).all (C14.nodeOK G14) = true :=
  all_comb q12_16 p12_17 (by norm_num) (by norm_num)

theorem q12_18 : (List.range' 8093 344).all (C14.nodeOK G14) = true :=
  all_comb q12_17 p12_18 (by norm_num) (by norm_num)

theorem q12_19 : (List.range' 8093 363).all (C14.nodeOK G14) = true :=
  all_comb q12_18 p12_19 (by norm_num) (by norm_num)

theorem q12_20 : (List.range' 8093 379).all (C14.nodeOK G14) = true :=
  all_comb q12_19 p12_20 (by norm_num) (by norm_num)

theorem q12_21 : (List.range' 8093 393).all (C14.nodeOK G14) = true :=
  all_comb q12_20 p12_21 (by norm_num) (by norm_num)

theorem q12_22 : (List.range' 8093 412).all (C14.nodeOK G14) = true :=
  all_comb q12_21 p12_22 (by norm_num) (by norm_num)

theorem q12_23 : (List.range' 8093 430).all (C14.nodeOK G14) = true :=
  all_comb q12_22 p12_23 (by norm_num) (by norm_num)

theorem q12_24 : (List.range' 8093 449).all (C14.nodeOK G14) = true :=
  all_comb q12_23 p12_24 (by norm_num) (by norm_num)

theorem q12_25 : (List.range' 8093 457).all (C14.nodeOK G14) = true :=
  all_comb q12_24 p12_25 (by norm_num) (by norm_num)

theorem q12_26 : (List.range' 8093 472).all (C14.nodeOK G14) = true :=
  all_comb q12_25 p12_26 (by norm_num) (by norm_num)

theorem q12_27 : (List.range' 8093 477).all (C14.nodeOK G14) = true :=
  all_comb q12_26 p12_27 (by norm_num) (by norm_num)

theorem q12_28 : (List.range' 8093 502).all (C14.nodeOK G14) = true :=
  all_comb q12_27 p12_28 (by norm_num) (by norm_num)

theorem q12_29 : (List.range' 8093 506).all (C14.nodeOK G14) = true :=
  all_comb q12_28 p12_29 (by norm_num) (by norm_num)

theorem q12_30 : (List.range' 8093 521).all (C14.nodeOK G14) = true :=
  all_comb q12_29 p12_30 (by norm_num) (by norm_num)

theorem q12_31 : (List.range' 8093 537).all (C14.nodeOK G14) = true :=
  all_comb q12_30 p12_31 (by norm_num) (by norm_num)

theorem q12_32 : (List.range' 8093 550).all (C14.nodeOK G14) = true :=
  all_comb q12_31 p12_32 (by norm_num) (by norm_num)

theorem q12_33 : (List.range' 8093 567).all (C14.nodeOK G14) = true :=
  all_comb q12_32 p12_33 (by norm_num) (by norm_num)

theorem q12_34 : (List.range' 8093 584).all (C14.nodeOK G14) = true :=
  all_comb q12_33 p12_34 (by norm_num) (by norm_num)

theorem q12_35 : (List.range' 8093 597).all (C14.nodeOK G14) = true :=
  all_comb q12_34 p12_35 (by norm_num) (by norm_num)

theorem q12_36 : (List.range' 8093 618).all (C14.nodeOK G14) = true :=
  all_comb q12_35 p12_36 (by norm_num) (by norm_num)

theorem q12_37 : (List.range' 8093 624).all (C14.nodeOK G14) = true :=
  all_comb q12_36 p12_37 (by norm_num) (by norm_num)

theorem q12_38 : (List.range' 8093 645).all (C14.nodeOK G14) = true :=
  all_comb q12_37 p12_38 (by norm_num) (by norm_num)

theorem q12_39 : (List.range' 8093 660).all (C14.nodeOK G14) = true :=
  all_comb q12_38 p12_39 (by norm_num) (by norm_num)

theorem q12_40 : (List.range' 8093 675).all (C14.nodeOK G14) = true :=
  all_comb q12_39 p12_40 (by norm_num) (by norm_num)

theorem q12_41 : (List.range' 8093 683).all (C14.nodeOK G14) = true :=
  all_comb q12_40 p12_41 (by norm_num) (by norm_num)

theorem q12_42 : (List.range' 8093 692).all (C14.nodeOK G14) = true :=
  all_comb q12_41 p12_42 (by norm_num) (by norm_num)

theorem q12_43 : (List.range' 8093 704).all (C14.nodeOK G14) = true :=
  all_comb q12_42 p12_43 (by norm_num) (by norm_num)

theorem ok12 : (List.range' 8093 704).all (C14.nodeOK G14) = true :=
  q12_43

end NormalNumbers.SqrtTwoRoutes.RunBudget14
