/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 9225..10051. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p11_0 : (List.range' 9225 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_1 : (List.range' 9243 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_2 : (List.range' 9253 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_3 : (List.range' 9261 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_4 : (List.range' 9277 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_5 : (List.range' 9290 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_6 : (List.range' 9308 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_7 : (List.range' 9321 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_8 : (List.range' 9331 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_9 : (List.range' 9344 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_10 : (List.range' 9361 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_11 : (List.range' 9381 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_12 : (List.range' 9398 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_13 : (List.range' 9409 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_14 : (List.range' 9419 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_15 : (List.range' 9433 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_16 : (List.range' 9453 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_17 : (List.range' 9463 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_18 : (List.range' 9481 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_19 : (List.range' 9486 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_20 : (List.range' 9510 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_21 : (List.range' 9526 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_22 : (List.range' 9552 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_23 : (List.range' 9577 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_24 : (List.range' 9588 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_25 : (List.range' 9607 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_26 : (List.range' 9626 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_27 : (List.range' 9646 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_28 : (List.range' 9669 30).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_29 : (List.range' 9699 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_30 : (List.range' 9714 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_31 : (List.range' 9739 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_32 : (List.range' 9746 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_33 : (List.range' 9767 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_34 : (List.range' 9789 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_35 : (List.range' 9803 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_36 : (List.range' 9823 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_37 : (List.range' 9843 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_38 : (List.range' 9858 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_39 : (List.range' 9877 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_40 : (List.range' 9883 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_41 : (List.range' 9888 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_42 : (List.range' 9916 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_43 : (List.range' 9930 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_44 : (List.range' 9940 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_45 : (List.range' 9956 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_46 : (List.range' 9966 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_47 : (List.range' 9994 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_48 : (List.range' 10022 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p11_49 : (List.range' 10042 10).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q11_0 : (List.range' 9225 18).all (C15.nodeOK G15) = true :=
  p11_0

theorem q11_1 : (List.range' 9225 28).all (C15.nodeOK G15) = true :=
  all_comb q11_0 p11_1 (by norm_num) (by norm_num)

theorem q11_2 : (List.range' 9225 36).all (C15.nodeOK G15) = true :=
  all_comb q11_1 p11_2 (by norm_num) (by norm_num)

theorem q11_3 : (List.range' 9225 52).all (C15.nodeOK G15) = true :=
  all_comb q11_2 p11_3 (by norm_num) (by norm_num)

theorem q11_4 : (List.range' 9225 65).all (C15.nodeOK G15) = true :=
  all_comb q11_3 p11_4 (by norm_num) (by norm_num)

theorem q11_5 : (List.range' 9225 83).all (C15.nodeOK G15) = true :=
  all_comb q11_4 p11_5 (by norm_num) (by norm_num)

theorem q11_6 : (List.range' 9225 96).all (C15.nodeOK G15) = true :=
  all_comb q11_5 p11_6 (by norm_num) (by norm_num)

theorem q11_7 : (List.range' 9225 106).all (C15.nodeOK G15) = true :=
  all_comb q11_6 p11_7 (by norm_num) (by norm_num)

theorem q11_8 : (List.range' 9225 119).all (C15.nodeOK G15) = true :=
  all_comb q11_7 p11_8 (by norm_num) (by norm_num)

theorem q11_9 : (List.range' 9225 136).all (C15.nodeOK G15) = true :=
  all_comb q11_8 p11_9 (by norm_num) (by norm_num)

theorem q11_10 : (List.range' 9225 156).all (C15.nodeOK G15) = true :=
  all_comb q11_9 p11_10 (by norm_num) (by norm_num)

theorem q11_11 : (List.range' 9225 173).all (C15.nodeOK G15) = true :=
  all_comb q11_10 p11_11 (by norm_num) (by norm_num)

theorem q11_12 : (List.range' 9225 184).all (C15.nodeOK G15) = true :=
  all_comb q11_11 p11_12 (by norm_num) (by norm_num)

theorem q11_13 : (List.range' 9225 194).all (C15.nodeOK G15) = true :=
  all_comb q11_12 p11_13 (by norm_num) (by norm_num)

theorem q11_14 : (List.range' 9225 208).all (C15.nodeOK G15) = true :=
  all_comb q11_13 p11_14 (by norm_num) (by norm_num)

theorem q11_15 : (List.range' 9225 228).all (C15.nodeOK G15) = true :=
  all_comb q11_14 p11_15 (by norm_num) (by norm_num)

theorem q11_16 : (List.range' 9225 238).all (C15.nodeOK G15) = true :=
  all_comb q11_15 p11_16 (by norm_num) (by norm_num)

theorem q11_17 : (List.range' 9225 256).all (C15.nodeOK G15) = true :=
  all_comb q11_16 p11_17 (by norm_num) (by norm_num)

theorem q11_18 : (List.range' 9225 261).all (C15.nodeOK G15) = true :=
  all_comb q11_17 p11_18 (by norm_num) (by norm_num)

theorem q11_19 : (List.range' 9225 285).all (C15.nodeOK G15) = true :=
  all_comb q11_18 p11_19 (by norm_num) (by norm_num)

theorem q11_20 : (List.range' 9225 301).all (C15.nodeOK G15) = true :=
  all_comb q11_19 p11_20 (by norm_num) (by norm_num)

theorem q11_21 : (List.range' 9225 327).all (C15.nodeOK G15) = true :=
  all_comb q11_20 p11_21 (by norm_num) (by norm_num)

theorem q11_22 : (List.range' 9225 352).all (C15.nodeOK G15) = true :=
  all_comb q11_21 p11_22 (by norm_num) (by norm_num)

theorem q11_23 : (List.range' 9225 363).all (C15.nodeOK G15) = true :=
  all_comb q11_22 p11_23 (by norm_num) (by norm_num)

theorem q11_24 : (List.range' 9225 382).all (C15.nodeOK G15) = true :=
  all_comb q11_23 p11_24 (by norm_num) (by norm_num)

theorem q11_25 : (List.range' 9225 401).all (C15.nodeOK G15) = true :=
  all_comb q11_24 p11_25 (by norm_num) (by norm_num)

theorem q11_26 : (List.range' 9225 421).all (C15.nodeOK G15) = true :=
  all_comb q11_25 p11_26 (by norm_num) (by norm_num)

theorem q11_27 : (List.range' 9225 444).all (C15.nodeOK G15) = true :=
  all_comb q11_26 p11_27 (by norm_num) (by norm_num)

theorem q11_28 : (List.range' 9225 474).all (C15.nodeOK G15) = true :=
  all_comb q11_27 p11_28 (by norm_num) (by norm_num)

theorem q11_29 : (List.range' 9225 489).all (C15.nodeOK G15) = true :=
  all_comb q11_28 p11_29 (by norm_num) (by norm_num)

theorem q11_30 : (List.range' 9225 514).all (C15.nodeOK G15) = true :=
  all_comb q11_29 p11_30 (by norm_num) (by norm_num)

theorem q11_31 : (List.range' 9225 521).all (C15.nodeOK G15) = true :=
  all_comb q11_30 p11_31 (by norm_num) (by norm_num)

theorem q11_32 : (List.range' 9225 542).all (C15.nodeOK G15) = true :=
  all_comb q11_31 p11_32 (by norm_num) (by norm_num)

theorem q11_33 : (List.range' 9225 564).all (C15.nodeOK G15) = true :=
  all_comb q11_32 p11_33 (by norm_num) (by norm_num)

theorem q11_34 : (List.range' 9225 578).all (C15.nodeOK G15) = true :=
  all_comb q11_33 p11_34 (by norm_num) (by norm_num)

theorem q11_35 : (List.range' 9225 598).all (C15.nodeOK G15) = true :=
  all_comb q11_34 p11_35 (by norm_num) (by norm_num)

theorem q11_36 : (List.range' 9225 618).all (C15.nodeOK G15) = true :=
  all_comb q11_35 p11_36 (by norm_num) (by norm_num)

theorem q11_37 : (List.range' 9225 633).all (C15.nodeOK G15) = true :=
  all_comb q11_36 p11_37 (by norm_num) (by norm_num)

theorem q11_38 : (List.range' 9225 652).all (C15.nodeOK G15) = true :=
  all_comb q11_37 p11_38 (by norm_num) (by norm_num)

theorem q11_39 : (List.range' 9225 658).all (C15.nodeOK G15) = true :=
  all_comb q11_38 p11_39 (by norm_num) (by norm_num)

theorem q11_40 : (List.range' 9225 663).all (C15.nodeOK G15) = true :=
  all_comb q11_39 p11_40 (by norm_num) (by norm_num)

theorem q11_41 : (List.range' 9225 691).all (C15.nodeOK G15) = true :=
  all_comb q11_40 p11_41 (by norm_num) (by norm_num)

theorem q11_42 : (List.range' 9225 705).all (C15.nodeOK G15) = true :=
  all_comb q11_41 p11_42 (by norm_num) (by norm_num)

theorem q11_43 : (List.range' 9225 715).all (C15.nodeOK G15) = true :=
  all_comb q11_42 p11_43 (by norm_num) (by norm_num)

theorem q11_44 : (List.range' 9225 731).all (C15.nodeOK G15) = true :=
  all_comb q11_43 p11_44 (by norm_num) (by norm_num)

theorem q11_45 : (List.range' 9225 741).all (C15.nodeOK G15) = true :=
  all_comb q11_44 p11_45 (by norm_num) (by norm_num)

theorem q11_46 : (List.range' 9225 769).all (C15.nodeOK G15) = true :=
  all_comb q11_45 p11_46 (by norm_num) (by norm_num)

theorem q11_47 : (List.range' 9225 797).all (C15.nodeOK G15) = true :=
  all_comb q11_46 p11_47 (by norm_num) (by norm_num)

theorem q11_48 : (List.range' 9225 817).all (C15.nodeOK G15) = true :=
  all_comb q11_47 p11_48 (by norm_num) (by norm_num)

theorem q11_49 : (List.range' 9225 827).all (C15.nodeOK G15) = true :=
  all_comb q11_48 p11_49 (by norm_num) (by norm_num)

theorem ok11 : (List.range' 9225 827).all (C15.nodeOK G15) = true :=
  q11_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
