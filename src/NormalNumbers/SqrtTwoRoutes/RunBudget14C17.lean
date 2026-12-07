/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget14Data

/-! Kernel check of run-budget certificate nodes 11884..12619. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p17_0 : (List.range' 11884 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_1 : (List.range' 11885 1).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_2 : (List.range' 11886 2).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_3 : (List.range' 11888 30).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_4 : (List.range' 11918 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_5 : (List.range' 11932 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_6 : (List.range' 11950 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_7 : (List.range' 11969 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_8 : (List.range' 11986 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_9 : (List.range' 12004 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_10 : (List.range' 12012 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_11 : (List.range' 12024 25).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_12 : (List.range' 12049 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_13 : (List.range' 12060 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_14 : (List.range' 12076 23).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_15 : (List.range' 12099 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_16 : (List.range' 12114 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_17 : (List.range' 12127 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_18 : (List.range' 12144 28).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_19 : (List.range' 12172 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_20 : (List.range' 12187 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_21 : (List.range' 12200 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_22 : (List.range' 12218 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_23 : (List.range' 12231 14).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_24 : (List.range' 12245 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_25 : (List.range' 12258 12).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_26 : (List.range' 12270 10).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_27 : (List.range' 12280 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_28 : (List.range' 12298 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_29 : (List.range' 12318 15).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_30 : (List.range' 12333 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_31 : (List.range' 12354 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_32 : (List.range' 12374 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_33 : (List.range' 12382 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_34 : (List.range' 12400 26).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_35 : (List.range' 12426 5).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_36 : (List.range' 12431 13).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_37 : (List.range' 12444 8).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_38 : (List.range' 12452 18).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_39 : (List.range' 12470 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_40 : (List.range' 12491 24).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_41 : (List.range' 12515 17).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_42 : (List.range' 12532 11).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_43 : (List.range' 12543 21).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_44 : (List.range' 12564 20).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_45 : (List.range' 12584 16).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_46 : (List.range' 12600 19).all (C14.nodeOK G14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p17_47 : (List.range' 12619 1).all (C14.nodeOK G14) = true := by
  decide +kernel

theorem q17_0 : (List.range' 11884 1).all (C14.nodeOK G14) = true :=
  p17_0

theorem q17_1 : (List.range' 11884 2).all (C14.nodeOK G14) = true :=
  all_comb q17_0 p17_1 (by norm_num) (by norm_num)

theorem q17_2 : (List.range' 11884 4).all (C14.nodeOK G14) = true :=
  all_comb q17_1 p17_2 (by norm_num) (by norm_num)

theorem q17_3 : (List.range' 11884 34).all (C14.nodeOK G14) = true :=
  all_comb q17_2 p17_3 (by norm_num) (by norm_num)

theorem q17_4 : (List.range' 11884 48).all (C14.nodeOK G14) = true :=
  all_comb q17_3 p17_4 (by norm_num) (by norm_num)

theorem q17_5 : (List.range' 11884 66).all (C14.nodeOK G14) = true :=
  all_comb q17_4 p17_5 (by norm_num) (by norm_num)

theorem q17_6 : (List.range' 11884 85).all (C14.nodeOK G14) = true :=
  all_comb q17_5 p17_6 (by norm_num) (by norm_num)

theorem q17_7 : (List.range' 11884 102).all (C14.nodeOK G14) = true :=
  all_comb q17_6 p17_7 (by norm_num) (by norm_num)

theorem q17_8 : (List.range' 11884 120).all (C14.nodeOK G14) = true :=
  all_comb q17_7 p17_8 (by norm_num) (by norm_num)

theorem q17_9 : (List.range' 11884 128).all (C14.nodeOK G14) = true :=
  all_comb q17_8 p17_9 (by norm_num) (by norm_num)

theorem q17_10 : (List.range' 11884 140).all (C14.nodeOK G14) = true :=
  all_comb q17_9 p17_10 (by norm_num) (by norm_num)

theorem q17_11 : (List.range' 11884 165).all (C14.nodeOK G14) = true :=
  all_comb q17_10 p17_11 (by norm_num) (by norm_num)

theorem q17_12 : (List.range' 11884 176).all (C14.nodeOK G14) = true :=
  all_comb q17_11 p17_12 (by norm_num) (by norm_num)

theorem q17_13 : (List.range' 11884 192).all (C14.nodeOK G14) = true :=
  all_comb q17_12 p17_13 (by norm_num) (by norm_num)

theorem q17_14 : (List.range' 11884 215).all (C14.nodeOK G14) = true :=
  all_comb q17_13 p17_14 (by norm_num) (by norm_num)

theorem q17_15 : (List.range' 11884 230).all (C14.nodeOK G14) = true :=
  all_comb q17_14 p17_15 (by norm_num) (by norm_num)

theorem q17_16 : (List.range' 11884 243).all (C14.nodeOK G14) = true :=
  all_comb q17_15 p17_16 (by norm_num) (by norm_num)

theorem q17_17 : (List.range' 11884 260).all (C14.nodeOK G14) = true :=
  all_comb q17_16 p17_17 (by norm_num) (by norm_num)

theorem q17_18 : (List.range' 11884 288).all (C14.nodeOK G14) = true :=
  all_comb q17_17 p17_18 (by norm_num) (by norm_num)

theorem q17_19 : (List.range' 11884 303).all (C14.nodeOK G14) = true :=
  all_comb q17_18 p17_19 (by norm_num) (by norm_num)

theorem q17_20 : (List.range' 11884 316).all (C14.nodeOK G14) = true :=
  all_comb q17_19 p17_20 (by norm_num) (by norm_num)

theorem q17_21 : (List.range' 11884 334).all (C14.nodeOK G14) = true :=
  all_comb q17_20 p17_21 (by norm_num) (by norm_num)

theorem q17_22 : (List.range' 11884 347).all (C14.nodeOK G14) = true :=
  all_comb q17_21 p17_22 (by norm_num) (by norm_num)

theorem q17_23 : (List.range' 11884 361).all (C14.nodeOK G14) = true :=
  all_comb q17_22 p17_23 (by norm_num) (by norm_num)

theorem q17_24 : (List.range' 11884 374).all (C14.nodeOK G14) = true :=
  all_comb q17_23 p17_24 (by norm_num) (by norm_num)

theorem q17_25 : (List.range' 11884 386).all (C14.nodeOK G14) = true :=
  all_comb q17_24 p17_25 (by norm_num) (by norm_num)

theorem q17_26 : (List.range' 11884 396).all (C14.nodeOK G14) = true :=
  all_comb q17_25 p17_26 (by norm_num) (by norm_num)

theorem q17_27 : (List.range' 11884 414).all (C14.nodeOK G14) = true :=
  all_comb q17_26 p17_27 (by norm_num) (by norm_num)

theorem q17_28 : (List.range' 11884 434).all (C14.nodeOK G14) = true :=
  all_comb q17_27 p17_28 (by norm_num) (by norm_num)

theorem q17_29 : (List.range' 11884 449).all (C14.nodeOK G14) = true :=
  all_comb q17_28 p17_29 (by norm_num) (by norm_num)

theorem q17_30 : (List.range' 11884 470).all (C14.nodeOK G14) = true :=
  all_comb q17_29 p17_30 (by norm_num) (by norm_num)

theorem q17_31 : (List.range' 11884 490).all (C14.nodeOK G14) = true :=
  all_comb q17_30 p17_31 (by norm_num) (by norm_num)

theorem q17_32 : (List.range' 11884 498).all (C14.nodeOK G14) = true :=
  all_comb q17_31 p17_32 (by norm_num) (by norm_num)

theorem q17_33 : (List.range' 11884 516).all (C14.nodeOK G14) = true :=
  all_comb q17_32 p17_33 (by norm_num) (by norm_num)

theorem q17_34 : (List.range' 11884 542).all (C14.nodeOK G14) = true :=
  all_comb q17_33 p17_34 (by norm_num) (by norm_num)

theorem q17_35 : (List.range' 11884 547).all (C14.nodeOK G14) = true :=
  all_comb q17_34 p17_35 (by norm_num) (by norm_num)

theorem q17_36 : (List.range' 11884 560).all (C14.nodeOK G14) = true :=
  all_comb q17_35 p17_36 (by norm_num) (by norm_num)

theorem q17_37 : (List.range' 11884 568).all (C14.nodeOK G14) = true :=
  all_comb q17_36 p17_37 (by norm_num) (by norm_num)

theorem q17_38 : (List.range' 11884 586).all (C14.nodeOK G14) = true :=
  all_comb q17_37 p17_38 (by norm_num) (by norm_num)

theorem q17_39 : (List.range' 11884 607).all (C14.nodeOK G14) = true :=
  all_comb q17_38 p17_39 (by norm_num) (by norm_num)

theorem q17_40 : (List.range' 11884 631).all (C14.nodeOK G14) = true :=
  all_comb q17_39 p17_40 (by norm_num) (by norm_num)

theorem q17_41 : (List.range' 11884 648).all (C14.nodeOK G14) = true :=
  all_comb q17_40 p17_41 (by norm_num) (by norm_num)

theorem q17_42 : (List.range' 11884 659).all (C14.nodeOK G14) = true :=
  all_comb q17_41 p17_42 (by norm_num) (by norm_num)

theorem q17_43 : (List.range' 11884 680).all (C14.nodeOK G14) = true :=
  all_comb q17_42 p17_43 (by norm_num) (by norm_num)

theorem q17_44 : (List.range' 11884 700).all (C14.nodeOK G14) = true :=
  all_comb q17_43 p17_44 (by norm_num) (by norm_num)

theorem q17_45 : (List.range' 11884 716).all (C14.nodeOK G14) = true :=
  all_comb q17_44 p17_45 (by norm_num) (by norm_num)

theorem q17_46 : (List.range' 11884 735).all (C14.nodeOK G14) = true :=
  all_comb q17_45 p17_46 (by norm_num) (by norm_num)

theorem q17_47 : (List.range' 11884 736).all (C14.nodeOK G14) = true :=
  all_comb q17_46 p17_47 (by norm_num) (by norm_num)

theorem ok17 : (List.range' 11884 736).all (C14.nodeOK G14) = true :=
  q17_47

end NormalNumbers.SqrtTwoRoutes.RunBudget14
