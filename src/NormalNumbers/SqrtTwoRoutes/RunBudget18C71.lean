/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 29439..31652. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p71_0 : (List.range' 29439 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_1 : (List.range' 29481 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_2 : (List.range' 29532 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_3 : (List.range' 29576 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_4 : (List.range' 29621 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_5 : (List.range' 29663 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_6 : (List.range' 29727 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_7 : (List.range' 29800 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_8 : (List.range' 29866 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_9 : (List.range' 29919 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_10 : (List.range' 29971 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_11 : (List.range' 30009 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_12 : (List.range' 30056 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_13 : (List.range' 30131 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_14 : (List.range' 30158 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_15 : (List.range' 30232 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_16 : (List.range' 30279 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_17 : (List.range' 30327 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_18 : (List.range' 30387 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_19 : (List.range' 30438 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_20 : (List.range' 30489 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_21 : (List.range' 30524 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_22 : (List.range' 30593 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_23 : (List.range' 30658 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_24 : (List.range' 30702 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_25 : (List.range' 30748 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_26 : (List.range' 30786 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_27 : (List.range' 30821 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_28 : (List.range' 30875 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_29 : (List.range' 30902 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_30 : (List.range' 30934 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_31 : (List.range' 30979 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_32 : (List.range' 31023 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_33 : (List.range' 31079 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_34 : (List.range' 31112 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_35 : (List.range' 31158 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_36 : (List.range' 31193 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_37 : (List.range' 31218 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_38 : (List.range' 31253 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_39 : (List.range' 31305 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_40 : (List.range' 31335 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_41 : (List.range' 31382 14).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_42 : (List.range' 31396 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_43 : (List.range' 31435 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_44 : (List.range' 31466 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_45 : (List.range' 31498 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_46 : (List.range' 31558 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p71_47 : (List.range' 31630 23).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q71_0 : (List.range' 29439 42).all (C18.nodeOK G18) = true :=
  p71_0

theorem q71_1 : (List.range' 29439 93).all (C18.nodeOK G18) = true :=
  all_comb q71_0 p71_1 (by norm_num) (by norm_num)

theorem q71_2 : (List.range' 29439 137).all (C18.nodeOK G18) = true :=
  all_comb q71_1 p71_2 (by norm_num) (by norm_num)

theorem q71_3 : (List.range' 29439 182).all (C18.nodeOK G18) = true :=
  all_comb q71_2 p71_3 (by norm_num) (by norm_num)

theorem q71_4 : (List.range' 29439 224).all (C18.nodeOK G18) = true :=
  all_comb q71_3 p71_4 (by norm_num) (by norm_num)

theorem q71_5 : (List.range' 29439 288).all (C18.nodeOK G18) = true :=
  all_comb q71_4 p71_5 (by norm_num) (by norm_num)

theorem q71_6 : (List.range' 29439 361).all (C18.nodeOK G18) = true :=
  all_comb q71_5 p71_6 (by norm_num) (by norm_num)

theorem q71_7 : (List.range' 29439 427).all (C18.nodeOK G18) = true :=
  all_comb q71_6 p71_7 (by norm_num) (by norm_num)

theorem q71_8 : (List.range' 29439 480).all (C18.nodeOK G18) = true :=
  all_comb q71_7 p71_8 (by norm_num) (by norm_num)

theorem q71_9 : (List.range' 29439 532).all (C18.nodeOK G18) = true :=
  all_comb q71_8 p71_9 (by norm_num) (by norm_num)

theorem q71_10 : (List.range' 29439 570).all (C18.nodeOK G18) = true :=
  all_comb q71_9 p71_10 (by norm_num) (by norm_num)

theorem q71_11 : (List.range' 29439 617).all (C18.nodeOK G18) = true :=
  all_comb q71_10 p71_11 (by norm_num) (by norm_num)

theorem q71_12 : (List.range' 29439 692).all (C18.nodeOK G18) = true :=
  all_comb q71_11 p71_12 (by norm_num) (by norm_num)

theorem q71_13 : (List.range' 29439 719).all (C18.nodeOK G18) = true :=
  all_comb q71_12 p71_13 (by norm_num) (by norm_num)

theorem q71_14 : (List.range' 29439 793).all (C18.nodeOK G18) = true :=
  all_comb q71_13 p71_14 (by norm_num) (by norm_num)

theorem q71_15 : (List.range' 29439 840).all (C18.nodeOK G18) = true :=
  all_comb q71_14 p71_15 (by norm_num) (by norm_num)

theorem q71_16 : (List.range' 29439 888).all (C18.nodeOK G18) = true :=
  all_comb q71_15 p71_16 (by norm_num) (by norm_num)

theorem q71_17 : (List.range' 29439 948).all (C18.nodeOK G18) = true :=
  all_comb q71_16 p71_17 (by norm_num) (by norm_num)

theorem q71_18 : (List.range' 29439 999).all (C18.nodeOK G18) = true :=
  all_comb q71_17 p71_18 (by norm_num) (by norm_num)

theorem q71_19 : (List.range' 29439 1050).all (C18.nodeOK G18) = true :=
  all_comb q71_18 p71_19 (by norm_num) (by norm_num)

theorem q71_20 : (List.range' 29439 1085).all (C18.nodeOK G18) = true :=
  all_comb q71_19 p71_20 (by norm_num) (by norm_num)

theorem q71_21 : (List.range' 29439 1154).all (C18.nodeOK G18) = true :=
  all_comb q71_20 p71_21 (by norm_num) (by norm_num)

theorem q71_22 : (List.range' 29439 1219).all (C18.nodeOK G18) = true :=
  all_comb q71_21 p71_22 (by norm_num) (by norm_num)

theorem q71_23 : (List.range' 29439 1263).all (C18.nodeOK G18) = true :=
  all_comb q71_22 p71_23 (by norm_num) (by norm_num)

theorem q71_24 : (List.range' 29439 1309).all (C18.nodeOK G18) = true :=
  all_comb q71_23 p71_24 (by norm_num) (by norm_num)

theorem q71_25 : (List.range' 29439 1347).all (C18.nodeOK G18) = true :=
  all_comb q71_24 p71_25 (by norm_num) (by norm_num)

theorem q71_26 : (List.range' 29439 1382).all (C18.nodeOK G18) = true :=
  all_comb q71_25 p71_26 (by norm_num) (by norm_num)

theorem q71_27 : (List.range' 29439 1436).all (C18.nodeOK G18) = true :=
  all_comb q71_26 p71_27 (by norm_num) (by norm_num)

theorem q71_28 : (List.range' 29439 1463).all (C18.nodeOK G18) = true :=
  all_comb q71_27 p71_28 (by norm_num) (by norm_num)

theorem q71_29 : (List.range' 29439 1495).all (C18.nodeOK G18) = true :=
  all_comb q71_28 p71_29 (by norm_num) (by norm_num)

theorem q71_30 : (List.range' 29439 1540).all (C18.nodeOK G18) = true :=
  all_comb q71_29 p71_30 (by norm_num) (by norm_num)

theorem q71_31 : (List.range' 29439 1584).all (C18.nodeOK G18) = true :=
  all_comb q71_30 p71_31 (by norm_num) (by norm_num)

theorem q71_32 : (List.range' 29439 1640).all (C18.nodeOK G18) = true :=
  all_comb q71_31 p71_32 (by norm_num) (by norm_num)

theorem q71_33 : (List.range' 29439 1673).all (C18.nodeOK G18) = true :=
  all_comb q71_32 p71_33 (by norm_num) (by norm_num)

theorem q71_34 : (List.range' 29439 1719).all (C18.nodeOK G18) = true :=
  all_comb q71_33 p71_34 (by norm_num) (by norm_num)

theorem q71_35 : (List.range' 29439 1754).all (C18.nodeOK G18) = true :=
  all_comb q71_34 p71_35 (by norm_num) (by norm_num)

theorem q71_36 : (List.range' 29439 1779).all (C18.nodeOK G18) = true :=
  all_comb q71_35 p71_36 (by norm_num) (by norm_num)

theorem q71_37 : (List.range' 29439 1814).all (C18.nodeOK G18) = true :=
  all_comb q71_36 p71_37 (by norm_num) (by norm_num)

theorem q71_38 : (List.range' 29439 1866).all (C18.nodeOK G18) = true :=
  all_comb q71_37 p71_38 (by norm_num) (by norm_num)

theorem q71_39 : (List.range' 29439 1896).all (C18.nodeOK G18) = true :=
  all_comb q71_38 p71_39 (by norm_num) (by norm_num)

theorem q71_40 : (List.range' 29439 1943).all (C18.nodeOK G18) = true :=
  all_comb q71_39 p71_40 (by norm_num) (by norm_num)

theorem q71_41 : (List.range' 29439 1957).all (C18.nodeOK G18) = true :=
  all_comb q71_40 p71_41 (by norm_num) (by norm_num)

theorem q71_42 : (List.range' 29439 1996).all (C18.nodeOK G18) = true :=
  all_comb q71_41 p71_42 (by norm_num) (by norm_num)

theorem q71_43 : (List.range' 29439 2027).all (C18.nodeOK G18) = true :=
  all_comb q71_42 p71_43 (by norm_num) (by norm_num)

theorem q71_44 : (List.range' 29439 2059).all (C18.nodeOK G18) = true :=
  all_comb q71_43 p71_44 (by norm_num) (by norm_num)

theorem q71_45 : (List.range' 29439 2119).all (C18.nodeOK G18) = true :=
  all_comb q71_44 p71_45 (by norm_num) (by norm_num)

theorem q71_46 : (List.range' 29439 2191).all (C18.nodeOK G18) = true :=
  all_comb q71_45 p71_46 (by norm_num) (by norm_num)

theorem q71_47 : (List.range' 29439 2214).all (C18.nodeOK G18) = true :=
  all_comb q71_46 p71_47 (by norm_num) (by norm_num)

theorem ok71 : (List.range' 29439 2214).all (C18.nodeOK G18) = true :=
  q71_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
