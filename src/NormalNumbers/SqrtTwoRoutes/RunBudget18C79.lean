/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 48760..50686. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p79_0 : (List.range' 48760 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_1 : (List.range' 48787 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_2 : (List.range' 48812 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_3 : (List.range' 48855 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_4 : (List.range' 48900 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_5 : (List.range' 48955 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_6 : (List.range' 49012 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_7 : (List.range' 49068 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_8 : (List.range' 49097 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_9 : (List.range' 49156 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_10 : (List.range' 49200 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_11 : (List.range' 49242 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_12 : (List.range' 49285 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_13 : (List.range' 49324 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_14 : (List.range' 49369 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_15 : (List.range' 49412 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_16 : (List.range' 49446 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_17 : (List.range' 49488 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_18 : (List.range' 49530 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_19 : (List.range' 49567 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_20 : (List.range' 49597 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_21 : (List.range' 49653 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_22 : (List.range' 49684 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_23 : (List.range' 49731 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_24 : (List.range' 49770 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_25 : (List.range' 49791 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_26 : (List.range' 49820 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_27 : (List.range' 49859 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_28 : (List.range' 49894 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_29 : (List.range' 49932 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_30 : (List.range' 49969 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_31 : (List.range' 50002 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_32 : (List.range' 50042 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_33 : (List.range' 50079 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_34 : (List.range' 50129 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_35 : (List.range' 50178 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_36 : (List.range' 50228 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_37 : (List.range' 50272 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_38 : (List.range' 50303 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_39 : (List.range' 50349 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_40 : (List.range' 50390 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_41 : (List.range' 50430 32).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_42 : (List.range' 50462 33).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_43 : (List.range' 50495 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_44 : (List.range' 50541 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_45 : (List.range' 50565 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_46 : (List.range' 50611 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p79_47 : (List.range' 50653 34).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q79_0 : (List.range' 48760 27).all (C18.nodeOK G18) = true :=
  p79_0

theorem q79_1 : (List.range' 48760 52).all (C18.nodeOK G18) = true :=
  all_comb q79_0 p79_1 (by norm_num) (by norm_num)

theorem q79_2 : (List.range' 48760 95).all (C18.nodeOK G18) = true :=
  all_comb q79_1 p79_2 (by norm_num) (by norm_num)

theorem q79_3 : (List.range' 48760 140).all (C18.nodeOK G18) = true :=
  all_comb q79_2 p79_3 (by norm_num) (by norm_num)

theorem q79_4 : (List.range' 48760 195).all (C18.nodeOK G18) = true :=
  all_comb q79_3 p79_4 (by norm_num) (by norm_num)

theorem q79_5 : (List.range' 48760 252).all (C18.nodeOK G18) = true :=
  all_comb q79_4 p79_5 (by norm_num) (by norm_num)

theorem q79_6 : (List.range' 48760 308).all (C18.nodeOK G18) = true :=
  all_comb q79_5 p79_6 (by norm_num) (by norm_num)

theorem q79_7 : (List.range' 48760 337).all (C18.nodeOK G18) = true :=
  all_comb q79_6 p79_7 (by norm_num) (by norm_num)

theorem q79_8 : (List.range' 48760 396).all (C18.nodeOK G18) = true :=
  all_comb q79_7 p79_8 (by norm_num) (by norm_num)

theorem q79_9 : (List.range' 48760 440).all (C18.nodeOK G18) = true :=
  all_comb q79_8 p79_9 (by norm_num) (by norm_num)

theorem q79_10 : (List.range' 48760 482).all (C18.nodeOK G18) = true :=
  all_comb q79_9 p79_10 (by norm_num) (by norm_num)

theorem q79_11 : (List.range' 48760 525).all (C18.nodeOK G18) = true :=
  all_comb q79_10 p79_11 (by norm_num) (by norm_num)

theorem q79_12 : (List.range' 48760 564).all (C18.nodeOK G18) = true :=
  all_comb q79_11 p79_12 (by norm_num) (by norm_num)

theorem q79_13 : (List.range' 48760 609).all (C18.nodeOK G18) = true :=
  all_comb q79_12 p79_13 (by norm_num) (by norm_num)

theorem q79_14 : (List.range' 48760 652).all (C18.nodeOK G18) = true :=
  all_comb q79_13 p79_14 (by norm_num) (by norm_num)

theorem q79_15 : (List.range' 48760 686).all (C18.nodeOK G18) = true :=
  all_comb q79_14 p79_15 (by norm_num) (by norm_num)

theorem q79_16 : (List.range' 48760 728).all (C18.nodeOK G18) = true :=
  all_comb q79_15 p79_16 (by norm_num) (by norm_num)

theorem q79_17 : (List.range' 48760 770).all (C18.nodeOK G18) = true :=
  all_comb q79_16 p79_17 (by norm_num) (by norm_num)

theorem q79_18 : (List.range' 48760 807).all (C18.nodeOK G18) = true :=
  all_comb q79_17 p79_18 (by norm_num) (by norm_num)

theorem q79_19 : (List.range' 48760 837).all (C18.nodeOK G18) = true :=
  all_comb q79_18 p79_19 (by norm_num) (by norm_num)

theorem q79_20 : (List.range' 48760 893).all (C18.nodeOK G18) = true :=
  all_comb q79_19 p79_20 (by norm_num) (by norm_num)

theorem q79_21 : (List.range' 48760 924).all (C18.nodeOK G18) = true :=
  all_comb q79_20 p79_21 (by norm_num) (by norm_num)

theorem q79_22 : (List.range' 48760 971).all (C18.nodeOK G18) = true :=
  all_comb q79_21 p79_22 (by norm_num) (by norm_num)

theorem q79_23 : (List.range' 48760 1010).all (C18.nodeOK G18) = true :=
  all_comb q79_22 p79_23 (by norm_num) (by norm_num)

theorem q79_24 : (List.range' 48760 1031).all (C18.nodeOK G18) = true :=
  all_comb q79_23 p79_24 (by norm_num) (by norm_num)

theorem q79_25 : (List.range' 48760 1060).all (C18.nodeOK G18) = true :=
  all_comb q79_24 p79_25 (by norm_num) (by norm_num)

theorem q79_26 : (List.range' 48760 1099).all (C18.nodeOK G18) = true :=
  all_comb q79_25 p79_26 (by norm_num) (by norm_num)

theorem q79_27 : (List.range' 48760 1134).all (C18.nodeOK G18) = true :=
  all_comb q79_26 p79_27 (by norm_num) (by norm_num)

theorem q79_28 : (List.range' 48760 1172).all (C18.nodeOK G18) = true :=
  all_comb q79_27 p79_28 (by norm_num) (by norm_num)

theorem q79_29 : (List.range' 48760 1209).all (C18.nodeOK G18) = true :=
  all_comb q79_28 p79_29 (by norm_num) (by norm_num)

theorem q79_30 : (List.range' 48760 1242).all (C18.nodeOK G18) = true :=
  all_comb q79_29 p79_30 (by norm_num) (by norm_num)

theorem q79_31 : (List.range' 48760 1282).all (C18.nodeOK G18) = true :=
  all_comb q79_30 p79_31 (by norm_num) (by norm_num)

theorem q79_32 : (List.range' 48760 1319).all (C18.nodeOK G18) = true :=
  all_comb q79_31 p79_32 (by norm_num) (by norm_num)

theorem q79_33 : (List.range' 48760 1369).all (C18.nodeOK G18) = true :=
  all_comb q79_32 p79_33 (by norm_num) (by norm_num)

theorem q79_34 : (List.range' 48760 1418).all (C18.nodeOK G18) = true :=
  all_comb q79_33 p79_34 (by norm_num) (by norm_num)

theorem q79_35 : (List.range' 48760 1468).all (C18.nodeOK G18) = true :=
  all_comb q79_34 p79_35 (by norm_num) (by norm_num)

theorem q79_36 : (List.range' 48760 1512).all (C18.nodeOK G18) = true :=
  all_comb q79_35 p79_36 (by norm_num) (by norm_num)

theorem q79_37 : (List.range' 48760 1543).all (C18.nodeOK G18) = true :=
  all_comb q79_36 p79_37 (by norm_num) (by norm_num)

theorem q79_38 : (List.range' 48760 1589).all (C18.nodeOK G18) = true :=
  all_comb q79_37 p79_38 (by norm_num) (by norm_num)

theorem q79_39 : (List.range' 48760 1630).all (C18.nodeOK G18) = true :=
  all_comb q79_38 p79_39 (by norm_num) (by norm_num)

theorem q79_40 : (List.range' 48760 1670).all (C18.nodeOK G18) = true :=
  all_comb q79_39 p79_40 (by norm_num) (by norm_num)

theorem q79_41 : (List.range' 48760 1702).all (C18.nodeOK G18) = true :=
  all_comb q79_40 p79_41 (by norm_num) (by norm_num)

theorem q79_42 : (List.range' 48760 1735).all (C18.nodeOK G18) = true :=
  all_comb q79_41 p79_42 (by norm_num) (by norm_num)

theorem q79_43 : (List.range' 48760 1781).all (C18.nodeOK G18) = true :=
  all_comb q79_42 p79_43 (by norm_num) (by norm_num)

theorem q79_44 : (List.range' 48760 1805).all (C18.nodeOK G18) = true :=
  all_comb q79_43 p79_44 (by norm_num) (by norm_num)

theorem q79_45 : (List.range' 48760 1851).all (C18.nodeOK G18) = true :=
  all_comb q79_44 p79_45 (by norm_num) (by norm_num)

theorem q79_46 : (List.range' 48760 1893).all (C18.nodeOK G18) = true :=
  all_comb q79_45 p79_46 (by norm_num) (by norm_num)

theorem q79_47 : (List.range' 48760 1927).all (C18.nodeOK G18) = true :=
  all_comb q79_46 p79_47 (by norm_num) (by norm_num)

theorem ok79 : (List.range' 48760 1927).all (C18.nodeOK G18) = true :=
  q79_47

end NormalNumbers.SqrtTwoRoutes.RunBudget18
