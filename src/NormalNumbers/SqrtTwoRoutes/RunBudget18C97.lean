/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 89327..91656. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p97_0 : (List.range' 89327 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_1 : (List.range' 89378 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_2 : (List.range' 89428 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_3 : (List.range' 89493 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_4 : (List.range' 89549 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_5 : (List.range' 89605 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_6 : (List.range' 89670 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_7 : (List.range' 89715 27).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_8 : (List.range' 89742 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_9 : (List.range' 89778 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_10 : (List.range' 89826 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_11 : (List.range' 89890 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_12 : (List.range' 89940 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_13 : (List.range' 89975 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_14 : (List.range' 90019 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_15 : (List.range' 90064 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_16 : (List.range' 90122 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_17 : (List.range' 90165 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_18 : (List.range' 90227 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_19 : (List.range' 90285 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_20 : (List.range' 90326 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_21 : (List.range' 90364 71).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_22 : (List.range' 90435 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_23 : (List.range' 90488 68).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_24 : (List.range' 90556 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_25 : (List.range' 90606 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_26 : (List.range' 90661 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_27 : (List.range' 90713 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_28 : (List.range' 90755 30).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_29 : (List.range' 90785 64).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_30 : (List.range' 90849 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_31 : (List.range' 90888 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_32 : (List.range' 90924 24).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_33 : (List.range' 90948 53).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_34 : (List.range' 91001 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_35 : (List.range' 91039 23).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_36 : (List.range' 91062 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_37 : (List.range' 91109 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_38 : (List.range' 91158 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_39 : (List.range' 91200 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_40 : (List.range' 91255 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_41 : (List.range' 91315 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_42 : (List.range' 91356 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_43 : (List.range' 91400 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_44 : (List.range' 91450 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_45 : (List.range' 91494 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_46 : (List.range' 91564 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_47 : (List.range' 91610 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p97_48 : (List.range' 91651 6).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q97_0 : (List.range' 89327 51).all (C18.nodeOK G18) = true :=
  p97_0

theorem q97_1 : (List.range' 89327 101).all (C18.nodeOK G18) = true :=
  all_comb q97_0 p97_1 (by norm_num) (by norm_num)

theorem q97_2 : (List.range' 89327 166).all (C18.nodeOK G18) = true :=
  all_comb q97_1 p97_2 (by norm_num) (by norm_num)

theorem q97_3 : (List.range' 89327 222).all (C18.nodeOK G18) = true :=
  all_comb q97_2 p97_3 (by norm_num) (by norm_num)

theorem q97_4 : (List.range' 89327 278).all (C18.nodeOK G18) = true :=
  all_comb q97_3 p97_4 (by norm_num) (by norm_num)

theorem q97_5 : (List.range' 89327 343).all (C18.nodeOK G18) = true :=
  all_comb q97_4 p97_5 (by norm_num) (by norm_num)

theorem q97_6 : (List.range' 89327 388).all (C18.nodeOK G18) = true :=
  all_comb q97_5 p97_6 (by norm_num) (by norm_num)

theorem q97_7 : (List.range' 89327 415).all (C18.nodeOK G18) = true :=
  all_comb q97_6 p97_7 (by norm_num) (by norm_num)

theorem q97_8 : (List.range' 89327 451).all (C18.nodeOK G18) = true :=
  all_comb q97_7 p97_8 (by norm_num) (by norm_num)

theorem q97_9 : (List.range' 89327 499).all (C18.nodeOK G18) = true :=
  all_comb q97_8 p97_9 (by norm_num) (by norm_num)

theorem q97_10 : (List.range' 89327 563).all (C18.nodeOK G18) = true :=
  all_comb q97_9 p97_10 (by norm_num) (by norm_num)

theorem q97_11 : (List.range' 89327 613).all (C18.nodeOK G18) = true :=
  all_comb q97_10 p97_11 (by norm_num) (by norm_num)

theorem q97_12 : (List.range' 89327 648).all (C18.nodeOK G18) = true :=
  all_comb q97_11 p97_12 (by norm_num) (by norm_num)

theorem q97_13 : (List.range' 89327 692).all (C18.nodeOK G18) = true :=
  all_comb q97_12 p97_13 (by norm_num) (by norm_num)

theorem q97_14 : (List.range' 89327 737).all (C18.nodeOK G18) = true :=
  all_comb q97_13 p97_14 (by norm_num) (by norm_num)

theorem q97_15 : (List.range' 89327 795).all (C18.nodeOK G18) = true :=
  all_comb q97_14 p97_15 (by norm_num) (by norm_num)

theorem q97_16 : (List.range' 89327 838).all (C18.nodeOK G18) = true :=
  all_comb q97_15 p97_16 (by norm_num) (by norm_num)

theorem q97_17 : (List.range' 89327 900).all (C18.nodeOK G18) = true :=
  all_comb q97_16 p97_17 (by norm_num) (by norm_num)

theorem q97_18 : (List.range' 89327 958).all (C18.nodeOK G18) = true :=
  all_comb q97_17 p97_18 (by norm_num) (by norm_num)

theorem q97_19 : (List.range' 89327 999).all (C18.nodeOK G18) = true :=
  all_comb q97_18 p97_19 (by norm_num) (by norm_num)

theorem q97_20 : (List.range' 89327 1037).all (C18.nodeOK G18) = true :=
  all_comb q97_19 p97_20 (by norm_num) (by norm_num)

theorem q97_21 : (List.range' 89327 1108).all (C18.nodeOK G18) = true :=
  all_comb q97_20 p97_21 (by norm_num) (by norm_num)

theorem q97_22 : (List.range' 89327 1161).all (C18.nodeOK G18) = true :=
  all_comb q97_21 p97_22 (by norm_num) (by norm_num)

theorem q97_23 : (List.range' 89327 1229).all (C18.nodeOK G18) = true :=
  all_comb q97_22 p97_23 (by norm_num) (by norm_num)

theorem q97_24 : (List.range' 89327 1279).all (C18.nodeOK G18) = true :=
  all_comb q97_23 p97_24 (by norm_num) (by norm_num)

theorem q97_25 : (List.range' 89327 1334).all (C18.nodeOK G18) = true :=
  all_comb q97_24 p97_25 (by norm_num) (by norm_num)

theorem q97_26 : (List.range' 89327 1386).all (C18.nodeOK G18) = true :=
  all_comb q97_25 p97_26 (by norm_num) (by norm_num)

theorem q97_27 : (List.range' 89327 1428).all (C18.nodeOK G18) = true :=
  all_comb q97_26 p97_27 (by norm_num) (by norm_num)

theorem q97_28 : (List.range' 89327 1458).all (C18.nodeOK G18) = true :=
  all_comb q97_27 p97_28 (by norm_num) (by norm_num)

theorem q97_29 : (List.range' 89327 1522).all (C18.nodeOK G18) = true :=
  all_comb q97_28 p97_29 (by norm_num) (by norm_num)

theorem q97_30 : (List.range' 89327 1561).all (C18.nodeOK G18) = true :=
  all_comb q97_29 p97_30 (by norm_num) (by norm_num)

theorem q97_31 : (List.range' 89327 1597).all (C18.nodeOK G18) = true :=
  all_comb q97_30 p97_31 (by norm_num) (by norm_num)

theorem q97_32 : (List.range' 89327 1621).all (C18.nodeOK G18) = true :=
  all_comb q97_31 p97_32 (by norm_num) (by norm_num)

theorem q97_33 : (List.range' 89327 1674).all (C18.nodeOK G18) = true :=
  all_comb q97_32 p97_33 (by norm_num) (by norm_num)

theorem q97_34 : (List.range' 89327 1712).all (C18.nodeOK G18) = true :=
  all_comb q97_33 p97_34 (by norm_num) (by norm_num)

theorem q97_35 : (List.range' 89327 1735).all (C18.nodeOK G18) = true :=
  all_comb q97_34 p97_35 (by norm_num) (by norm_num)

theorem q97_36 : (List.range' 89327 1782).all (C18.nodeOK G18) = true :=
  all_comb q97_35 p97_36 (by norm_num) (by norm_num)

theorem q97_37 : (List.range' 89327 1831).all (C18.nodeOK G18) = true :=
  all_comb q97_36 p97_37 (by norm_num) (by norm_num)

theorem q97_38 : (List.range' 89327 1873).all (C18.nodeOK G18) = true :=
  all_comb q97_37 p97_38 (by norm_num) (by norm_num)

theorem q97_39 : (List.range' 89327 1928).all (C18.nodeOK G18) = true :=
  all_comb q97_38 p97_39 (by norm_num) (by norm_num)

theorem q97_40 : (List.range' 89327 1988).all (C18.nodeOK G18) = true :=
  all_comb q97_39 p97_40 (by norm_num) (by norm_num)

theorem q97_41 : (List.range' 89327 2029).all (C18.nodeOK G18) = true :=
  all_comb q97_40 p97_41 (by norm_num) (by norm_num)

theorem q97_42 : (List.range' 89327 2073).all (C18.nodeOK G18) = true :=
  all_comb q97_41 p97_42 (by norm_num) (by norm_num)

theorem q97_43 : (List.range' 89327 2123).all (C18.nodeOK G18) = true :=
  all_comb q97_42 p97_43 (by norm_num) (by norm_num)

theorem q97_44 : (List.range' 89327 2167).all (C18.nodeOK G18) = true :=
  all_comb q97_43 p97_44 (by norm_num) (by norm_num)

theorem q97_45 : (List.range' 89327 2237).all (C18.nodeOK G18) = true :=
  all_comb q97_44 p97_45 (by norm_num) (by norm_num)

theorem q97_46 : (List.range' 89327 2283).all (C18.nodeOK G18) = true :=
  all_comb q97_45 p97_46 (by norm_num) (by norm_num)

theorem q97_47 : (List.range' 89327 2324).all (C18.nodeOK G18) = true :=
  all_comb q97_46 p97_47 (by norm_num) (by norm_num)

theorem q97_48 : (List.range' 89327 2330).all (C18.nodeOK G18) = true :=
  all_comb q97_47 p97_48 (by norm_num) (by norm_num)

theorem ok97 : (List.range' 89327 2330).all (C18.nodeOK G18) = true :=
  q97_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
