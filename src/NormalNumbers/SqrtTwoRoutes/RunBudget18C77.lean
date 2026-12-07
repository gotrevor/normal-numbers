/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 44023..46378. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p77_0 : (List.range' 44023 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_1 : (List.range' 44079 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_2 : (List.range' 44119 72).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_3 : (List.range' 44191 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_4 : (List.range' 44222 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_5 : (List.range' 44279 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_6 : (List.range' 44308 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_7 : (List.range' 44354 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_8 : (List.range' 44404 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_9 : (List.range' 44441 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_10 : (List.range' 44478 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_11 : (List.range' 44528 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_12 : (List.range' 44578 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_13 : (List.range' 44636 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_14 : (List.range' 44672 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_15 : (List.range' 44703 31).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_16 : (List.range' 44734 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_17 : (List.range' 44790 85).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_18 : (List.range' 44875 63).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_19 : (List.range' 44938 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_20 : (List.range' 44973 21).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_21 : (List.range' 44994 40).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_22 : (List.range' 45034 22).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_23 : (List.range' 45056 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_24 : (List.range' 45094 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_25 : (List.range' 45146 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_26 : (List.range' 45187 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_27 : (List.range' 45228 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_28 : (List.range' 45274 35).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_29 : (List.range' 45309 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_30 : (List.range' 45351 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_31 : (List.range' 45399 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_32 : (List.range' 45446 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_33 : (List.range' 45492 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_34 : (List.range' 45552 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_35 : (List.range' 45609 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_36 : (List.range' 45665 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_37 : (List.range' 45714 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_38 : (List.range' 45766 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_39 : (List.range' 45824 54).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_40 : (List.range' 45878 87).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_41 : (List.range' 45965 51).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_42 : (List.range' 46016 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_43 : (List.range' 46060 39).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_44 : (List.range' 46099 41).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_45 : (List.range' 46140 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_46 : (List.range' 46210 74).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_47 : (List.range' 46284 70).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p77_48 : (List.range' 46354 25).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q77_0 : (List.range' 44023 56).all (C18.nodeOK G18) = true :=
  p77_0

theorem q77_1 : (List.range' 44023 96).all (C18.nodeOK G18) = true :=
  all_comb q77_0 p77_1 (by norm_num) (by norm_num)

theorem q77_2 : (List.range' 44023 168).all (C18.nodeOK G18) = true :=
  all_comb q77_1 p77_2 (by norm_num) (by norm_num)

theorem q77_3 : (List.range' 44023 199).all (C18.nodeOK G18) = true :=
  all_comb q77_2 p77_3 (by norm_num) (by norm_num)

theorem q77_4 : (List.range' 44023 256).all (C18.nodeOK G18) = true :=
  all_comb q77_3 p77_4 (by norm_num) (by norm_num)

theorem q77_5 : (List.range' 44023 285).all (C18.nodeOK G18) = true :=
  all_comb q77_4 p77_5 (by norm_num) (by norm_num)

theorem q77_6 : (List.range' 44023 331).all (C18.nodeOK G18) = true :=
  all_comb q77_5 p77_6 (by norm_num) (by norm_num)

theorem q77_7 : (List.range' 44023 381).all (C18.nodeOK G18) = true :=
  all_comb q77_6 p77_7 (by norm_num) (by norm_num)

theorem q77_8 : (List.range' 44023 418).all (C18.nodeOK G18) = true :=
  all_comb q77_7 p77_8 (by norm_num) (by norm_num)

theorem q77_9 : (List.range' 44023 455).all (C18.nodeOK G18) = true :=
  all_comb q77_8 p77_9 (by norm_num) (by norm_num)

theorem q77_10 : (List.range' 44023 505).all (C18.nodeOK G18) = true :=
  all_comb q77_9 p77_10 (by norm_num) (by norm_num)

theorem q77_11 : (List.range' 44023 555).all (C18.nodeOK G18) = true :=
  all_comb q77_10 p77_11 (by norm_num) (by norm_num)

theorem q77_12 : (List.range' 44023 613).all (C18.nodeOK G18) = true :=
  all_comb q77_11 p77_12 (by norm_num) (by norm_num)

theorem q77_13 : (List.range' 44023 649).all (C18.nodeOK G18) = true :=
  all_comb q77_12 p77_13 (by norm_num) (by norm_num)

theorem q77_14 : (List.range' 44023 680).all (C18.nodeOK G18) = true :=
  all_comb q77_13 p77_14 (by norm_num) (by norm_num)

theorem q77_15 : (List.range' 44023 711).all (C18.nodeOK G18) = true :=
  all_comb q77_14 p77_15 (by norm_num) (by norm_num)

theorem q77_16 : (List.range' 44023 767).all (C18.nodeOK G18) = true :=
  all_comb q77_15 p77_16 (by norm_num) (by norm_num)

theorem q77_17 : (List.range' 44023 852).all (C18.nodeOK G18) = true :=
  all_comb q77_16 p77_17 (by norm_num) (by norm_num)

theorem q77_18 : (List.range' 44023 915).all (C18.nodeOK G18) = true :=
  all_comb q77_17 p77_18 (by norm_num) (by norm_num)

theorem q77_19 : (List.range' 44023 950).all (C18.nodeOK G18) = true :=
  all_comb q77_18 p77_19 (by norm_num) (by norm_num)

theorem q77_20 : (List.range' 44023 971).all (C18.nodeOK G18) = true :=
  all_comb q77_19 p77_20 (by norm_num) (by norm_num)

theorem q77_21 : (List.range' 44023 1011).all (C18.nodeOK G18) = true :=
  all_comb q77_20 p77_21 (by norm_num) (by norm_num)

theorem q77_22 : (List.range' 44023 1033).all (C18.nodeOK G18) = true :=
  all_comb q77_21 p77_22 (by norm_num) (by norm_num)

theorem q77_23 : (List.range' 44023 1071).all (C18.nodeOK G18) = true :=
  all_comb q77_22 p77_23 (by norm_num) (by norm_num)

theorem q77_24 : (List.range' 44023 1123).all (C18.nodeOK G18) = true :=
  all_comb q77_23 p77_24 (by norm_num) (by norm_num)

theorem q77_25 : (List.range' 44023 1164).all (C18.nodeOK G18) = true :=
  all_comb q77_24 p77_25 (by norm_num) (by norm_num)

theorem q77_26 : (List.range' 44023 1205).all (C18.nodeOK G18) = true :=
  all_comb q77_25 p77_26 (by norm_num) (by norm_num)

theorem q77_27 : (List.range' 44023 1251).all (C18.nodeOK G18) = true :=
  all_comb q77_26 p77_27 (by norm_num) (by norm_num)

theorem q77_28 : (List.range' 44023 1286).all (C18.nodeOK G18) = true :=
  all_comb q77_27 p77_28 (by norm_num) (by norm_num)

theorem q77_29 : (List.range' 44023 1328).all (C18.nodeOK G18) = true :=
  all_comb q77_28 p77_29 (by norm_num) (by norm_num)

theorem q77_30 : (List.range' 44023 1376).all (C18.nodeOK G18) = true :=
  all_comb q77_29 p77_30 (by norm_num) (by norm_num)

theorem q77_31 : (List.range' 44023 1423).all (C18.nodeOK G18) = true :=
  all_comb q77_30 p77_31 (by norm_num) (by norm_num)

theorem q77_32 : (List.range' 44023 1469).all (C18.nodeOK G18) = true :=
  all_comb q77_31 p77_32 (by norm_num) (by norm_num)

theorem q77_33 : (List.range' 44023 1529).all (C18.nodeOK G18) = true :=
  all_comb q77_32 p77_33 (by norm_num) (by norm_num)

theorem q77_34 : (List.range' 44023 1586).all (C18.nodeOK G18) = true :=
  all_comb q77_33 p77_34 (by norm_num) (by norm_num)

theorem q77_35 : (List.range' 44023 1642).all (C18.nodeOK G18) = true :=
  all_comb q77_34 p77_35 (by norm_num) (by norm_num)

theorem q77_36 : (List.range' 44023 1691).all (C18.nodeOK G18) = true :=
  all_comb q77_35 p77_36 (by norm_num) (by norm_num)

theorem q77_37 : (List.range' 44023 1743).all (C18.nodeOK G18) = true :=
  all_comb q77_36 p77_37 (by norm_num) (by norm_num)

theorem q77_38 : (List.range' 44023 1801).all (C18.nodeOK G18) = true :=
  all_comb q77_37 p77_38 (by norm_num) (by norm_num)

theorem q77_39 : (List.range' 44023 1855).all (C18.nodeOK G18) = true :=
  all_comb q77_38 p77_39 (by norm_num) (by norm_num)

theorem q77_40 : (List.range' 44023 1942).all (C18.nodeOK G18) = true :=
  all_comb q77_39 p77_40 (by norm_num) (by norm_num)

theorem q77_41 : (List.range' 44023 1993).all (C18.nodeOK G18) = true :=
  all_comb q77_40 p77_41 (by norm_num) (by norm_num)

theorem q77_42 : (List.range' 44023 2037).all (C18.nodeOK G18) = true :=
  all_comb q77_41 p77_42 (by norm_num) (by norm_num)

theorem q77_43 : (List.range' 44023 2076).all (C18.nodeOK G18) = true :=
  all_comb q77_42 p77_43 (by norm_num) (by norm_num)

theorem q77_44 : (List.range' 44023 2117).all (C18.nodeOK G18) = true :=
  all_comb q77_43 p77_44 (by norm_num) (by norm_num)

theorem q77_45 : (List.range' 44023 2187).all (C18.nodeOK G18) = true :=
  all_comb q77_44 p77_45 (by norm_num) (by norm_num)

theorem q77_46 : (List.range' 44023 2261).all (C18.nodeOK G18) = true :=
  all_comb q77_45 p77_46 (by norm_num) (by norm_num)

theorem q77_47 : (List.range' 44023 2331).all (C18.nodeOK G18) = true :=
  all_comb q77_46 p77_47 (by norm_num) (by norm_num)

theorem q77_48 : (List.range' 44023 2356).all (C18.nodeOK G18) = true :=
  all_comb q77_47 p77_48 (by norm_num) (by norm_num)

theorem ok77 : (List.range' 44023 2356).all (C18.nodeOK G18) = true :=
  q77_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
