/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 12036..12958. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p14_0 : (List.range' 12036 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_1 : (List.range' 12053 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_2 : (List.range' 12072 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_3 : (List.range' 12099 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_4 : (List.range' 12119 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_5 : (List.range' 12140 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_6 : (List.range' 12160 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_7 : (List.range' 12172 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_8 : (List.range' 12194 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_9 : (List.range' 12213 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_10 : (List.range' 12234 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_11 : (List.range' 12245 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_12 : (List.range' 12264 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_13 : (List.range' 12280 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_14 : (List.range' 12290 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_15 : (List.range' 12303 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_16 : (List.range' 12314 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_17 : (List.range' 12337 5).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_18 : (List.range' 12342 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_19 : (List.range' 12352 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_20 : (List.range' 12367 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_21 : (List.range' 12379 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_22 : (List.range' 12410 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_23 : (List.range' 12425 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_24 : (List.range' 12456 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_25 : (List.range' 12479 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_26 : (List.range' 12490 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_27 : (List.range' 12501 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_28 : (List.range' 12525 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_29 : (List.range' 12544 12).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_30 : (List.range' 12556 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_31 : (List.range' 12578 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_32 : (List.range' 12599 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_33 : (List.range' 12619 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_34 : (List.range' 12648 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_35 : (List.range' 12657 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_36 : (List.range' 12680 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_37 : (List.range' 12707 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_38 : (List.range' 12727 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_39 : (List.range' 12756 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_40 : (List.range' 12769 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_41 : (List.range' 12792 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_42 : (List.range' 12811 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_43 : (List.range' 12832 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_44 : (List.range' 12850 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_45 : (List.range' 12870 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_46 : (List.range' 12886 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_47 : (List.range' 12902 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_48 : (List.range' 12922 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p14_49 : (List.range' 12940 19).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q14_0 : (List.range' 12036 17).all (C15.nodeOK G15) = true :=
  p14_0

theorem q14_1 : (List.range' 12036 36).all (C15.nodeOK G15) = true :=
  all_comb q14_0 p14_1 (by norm_num) (by norm_num)

theorem q14_2 : (List.range' 12036 63).all (C15.nodeOK G15) = true :=
  all_comb q14_1 p14_2 (by norm_num) (by norm_num)

theorem q14_3 : (List.range' 12036 83).all (C15.nodeOK G15) = true :=
  all_comb q14_2 p14_3 (by norm_num) (by norm_num)

theorem q14_4 : (List.range' 12036 104).all (C15.nodeOK G15) = true :=
  all_comb q14_3 p14_4 (by norm_num) (by norm_num)

theorem q14_5 : (List.range' 12036 124).all (C15.nodeOK G15) = true :=
  all_comb q14_4 p14_5 (by norm_num) (by norm_num)

theorem q14_6 : (List.range' 12036 136).all (C15.nodeOK G15) = true :=
  all_comb q14_5 p14_6 (by norm_num) (by norm_num)

theorem q14_7 : (List.range' 12036 158).all (C15.nodeOK G15) = true :=
  all_comb q14_6 p14_7 (by norm_num) (by norm_num)

theorem q14_8 : (List.range' 12036 177).all (C15.nodeOK G15) = true :=
  all_comb q14_7 p14_8 (by norm_num) (by norm_num)

theorem q14_9 : (List.range' 12036 198).all (C15.nodeOK G15) = true :=
  all_comb q14_8 p14_9 (by norm_num) (by norm_num)

theorem q14_10 : (List.range' 12036 209).all (C15.nodeOK G15) = true :=
  all_comb q14_9 p14_10 (by norm_num) (by norm_num)

theorem q14_11 : (List.range' 12036 228).all (C15.nodeOK G15) = true :=
  all_comb q14_10 p14_11 (by norm_num) (by norm_num)

theorem q14_12 : (List.range' 12036 244).all (C15.nodeOK G15) = true :=
  all_comb q14_11 p14_12 (by norm_num) (by norm_num)

theorem q14_13 : (List.range' 12036 254).all (C15.nodeOK G15) = true :=
  all_comb q14_12 p14_13 (by norm_num) (by norm_num)

theorem q14_14 : (List.range' 12036 267).all (C15.nodeOK G15) = true :=
  all_comb q14_13 p14_14 (by norm_num) (by norm_num)

theorem q14_15 : (List.range' 12036 278).all (C15.nodeOK G15) = true :=
  all_comb q14_14 p14_15 (by norm_num) (by norm_num)

theorem q14_16 : (List.range' 12036 301).all (C15.nodeOK G15) = true :=
  all_comb q14_15 p14_16 (by norm_num) (by norm_num)

theorem q14_17 : (List.range' 12036 306).all (C15.nodeOK G15) = true :=
  all_comb q14_16 p14_17 (by norm_num) (by norm_num)

theorem q14_18 : (List.range' 12036 316).all (C15.nodeOK G15) = true :=
  all_comb q14_17 p14_18 (by norm_num) (by norm_num)

theorem q14_19 : (List.range' 12036 331).all (C15.nodeOK G15) = true :=
  all_comb q14_18 p14_19 (by norm_num) (by norm_num)

theorem q14_20 : (List.range' 12036 343).all (C15.nodeOK G15) = true :=
  all_comb q14_19 p14_20 (by norm_num) (by norm_num)

theorem q14_21 : (List.range' 12036 374).all (C15.nodeOK G15) = true :=
  all_comb q14_20 p14_21 (by norm_num) (by norm_num)

theorem q14_22 : (List.range' 12036 389).all (C15.nodeOK G15) = true :=
  all_comb q14_21 p14_22 (by norm_num) (by norm_num)

theorem q14_23 : (List.range' 12036 420).all (C15.nodeOK G15) = true :=
  all_comb q14_22 p14_23 (by norm_num) (by norm_num)

theorem q14_24 : (List.range' 12036 443).all (C15.nodeOK G15) = true :=
  all_comb q14_23 p14_24 (by norm_num) (by norm_num)

theorem q14_25 : (List.range' 12036 454).all (C15.nodeOK G15) = true :=
  all_comb q14_24 p14_25 (by norm_num) (by norm_num)

theorem q14_26 : (List.range' 12036 465).all (C15.nodeOK G15) = true :=
  all_comb q14_25 p14_26 (by norm_num) (by norm_num)

theorem q14_27 : (List.range' 12036 489).all (C15.nodeOK G15) = true :=
  all_comb q14_26 p14_27 (by norm_num) (by norm_num)

theorem q14_28 : (List.range' 12036 508).all (C15.nodeOK G15) = true :=
  all_comb q14_27 p14_28 (by norm_num) (by norm_num)

theorem q14_29 : (List.range' 12036 520).all (C15.nodeOK G15) = true :=
  all_comb q14_28 p14_29 (by norm_num) (by norm_num)

theorem q14_30 : (List.range' 12036 542).all (C15.nodeOK G15) = true :=
  all_comb q14_29 p14_30 (by norm_num) (by norm_num)

theorem q14_31 : (List.range' 12036 563).all (C15.nodeOK G15) = true :=
  all_comb q14_30 p14_31 (by norm_num) (by norm_num)

theorem q14_32 : (List.range' 12036 583).all (C15.nodeOK G15) = true :=
  all_comb q14_31 p14_32 (by norm_num) (by norm_num)

theorem q14_33 : (List.range' 12036 612).all (C15.nodeOK G15) = true :=
  all_comb q14_32 p14_33 (by norm_num) (by norm_num)

theorem q14_34 : (List.range' 12036 621).all (C15.nodeOK G15) = true :=
  all_comb q14_33 p14_34 (by norm_num) (by norm_num)

theorem q14_35 : (List.range' 12036 644).all (C15.nodeOK G15) = true :=
  all_comb q14_34 p14_35 (by norm_num) (by norm_num)

theorem q14_36 : (List.range' 12036 671).all (C15.nodeOK G15) = true :=
  all_comb q14_35 p14_36 (by norm_num) (by norm_num)

theorem q14_37 : (List.range' 12036 691).all (C15.nodeOK G15) = true :=
  all_comb q14_36 p14_37 (by norm_num) (by norm_num)

theorem q14_38 : (List.range' 12036 720).all (C15.nodeOK G15) = true :=
  all_comb q14_37 p14_38 (by norm_num) (by norm_num)

theorem q14_39 : (List.range' 12036 733).all (C15.nodeOK G15) = true :=
  all_comb q14_38 p14_39 (by norm_num) (by norm_num)

theorem q14_40 : (List.range' 12036 756).all (C15.nodeOK G15) = true :=
  all_comb q14_39 p14_40 (by norm_num) (by norm_num)

theorem q14_41 : (List.range' 12036 775).all (C15.nodeOK G15) = true :=
  all_comb q14_40 p14_41 (by norm_num) (by norm_num)

theorem q14_42 : (List.range' 12036 796).all (C15.nodeOK G15) = true :=
  all_comb q14_41 p14_42 (by norm_num) (by norm_num)

theorem q14_43 : (List.range' 12036 814).all (C15.nodeOK G15) = true :=
  all_comb q14_42 p14_43 (by norm_num) (by norm_num)

theorem q14_44 : (List.range' 12036 834).all (C15.nodeOK G15) = true :=
  all_comb q14_43 p14_44 (by norm_num) (by norm_num)

theorem q14_45 : (List.range' 12036 850).all (C15.nodeOK G15) = true :=
  all_comb q14_44 p14_45 (by norm_num) (by norm_num)

theorem q14_46 : (List.range' 12036 866).all (C15.nodeOK G15) = true :=
  all_comb q14_45 p14_46 (by norm_num) (by norm_num)

theorem q14_47 : (List.range' 12036 886).all (C15.nodeOK G15) = true :=
  all_comb q14_46 p14_47 (by norm_num) (by norm_num)

theorem q14_48 : (List.range' 12036 904).all (C15.nodeOK G15) = true :=
  all_comb q14_47 p14_48 (by norm_num) (by norm_num)

theorem q14_49 : (List.range' 12036 923).all (C15.nodeOK G15) = true :=
  all_comb q14_48 p14_49 (by norm_num) (by norm_num)

theorem ok14 : (List.range' 12036 923).all (C15.nodeOK G15) = true :=
  q14_49

end NormalNumbers.SqrtTwoRoutes.RunBudget15
