/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 26558..27508. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p28_0 : (List.range' 26558 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_1 : (List.range' 26578 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_2 : (List.range' 26598 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_3 : (List.range' 26616 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_4 : (List.range' 26636 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_5 : (List.range' 26663 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_6 : (List.range' 26689 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_7 : (List.range' 26711 7).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_8 : (List.range' 26718 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_9 : (List.range' 26732 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_10 : (List.range' 26749 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_11 : (List.range' 26778 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_12 : (List.range' 26802 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_13 : (List.range' 26827 27).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_14 : (List.range' 26854 22).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_15 : (List.range' 26876 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_16 : (List.range' 26894 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_17 : (List.range' 26910 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_18 : (List.range' 26930 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_19 : (List.range' 26945 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_20 : (List.range' 26974 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_21 : (List.range' 27003 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_22 : (List.range' 27012 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_23 : (List.range' 27030 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_24 : (List.range' 27044 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_25 : (List.range' 27058 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_26 : (List.range' 27083 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_27 : (List.range' 27086 3).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_28 : (List.range' 27089 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_29 : (List.range' 27114 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_30 : (List.range' 27140 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_31 : (List.range' 27149 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_32 : (List.range' 27174 41).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_33 : (List.range' 27215 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_34 : (List.range' 27240 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_35 : (List.range' 27250 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_36 : (List.range' 27273 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_37 : (List.range' 27298 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_38 : (List.range' 27316 8).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_39 : (List.range' 27324 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_40 : (List.range' 27333 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_41 : (List.range' 27350 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_42 : (List.range' 27369 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_43 : (List.range' 27379 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_44 : (List.range' 27394 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_45 : (List.range' 27405 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_46 : (List.range' 27425 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_47 : (List.range' 27445 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_48 : (List.range' 27465 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_49 : (List.range' 27471 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_50 : (List.range' 27489 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p28_51 : (List.range' 27508 1).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q28_0 : (List.range' 26558 20).all (C15.nodeOK G15) = true :=
  p28_0

theorem q28_1 : (List.range' 26558 40).all (C15.nodeOK G15) = true :=
  all_comb q28_0 p28_1 (by norm_num) (by norm_num)

theorem q28_2 : (List.range' 26558 58).all (C15.nodeOK G15) = true :=
  all_comb q28_1 p28_2 (by norm_num) (by norm_num)

theorem q28_3 : (List.range' 26558 78).all (C15.nodeOK G15) = true :=
  all_comb q28_2 p28_3 (by norm_num) (by norm_num)

theorem q28_4 : (List.range' 26558 105).all (C15.nodeOK G15) = true :=
  all_comb q28_3 p28_4 (by norm_num) (by norm_num)

theorem q28_5 : (List.range' 26558 131).all (C15.nodeOK G15) = true :=
  all_comb q28_4 p28_5 (by norm_num) (by norm_num)

theorem q28_6 : (List.range' 26558 153).all (C15.nodeOK G15) = true :=
  all_comb q28_5 p28_6 (by norm_num) (by norm_num)

theorem q28_7 : (List.range' 26558 160).all (C15.nodeOK G15) = true :=
  all_comb q28_6 p28_7 (by norm_num) (by norm_num)

theorem q28_8 : (List.range' 26558 174).all (C15.nodeOK G15) = true :=
  all_comb q28_7 p28_8 (by norm_num) (by norm_num)

theorem q28_9 : (List.range' 26558 191).all (C15.nodeOK G15) = true :=
  all_comb q28_8 p28_9 (by norm_num) (by norm_num)

theorem q28_10 : (List.range' 26558 220).all (C15.nodeOK G15) = true :=
  all_comb q28_9 p28_10 (by norm_num) (by norm_num)

theorem q28_11 : (List.range' 26558 244).all (C15.nodeOK G15) = true :=
  all_comb q28_10 p28_11 (by norm_num) (by norm_num)

theorem q28_12 : (List.range' 26558 269).all (C15.nodeOK G15) = true :=
  all_comb q28_11 p28_12 (by norm_num) (by norm_num)

theorem q28_13 : (List.range' 26558 296).all (C15.nodeOK G15) = true :=
  all_comb q28_12 p28_13 (by norm_num) (by norm_num)

theorem q28_14 : (List.range' 26558 318).all (C15.nodeOK G15) = true :=
  all_comb q28_13 p28_14 (by norm_num) (by norm_num)

theorem q28_15 : (List.range' 26558 336).all (C15.nodeOK G15) = true :=
  all_comb q28_14 p28_15 (by norm_num) (by norm_num)

theorem q28_16 : (List.range' 26558 352).all (C15.nodeOK G15) = true :=
  all_comb q28_15 p28_16 (by norm_num) (by norm_num)

theorem q28_17 : (List.range' 26558 372).all (C15.nodeOK G15) = true :=
  all_comb q28_16 p28_17 (by norm_num) (by norm_num)

theorem q28_18 : (List.range' 26558 387).all (C15.nodeOK G15) = true :=
  all_comb q28_17 p28_18 (by norm_num) (by norm_num)

theorem q28_19 : (List.range' 26558 416).all (C15.nodeOK G15) = true :=
  all_comb q28_18 p28_19 (by norm_num) (by norm_num)

theorem q28_20 : (List.range' 26558 445).all (C15.nodeOK G15) = true :=
  all_comb q28_19 p28_20 (by norm_num) (by norm_num)

theorem q28_21 : (List.range' 26558 454).all (C15.nodeOK G15) = true :=
  all_comb q28_20 p28_21 (by norm_num) (by norm_num)

theorem q28_22 : (List.range' 26558 472).all (C15.nodeOK G15) = true :=
  all_comb q28_21 p28_22 (by norm_num) (by norm_num)

theorem q28_23 : (List.range' 26558 486).all (C15.nodeOK G15) = true :=
  all_comb q28_22 p28_23 (by norm_num) (by norm_num)

theorem q28_24 : (List.range' 26558 500).all (C15.nodeOK G15) = true :=
  all_comb q28_23 p28_24 (by norm_num) (by norm_num)

theorem q28_25 : (List.range' 26558 525).all (C15.nodeOK G15) = true :=
  all_comb q28_24 p28_25 (by norm_num) (by norm_num)

theorem q28_26 : (List.range' 26558 528).all (C15.nodeOK G15) = true :=
  all_comb q28_25 p28_26 (by norm_num) (by norm_num)

theorem q28_27 : (List.range' 26558 531).all (C15.nodeOK G15) = true :=
  all_comb q28_26 p28_27 (by norm_num) (by norm_num)

theorem q28_28 : (List.range' 26558 556).all (C15.nodeOK G15) = true :=
  all_comb q28_27 p28_28 (by norm_num) (by norm_num)

theorem q28_29 : (List.range' 26558 582).all (C15.nodeOK G15) = true :=
  all_comb q28_28 p28_29 (by norm_num) (by norm_num)

theorem q28_30 : (List.range' 26558 591).all (C15.nodeOK G15) = true :=
  all_comb q28_29 p28_30 (by norm_num) (by norm_num)

theorem q28_31 : (List.range' 26558 616).all (C15.nodeOK G15) = true :=
  all_comb q28_30 p28_31 (by norm_num) (by norm_num)

theorem q28_32 : (List.range' 26558 657).all (C15.nodeOK G15) = true :=
  all_comb q28_31 p28_32 (by norm_num) (by norm_num)

theorem q28_33 : (List.range' 26558 682).all (C15.nodeOK G15) = true :=
  all_comb q28_32 p28_33 (by norm_num) (by norm_num)

theorem q28_34 : (List.range' 26558 692).all (C15.nodeOK G15) = true :=
  all_comb q28_33 p28_34 (by norm_num) (by norm_num)

theorem q28_35 : (List.range' 26558 715).all (C15.nodeOK G15) = true :=
  all_comb q28_34 p28_35 (by norm_num) (by norm_num)

theorem q28_36 : (List.range' 26558 740).all (C15.nodeOK G15) = true :=
  all_comb q28_35 p28_36 (by norm_num) (by norm_num)

theorem q28_37 : (List.range' 26558 758).all (C15.nodeOK G15) = true :=
  all_comb q28_36 p28_37 (by norm_num) (by norm_num)

theorem q28_38 : (List.range' 26558 766).all (C15.nodeOK G15) = true :=
  all_comb q28_37 p28_38 (by norm_num) (by norm_num)

theorem q28_39 : (List.range' 26558 775).all (C15.nodeOK G15) = true :=
  all_comb q28_38 p28_39 (by norm_num) (by norm_num)

theorem q28_40 : (List.range' 26558 792).all (C15.nodeOK G15) = true :=
  all_comb q28_39 p28_40 (by norm_num) (by norm_num)

theorem q28_41 : (List.range' 26558 811).all (C15.nodeOK G15) = true :=
  all_comb q28_40 p28_41 (by norm_num) (by norm_num)

theorem q28_42 : (List.range' 26558 821).all (C15.nodeOK G15) = true :=
  all_comb q28_41 p28_42 (by norm_num) (by norm_num)

theorem q28_43 : (List.range' 26558 836).all (C15.nodeOK G15) = true :=
  all_comb q28_42 p28_43 (by norm_num) (by norm_num)

theorem q28_44 : (List.range' 26558 847).all (C15.nodeOK G15) = true :=
  all_comb q28_43 p28_44 (by norm_num) (by norm_num)

theorem q28_45 : (List.range' 26558 867).all (C15.nodeOK G15) = true :=
  all_comb q28_44 p28_45 (by norm_num) (by norm_num)

theorem q28_46 : (List.range' 26558 887).all (C15.nodeOK G15) = true :=
  all_comb q28_45 p28_46 (by norm_num) (by norm_num)

theorem q28_47 : (List.range' 26558 907).all (C15.nodeOK G15) = true :=
  all_comb q28_46 p28_47 (by norm_num) (by norm_num)

theorem q28_48 : (List.range' 26558 913).all (C15.nodeOK G15) = true :=
  all_comb q28_47 p28_48 (by norm_num) (by norm_num)

theorem q28_49 : (List.range' 26558 931).all (C15.nodeOK G15) = true :=
  all_comb q28_48 p28_49 (by norm_num) (by norm_num)

theorem q28_50 : (List.range' 26558 950).all (C15.nodeOK G15) = true :=
  all_comb q28_49 p28_50 (by norm_num) (by norm_num)

theorem q28_51 : (List.range' 26558 951).all (C15.nodeOK G15) = true :=
  all_comb q28_50 p28_51 (by norm_num) (by norm_num)

theorem ok28 : (List.range' 26558 951).all (C15.nodeOK G15) = true :=
  q28_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
