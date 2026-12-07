/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15Data

/-! Kernel check of run-budget certificate nodes 22099..23178. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open NormalNumbers.SqrtTwoRoutes.RunBudget14

set_option maxRecDepth 100000 in
theorem p24_0 : (List.range' 22099 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_1 : (List.range' 22110 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_2 : (List.range' 22135 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_3 : (List.range' 22148 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_4 : (List.range' 22166 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_5 : (List.range' 22198 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_6 : (List.range' 22214 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_7 : (List.range' 22233 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_8 : (List.range' 22250 24).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_9 : (List.range' 22274 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_10 : (List.range' 22293 32).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_11 : (List.range' 22325 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_12 : (List.range' 22341 19).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_13 : (List.range' 22360 56).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_14 : (List.range' 22416 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_15 : (List.range' 22453 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_16 : (List.range' 22486 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_17 : (List.range' 22503 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_18 : (List.range' 22514 6).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_19 : (List.range' 22520 20).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_20 : (List.range' 22540 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_21 : (List.range' 22565 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_22 : (List.range' 22579 18).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_23 : (List.range' 22597 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_24 : (List.range' 22610 11).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_25 : (List.range' 22621 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_26 : (List.range' 22634 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_27 : (List.range' 22644 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_28 : (List.range' 22658 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_29 : (List.range' 22672 14).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_30 : (List.range' 22686 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_31 : (List.range' 22699 15).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_32 : (List.range' 22714 13).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_33 : (List.range' 22727 26).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_34 : (List.range' 22753 16).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_35 : (List.range' 22769 10).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_36 : (List.range' 22779 23).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_37 : (List.range' 22802 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_38 : (List.range' 22823 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_39 : (List.range' 22848 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_40 : (List.range' 22865 31).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_41 : (List.range' 22896 37).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_42 : (List.range' 22933 40).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_43 : (List.range' 22973 33).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_44 : (List.range' 23006 9).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_45 : (List.range' 23015 17).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_46 : (List.range' 23032 29).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_47 : (List.range' 23061 28).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_48 : (List.range' 23089 39).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_49 : (List.range' 23128 25).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_50 : (List.range' 23153 21).all (C15.nodeOK G15) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p24_51 : (List.range' 23174 5).all (C15.nodeOK G15) = true := by
  decide +kernel

theorem q24_0 : (List.range' 22099 11).all (C15.nodeOK G15) = true :=
  p24_0

theorem q24_1 : (List.range' 22099 36).all (C15.nodeOK G15) = true :=
  all_comb q24_0 p24_1 (by norm_num) (by norm_num)

theorem q24_2 : (List.range' 22099 49).all (C15.nodeOK G15) = true :=
  all_comb q24_1 p24_2 (by norm_num) (by norm_num)

theorem q24_3 : (List.range' 22099 67).all (C15.nodeOK G15) = true :=
  all_comb q24_2 p24_3 (by norm_num) (by norm_num)

theorem q24_4 : (List.range' 22099 99).all (C15.nodeOK G15) = true :=
  all_comb q24_3 p24_4 (by norm_num) (by norm_num)

theorem q24_5 : (List.range' 22099 115).all (C15.nodeOK G15) = true :=
  all_comb q24_4 p24_5 (by norm_num) (by norm_num)

theorem q24_6 : (List.range' 22099 134).all (C15.nodeOK G15) = true :=
  all_comb q24_5 p24_6 (by norm_num) (by norm_num)

theorem q24_7 : (List.range' 22099 151).all (C15.nodeOK G15) = true :=
  all_comb q24_6 p24_7 (by norm_num) (by norm_num)

theorem q24_8 : (List.range' 22099 175).all (C15.nodeOK G15) = true :=
  all_comb q24_7 p24_8 (by norm_num) (by norm_num)

theorem q24_9 : (List.range' 22099 194).all (C15.nodeOK G15) = true :=
  all_comb q24_8 p24_9 (by norm_num) (by norm_num)

theorem q24_10 : (List.range' 22099 226).all (C15.nodeOK G15) = true :=
  all_comb q24_9 p24_10 (by norm_num) (by norm_num)

theorem q24_11 : (List.range' 22099 242).all (C15.nodeOK G15) = true :=
  all_comb q24_10 p24_11 (by norm_num) (by norm_num)

theorem q24_12 : (List.range' 22099 261).all (C15.nodeOK G15) = true :=
  all_comb q24_11 p24_12 (by norm_num) (by norm_num)

theorem q24_13 : (List.range' 22099 317).all (C15.nodeOK G15) = true :=
  all_comb q24_12 p24_13 (by norm_num) (by norm_num)

theorem q24_14 : (List.range' 22099 354).all (C15.nodeOK G15) = true :=
  all_comb q24_13 p24_14 (by norm_num) (by norm_num)

theorem q24_15 : (List.range' 22099 387).all (C15.nodeOK G15) = true :=
  all_comb q24_14 p24_15 (by norm_num) (by norm_num)

theorem q24_16 : (List.range' 22099 404).all (C15.nodeOK G15) = true :=
  all_comb q24_15 p24_16 (by norm_num) (by norm_num)

theorem q24_17 : (List.range' 22099 415).all (C15.nodeOK G15) = true :=
  all_comb q24_16 p24_17 (by norm_num) (by norm_num)

theorem q24_18 : (List.range' 22099 421).all (C15.nodeOK G15) = true :=
  all_comb q24_17 p24_18 (by norm_num) (by norm_num)

theorem q24_19 : (List.range' 22099 441).all (C15.nodeOK G15) = true :=
  all_comb q24_18 p24_19 (by norm_num) (by norm_num)

theorem q24_20 : (List.range' 22099 466).all (C15.nodeOK G15) = true :=
  all_comb q24_19 p24_20 (by norm_num) (by norm_num)

theorem q24_21 : (List.range' 22099 480).all (C15.nodeOK G15) = true :=
  all_comb q24_20 p24_21 (by norm_num) (by norm_num)

theorem q24_22 : (List.range' 22099 498).all (C15.nodeOK G15) = true :=
  all_comb q24_21 p24_22 (by norm_num) (by norm_num)

theorem q24_23 : (List.range' 22099 511).all (C15.nodeOK G15) = true :=
  all_comb q24_22 p24_23 (by norm_num) (by norm_num)

theorem q24_24 : (List.range' 22099 522).all (C15.nodeOK G15) = true :=
  all_comb q24_23 p24_24 (by norm_num) (by norm_num)

theorem q24_25 : (List.range' 22099 535).all (C15.nodeOK G15) = true :=
  all_comb q24_24 p24_25 (by norm_num) (by norm_num)

theorem q24_26 : (List.range' 22099 545).all (C15.nodeOK G15) = true :=
  all_comb q24_25 p24_26 (by norm_num) (by norm_num)

theorem q24_27 : (List.range' 22099 559).all (C15.nodeOK G15) = true :=
  all_comb q24_26 p24_27 (by norm_num) (by norm_num)

theorem q24_28 : (List.range' 22099 573).all (C15.nodeOK G15) = true :=
  all_comb q24_27 p24_28 (by norm_num) (by norm_num)

theorem q24_29 : (List.range' 22099 587).all (C15.nodeOK G15) = true :=
  all_comb q24_28 p24_29 (by norm_num) (by norm_num)

theorem q24_30 : (List.range' 22099 600).all (C15.nodeOK G15) = true :=
  all_comb q24_29 p24_30 (by norm_num) (by norm_num)

theorem q24_31 : (List.range' 22099 615).all (C15.nodeOK G15) = true :=
  all_comb q24_30 p24_31 (by norm_num) (by norm_num)

theorem q24_32 : (List.range' 22099 628).all (C15.nodeOK G15) = true :=
  all_comb q24_31 p24_32 (by norm_num) (by norm_num)

theorem q24_33 : (List.range' 22099 654).all (C15.nodeOK G15) = true :=
  all_comb q24_32 p24_33 (by norm_num) (by norm_num)

theorem q24_34 : (List.range' 22099 670).all (C15.nodeOK G15) = true :=
  all_comb q24_33 p24_34 (by norm_num) (by norm_num)

theorem q24_35 : (List.range' 22099 680).all (C15.nodeOK G15) = true :=
  all_comb q24_34 p24_35 (by norm_num) (by norm_num)

theorem q24_36 : (List.range' 22099 703).all (C15.nodeOK G15) = true :=
  all_comb q24_35 p24_36 (by norm_num) (by norm_num)

theorem q24_37 : (List.range' 22099 724).all (C15.nodeOK G15) = true :=
  all_comb q24_36 p24_37 (by norm_num) (by norm_num)

theorem q24_38 : (List.range' 22099 749).all (C15.nodeOK G15) = true :=
  all_comb q24_37 p24_38 (by norm_num) (by norm_num)

theorem q24_39 : (List.range' 22099 766).all (C15.nodeOK G15) = true :=
  all_comb q24_38 p24_39 (by norm_num) (by norm_num)

theorem q24_40 : (List.range' 22099 797).all (C15.nodeOK G15) = true :=
  all_comb q24_39 p24_40 (by norm_num) (by norm_num)

theorem q24_41 : (List.range' 22099 834).all (C15.nodeOK G15) = true :=
  all_comb q24_40 p24_41 (by norm_num) (by norm_num)

theorem q24_42 : (List.range' 22099 874).all (C15.nodeOK G15) = true :=
  all_comb q24_41 p24_42 (by norm_num) (by norm_num)

theorem q24_43 : (List.range' 22099 907).all (C15.nodeOK G15) = true :=
  all_comb q24_42 p24_43 (by norm_num) (by norm_num)

theorem q24_44 : (List.range' 22099 916).all (C15.nodeOK G15) = true :=
  all_comb q24_43 p24_44 (by norm_num) (by norm_num)

theorem q24_45 : (List.range' 22099 933).all (C15.nodeOK G15) = true :=
  all_comb q24_44 p24_45 (by norm_num) (by norm_num)

theorem q24_46 : (List.range' 22099 962).all (C15.nodeOK G15) = true :=
  all_comb q24_45 p24_46 (by norm_num) (by norm_num)

theorem q24_47 : (List.range' 22099 990).all (C15.nodeOK G15) = true :=
  all_comb q24_46 p24_47 (by norm_num) (by norm_num)

theorem q24_48 : (List.range' 22099 1029).all (C15.nodeOK G15) = true :=
  all_comb q24_47 p24_48 (by norm_num) (by norm_num)

theorem q24_49 : (List.range' 22099 1054).all (C15.nodeOK G15) = true :=
  all_comb q24_48 p24_49 (by norm_num) (by norm_num)

theorem q24_50 : (List.range' 22099 1075).all (C15.nodeOK G15) = true :=
  all_comb q24_49 p24_50 (by norm_num) (by norm_num)

theorem q24_51 : (List.range' 22099 1080).all (C15.nodeOK G15) = true :=
  all_comb q24_50 p24_51 (by norm_num) (by norm_num)

theorem ok24 : (List.range' 22099 1080).all (C15.nodeOK G15) = true :=
  q24_51

end NormalNumbers.SqrtTwoRoutes.RunBudget15
