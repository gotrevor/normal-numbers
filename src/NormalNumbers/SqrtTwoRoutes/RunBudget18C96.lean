/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget18Data

/-! Kernel check of run-budget certificate nodes 86694..89326. -/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget18

open RunBudget14 RunBudgetW

set_option maxRecDepth 100000 in
theorem p96_0 : (List.range' 86694 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_1 : (List.range' 86751 25).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_2 : (List.range' 86776 36).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_3 : (List.range' 86812 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_4 : (List.range' 86871 65).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_5 : (List.range' 86936 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_6 : (List.range' 86981 75).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_7 : (List.range' 87056 34).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_8 : (List.range' 87090 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_9 : (List.range' 87157 42).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_10 : (List.range' 87199 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_11 : (List.range' 87256 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_12 : (List.range' 87312 78).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_13 : (List.range' 87390 55).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_14 : (List.range' 87445 78).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_15 : (List.range' 87523 73).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_16 : (List.range' 87596 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_17 : (List.range' 87644 67).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_18 : (List.range' 87711 37).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_19 : (List.range' 87748 43).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_20 : (List.range' 87791 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_21 : (List.range' 87837 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_22 : (List.range' 87887 45).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_23 : (List.range' 87932 62).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_24 : (List.range' 87994 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_25 : (List.range' 88055 59).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_26 : (List.range' 88114 77).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_27 : (List.range' 88191 57).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_28 : (List.range' 88248 46).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_29 : (List.range' 88294 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_30 : (List.range' 88342 44).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_31 : (List.range' 88386 38).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_32 : (List.range' 88424 49).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_33 : (List.range' 88473 58).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_34 : (List.range' 88531 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_35 : (List.range' 88591 61).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_36 : (List.range' 88652 29).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_37 : (List.range' 88681 56).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_38 : (List.range' 88737 48).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_39 : (List.range' 88785 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_40 : (List.range' 88832 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_41 : (List.range' 88901 47).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_42 : (List.range' 88948 66).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_43 : (List.range' 89014 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_44 : (List.range' 89066 52).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_45 : (List.range' 89118 50).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_46 : (List.range' 89168 60).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_47 : (List.range' 89228 69).all (C18.nodeOK G18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem p96_48 : (List.range' 89297 30).all (C18.nodeOK G18) = true := by
  decide +kernel

theorem q96_0 : (List.range' 86694 57).all (C18.nodeOK G18) = true :=
  p96_0

theorem q96_1 : (List.range' 86694 82).all (C18.nodeOK G18) = true :=
  all_comb q96_0 p96_1 (by norm_num) (by norm_num)

theorem q96_2 : (List.range' 86694 118).all (C18.nodeOK G18) = true :=
  all_comb q96_1 p96_2 (by norm_num) (by norm_num)

theorem q96_3 : (List.range' 86694 177).all (C18.nodeOK G18) = true :=
  all_comb q96_2 p96_3 (by norm_num) (by norm_num)

theorem q96_4 : (List.range' 86694 242).all (C18.nodeOK G18) = true :=
  all_comb q96_3 p96_4 (by norm_num) (by norm_num)

theorem q96_5 : (List.range' 86694 287).all (C18.nodeOK G18) = true :=
  all_comb q96_4 p96_5 (by norm_num) (by norm_num)

theorem q96_6 : (List.range' 86694 362).all (C18.nodeOK G18) = true :=
  all_comb q96_5 p96_6 (by norm_num) (by norm_num)

theorem q96_7 : (List.range' 86694 396).all (C18.nodeOK G18) = true :=
  all_comb q96_6 p96_7 (by norm_num) (by norm_num)

theorem q96_8 : (List.range' 86694 463).all (C18.nodeOK G18) = true :=
  all_comb q96_7 p96_8 (by norm_num) (by norm_num)

theorem q96_9 : (List.range' 86694 505).all (C18.nodeOK G18) = true :=
  all_comb q96_8 p96_9 (by norm_num) (by norm_num)

theorem q96_10 : (List.range' 86694 562).all (C18.nodeOK G18) = true :=
  all_comb q96_9 p96_10 (by norm_num) (by norm_num)

theorem q96_11 : (List.range' 86694 618).all (C18.nodeOK G18) = true :=
  all_comb q96_10 p96_11 (by norm_num) (by norm_num)

theorem q96_12 : (List.range' 86694 696).all (C18.nodeOK G18) = true :=
  all_comb q96_11 p96_12 (by norm_num) (by norm_num)

theorem q96_13 : (List.range' 86694 751).all (C18.nodeOK G18) = true :=
  all_comb q96_12 p96_13 (by norm_num) (by norm_num)

theorem q96_14 : (List.range' 86694 829).all (C18.nodeOK G18) = true :=
  all_comb q96_13 p96_14 (by norm_num) (by norm_num)

theorem q96_15 : (List.range' 86694 902).all (C18.nodeOK G18) = true :=
  all_comb q96_14 p96_15 (by norm_num) (by norm_num)

theorem q96_16 : (List.range' 86694 950).all (C18.nodeOK G18) = true :=
  all_comb q96_15 p96_16 (by norm_num) (by norm_num)

theorem q96_17 : (List.range' 86694 1017).all (C18.nodeOK G18) = true :=
  all_comb q96_16 p96_17 (by norm_num) (by norm_num)

theorem q96_18 : (List.range' 86694 1054).all (C18.nodeOK G18) = true :=
  all_comb q96_17 p96_18 (by norm_num) (by norm_num)

theorem q96_19 : (List.range' 86694 1097).all (C18.nodeOK G18) = true :=
  all_comb q96_18 p96_19 (by norm_num) (by norm_num)

theorem q96_20 : (List.range' 86694 1143).all (C18.nodeOK G18) = true :=
  all_comb q96_19 p96_20 (by norm_num) (by norm_num)

theorem q96_21 : (List.range' 86694 1193).all (C18.nodeOK G18) = true :=
  all_comb q96_20 p96_21 (by norm_num) (by norm_num)

theorem q96_22 : (List.range' 86694 1238).all (C18.nodeOK G18) = true :=
  all_comb q96_21 p96_22 (by norm_num) (by norm_num)

theorem q96_23 : (List.range' 86694 1300).all (C18.nodeOK G18) = true :=
  all_comb q96_22 p96_23 (by norm_num) (by norm_num)

theorem q96_24 : (List.range' 86694 1361).all (C18.nodeOK G18) = true :=
  all_comb q96_23 p96_24 (by norm_num) (by norm_num)

theorem q96_25 : (List.range' 86694 1420).all (C18.nodeOK G18) = true :=
  all_comb q96_24 p96_25 (by norm_num) (by norm_num)

theorem q96_26 : (List.range' 86694 1497).all (C18.nodeOK G18) = true :=
  all_comb q96_25 p96_26 (by norm_num) (by norm_num)

theorem q96_27 : (List.range' 86694 1554).all (C18.nodeOK G18) = true :=
  all_comb q96_26 p96_27 (by norm_num) (by norm_num)

theorem q96_28 : (List.range' 86694 1600).all (C18.nodeOK G18) = true :=
  all_comb q96_27 p96_28 (by norm_num) (by norm_num)

theorem q96_29 : (List.range' 86694 1648).all (C18.nodeOK G18) = true :=
  all_comb q96_28 p96_29 (by norm_num) (by norm_num)

theorem q96_30 : (List.range' 86694 1692).all (C18.nodeOK G18) = true :=
  all_comb q96_29 p96_30 (by norm_num) (by norm_num)

theorem q96_31 : (List.range' 86694 1730).all (C18.nodeOK G18) = true :=
  all_comb q96_30 p96_31 (by norm_num) (by norm_num)

theorem q96_32 : (List.range' 86694 1779).all (C18.nodeOK G18) = true :=
  all_comb q96_31 p96_32 (by norm_num) (by norm_num)

theorem q96_33 : (List.range' 86694 1837).all (C18.nodeOK G18) = true :=
  all_comb q96_32 p96_33 (by norm_num) (by norm_num)

theorem q96_34 : (List.range' 86694 1897).all (C18.nodeOK G18) = true :=
  all_comb q96_33 p96_34 (by norm_num) (by norm_num)

theorem q96_35 : (List.range' 86694 1958).all (C18.nodeOK G18) = true :=
  all_comb q96_34 p96_35 (by norm_num) (by norm_num)

theorem q96_36 : (List.range' 86694 1987).all (C18.nodeOK G18) = true :=
  all_comb q96_35 p96_36 (by norm_num) (by norm_num)

theorem q96_37 : (List.range' 86694 2043).all (C18.nodeOK G18) = true :=
  all_comb q96_36 p96_37 (by norm_num) (by norm_num)

theorem q96_38 : (List.range' 86694 2091).all (C18.nodeOK G18) = true :=
  all_comb q96_37 p96_38 (by norm_num) (by norm_num)

theorem q96_39 : (List.range' 86694 2138).all (C18.nodeOK G18) = true :=
  all_comb q96_38 p96_39 (by norm_num) (by norm_num)

theorem q96_40 : (List.range' 86694 2207).all (C18.nodeOK G18) = true :=
  all_comb q96_39 p96_40 (by norm_num) (by norm_num)

theorem q96_41 : (List.range' 86694 2254).all (C18.nodeOK G18) = true :=
  all_comb q96_40 p96_41 (by norm_num) (by norm_num)

theorem q96_42 : (List.range' 86694 2320).all (C18.nodeOK G18) = true :=
  all_comb q96_41 p96_42 (by norm_num) (by norm_num)

theorem q96_43 : (List.range' 86694 2372).all (C18.nodeOK G18) = true :=
  all_comb q96_42 p96_43 (by norm_num) (by norm_num)

theorem q96_44 : (List.range' 86694 2424).all (C18.nodeOK G18) = true :=
  all_comb q96_43 p96_44 (by norm_num) (by norm_num)

theorem q96_45 : (List.range' 86694 2474).all (C18.nodeOK G18) = true :=
  all_comb q96_44 p96_45 (by norm_num) (by norm_num)

theorem q96_46 : (List.range' 86694 2534).all (C18.nodeOK G18) = true :=
  all_comb q96_45 p96_46 (by norm_num) (by norm_num)

theorem q96_47 : (List.range' 86694 2603).all (C18.nodeOK G18) = true :=
  all_comb q96_46 p96_47 (by norm_num) (by norm_num)

theorem q96_48 : (List.range' 86694 2633).all (C18.nodeOK G18) = true :=
  all_comb q96_47 p96_48 (by norm_num) (by norm_num)

theorem ok96 : (List.range' 86694 2633).all (C18.nodeOK G18) = true :=
  q96_48

end NormalNumbers.SqrtTwoRoutes.RunBudget18
