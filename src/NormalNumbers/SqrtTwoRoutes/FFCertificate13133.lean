/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FFCertificate

/-!
# First-minimum certificates for the walk shape {1,31,33} (4,4), levels T = 1..36

GENERATED (2026-11-27) from the exact function-field reduced bases of `ff_lattice.py` by
`ff_lean_cert.py ../menu_1_31_33/es_4,4.log 1 36 c13133_ "{1,31,33} (4,4)"`
(in `experiments/menu_upper`).  Menu {1, 31, 33}, aligned four-cycle walk.
Every `validN` is checked by `decide +kernel`; `first_minN` is then `Cert.first_min`.
Minima `μ(T)`, T = 1..36:
0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 6, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8,
9, 10, 11, 12.

**Controls.**  `trivial_not_valid`: the starting basis `(1,0,0), (0,1,0), (0,0,1)` at T = 12 spans
the same lattice but is not reduced (all leading vectors lie on the `F(y)` axis), and `Valid`
rejects it.  `lowered_not_valid`: the T = 12 certificate with one row degree lowered by one is
rejected (the row does not vanish there).
-/

namespace NormalNumbers.SqrtTwoRoutes.FFCertificate.Cert

/-- `N` for this shape: common denominator of the walk coefficients. -/
def c13133_N : ℤ := 3047424

/-- `Y = N X^J y(1/X)` for this shape (support [4, 8, 12]). -/
def c13133_Y : IP := [1, 0, 0, 0, 192, 0, 0, 0, 24576]

/-- FF first-minimum certificate, level T = 1, mu = 0. -/
def c13133_1 : Cert where
  T := 1
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [], [1]]]
  δ := ![0, 0, 1]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid1 : c13133_1.Valid := by decide +kernel

theorem c13133_first_min1 : c13133_1.FirstMin :=
  c13133_1.first_min c13133_valid1

/-- FF first-minimum certificate, level T = 2, mu = 0. -/
def c13133_2 : Cert where
  T := 2
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [], [1]]]
  δ := ![0, 0, 2]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid2 : c13133_2.Valid := by decide +kernel

theorem c13133_first_min2 : c13133_2.FirstMin :=
  c13133_2.first_min c13133_valid2

/-- FF first-minimum certificate, level T = 3, mu = 0. -/
def c13133_3 : Cert where
  T := 3
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [], [1]]]
  δ := ![0, 0, 3]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid3 : c13133_3.Valid := by decide +kernel

theorem c13133_first_min3 : c13133_3.FirstMin :=
  c13133_3.first_min c13133_valid3

/-- FF first-minimum certificate, level T = 4, mu = 0. -/
def c13133_4 : Cert where
  T := 4
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [], [1]]]
  δ := ![0, 0, 4]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid4 : c13133_4.Valid := by decide +kernel

theorem c13133_first_min4 : c13133_4.FirstMin :=
  c13133_4.first_min c13133_valid4

/-- FF first-minimum certificate, level T = 5, mu = 0. -/
def c13133_5 : Cert where
  T := 5
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [0, 0, 0, 0, -124], [1]]]
  δ := ![0, 1, 4]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid5 : c13133_5.Valid := by decide +kernel

theorem c13133_first_min5 : c13133_5.FirstMin :=
  c13133_5.first_min c13133_valid5

/-- FF first-minimum certificate, level T = 6, mu = 0. -/
def c13133_6 : Cert where
  T := 6
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [0, 0, 0, 0, -124], [1]]]
  δ := ![0, 2, 4]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid6 : c13133_6.Valid := by decide +kernel

theorem c13133_first_min6 : c13133_6.FirstMin :=
  c13133_6.first_min c13133_valid6

/-- FF first-minimum certificate, level T = 7, mu = 0. -/
def c13133_7 : Cert where
  T := 7
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [0, 0, 0, 0, -124], [1]]]
  δ := ![0, 3, 4]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid7 : c13133_7.Valid := by decide +kernel

theorem c13133_first_min7 : c13133_7.FirstMin :=
  c13133_7.first_min c13133_valid7

/-- FF first-minimum certificate, level T = 8, mu = 0. -/
def c13133_8 : Cert where
  T := 8
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[], [1], []],
    ![[], [0, 0, 0, 0, -124], [1]]]
  δ := ![0, 4, 4]
  sel := ![0, 1, 3]
  D := 1
  μ := 0

theorem c13133_valid8 : c13133_8.Valid := by decide +kernel

theorem c13133_first_min8 : c13133_8.FirstMin :=
  c13133_8.first_min c13133_valid8

/-- FF first-minimum certificate, level T = 9, mu = 1. -/
def c13133_9 : Cert where
  T := 9
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[0, 0, 0, 0, -124], [1], []],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![1, 4, 4]
  sel := ![0, 1, 3]
  D := 8
  μ := 1

theorem c13133_valid9 : c13133_9.Valid := by decide +kernel

theorem c13133_first_min9 : c13133_9.FirstMin :=
  c13133_9.first_min c13133_valid9

/-- FF first-minimum certificate, level T = 10, mu = 2. -/
def c13133_10 : Cert where
  T := 10
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[0, 0, 0, 0, -124], [1], []],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![2, 4, 4]
  sel := ![0, 1, 3]
  D := 8
  μ := 2

theorem c13133_valid10 : c13133_10.Valid := by decide +kernel

theorem c13133_first_min10 : c13133_10.FirstMin :=
  c13133_10.first_min c13133_valid10

/-- FF first-minimum certificate, level T = 11, mu = 3. -/
def c13133_11 : Cert where
  T := 11
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[0, 0, 0, 0, -124], [1], []],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![3, 4, 4]
  sel := ![0, 1, 3]
  D := 8
  μ := 3

theorem c13133_valid11 : c13133_11.Valid := by decide +kernel

theorem c13133_first_min11 : c13133_11.FirstMin :=
  c13133_11.first_min c13133_valid11

/-- FF first-minimum certificate, level T = 12, mu = 4. -/
def c13133_12 : Cert where
  T := 12
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[1], [], []],
    ![[0, 0, 0, 0, -124], [1], []],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![4, 4, 4]
  sel := ![0, 1, 3]
  D := 8
  μ := 4

theorem c13133_valid12 : c13133_12.Valid := by decide +kernel

theorem c13133_first_min12 : c13133_12.FirstMin :=
  c13133_12.first_min c13133_valid12

/-- FF first-minimum certificate, level T = 13, mu = 4. -/
def c13133_13 : Cert where
  T := 13
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[31, 0, 0, 0, -3968], [32], []],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![4, 4, 5]
  sel := ![0, 1, 3]
  D := 7688
  μ := 4

theorem c13133_valid13 : c13133_13.Valid := by decide +kernel

theorem c13133_first_min13 : c13133_13.FirstMin :=
  c13133_13.first_min c13133_valid13

/-- FF first-minimum certificate, level T = 14, mu = 4. -/
def c13133_14 : Cert where
  T := 14
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[31, 0, 0, 0, -3968], [32], []],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![4, 4, 6]
  sel := ![0, 1, 3]
  D := 7688
  μ := 4

theorem c13133_valid14 : c13133_14.Valid := by decide +kernel

theorem c13133_first_min14 : c13133_14.FirstMin :=
  c13133_14.first_min c13133_valid14

/-- FF first-minimum certificate, level T = 15, mu = 4. -/
def c13133_15 : Cert where
  T := 15
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[31, 0, 0, 0, -3968], [32], []],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, 961], [0, 0, 0, 0, -992], [8]]]
  δ := ![4, 4, 7]
  sel := ![0, 1, 3]
  D := 7688
  μ := 4

theorem c13133_valid15 : c13133_15.Valid := by decide +kernel

theorem c13133_first_min15 : c13133_15.FirstMin :=
  c13133_15.first_min c13133_valid15

/-- FF first-minimum certificate, level T = 16, mu = 4. -/
def c13133_16 : Cert where
  T := 16
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[31, 0, 0, 0, -3968], [32], []],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 15376], [0, 0, 0, 0, -248], [1]]]
  δ := ![4, 4, 8]
  sel := ![0, 1, 3]
  D := 961
  μ := 4

theorem c13133_valid16 : c13133_16.Valid := by decide +kernel

theorem c13133_first_min16 : c13133_16.FirstMin :=
  c13133_16.first_min c13133_valid16

/-- FF first-minimum certificate, level T = 17, mu = 4. -/
def c13133_17 : Cert where
  T := 17
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, -2883, 0, 0, 0, 492032], [0, 0, 0, 0, -4960], [8]]]
  δ := ![4, 5, 8]
  sel := ![0, 1, 3]
  D := 238328
  μ := 4

theorem c13133_valid17 : c13133_17.Valid := by decide +kernel

theorem c13133_first_min17 : c13133_17.FirstMin :=
  c13133_17.first_min c13133_valid17

/-- FF first-minimum certificate, level T = 18, mu = 4. -/
def c13133_18 : Cert where
  T := 18
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, -2883, 0, 0, 0, 492032], [0, 0, 0, 0, -4960], [8]]]
  δ := ![4, 6, 8]
  sel := ![0, 1, 3]
  D := 238328
  μ := 4

theorem c13133_valid18 : c13133_18.Valid := by decide +kernel

theorem c13133_first_min18 : c13133_18.FirstMin :=
  c13133_18.first_min c13133_valid18

/-- FF first-minimum certificate, level T = 19, mu = 4. -/
def c13133_19 : Cert where
  T := 19
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -961], [31, 0, 0, 0, -2976], [24]],
    ![[0, 0, 0, 0, -2883, 0, 0, 0, 492032], [0, 0, 0, 0, -4960], [8]]]
  δ := ![4, 7, 8]
  sel := ![0, 1, 3]
  D := 238328
  μ := 4

theorem c13133_valid19 : c13133_19.Valid := by decide +kernel

theorem c13133_first_min19 : c13133_19.FirstMin :=
  c13133_19.first_min c13133_valid19

/-- FF first-minimum certificate, level T = 20, mu = 4. -/
def c13133_20 : Cert where
  T := 20
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, 248, 0, 0, 0, -47616], [1, 0, 0, 0, 384], []],
    ![[0, 0, 0, 0, -2883, 0, 0, 0, 492032], [0, 0, 0, 0, -4960], [8]]]
  δ := ![4, 8, 8]
  sel := ![0, 1, 3]
  D := 7688
  μ := 4

theorem c13133_valid20 : c13133_20.Valid := by decide +kernel

theorem c13133_first_min20 : c13133_20.FirstMin :=
  c13133_20.first_min c13133_valid20

/-- FF first-minimum certificate, level T = 21, mu = 5. -/
def c13133_21 : Cert where
  T := 21
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -7688, 0, 0, 0, 492032], [155, 0, 0, 0, -19840], [128]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![5, 8, 8]
  sel := ![0, 1, 3]
  D := 1042685
  μ := 5

theorem c13133_valid21 : c13133_21.Valid := by decide +kernel

theorem c13133_first_min21 : c13133_21.FirstMin :=
  c13133_21.first_min c13133_valid21

/-- FF first-minimum certificate, level T = 22, mu = 6. -/
def c13133_22 : Cert where
  T := 22
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -7688, 0, 0, 0, 492032], [155, 0, 0, 0, -19840], [128]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![6, 8, 8]
  sel := ![0, 1, 3]
  D := 1042685
  μ := 6

theorem c13133_valid22 : c13133_22.Valid := by decide +kernel

theorem c13133_first_min22 : c13133_22.FirstMin :=
  c13133_22.first_min c13133_valid22

/-- FF first-minimum certificate, level T = 23, mu = 7. -/
def c13133_23 : Cert where
  T := 23
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961], [-2976, 0, 0, 0, 380928], [-3072]],
    ![[0, 0, 0, 0, -7688, 0, 0, 0, 492032], [155, 0, 0, 0, -19840], [128]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![7, 8, 8]
  sel := ![0, 1, 3]
  D := 1042685
  μ := 7

theorem c13133_valid23 : c13133_23.Valid := by decide +kernel

theorem c13133_first_min23 : c13133_23.FirstMin :=
  c13133_23.first_min c13133_valid23

/-- FF first-minimum certificate, level T = 24, mu = 8. -/
def c13133_24 : Cert where
  T := 24
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[31, 0, 0, 0, -5952, 0, 0, 0, 380928], [24, 0, 0, 0, -3072], []],
    ![[0, 0, 0, 0, -7688, 0, 0, 0, 492032], [155, 0, 0, 0, -19840], [128]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![8, 8, 8]
  sel := ![0, 1, 3]
  D := 33635
  μ := 8

theorem c13133_valid24 : c13133_24.Valid := by decide +kernel

theorem c13133_first_min24 : c13133_24.FirstMin :=
  c13133_24.first_min c13133_valid24

/-- FF first-minimum certificate, level T = 25, mu = 8. -/
def c13133_25 : Cert where
  T := 25
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[4805, 0, 0, 0, -1291584, 0, 0, 0, 82661376], [11160, 0, 0, 0, -1428480], [6144]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![8, 8, 9]
  sel := ![0, 1, 3]
  D := 5213425
  μ := 8

theorem c13133_valid25 : c13133_25.Valid := by decide +kernel

theorem c13133_first_min25 : c13133_25.FirstMin :=
  c13133_25.first_min c13133_valid25

/-- FF first-minimum certificate, level T = 26, mu = 8. -/
def c13133_26 : Cert where
  T := 26
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[4805, 0, 0, 0, -1291584, 0, 0, 0, 82661376], [11160, 0, 0, 0, -1428480], [6144]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![8, 8, 10]
  sel := ![0, 1, 3]
  D := 5213425
  μ := 8

theorem c13133_valid26 : c13133_26.Valid := by decide +kernel

theorem c13133_first_min26 : c13133_26.FirstMin :=
  c13133_26.first_min c13133_valid26

/-- FF first-minimum certificate, level T = 27, mu = 8. -/
def c13133_27 : Cert where
  T := 27
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[4805, 0, 0, 0, -1291584, 0, 0, 0, 82661376], [11160, 0, 0, 0, -1428480], [6144]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, -1922, 0, 0, 0, 430528],
      [0, 0, 0, 0, -6200, 0, 0, 0, 238080],
      [7, 0, 0, 0, -1920]]]
  δ := ![8, 8, 11]
  sel := ![0, 1, 3]
  D := 5213425
  μ := 8

theorem c13133_valid27 : c13133_27.Valid := by decide +kernel

theorem c13133_first_min27 : c13133_27.FirstMin :=
  c13133_27.first_min c13133_valid27

/-- FF first-minimum certificate, level T = 28, mu = 8. -/
def c13133_28 : Cert where
  T := 28
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[4805, 0, 0, 0, -1291584, 0, 0, 0, 82661376], [11160, 0, 0, 0, -1428480], [6144]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, -961, 0, 0, 0, 61504, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -6200, 0, 0, 0, -476160],
      [16]]]
  δ := ![8, 8, 12]
  sel := ![0, 1, 3]
  D := 11916400
  μ := 8

theorem c13133_valid28 : c13133_28.Valid := by decide +kernel

theorem c13133_first_min28 : c13133_28.FirstMin :=
  c13133_28.first_min c13133_valid28

/-- FF first-minimum certificate, level T = 29, mu = 8. -/
def c13133_29 : Cert where
  T := 29
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, 961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, 0, 0, 0, 0, -714240],
      [9, 0, 0, 0, 1920]]]
  δ := ![8, 9, 12]
  sel := ![0, 1, 3]
  D := 1340595
  μ := 8

theorem c13133_valid29 : c13133_29.Valid := by decide +kernel

theorem c13133_first_min29 : c13133_29.FirstMin :=
  c13133_29.first_min c13133_valid29

/-- FF first-minimum certificate, level T = 30, mu = 8. -/
def c13133_30 : Cert where
  T := 30
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, 961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, 0, 0, 0, 0, -714240],
      [9, 0, 0, 0, 1920]]]
  δ := ![8, 10, 12]
  sel := ![0, 1, 3]
  D := 1340595
  μ := 8

theorem c13133_valid30 : c13133_30.Valid := by decide +kernel

theorem c13133_first_min30 : c13133_30.FirstMin :=
  c13133_30.first_min c13133_valid30

/-- FF first-minimum certificate, level T = 31, mu = 8. -/
def c13133_31 : Cert where
  T := 31
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 7688, 0, 0, 0, -2952192],
      [155, 0, 0, 0, 29760, 0, 0, 0, -1904640],
      [72, 0, 0, 0, 15360]],
    ![[0, 0, 0, 0, 961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, 0, 0, 0, 0, -714240],
      [9, 0, 0, 0, 1920]]]
  δ := ![8, 11, 12]
  sel := ![0, 1, 3]
  D := 1340595
  μ := 8

theorem c13133_valid31 : c13133_31.Valid := by decide +kernel

theorem c13133_first_min31 : c13133_31.FirstMin :=
  c13133_31.first_min c13133_valid31

/-- FF first-minimum certificate, level T = 32, mu = 8. -/
def c13133_32 : Cert where
  T := 32
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576], []],
    ![[0, 0, 0, 0, 961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, 0, 0, 0, 0, -714240],
      [9, 0, 0, 0, 1920]]]
  δ := ![8, 12, 12]
  sel := ![0, 1, 3]
  D := 8649
  μ := 8

theorem c13133_valid32 : c13133_32.Valid := by decide +kernel

theorem c13133_first_min32 : c13133_32.FirstMin :=
  c13133_32.first_min c13133_valid32

/-- FF first-minimum certificate, level T = 33, mu = 9. -/
def c13133_33 : Cert where
  T := 33
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576], []],
    ![[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576]]]
  δ := ![9, 12, 12]
  sel := ![0, 1, 3]
  D := 961
  μ := 9

theorem c13133_valid33 : c13133_33.Valid := by decide +kernel

theorem c13133_first_min33 : c13133_33.FirstMin :=
  c13133_33.first_min c13133_valid33

/-- FF first-minimum certificate, level T = 34, mu = 10. -/
def c13133_34 : Cert where
  T := 34
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576], []],
    ![[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576]]]
  δ := ![10, 12, 12]
  sel := ![0, 1, 3]
  D := 961
  μ := 10

theorem c13133_valid34 : c13133_34.Valid := by decide +kernel

theorem c13133_first_min34 : c13133_34.FirstMin :=
  c13133_34.first_min c13133_valid34

/-- FF first-minimum certificate, level T = 35, mu = 11. -/
def c13133_35 : Cert where
  T := 35
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840],
      [0, 0, 0, 0, -714240, 0, 0, 0, 27426816],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576], []],
    ![[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576]]]
  δ := ![11, 12, 12]
  sel := ![0, 1, 3]
  D := 961
  μ := 11

theorem c13133_valid35 : c13133_35.Valid := by decide +kernel

theorem c13133_first_min35 : c13133_35.FirstMin :=
  c13133_35.first_min c13133_valid35

/-- FF first-minimum certificate, level T = 36, mu = 12. -/
def c13133_36 : Cert where
  T := 36
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![
    ![[961, 0, 0, 0, -369024, 0, 0, 0, 59043840, 0, 0, 0, -2267283456],
      [744, 0, 0, 0, -571392, 0, 0, 0, 45711360],
      [192, 0, 0, 0, -221184]],
    ![[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576], []],
    ![[], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3047424], [1, 0, 0, 0, 192, 0, 0, 0, 24576]]]
  δ := ![12, 12, 12]
  sel := ![0, 1, 3]
  D := 961
  μ := 12

theorem c13133_valid36 : c13133_36.Valid := by decide +kernel

theorem c13133_first_min36 : c13133_36.FirstMin :=
  c13133_36.first_min c13133_valid36

/-- Control: the unreduced starting basis at T = 12. -/
def c13133_trivial12 : Cert where
  T := 12
  J := 12
  N := c13133_N
  Y := c13133_Y
  abc := ![![[1], [], []], ![[], [1], []], ![[], [], [1]]]
  δ := ![12, 12, 12]
  sel := ![0, 1, 3]
  D := 1
  μ := 12

theorem c13133_trivial_not_valid : ¬ c13133_trivial12.Valid := by decide +kernel

/-- Control: the T = 12 certificate with row 0 claimed one degree lower. -/
def c13133_lowered12 : Cert := { c13133_12 with δ := ![3, 4, 4] }

theorem c13133_lowered_not_valid : ¬ c13133_lowered12.Valid := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.FFCertificate.Cert
