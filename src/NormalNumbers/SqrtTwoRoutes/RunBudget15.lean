/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RunBudget15C00
import NormalNumbers.SqrtTwoRoutes.RunBudget15C01
import NormalNumbers.SqrtTwoRoutes.RunBudget15C02
import NormalNumbers.SqrtTwoRoutes.RunBudget15C03
import NormalNumbers.SqrtTwoRoutes.RunBudget15C04
import NormalNumbers.SqrtTwoRoutes.RunBudget15C05
import NormalNumbers.SqrtTwoRoutes.RunBudget15C06
import NormalNumbers.SqrtTwoRoutes.RunBudget15C07
import NormalNumbers.SqrtTwoRoutes.RunBudget15C08
import NormalNumbers.SqrtTwoRoutes.RunBudget15C09
import NormalNumbers.SqrtTwoRoutes.RunBudget15C10
import NormalNumbers.SqrtTwoRoutes.RunBudget15C11
import NormalNumbers.SqrtTwoRoutes.RunBudget15C12
import NormalNumbers.SqrtTwoRoutes.RunBudget15C13
import NormalNumbers.SqrtTwoRoutes.RunBudget15C14
import NormalNumbers.SqrtTwoRoutes.RunBudget15C15
import NormalNumbers.SqrtTwoRoutes.RunBudget15C16
import NormalNumbers.SqrtTwoRoutes.RunBudget15C17
import NormalNumbers.SqrtTwoRoutes.RunBudget15C18
import NormalNumbers.SqrtTwoRoutes.RunBudget15C19
import NormalNumbers.SqrtTwoRoutes.RunBudget15C20
import NormalNumbers.SqrtTwoRoutes.RunBudget15C21
import NormalNumbers.SqrtTwoRoutes.RunBudget15C22
import NormalNumbers.SqrtTwoRoutes.RunBudget15C23
import NormalNumbers.SqrtTwoRoutes.RunBudget15C24
import NormalNumbers.SqrtTwoRoutes.RunBudget15C25
import NormalNumbers.SqrtTwoRoutes.RunBudget15C26
import NormalNumbers.SqrtTwoRoutes.RunBudget15C27
import NormalNumbers.SqrtTwoRoutes.RunBudget15C28
import NormalNumbers.SqrtTwoRoutes.RunBudget15C29
import NormalNumbers.SqrtTwoRoutes.RunBudget15C30
import NormalNumbers.SqrtTwoRoutes.RunBudget15C31
import NormalNumbers.SqrtTwoRoutes.RunBudget15C32
import NormalNumbers.SqrtTwoRoutes.RunBudget15C33
import NormalNumbers.SqrtTwoRoutes.RunBudget15C34
import NormalNumbers.SqrtTwoRoutes.RunBudget15C35

/-!
# The fifteen-menu run budget: at most two periodic runs on every allowed path

The graph side of the slope-four plan for the menu
(1, 3, 5, 7, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101) (the fourteen-menu plus 7).

**`paths15`**, in the `RunMenuDeadline.Paths D15.data 30 6152 2` shape.  Fix one
omitted triple `f k` for each multiplier.  Every path of `D15` cells on `[N, E)` that avoids
the omitted label of every multiplier at every vertex (a one-vertex path included) and follows
the doubling successor ranges on every internal edge reads, through any vertex readout `g`,
digits that split into `RunSegments` with at most **2** periodic runs, each of period `<= 30`,
separated by gaps of length `<= 6152 = K`.  The graph is `MenuGrid15`'s grid
(`D15.data.globalOK` kernel-checked) read through `RunBudget15Layout.ofData`.

**Certificate.**  35189 nodes, about 1.5 million local rows (`gen_cert15.py`, target run
budget 2), packed with 16-bit child ids and mirror-checked (`emit.py`, `RB_GR=16`); checked by
`decide +kernel` in 36 shards (`RunBudget15C*`), sound by `RunBudgetCert.paths`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudget15

open RunBudgetCert RunBudgetSegments MenuCert RunBudget14

theorem nodes_ok : ∀ j < C15.T, C15.nodeOK G15 j = true := by
  have key : ∀ {a n : ℕ}, (List.range' a n).all (C15.nodeOK G15) = true →
      ∀ j, a ≤ j → j < a + n → C15.nodeOK G15 j = true := fun h j h1 h2 =>
    List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩)
  intro j hj
  change j < 35189 at hj
  by_cases h0 : j < 462
  · exact key ok00 j (by omega) (by omega)
  by_cases h1 : j < 1220
  · exact key ok01 j (by omega) (by omega)
  by_cases h2 : j < 2118
  · exact key ok02 j (by omega) (by omega)
  by_cases h3 : j < 2921
  · exact key ok03 j (by omega) (by omega)
  by_cases h4 : j < 3753
  · exact key ok04 j (by omega) (by omega)
  by_cases h5 : j < 4707
  · exact key ok05 j (by omega) (by omega)
  by_cases h6 : j < 5606
  · exact key ok06 j (by omega) (by omega)
  by_cases h7 : j < 6524
  · exact key ok07 j (by omega) (by omega)
  by_cases h8 : j < 7551
  · exact key ok08 j (by omega) (by omega)
  by_cases h9 : j < 8539
  · exact key ok09 j (by omega) (by omega)
  by_cases h10 : j < 9225
  · exact key ok10 j (by omega) (by omega)
  by_cases h11 : j < 10052
  · exact key ok11 j (by omega) (by omega)
  by_cases h12 : j < 11197
  · exact key ok12 j (by omega) (by omega)
  by_cases h13 : j < 12036
  · exact key ok13 j (by omega) (by omega)
  by_cases h14 : j < 12959
  · exact key ok14 j (by omega) (by omega)
  by_cases h15 : j < 13793
  · exact key ok15 j (by omega) (by omega)
  by_cases h16 : j < 14877
  · exact key ok16 j (by omega) (by omega)
  by_cases h17 : j < 16307
  · exact key ok17 j (by omega) (by omega)
  by_cases h18 : j < 17185
  · exact key ok18 j (by omega) (by omega)
  by_cases h19 : j < 18010
  · exact key ok19 j (by omega) (by omega)
  by_cases h20 : j < 19032
  · exact key ok20 j (by omega) (by omega)
  by_cases h21 : j < 20130
  · exact key ok21 j (by omega) (by omega)
  by_cases h22 : j < 21044
  · exact key ok22 j (by omega) (by omega)
  by_cases h23 : j < 22099
  · exact key ok23 j (by omega) (by omega)
  by_cases h24 : j < 23179
  · exact key ok24 j (by omega) (by omega)
  by_cases h25 : j < 24205
  · exact key ok25 j (by omega) (by omega)
  by_cases h26 : j < 25339
  · exact key ok26 j (by omega) (by omega)
  by_cases h27 : j < 26558
  · exact key ok27 j (by omega) (by omega)
  by_cases h28 : j < 27509
  · exact key ok28 j (by omega) (by omega)
  by_cases h29 : j < 28637
  · exact key ok29 j (by omega) (by omega)
  by_cases h30 : j < 29507
  · exact key ok30 j (by omega) (by omega)
  by_cases h31 : j < 30454
  · exact key ok31 j (by omega) (by omega)
  by_cases h32 : j < 31617
  · exact key ok32 j (by omega) (by omega)
  by_cases h33 : j < 32635
  · exact key ok33 j (by omega) (by omega)
  by_cases h34 : j < 33783
  · exact key ok34 j (by omega) (by omega)
  exact key ok35 j (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem root_ok : C15.rootOK G15 = true := by decide +kernel

theorem root_value : C15.V 0 ≤ 2 := by decide +kernel

theorem cells : G15.K ≤ 6152 := by decide +kernel

/-- **Every allowed path of the fifteen-menu graph has at most two periodic runs**, of period
`<= 30`, with gaps `<= 6152` (the `Paths D15.data 30 6152 2` shape). -/
theorem paths15 : ∀ (f : Fin D15.data.menu.length → Fin 8) (s g : ℕ → ℕ) (N E : ℕ), N < E →
    (∀ i, N ≤ i → i < E → s i < D15.data.K ∧
      ∀ k : Fin D15.data.menu.length, D15.data.lab k (s i) ≠ (f k).val) →
    (∀ i, N ≤ i → i + 1 < E → D15.data.A (s i) ≤ s (i + 1) ∧ s (i + 1) < D15.data.B (s i)) →
    RunSegments (fun i => g (s i)) 30 6152 2 N E :=
  paths (G := G15) (C := C15) nodes_ok root_ok le_rfl cells root_value

end NormalNumbers.SqrtTwoRoutes.RunBudget15
