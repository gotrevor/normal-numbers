/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourteenCertifiedWindow
import NormalNumbers.SqrtTwoRoutes.EffectiveFewCycle

/-!
# Fourteen multiples of `sqrt 2` under Diophantine inputs stronger than Liouville

The certified fourteen-menu (1, 3, 5, 39, 41, 59, 61, 67, 73, 75, 79, 89,
93, 101) has the unconditional window `[N, 8N + 91995)` (`RunMenuDeadline.fourteen_certified`,
from `RunBudget14.paths14`, `r = 3`), whose slope `8 = 2 ^ 3` is Liouville's.  Here the same
certificate is combined with sharper approximation measures for `sqrt 2` at the denominators
`(2 ^ p - 1) 2 ^ u`, `p <= 30`, that its periodic runs shadow.

* **`segments_of_omits`**: the graph step of `RunMenuDeadline.deadline` on its own.
* **`deadline_of_rate`**: any rate `b <= κ ^ r a + ovh` for `Segments` gives windows
  `[N, κ ^ r N + C)`.
* **`fourteen_bauer_bennett`**: from `EffectiveFewCycle.BauerBennettMersenne 30` (Bauer–Bennett
  2002, Corollary 1.4, `y = 2`, extra denominators `2 ^ p - 1`; a literature hypothesis with
  effectively computable thresholds), windows `[N, (293/200) ^ 3 N + C)`, slope about `3.144`.
* **`fourteen_ridout`**: from `PairWindow.RidoutDyadic` (Ridout 1957; literature hypothesis,
  ineffective constant), windows `[N, (1 + ε) N + C)` for every `ε > 0`.

Literature results enter as hypothesis `Prop`s taken as arguments, never axioms.  Scope: one
menu member per window (the same for all eight triples, depending on `N`); nothing about the
digits of `sqrt 2` alone.  The constants are not computed.
-/
namespace NormalNumbers.SqrtTwoRoutes.FourteenDiophantine
open NormalNumbers MenuCert RecurrentComplexity TwoFrequencyDivergence
open DictionaryWindow RunBudgetSegments FewCycleWindow RunMenuDeadline

private theorem segments {digits : ℕ → ℕ} {P G r N E : ℕ}
    (h : RunSegments digits P G r N E) : Segments digits P G r N E := by
  induction h with
  | short bound => exact .short bound
  | run gap hp hP periodic _ ih => exact .run gap hp hP periodic ih

/-- **The graph step**: if every member omits a triple throughout `[N, E)`, the digits of
`sqrt 2` there split into at most `r` periodic segments. -/
theorem segments_of_omits (d : Data) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) (N E : ℕ) (wide : N < E)
    (bad : ∀ m ∈ d.menu, ∃ w < 8, ∀ i, N ≤ i → i < E → qk ((m:ℝ)*Real.sqrt 2) 3 i ≠ w) :
    Segments (dig (Real.sqrt 2)) P G r N E := by
  classical
  obtain ⟨s,small,step,read,_⟩ := MenuGridWalk.itinerary d hg hD (Real.sqrt 2)
  let g := fun j => d.lab one (j : ℕ) / 4 % 2
  have digits : dig (Real.sqrt 2) = fun i => g (s i) := by
    funext i
    have h := FullDictWords.qk_sub (Real.sqrt 2) (w:=1) (k:=3) (s:=2) (by decide) i
    have hit := read one i
    rw [hone] at hit
    change TriplePin.dg (Real.sqrt 2) i = _
    simpa [g,TrioLanguageWords.qk_one,Nat.shiftRight_eq_div_pow,
      show qk (Real.sqrt 2) 3 i = d.lab one (s i) by simpa using hit] using h
  have missing (k : Fin d.menu.length) :
      ∃ w : Fin 8, ∀ i, N ≤ i → i < E → d.lab k (s i) ≠ w.val := by
    have mem : d.mul k ∈ d.menu := by simp [Data.mul]
    obtain ⟨w,hw,skip⟩ := bad _ mem
    exact ⟨⟨w,hw⟩,fun i hi he => by rw [←read]; exact skip i hi he⟩
  choose f missed using missing
  have h := segments (paths f s g N E wide (fun i lo hi => ⟨small i,fun k => missed k i lo hi⟩)
    (fun i _ _ => (step i).2.2))
  rwa [←digits] at h

/-- **From a segment rate to a window**: a rate `b ≤ κ ^ r a + ovh` gives every window
`[N, κ ^ r N + ovh + 1)` a member with all eight triples. -/
theorem deadline_of_rate (d : Data) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) {κ : ℝ} (hκ : 1 ≤ κ) {L : ℕ}
    (rate : ∀ {a b : ℕ}, Segments (dig (Real.sqrt 2)) P G r a b →
      (b : ℝ) ≤ κ ^ r * a + RidoutFewCycle.ovh κ P G L r) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < κ ^ r * N + (RidoutFewCycle.ovh κ P G L r + 1) ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  set X := κ ^ r * N + RidoutFewCycle.ovh κ P G L r with hXdef
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hX : (N : ℝ) ≤ X := by
    have h1 : (1 : ℝ) ≤ κ ^ r := one_le_pow₀ hκ
    have h2 := RidoutFewCycle.ovh_ge (κ := κ) (by linarith) P G L r
    have h3 : (0 : ℝ) ≤ G := by positivity
    nlinarith
  have hX0 : (0 : ℝ) ≤ X := le_trans hN0 hX
  let E := ⌊X⌋₊ + 1
  have wide : N < E := Nat.lt_succ_of_le (Nat.le_floor hX)
  by_contra! bad
  have h := segments_of_omits d hg hD one hone paths N E wide (fun m hm => by
    obtain ⟨w, hw, skip⟩ := bad m hm
    refine ⟨w, hw, fun i hi he => skip i hi ?_⟩
    have hi' : (i : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp he
    linarith [Nat.floor_le hX0])
  have hb := rate h
  have hE : X < (E : ℝ) := by
    simp only [E]; push_cast; exact Nat.lt_floor_add_one X
  linarith

/-- **Conditional on Ridout** (`PairWindow.RidoutDyadic`, a literature hypothesis): a certificate
with `r` runs gives, for every `ε > 0`, a constant `C` (ineffective) such that every window
`[N, (1 + ε) N + C)` holds all eight triples in one member. -/
theorem deadline_ridout (hR : PairWindow.RidoutDyadic) (d : Data) (hg : d.globalOK = true)
    (hD : 0 < d.D) (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧ (i : ℝ) < (1 + ε) * N + C ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  obtain ⟨δ, hδ, hsplit⟩ := RidoutFewCycle.exists_split hε r
  obtain ⟨L, hL⟩ := RidoutFewCycle.rate_of_ridout hR RidoutFewCycle.sqrt_two_algebraic
    irrational_sqrt_two hδ P G
  refine ⟨RidoutFewCycle.ovh (1 + δ) P G L r + 1, fun N => ?_⟩
  obtain ⟨m, hm, hw⟩ := deadline_of_rate d hg hD one hone paths (by linarith) (fun h => hL h) N
  refine ⟨m, hm, fun w hw' => ?_⟩
  obtain ⟨i, h1, h2, h3⟩ := hw w hw'
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have := mul_le_mul_of_nonneg_right hsplit hN0
  exact ⟨i, h1, by linarith, h3⟩

/-- **Fourteen multiples of `sqrt 2`, conditional on Bauer–Bennett**: there is `C` such that for
every `N`, one of the fourteen multipliers
(1, 3, 5, 39, 41, 59, 61, 67, 73, 75, 79, 89, 93, 101) times `sqrt 2` shows all eight binary
triples at starts in `[N, (293/200) ^ 3 N + C)` (slope about `3.144`, against the unconditional
`8`).  Dependency: `EffectiveFewCycle.BauerBennettMersenne 30` (Bauer–Bennett 2002, Corollary
1.4, a literature hypothesis whose thresholds are effectively computable). -/
theorem fourteen_bauer_bennett (lit : EffectiveFewCycle.BauerBennettMersenne 30) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D14.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < (293 / 200 : ℝ) ^ 3 * N + C ∧ qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  obtain ⟨L, hL⟩ := EffectiveFewCycle.bauerBennett_rate lit 6104
  exact ⟨_, deadline_of_rate D14.grid D14.grid_global_ok (by decide) ⟨0, by decide⟩ (by decide)
    RunBudget14.paths14 (by norm_num) (fun h => hL h)⟩

/-- **Fourteen multiples of `sqrt 2`, conditional on Ridout**: for every `ε > 0` there is `C`
such that for every `N`, one of the fourteen multipliers times `sqrt 2` shows all eight binary
triples at starts in `[N, (1 + ε) N + C)`.  Dependency: `PairWindow.RidoutDyadic` (literature
hypothesis).  `C` is ineffective. -/
theorem fourteen_ridout (hR : PairWindow.RidoutDyadic) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ m ∈ D14.grid.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < (1 + ε) * N + C ∧ qk ((m:ℝ)*Real.sqrt 2) 3 i = w :=
  deadline_ridout hR D14.grid D14.grid_global_ok (by decide) ⟨0, by decide⟩ (by decide)
    RunBudget14.paths14 hε

end NormalNumbers.SqrtTwoRoutes.FourteenDiophantine
