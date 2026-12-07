/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FewCycleWindow
import NormalNumbers.SqrtTwoRoutes.RunBudgetSegments
import NormalNumbers.SqrtTwoRoutes.MenuGridWide
import NormalNumbers.SqrtTwoRoutes.FullDictWords
import NormalNumbers.SqrtTwoRoutes.TrioLanguageWords
import NormalNumbers.SqrtTwoRoutes.RidoutFewCycle

/-!
# Run-budget deadlines over wide grids

`RunMenuDeadline.deadline` restated for `MenuGridWide.Grid`, whose
successor fields have a parametric width (needed once a menu has more than 8192 cells, as the
eighteen-menu grid does).  The proof is the same, with `MenuGridWide.itinerary` in place of
`MenuGridWalk.itinerary`.  **`segments_of_omits`**: if every member omits a triple on `[N, E)`,
the digits of `sqrt 2` there split into `Segments` with at most `r` runs.  **`one`**: a
certificate with one run gives the slope-two deadline `2N + 3G + 2P + 3` (the
`OneRunWindow.one` arithmetic).  **`deadline_ridout`** (conditional on the literature hypothesis
`PairWindow.RidoutDyadic`): windows `[N, (1 + ε) N + C)` for every `ε > 0`, `C` ineffective.
**`deadline_of_rate`**: any segment rate `b ≤ κ ^ r a + ovh` gives windows `[N, κ ^ r N + C)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunMenuDeadlineW
open NormalNumbers MenuGridWide RecurrentComplexity TwoFrequencyDivergence
open DictionaryWindow RunBudgetSegments FewCycleWindow

/-- The certificate interface, including a legality check at isolated vertices. -/
def Paths (d : Grid) (P G r : ℕ) : Prop :=
  ∀ (f : Fin d.menu.length → Fin 8) (s g : ℕ → ℕ) (N E : ℕ), N < E →
    (∀ i, N ≤ i → i < E → s i < d.K ∧ ∀ k : Fin d.menu.length, d.lab k (s i) ≠ (f k).val) →
    (∀ i, N ≤ i → i+1 < E → d.A (s i) ≤ s (i+1) ∧ s (i+1) < d.B (s i)) →
    RunSegments (fun i => g (s i)) P G r N E

private theorem segments {digits : ℕ → ℕ} {P G r N E : ℕ}
    (h : RunSegments digits P G r N E) : Segments digits P G r N E := by
  induction h with
  | short bound => exact .short bound
  | run gap hp hP periodic _ ih => exact .run gap hp hP periodic ih

/-- **The graph step**: if every member omits a triple throughout `[N, E)`, the digits of
`sqrt 2` there split into at most `r` periodic segments. -/
theorem segments_of_omits (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) (N E : ℕ) (wide : N < E)
    (bad : ∀ m ∈ d.menu, ∃ w < 8, ∀ i, N ≤ i → i < E → qk ((m:ℝ)*Real.sqrt 2) 3 i ≠ w) :
    Segments (dig (Real.sqrt 2)) P G r N E := by
  classical
  obtain ⟨s,small,step,read,_⟩ := MenuGridWide.itinerary d hg hD (Real.sqrt 2)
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
    have mem : d.mul k ∈ d.menu := by simp [Grid.mul]
    obtain ⟨w,hw,skip⟩ := bad _ mem
    exact ⟨⟨w,hw⟩,fun i hi he => by rw [←read]; exact skip i hi he⟩
  choose f missed using missing
  have h := segments (paths f s g N E wide (fun i lo hi => ⟨small i,fun k => missed k i lo hi⟩)
    (fun i _ _ => (step i).2.2))
  rwa [←digits] at h

/-- A certificate with r runs gives slope 2^r for the actual multiples of sqrt two. -/
theorem deadline (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 2^r*N + overhead 1 2 P G r + 1 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  let E := 2^r*N+overhead 1 2 P G r+1
  have lower : N ≤ 2^r*N := Nat.le_mul_of_pos_left _ (by positivity)
  have wide : N < E := by dsimp [E]; omega
  by_contra! bad
  have h := segments_of_omits d hg hD one hone paths N E wide bad
  have sep : Sep (Real.sqrt 2) (1/4) 1 := by
    intro q hq p
    simpa [pow_one,div_eq_mul_inv,mul_comm] using sep_sqrt_two hq p
  have impossible := bound (by norm_num : 0 < (1/4:ℝ)) (by norm_num : 1 ≤ (2:ℝ)^2*(1/4)) sep h
  change 2^r*N+overhead 1 2 P G r+1 ≤ 2^r*N+overhead 1 2 P G r at impossible
  omega

theorem one (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1) {P G : ℕ} (paths : Paths d P G 1) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧ i < 2*N+3*G+2*P+3 ∧
      qk ((m:ℝ)*Real.sqrt 2) 3 i = w := by
  have eq : 2^1*N + overhead 1 2 P G 1 + 1 = 2*N+3*G+2*P+3 := by
    simp only [overhead]; ring
  rw [←eq]
  exact deadline d hg hD one hone paths N

/-- **From a segment rate to a window**: a rate `b ≤ κ ^ r a + ovh` gives every window
`[N, κ ^ r N + ovh + 1)` a member with all eight triples. -/
theorem deadline_of_rate (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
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
theorem deadline_ridout (hR : PairWindow.RidoutDyadic) (d : Grid) (hg : d.globalOK = true)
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

/-- `segments_of_omits` for an arbitrary real `x` (the proof never uses `x = √2`). -/
theorem segments_of_omits_x (x : ℝ) (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) (N E : ℕ) (wide : N < E)
    (bad : ∀ m ∈ d.menu, ∃ w < 8, ∀ i, N ≤ i → i < E → qk ((m:ℝ)*x) 3 i ≠ w) :
    Segments (dig (x)) P G r N E := by
  classical
  obtain ⟨s,small,step,read,_⟩ := MenuGridWide.itinerary d hg hD (x)
  let g := fun j => d.lab one (j : ℕ) / 4 % 2
  have digits : dig (x) = fun i => g (s i) := by
    funext i
    have h := FullDictWords.qk_sub (x) (w:=1) (k:=3) (s:=2) (by decide) i
    have hit := read one i
    rw [hone] at hit
    change TriplePin.dg (x) i = _
    simpa [g,TrioLanguageWords.qk_one,Nat.shiftRight_eq_div_pow,
      show qk (x) 3 i = d.lab one (s i) by simpa using hit] using h
  have missing (k : Fin d.menu.length) :
      ∃ w : Fin 8, ∀ i, N ≤ i → i < E → d.lab k (s i) ≠ w.val := by
    have mem : d.mul k ∈ d.menu := by simp [Grid.mul]
    obtain ⟨w,hw,skip⟩ := bad _ mem
    exact ⟨⟨w,hw⟩,fun i hi he => by rw [←read]; exact skip i hi he⟩
  choose f missed using missing
  have h := segments (paths f s g N E wide (fun i lo hi => ⟨small i,fun k => missed k i lo hi⟩)
    (fun i _ _ => (step i).2.2))
  rwa [←digits] at h

/-- `deadline_of_rate` for an arbitrary real `x`: a certificate plus any segment rate for `x`
gives windows `[N, κ ^ r N + C)` for the multiples of `x`. -/
theorem deadline_of_rate_x (x : ℝ) (d : Grid) (hg : d.globalOK = true) (hD : 0 < d.D)
    (one : Fin d.menu.length) (hone : d.mul one = 1)
    {P G r : ℕ} (paths : Paths d P G r) {κ : ℝ} (hκ : 1 ≤ κ) {L : ℕ}
    (rate : ∀ {a b : ℕ}, Segments (dig (x)) P G r a b →
      (b : ℝ) ≤ κ ^ r * a + RidoutFewCycle.ovh κ P G L r) (N : ℕ) :
    ∃ m ∈ d.menu, ∀ w < 8, ∃ i, N ≤ i ∧
      (i : ℝ) < κ ^ r * N + (RidoutFewCycle.ovh κ P G L r + 1) ∧
      qk ((m:ℝ)*x) 3 i = w := by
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
  have h := segments_of_omits_x x d hg hD one hone paths N E wide (fun m hm => by
    obtain ⟨w, hw, skip⟩ := bad m hm
    refine ⟨w, hw, fun i hi he => skip i hi ?_⟩
    have hi' : (i : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp he
    linarith [Nat.floor_le hX0])
  have hb := rate h
  have hE : X < (E : ℝ) := by
    simp only [E]; push_cast; exact Nat.lt_floor_add_one X
  linarith

end NormalNumbers.SqrtTwoRoutes.RunMenuDeadlineW
