/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.DictionaryWindow

/-!
# A run-budget potential splits a path into few periodic runs and short gaps

The graph side of the slope-eight plan for the fourteen-multiplier menu.  `RunSegments` has the
constructors of `FewCycleWindow.Segments` (a short final gap, or a gap of length `<= G`, one
`p`-periodic block with `1 <= p <= P`, then the rest with one fewer run allowed), so the two convert
by induction.

**`segments_of_potential`** (graph-free).  Let `s` be a path of states `< K` on `[N, E)` with
digits `d i = g (s i)`, and suppose a potential `Φ` (any linear order) and a run budget `β`
satisfy, along the path:
* `Φ` never increases, and an equal step is a `run` step;
* `β` is monotone in `Φ`; a run step stays among `cyc` states and keeps `per`;
* leaving a `cyc` state by a non-run step drops `β`; `cyc` states have `β >= 1`;
* on a `cyc` state `u`, `1 <= per u <= P` and every walk of `per u` run steps returns to `u`.
Then `RunSegments d P K r N E` whenever `β (s N) <= r`.

Mechanism: after a non-run step `Φ` has dropped for good, so the states at non-run times are
distinct (`gap_bound`: a run-free stretch has length `<= K`); a maximal run is `per`-periodic
from its first state (`run_periodic`); each run ends with a drop of `β`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RunBudgetSegments

open DictionaryWindow

/-- `FewCycleWindow.Segments`, constructor for constructor. -/
inductive RunSegments (digits : ℕ → ℕ) (P G : ℕ) : ℕ → ℕ → ℕ → Prop
  | short {r a b : ℕ} (bound : b ≤ a + G) : RunSegments digits P G r a b
  | run {r a c t b p : ℕ} (gap : c ≤ a + G) (hp : 1 ≤ p) (hP : p ≤ P)
      (periodic : PerSeq digits p c t) (rest : RunSegments digits P G r t b) :
      RunSegments digits P G (r + 1) a b

section
variable {α : Type*} [LinearOrder α] {K P N E : ℕ} {d g s : ℕ → ℕ} {Φ : ℕ → α} {β : ℕ → ℕ}
  {run : ℕ → ℕ → Prop} {cyc : ℕ → Prop} {per : ℕ → ℕ}

/-- `Φ` never increases along the path. -/
theorem phi_mono (hle : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) ≤ Φ (s i))
    {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) (hj : j < E) : Φ (s j) ≤ Φ (s i) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact (hle (i + m) (by omega) (by omega)).trans (ih (by omega) (by omega))

/-- A state left by a non-run step never recurs. -/
theorem drop_ne (hle : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) ≤ Φ (s i))
    (heq : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) = Φ (s i) → run (s i) (s (i + 1)))
    {i j : ℕ} (hi : N ≤ i) (hij : i < j) (hj : j < E) (hnr : ¬ run (s i) (s (i + 1))) :
    s j ≠ s i := by
  have h1 := hle i hi (by omega)
  have h2 : Φ (s (i + 1)) ≠ Φ (s i) := fun h => hnr (heq i hi (by omega) h)
  have h3 := phi_mono hle (i := i + 1) (j := j) (by omega) (by omega) hj
  intro h
  rw [h] at h3
  exact h2 (le_antisymm h1 h3)

/-- A run-free stretch `[a, c]` has pairwise distinct states, so `c < a + K`. -/
theorem gap_bound (hK : ∀ i, N ≤ i → i < E → s i < K)
    (hle : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) ≤ Φ (s i))
    (heq : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) = Φ (s i) → run (s i) (s (i + 1)))
    {a c : ℕ} (ha : N ≤ a) (hac : a ≤ c) (hc : c < E)
    (hfree : ∀ i, a ≤ i → i < c → ¬ run (s i) (s (i + 1))) : c < a + K := by
  have hinj : Set.InjOn (fun t => s (a + t)) (Finset.range (c - a + 1) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact drop_ne hle heq (i := a + x) (j := a + y) (by omega) (by omega) (by omega)
        (hfree _ (by omega) (by omega)) hxy.symm
    · exact drop_ne hle heq (i := a + y) (j := a + x) (by omega) (by omega) (by omega)
        (hfree _ (by omega) (by omega)) hxy
  have hmaps : ∀ t ∈ Finset.range (c - a + 1), s (a + t) ∈ Finset.range K := by
    intro t ht
    simp only [Finset.mem_range] at ht ⊢
    exact hK _ (by omega) (by omega)
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simp only [Finset.card_range] at this
  omega

/-- Walks of run steps from a `cyc` state return after `per` steps. -/
def Returns (run : ℕ → ℕ → Prop) (per : ℕ → ℕ) (u : ℕ) : Prop :=
  ∀ w : ℕ → ℕ, w 0 = u → (∀ m < per u, run (w m) (w (m + 1))) → w (per u) = u

/-- Along consecutive run steps the path is `per`-periodic. -/
theorem run_periodic (hd : ∀ i, N ≤ i → i < E → d i = g (s i))
    (hrun : ∀ u v, run u v → cyc u ∧ cyc v ∧ per v = per u)
    (hper : ∀ i, N ≤ i → i < E → cyc (s i) → 1 ≤ per (s i) ∧ per (s i) ≤ P ∧
      Returns run per (s i))
    {c e : ℕ} (hc : N ≤ c) (hce : c < e) (he : e < E)
    (hruns : ∀ i, c ≤ i → i < e → run (s i) (s (i + 1))) :
    PerSeq d (per (s c)) c (e + 1) := by
  have hrun := fun i (hi : c ≤ i) (hie : i < e) => hrun _ _ (hruns i hi hie)
  have hper := fun i (hi : c ≤ i) (hie : i ≤ e) => hper i (by omega) (by omega)
  have hconst : ∀ m, c + m ≤ e → per (s (c + m)) = per (s c) ∧ cyc (s (c + m)) := by
    intro m
    induction m with
    | zero => intro; exact ⟨rfl, (hrun c le_rfl hce).1⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, -⟩ := ih (by omega)
      obtain ⟨-, h3, h4⟩ := hrun (c + m) (by omega) (by omega)
      rw [show c + (m + 1) = c + m + 1 by omega, h4, h1]
      exact ⟨rfl, h3⟩
  intro j hj1 hj2
  obtain ⟨m, rfl⟩ : ∃ m, j = c + m := ⟨j - c, by omega⟩
  obtain ⟨hpm, hcm⟩ := hconst m (by omega)
  obtain ⟨-, -, hret⟩ := hper (c + m) (by omega) (by omega) hcm
  have hw := hret (fun t => s (c + m + t)) (by simp) fun t ht => by
    rw [hpm] at ht
    rw [show c + m + (t + 1) = c + m + t + 1 by omega]
    exact hruns _ (by omega) (by omega)
  rw [hd _ (by omega) (by omega), hd _ (by omega) (by omega)]
  rw [hpm] at hw
  rw [hw]

/-- **A run-budget potential gives the segment decomposition.** -/
theorem segments_of_potential (hK : ∀ i, N ≤ i → i < E → s i < K)
    (hd : ∀ i, N ≤ i → i < E → d i = g (s i))
    (hle : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) ≤ Φ (s i))
    (heq : ∀ i, N ≤ i → i + 1 < E → Φ (s (i + 1)) = Φ (s i) → run (s i) (s (i + 1)))
    (hβ : ∀ u v, Φ v ≤ Φ u → β v ≤ β u)
    (hrun : ∀ u v, run u v → cyc u ∧ cyc v ∧ per v = per u)
    (hdrop : ∀ i, N ≤ i → i + 1 < E → cyc (s i) → ¬ run (s i) (s (i + 1)) →
      β (s (i + 1)) < β (s i))
    (hpos : ∀ i, N ≤ i → i < E → cyc (s i) → 1 ≤ β (s i))
    (hper : ∀ i, N ≤ i → i < E → cyc (s i) → 1 ≤ per (s i) ∧ per (s i) ≤ P ∧
      Returns run per (s i)) :
    ∀ r a, N ≤ a → (a < E → β (s a) ≤ r) → RunSegments d P K r a E := by
  intro r
  induction r with
  | zero =>
    intro a ha hb
    by_cases hE : a < E
    · refine RunSegments.short ?_
      by_contra hlong
      -- a run step would need beta >= 1 > 0
      have hfree : ∀ i, a ≤ i → i < E - 1 → ¬ run (s i) (s (i + 1)) := by
        intro i hi1 hi2 hr
        have h1 := hpos i (by omega) (by omega) (hrun _ _ hr).1
        have h2 := hβ _ _ (phi_mono hle (i := a) (j := i) ha hi1 (by omega))
        have := hb hE
        omega
      have := gap_bound hK hle heq ha (c := E - 1) (by omega) (by omega) hfree
      omega
    · exact RunSegments.short (by omega)
  | succ r ih =>
    intro a ha hb
    classical
    by_cases hE : a < E
    swap
    · exact RunSegments.short (by omega)
    by_cases hex : ∃ c, a ≤ c ∧ c + 1 < E ∧ run (s c) (s (c + 1))
    swap
    · push Not at hex
      refine RunSegments.short ?_
      have := gap_bound hK hle heq ha (c := E - 1) (by omega) (by omega)
        fun i hi1 hi2 => hex i hi1 (by omega)
      omega
    -- the first run step `c`
    let c := Nat.find hex
    obtain ⟨hc1, hc2, hc3⟩ : a ≤ c ∧ c + 1 < E ∧ run (s c) (s (c + 1)) := Nat.find_spec hex
    have hgap : c ≤ a + K := by
      have := gap_bound hK hle heq ha hc1 (by omega) fun i hi1 hi2 hr =>
        Nat.find_min hex (show i < c from hi2) ⟨hi1, by omega, hr⟩
      omega
    -- the end `e` of the run: the first later time that is last or not a run step
    have hex2 : ∃ e, c < e ∧ (e + 1 = E ∨ ¬ run (s e) (s (e + 1))) :=
      ⟨E - 1, by omega, Or.inl (by omega)⟩
    let e := Nat.find hex2
    obtain ⟨he1, he2⟩ : c < e ∧ (e + 1 = E ∨ ¬ run (s e) (s (e + 1))) := Nat.find_spec hex2
    have heE : e < E := by
      by_contra h
      have := Nat.find_min hex2 (show E - 1 < e by omega)
      exact this ⟨by omega, Or.inl (by omega)⟩
    have hruns : ∀ i, c ≤ i → i < e → run (s i) (s (i + 1)) := by
      intro i hi1 hi2
      rcases Nat.eq_or_lt_of_le hi1 with h | h
      · rw [← h]; exact hc3
      · have := Nat.find_min hex2 (show i < e from hi2)
        push Not at this
        exact (this h).2
    have hcyc : cyc (s c) := (hrun _ _ hc3).1
    obtain ⟨hp1, hpP, -⟩ := hper c (by omega) (by omega) hcyc
    have hβc : β (s c) ≤ β (s a) := hβ _ _ (phi_mono hle ha hc1 (by omega))
    refine RunSegments.run (c := c) (t := e + 1) hgap hp1 hpP
      (run_periodic hd hrun hper (by omega) he1 heE hruns) ?_
    rcases he2 with he2 | he2
    · rw [he2]; exact RunSegments.short (by omega)
    · refine ih (e + 1) (by omega) fun he3 => ?_
      have hcyce : cyc (s e) := (hrun _ _ (hruns (e - 1) (by omega) (by omega))).2.1 |>
        fun h => by rwa [show e - 1 + 1 = e by omega] at h
      have h1 := hdrop e (by omega) he3 hcyce he2
      have h2 := hβ _ _ (phi_mono hle (i := c) (j := e) (by omega) he1.le heE)
      have h3 := hb hE
      omega

end

end NormalNumbers.SqrtTwoRoutes.RunBudgetSegments
