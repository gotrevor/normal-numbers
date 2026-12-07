/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidHeight
import NormalNumbers.SqrtTwoRoutes.ThreeFiveHeightLower

/-!
# The height-uniform window for the rigid ratio `5/3`: three periodic blocks

Read `RigidCert.lean` (pair automaton, `cert35`), `RigidPairWindow.lean` and `RigidHeight.lean`.

`RigidCert.cert35` ranks the live states of the `(3, 5)` pair automaton in four levels (zero,
transient `001`, the `3/7` cycle, the `1/3` cycle).  On a finite window three suffice: the window
class of the top rank is weakened to `y₀ = y₁`, which the zero state, both transients and the
period-`1` block all satisfy, so the transients sit inside the zero block instead of costing a
block of their own.  The live graph really has a path through three cycles
(`experiments/rigid_height/pair35_graph.py`), so three blocks is the shape of this method.

* `winQ`, `perQ`, `per_of_classQ`: classes by rank, `y₀ = y₂` (period `2`), two `1`s in the
  window (period `3`), `y₀ = y₁` (period `1`).
* `mem_liveP_window`: legality on `[lo, hi)` puts the pair state at `i` in `liveP a b K n`.
* `segments_of_mono_gen`: monotone ranks below `R` with periodic classes give `Segments` with at
  most `R` blocks (the `RigidPairWindow.segments_of_mono` argument for any class predicate).
* `CertQ`, `certQ35` (kernel): the three-rank certificate for `(3, 5)` at `K = 7`, `L = 3`.
* `window_segments35`: no `11` in `3x` and `5x` at starts in `[lo, hi)` gives
  `Segments (dig x) 3 0 3 (lo + 3) (hi − 9)`.
* `Hit35 x i`: `11` starts at `i` in `3x` or in `5x`.
* `window_of_sep35`: `Sep x C 1` with `1 ≤ 2^L C` gives a `Hit35` in every `[N, 8N + 7L + 76)`.
* **`five_thirds_height_window`**: a quadratic irrational `x` of height `H` has a `Hit35` in every
  `[N, 8N + 7 log₂ H + 97)`.
* **`five_thirds_uniform`**: `HeightMenu.Uniform Hit35 8 7 125` (height of `3x`).
* **`five_thirds_coefficient`**: with `ThreeFiveHeightLower.obstruction`, the least
  height coefficient of a `{3, 5}` window lies in `[5, 7]`.

**Weight.**  The `{3, 5}` height coefficient lies in `[5, 7]`, the upper at slope `8`.  The lower
is the two-junction family (`ThreeFiveHeightLower`: no hit at `j + 2 ≤ 5I`), whose first
hit is exactly `5I` numerically (`experiments/rigid_height/five_thirds_family.py`).  So the ratio
`5/3` costs strictly more height than the ratios `3` and `11` (coefficient `3`).  The interval is
closed to exactly `5`, at slope `6`, by `FiveThirdsJoint.five_thirds_exact`: a joint norm on the
last two blocks replaces this file's independent-block recurrence.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveThirdsHeight

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight

/-- Window classes on `y`, indexed by rank: `0` period `2`, `1` exactly two `1`s, otherwise a
constant pair. -/
def winQ : ℕ → PS → Bool
  | 0, s => s.y0 == s.y2
  | 1, s => s.y0 + s.y1 + s.y2 == 2
  | _, s => s.y0 == s.y1

/-- The period of a class. -/
def perQ : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | _ => 1

theorem perQ_pos (k : ℕ) : 1 ≤ perQ k ∧ perQ k ≤ 3 := by
  rcases k with _ | _ | k <;> simp [perQ]

/-- **A class held on `[c, t)` makes the digits of `y` periodic there.** -/
theorem per_of_classQ (a b : ℕ) (y : ℝ) (k c t : ℕ)
    (h : ∀ j, c ≤ j → j < t → winQ k (realPS a b y j) = true) :
    PerSeq (dig y) (perQ k) c t := by
  intro j hj1 hj2
  rw [dig_eq, dig_eq]
  have := dg_le y j; have := dg_le y (j+1); have := dg_le y (j+2); have := dg_le y (j+3)
  rcases k with _ | _ | k
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    simp only [winQ, realPS, beq_iff_eq] at w
    simp only [perQ]; exact w
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    have w' := h (j+1) (by omega) (by simp only [perQ] at hj2; omega)
    simp only [winQ, realPS, beq_iff_eq] at w w'
    simp only [perQ]
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at w'
    omega
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    simp only [winQ, realPS, beq_iff_eq] at w
    simp only [perQ]; exact w

/-- **Finite live membership** for the pair automaton. -/
theorem mem_liveP_window (a b K : ℕ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) (lo hi : ℕ)
    (hL : ∀ j, lo ≤ j → j < hi → LegalP a b y j) :
    ∀ n i, lo + n ≤ i → i + K + 2 ≤ hi → realPS a b y i ∈ liveP a b K n := by
  have hf : ∀ i, lo ≤ i → i + K + 2 ≤ hi → realPS a b y i ∈ fwdP a b K := fun i hi1 hi2 =>
    realPS_mem_fwdP a b ha hb y K i fun j hj1 hj2 => hL j (by omega) (by omega)
  intro n
  induction n with
  | zero => intro i hi1 hi2; exact hf i (by omega) hi2
  | succ n ih =>
    intro i hi1 hi2
    refine List.mem_filter.2 ⟨hf i (by omega) hi2,
      List.any_eq_true.2 ⟨realPS a b y (i - 1), ?_, ?_⟩⟩
    · have := realPS_step a b ha hb y (i - 1) (hL (i - 1) (by omega) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega) (by omega))

/-- **Monotone ranks give few periodic segments**, for any periodic class predicate. -/
theorem segments_of_mono_gen (D : ℕ → ℕ) (W : ℕ → ℕ → Prop) (pr : ℕ → ℕ)
    (hpr : ∀ k, 1 ≤ pr k ∧ pr k ≤ 3)
    (hper : ∀ k c t, (∀ j, c ≤ j → j < t → W k j) → PerSeq D (pr k) c t)
    (f g : ℕ → ℕ) (s0 e : ℕ)
    (mono : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) ≤ f j)
    (same : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) = f j → g (j+1) = g j)
    (win : ∀ j, s0 ≤ j → j < e → W (g j) j) :
    ∀ R s, s0 ≤ s → (∀ j, s ≤ j → j < e → f j < R) → Segments D 3 0 R s e := by
  intro R
  induction R with
  | zero =>
    intro s _ hR
    refine Segments.short (by_contra fun hlt => ?_)
    exact absurd (hR s le_rfl (by omega)) (by omega)
  | succ R ih =>
    intro s hs0 hR
    by_cases hse : e ≤ s
    · exact Segments.short (by omega)
    have hex : ∃ k, s + k = e ∨ f (s + k) < f s := ⟨e - s, Or.inl (by omega)⟩
    classical
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hmin : ∀ k' < k, ¬(s + k' = e ∨ f (s + k') < f s) := fun k' hk' => Nat.find_min hex hk'
    have hke : s + k ≤ e := by
      by_contra hc
      exact hmin (e - s) (by omega) (Or.inl (by omega))
    have const : ∀ j, s ≤ j → j < s + k → f j = f s := by
      intro j hj1 hj2
      have down : ∀ i, i ≤ j - s → f (s + i) ≤ f s := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ihi =>
          intro hi
          exact (mono (s + i) (by omega) (by omega)).trans (ihi (by omega))
      have le := down (j - s) le_rfl
      rw [show s + (j - s) = j by omega] at le
      have nlt := hmin (j - s) (by omega)
      rw [show s + (j - s) = j by omega] at nlt
      push Not at nlt
      exact le_antisymm le nlt.2
    have hk0 : 0 < k := by
      by_contra h0
      have k0 : k = 0 := by omega
      have hk' : s + k = e ∨ f (s + k) < f s := hk
      rw [k0] at hk'
      simp only [Nat.add_zero, lt_self_iff_false, or_false] at hk'
      omega
    have rest : Segments D 3 0 R (s + k) e := by
      apply ih (s + k) (by omega)
      intro j hj1 hj2
      have hlt : f (s + k) < f s := by
        rcases hk with h | h
        · omega
        · exact h
      have down : ∀ i, i ≤ j - (s + k) → f (s + k + i) ≤ f (s + k) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ihi =>
          intro hi
          exact (mono (s + k + i) (by omega) (by omega)).trans (ihi (by omega))
      have le := down (j - (s + k)) le_rfl
      rw [show s + k + (j - (s + k)) = j by omega] at le
      have := hR s le_rfl (by omega)
      omega
    have gconst : ∀ i, s + i < s + k → g (s + i) = g s := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ihi =>
        intro hi
        rw [← ihi (by omega)]
        exact same (s + i) (by omega) (by omega)
          ((const (s + i + 1) (by omega) (by omega)).trans
            (const (s + i) (by omega) (by omega)).symm)
    exact Segments.run (c := s) (t := s + k) (p := pr (g s)) (by omega)
      (hpr _).1 (hpr _).2
      (hper _ s (s + k) fun j hj1 hj2 => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj1
        have := win (s + i) (by omega) (by omega)
        rwa [gconst i hj2] at this)
      rest

/-! ## A three-rank certificate for `(3, 5)` -/

/-- **Rank certificate**: every live state satisfies the class of its rank, and ranks never
increase one index deeper. -/
def CertQ (a b K L : ℕ) (rk : List (PS × ℕ)) : Bool :=
  (liveP a b K L).all fun s => winQ (rankP rk s) s &&
    (liveP a b K L).all fun t => !(s ∈ succsP a b t) || decide (rankP rk t ≤ rankP rk s)

/-- Zero and both transients (rank `2`), the `3/7` cycle (rank `1`), the `1/3` cycle (rank `0`). -/
def rk35 : List (PS × ℕ) :=
  [(⟨0, 0, 0, 0, 0, 0, 0⟩, 2), (⟨0, 0, 0, 0, 0, 0, 1⟩, 2), (⟨0, 1, 0, 0, 1, 1, 0⟩, 2),
   (⟨1, 2, 0, 1, 1, 0, 0⟩, 1), (⟨2, 3, 1, 0, 1, 0, 1⟩, 1), (⟨2, 4, 1, 1, 0, 1, 0⟩, 1)]

theorem certQ35 : CertQ 3 5 7 3 rk35 = true := by decide +kernel

/-- Teeth: two ranks (the `3/7` cycle merged into the bottom) fail. -/
theorem certQ35_teeth : CertQ 3 5 7 3
    [(⟨0, 0, 0, 0, 0, 0, 0⟩, 1), (⟨0, 0, 0, 0, 0, 0, 1⟩, 1), (⟨0, 1, 0, 0, 1, 1, 0⟩, 1)] =
    false := by decide +kernel

theorem certQ_step {a b K L : ℕ} {rk : List (PS × ℕ)} (hc : CertQ a b K L rk = true) {s t : PS}
    (hs : s ∈ liveP a b K L) (ht : t ∈ liveP a b K L) (hst : s ∈ succsP a b t) :
    rankP rk t ≤ rankP rk s := by
  unfold CertQ at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this with h | h
  · simp_all
  · exact h

theorem certQ_win {a b K L : ℕ} {rk : List (PS × ℕ)} (hc : CertQ a b K L rk = true) {s : PS}
    (hs : s ∈ liveP a b K L) : winQ (rankP rk s) s = true := by
  unfold CertQ at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true] at h1
  exact h1.1

theorem rank_lt35 (s : PS) : rankP rk35 s < 3 := by
  unfold rankP
  cases h : rk35.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [Option.map_some, Option.getD_some]
    have hall : ∀ q ∈ rk35, q.2 < 3 := by decide
    exact hall p hp

/-- **Window structure for the rigid ratio `5/3`**: at most three periodic blocks. -/
theorem window_segments35 (y : ℝ) (lo hi : ℕ) (h : ∀ j, lo ≤ j → j < hi → LegalP 3 5 y j) :
    Segments (dig y) 3 0 3 (lo + 3) (hi - 9) := by
  have alive : ∀ i, lo + 3 ≤ i → i + 9 ≤ hi → realPS 3 5 y i ∈ liveP 3 5 7 3 :=
    fun i hi1 hi2 => mem_liveP_window 3 5 7 (by norm_num) (by norm_num) y lo hi h 3 i hi1 hi2
  have step (j : ℕ) (hj0 : lo + 3 ≤ j) (hj : j + 1 < hi - 9) := certQ_step certQ35
    (alive j hj0 (by omega)) (alive (j+1) (by omega) (by omega))
    (realPS_step 3 5 (by norm_num) (by norm_num) y j (h j (by omega) (by omega)))
  exact segments_of_mono_gen (dig y) (fun k j => winQ k (realPS 3 5 y j) = true) perQ perQ_pos
    (per_of_classQ 3 5 y) (fun j => rankP rk35 (realPS 3 5 y j))
    (fun j => rankP rk35 (realPS 3 5 y j)) (lo + 3) (hi - 9)
    (fun j hj0 hj => step j hj0 hj) (fun _ _ _ e => e)
    (fun j hj0 hj => certQ_win certQ35 (alive j hj0 (by omega)))
    3 (lo + 3) le_rfl (fun j _ _ => rank_lt35 _)

/-! ## Height windows -/

/-- `11` starts at `i` in `3x` or in `5x`. -/
def Hit35 (x : ℝ) (i : ℕ) : Prop :=
  OccursAt 2 (3 * x) [1,1] i ∨ OccursAt 2 (5 * x) [1,1] i

/-- **A `{3, 5}` window from a separation constant.** -/
theorem window_of_sep35 {x C : ℝ} {L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2:ℝ)^L * C)
    (sep : Sep x C 1) (N : ℕ) : ∃ i, N ≤ i ∧ i < 8*N + 7*L + 76 ∧ Hit35 x i := by
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 8*N + 7*L + 76 → LegalP 3 5 x j := by
    intro j h1 h2
    have hj := hn j h1 h2
    unfold Hit35 at hj
    push Not at hj
    have g1 : ¬(dg (3*x) j = 1 ∧ dg (3*x) (j+1) = 1) := fun H =>
      hj.1 ((occursAt_pair_iff _ _ _ _).2 H)
    have g2 : ¬(dg (5*x) j = 1 ∧ dg (5*x) (j+1) = 1) := fun H =>
      hj.2 ((occursAt_pair_iff _ _ _ _).2 H)
    refine ⟨?_, ?_⟩
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1
    · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2
  have hb := bound hC hL sep (window_segments35 x N (8*N + 7*L + 76) legal)
  simp only [overhead] at hb
  norm_num at hb
  omega

/-- **The `{3, 5}` height window**: `[N, 8N + 7 log₂ H + 97)`. -/
theorem five_thirds_height_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 8*N + 7 * Nat.log 2 H + 97 ∧ Hit35 x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have sep := quad_sep1 hx ha0 root hH ha hb hc
  have hL := log_cover (H := H) 0 (H' := H) (by simp) (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep35 (by positivity) hL sep N
  exact ⟨i, h1, by omega, h3⟩

/-- **Uniform form** (height of `3x`, as in `HeightMenu.Uniform`). -/
theorem five_thirds_uniform : HeightMenu.Uniform Hit35 8 7 125 := by
  intro x a b c H hy ha0 root hH1 ha hb hc N
  have hx : Irrational x := by
    rcases hy.mul_cases with h | h
    · exact absurd h (by simp)
    · exact h
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have root' : ((9 * a : ℤ) : ℝ) * x ^ 2 + ((3 * b : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linear_combination root
  have h9 : (9 : ℝ) * H ≤ 2 ^ 4 * H := by nlinarith
  have sep := quad_sep1 (H := 9 * H) hx (by simpa using ha0) root' (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) (by linarith)
  have hL := log_cover (H := H) 4 (H' := 9 * H) h9 (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep35 (by positivity) hL sep N
  refine ⟨i, h1, ?_, h3⟩
  have : (i : ℝ) < ((8 * N + 7 * (Nat.log 2 H + 4 + 3) + 76 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this
  linarith

/-- **The `{3, 5}` height coefficient lies in `[5, 7]`.** -/
theorem five_thirds_coefficient :
    HeightMenu.Uniform Hit35 8 7 125 ∧ ∀ α β γ : ℝ, HeightMenu.Uniform Hit35 α β γ → 5 ≤ β := by
  refine ⟨five_thirds_uniform, fun α β γ h => ?_⟩
  by_contra! hb
  exact ThreeFiveHeightLower.obstruction hb h

end NormalNumbers.SqrtTwoRoutes.FiveThirdsHeight
