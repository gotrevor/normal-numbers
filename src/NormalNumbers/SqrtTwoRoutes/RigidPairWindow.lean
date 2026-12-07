/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidCert
import NormalNumbers.SqrtTwoRoutes.FewCycleWindow

/-!
# A linear window for the rigid ratio `11`: `x` or `11x` has `11`

Read `../../../MAZE.md` (rigid ratios), `RigidCert.lean` and `FewCycleWindow.lean`.

`RigidCert.rigid_eleven` is qualitative: an irrational `x` with `x` and `11x` both eventually free
of `11` does not exist.  Its certificate `cert11` ranks the live states of the multiplier automaton
in three levels, never increasing one index deeper, each level with one window class (zero, one `1`
per three digits, alternating).  On a FINITE window a sharper two-level certificate splits the
digits of `x` into at most two periodic blocks of period `≤ 3`, and `FewCycleWindow` bounds such
windows.

* `mem_live_window`: legality on `[a, b)` puts the real state at `i` in `live m K n` when
  `a + n ≤ i` and `i + K + 2 ≤ b` (finite form of `RigidCert.realMS_mem_live`).
* `per_of_class`: a window class held on `[c, t)` makes the digits `p`-periodic there, `p ≤ 3`.
* `segments_of_mono`: monotone ranks below `R` with constant-class levels give `Segments` with at
  most `R` periodic blocks and no gaps.
* `CertS`, `certS11` (kernel): a state-class certificate.  Ranks never increase one index deeper,
  an edge inside one rank keeps the window class, and every live state satisfies its class.  For
  `11`: the `1/3` cycle has rank `1` above the `1/7` cycle (the only edge between cycles), and the
  zero state is isolated.
* **`window_segments`**: no `11` in `x` and `11x` at starts in `[a, b)` gives
  `Segments (dig x) 3 0 2 (a + 1) (b − 10)`, at most two periodic blocks.
* **`sqrtTwo_eleven_window`**: every `[N, 4N + 39)` has `11` in `√2` or in `11√2`.

**Weight.**  A two-way disjunction, the first window for the ratio `11`, at the slope of the
ratio-`3` `PairWindow`.  Numerically the gaps are logarithmic (record `14` at `N = 961`).  `√2`
alone stays open.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidPairWindow

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity

theorem dig_eq (x : ℝ) (j : ℕ) : dig x j = dg x j := rfl

/-- **Finite live membership.** -/
theorem mem_live_window (m K : ℕ) (hm : 0 < m) (x : ℝ) (a b : ℕ)
    (hL : ∀ j, a ≤ j → j < b → LegalM m x j) :
    ∀ n i, a + n ≤ i → i + K + 2 ≤ b → realMS m x i ∈ live m K n := by
  have hf : ∀ i, a ≤ i → i + K + 2 ≤ b → realMS m x i ∈ fwd m K := fun i hi hb =>
    realMS_mem_fwd m hm x K i fun j hj1 hj2 => hL j (by omega) (by omega)
  intro n
  induction n with
  | zero => intro i hi hb; exact hf i (by omega) hb
  | succ n ih =>
    intro i hi hb
    refine List.mem_filter.2 ⟨hf i (by omega) hb, List.any_eq_true.2 ⟨realMS m x (i - 1), ?_, ?_⟩⟩
    · have := realMS_step m hm x (i - 1) (hL (i - 1) (by omega) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega) (by omega))

/-- The period of a window class. -/
def per : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | _ => 3

theorem per_pos (k : ℕ) : 1 ≤ per k ∧ per k ≤ 3 := by
  rcases k with _ | _ | k <;> simp [per]

/-- **A window class held on `[c, t)` makes the digits periodic there.** -/
theorem per_of_class (m : ℕ) (x : ℝ) (k c t : ℕ)
    (h : ∀ j, c ≤ j → j < t → winOK k (realMS m x j) = true) :
    PerSeq (dig x) (per k) c t := by
  intro j hj1 hj2
  rw [dig_eq, dig_eq]
  have := dg_le x j; have := dg_le x (j+1); have := dg_le x (j+2); have := dg_le x (j+3)
  rcases k with _ | _ | k
  · have w := h j hj1 (by simp only [per] at hj2; omega)
    simp only [winOK, realMS, Bool.and_eq_true, beq_iff_eq] at w
    simp only [per]; omega
  · have w := h j hj1 (by simp only [per] at hj2; omega)
    simp only [winOK, realMS, Bool.and_eq_true, beq_iff_eq] at w
    simp only [per]; omega
  · have w := h j hj1 (by simp only [per] at hj2; omega)
    have w' := h (j+1) (by omega) (by simp only [per] at hj2; omega)
    simp only [winOK, realMS, beq_iff_eq] at w w'
    simp only [per]
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at w'
    omega

/-- **Monotone ranks give few periodic segments.** -/
theorem segments_of_mono (m : ℕ) (x : ℝ) (f g : ℕ → ℕ) (s0 e : ℕ)
    (mono : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) ≤ f j)
    (same : ∀ j, s0 ≤ j → j + 1 < e → f (j+1) = f j → g (j+1) = g j)
    (win : ∀ j, s0 ≤ j → j < e → winOK (g j) (realMS m x j) = true) :
    ∀ R s, s0 ≤ s → (∀ j, s ≤ j → j < e → f j < R) → Segments (dig x) 3 0 R s e := by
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
    have rest : Segments (dig x) 3 0 R (s + k) e := by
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
    exact Segments.run (c := s) (t := s + k) (p := per (g s)) (by omega)
      (per_pos _).1 (per_pos _).2
      (per_of_class m x _ s (s + k) fun j hj1 hj2 => by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj1
        have := win (s + i) (by omega) (by omega)
        rwa [gconst i hj2] at this)
      rest

/-! ## A two-level certificate for `11` -/

/-- The `1/3` cycle sits above the `1/7` cycle; the zero state is isolated. -/
def rk11 : List (MS × ℕ) := [(⟨3, 0, 1, 0, 1⟩, 1), (⟨7, 1, 0, 1, 0⟩, 1)]

/-- Window class per state: zero `0`, the `1/7` cycle `2` (one `1`), the `1/3` cycle `1`. -/
def cl11 : List (MS × ℕ) :=
  [(⟨0, 0, 0, 0, 0⟩, 0), (⟨1, 0, 0, 1, 1⟩, 2), (⟨3, 0, 1, 0, 0⟩, 2), (⟨6, 1, 0, 0, 0⟩, 2),
   (⟨3, 0, 1, 0, 1⟩, 1), (⟨7, 1, 0, 1, 0⟩, 1)]

/-- **State-class certificate**: ranks never increase one index deeper, an edge inside one rank
keeps the class, and every live state satisfies its class. -/
def CertS (m K L : ℕ) (rk cl : List (MS × ℕ)) : Bool :=
  (alive m K L).all fun s => winOK (rankOf cl s) s &&
    (alive m K L).all fun t => !(s ∈ succs m t) ||
      (decide (rankOf rk t ≤ rankOf rk s) &&
        (rankOf rk t != rankOf rk s || rankOf cl t == rankOf cl s))

theorem certS11 : CertS 11 8 1 rk11 cl11 = true := by decide +kernel

theorem certS_step {m K L : ℕ} {rk cl : List (MS × ℕ)} (hc : CertS m K L rk cl = true) {s t : MS}
    (hs : s ∈ alive m K L) (ht : t ∈ alive m K L) (hst : s ∈ succs m t) :
    rankOf rk t ≤ rankOf rk s ∧ (rankOf rk t = rankOf rk s → rankOf cl t = rankOf cl s) := by
  unfold CertS at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h | ⟨h1, h2⟩
  · simp_all
  · exact ⟨h1, fun e => by tauto⟩

theorem certS_win {m K L : ℕ} {rk cl : List (MS × ℕ)} (hc : CertS m K L rk cl = true) {s : MS}
    (hs : s ∈ alive m K L) : winOK (rankOf cl s) s = true := by
  unfold CertS at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true] at h1
  exact h1.1

theorem rank_lt (s : MS) : rankOf rk11 s < 2 := by
  unfold rankOf
  cases h : rk11.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [Option.map_some, Option.getD_some]
    have hall : ∀ q ∈ rk11, q.2 < 2 := by decide
    exact hall p hp

/-- **Window structure for the rigid ratio `11`**: at most two periodic blocks. -/
theorem window_segments (x : ℝ) (a b : ℕ) (h : ∀ j, a ≤ j → j < b → LegalM 11 x j) :
    Segments (dig x) 3 0 2 (a + 1) (b - 10) := by
  have alive : ∀ i, a + 1 ≤ i → i + 10 ≤ b → realMS 11 x i ∈ alive 11 8 1 :=
    fun i hi hb => mem_live_window 11 8 (by norm_num) x a b h 1 i hi hb
  have step (j : ℕ) (hj0 : a + 1 ≤ j) (hj : j + 1 < b - 10) := certS_step certS11
    (alive j hj0 (by omega)) (alive (j+1) (by omega) (by omega))
    (realMS_step 11 (by norm_num) x j (h j (by omega) (by omega)))
  exact segments_of_mono 11 x (fun j => rankOf rk11 (realMS 11 x j))
    (fun j => rankOf cl11 (realMS 11 x j)) (a + 1) (b - 10)
    (fun j hj0 hj => (step j hj0 hj).1) (fun j hj0 hj => (step j hj0 hj).2)
    (fun j hj0 hj => certS_win certS11 (alive j hj0 (by omega)))
    2 (a + 1) le_rfl (fun j _ _ => rank_lt _)

/-- **`√2` or `11√2` has `11` in every window `[N, 4N + 39)`.** -/
theorem sqrtTwo_eleven_window (N : ℕ) : ∃ i, N ≤ i ∧ i < 4*N+39 ∧
    (OccursAt 2 (Real.sqrt 2) [1,1] i ∨ OccursAt 2 (11*Real.sqrt 2) [1,1] i) := by
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 4*N+39 → LegalM 11 (Real.sqrt 2) j := by
    intro j h1 h2
    have g1 : ¬(dg (Real.sqrt 2) j = 1 ∧ dg (Real.sqrt 2) (j+1) = 1) := fun H =>
      (hn j h1 h2).1 ((occursAt_pair_iff _ _ _ _).2 H)
    have g2 : ¬(dg (11*Real.sqrt 2) j = 1 ∧ dg (11*Real.sqrt 2) (j+1) = 1) := fun H =>
      (hn j h1 h2).2 ((occursAt_pair_iff _ _ _ _).2 H)
    refine ⟨bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1, ?_⟩
    simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2
  have sep : Sep (Real.sqrt 2) (1/4) 1 := by
    intro q hq p
    simpa [pow_one,div_eq_mul_inv,mul_comm] using sep_sqrt_two hq p
  have hb := bound (by norm_num : 0 < (1/4:ℝ)) (by norm_num : 1 ≤ (2:ℝ)^2*(1/4)) sep
    (window_segments (Real.sqrt 2) N (4*N+39) legal)
  simp only [overhead] at hb
  omega

end NormalNumbers.SqrtTwoRoutes.RigidPairWindow
