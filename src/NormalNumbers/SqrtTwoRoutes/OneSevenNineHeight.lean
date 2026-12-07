/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveThirdsJoint
import NormalNumbers.SqrtTwoRoutes.OneSevenNineLower

/-!
# A three-stream menu with three blocks: `{1, 7, 9}` has height coefficient at most `5`

Read `FiveThirdsHeight.lean` and `FiveThirdsJoint.lean`.  Census:
`experiments/rigid_height/{triple_census.py, inspect_menu.py, cert179.py}`, testing the pattern
"coefficient `2r − 1`".

`{1, 7, 9}` contains no rigid pair, but its joint carry automaton has zero entropy.  Its live
cycles are zero, a period-`3` cycle (`001`) and a period-`2` cycle (`01`), in that order from
shallow to deep: the same shape as `{3, 5}`, with `r = 3`.  The automaton is the `(7, 9)` pair
automaton of `RigidCert` with the extra ban "no `11` in `y`", a filter on the window of `y`
already carried by the state.

* `stepD`, `succsF`, `startF`, `fwdF`, `liveF`: the filtered automaton, with the deterministic
  step (two candidates per state instead of `RigidCert.succsP`'s 504) and a start set cut down by
  one carry column.  `realPS_stepF`, `realPS_mem_startF`, `realPS_mem_fwdF`, `mem_liveF_window`:
  real digits make legal paths.
* `winF`, `per_of_classF`: classes by rank, `y₀ = y₂` (period `2`), exactly one `1` (period `3`),
  `y₀ = y₁` (period `1`).
* `CertF`, `cert179` (kernel, `K = 4`, `L = 2`): three ranks.
* `window_segments179`: no `11` in `x`, `7x`, `9x` at starts in `[lo, hi)` gives
  `Segments (dig x) 3 0 3 (lo + 2) (hi − 6)`.
* **`one_seven_nine_window`**: a quadratic irrational of height `H` has `11` in `x`, `7x` or `9x`
  in every `[N, 6N + 5 log₂ H + 151)`, by `FiveThirdsJoint.cut_of_segments`.
* **`one_seven_nine_uniform`**: `HeightMenu.Uniform Hit179 6 5 136` (height of `3x`).
* `hit179_iff`: `Hit179` is the predicate `∃ m, member m ∧ 11 in m·x`.
* **`one_seven_nine_exact`**: with `OneSevenNineLower.obstruction`, the `{1, 7, 9}` height
  coefficient is exactly `5`, attained at slope `6`.

**Weight.**  A second menu with three blocks and coefficient exactly `5 = 2r − 1`, and the first
that is not a pair; it contains no rigid pair.  The pattern "coefficient `2r − 1`" now matches
`{1, 3}`, `{1, 11}`, `{3, 5}`, `{1, 7, 9}` and the whole `{1, 3, m}` classification; it is a
conjecture in general, with separate upper and lower halves.  The slope `6` is not known optimal.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneSevenNineHeight

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow
open RigidHeight FiveThirdsHeight FiveThirdsJoint

/-! ## The filtered automaton -/

/-- The deterministic step: reading the shallower bit `y₀` fixes both carries and both digits. -/
def stepD (t : PS) (y0 : ℕ) : PS :=
  ⟨(7 * y0 + t.ca) / 2, (9 * y0 + t.cb) / 2, y0, t.y0, t.y1, (7 * y0 + t.ca) % 2,
    (9 * y0 + t.cb) % 2⟩

/-- Successors of the `(7, 9)` pair automaton that also keep `y` free of `11`. -/
def succsF (t : PS) : List PS :=
  ([0, 1].map (stepD t)).filter fun s => s.da * t.da == 0 && s.db * t.db == 0 && s.y0 * s.y1 == 0

/-- Consistency with one carry column of `7y` and `9y`, and no `11` at the top of `y`. -/
def StartOK (s : PS) : Prop :=
  (s.y0 = 0 → s.da + 2 * s.ca ≤ 6) ∧ (s.y0 = 1 → 7 ≤ s.da + 2 * s.ca) ∧
  (s.y0 = 0 → s.db + 2 * s.cb ≤ 8) ∧ (s.y0 = 1 → 9 ≤ s.db + 2 * s.cb) ∧ s.y0 * s.y1 = 0

instance (s : PS) : Decidable (StartOK s) := by unfold StartOK; infer_instance

/-- The start set: states of `allPS 7 9` passing `StartOK`. -/
def startF : List PS := (allPS 7 9).filter fun s => decide (StartOK s)

def fwdF : ℕ → List PS
  | 0 => startF
  | n + 1 => ((fwdF n).flatMap succsF).dedup

def liveF (K : ℕ) : ℕ → List PS
  | 0 => fwdF K
  | n + 1 => (fwdF K).filter fun s => (succsF s).any fun t => t ∈ liveF K n

/-- The three `11` bans at index `j`. -/
def Legal179 (y : ℝ) (j : ℕ) : Prop := LegalP 7 9 y j ∧ dg y j * dg y (j + 1) = 0

theorem realPS_stepF (y : ℝ) (j : ℕ) (h : Legal179 y j) :
    realPS 7 9 y j ∈ succsF (realPS 7 9 y (j + 1)) := by
  obtain ⟨⟨hda, hdb⟩, hy⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds 7 (by norm_num) y j
  obtain ⟨b0, b1⟩ := cm_bounds 9 (by norm_num) y j
  obtain ⟨a0', _⟩ := cm_bounds 7 (by norm_num) y (j + 1)
  obtain ⟨b0', _⟩ := cm_bounds 9 (by norm_num) y (j + 1)
  have colA := col_m 7 y j
  have colB := col_m 9 y j
  have e1 := Int.toNat_of_nonneg a0; have e2 := Int.toNat_of_nonneg b0
  have e3 := Int.toNat_of_nonneg a0'; have e4 := Int.toNat_of_nonneg b0'
  have := dg_le y j; have := dg_le ((7 : ℕ) * y) j; have := dg_le ((9 : ℕ) * y) j
  have eq : realPS 7 9 y j = stepD (realPS 7 9 y (j + 1)) (dg y j) := by
    simp only [realPS, stepD, PS.mk.injEq, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  unfold succsF
  rw [List.mem_filter, eq]
  refine ⟨?_, ?_⟩
  · have hd : dg y j = 0 ∨ dg y j = 1 := by omega
    rcases hd with h0 | h0 <;> rw [h0] <;> simp
  · rw [← eq]
    simp only [realPS, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by simpa [mul_comm] using hda, by simpa [mul_comm] using hdb⟩, hy⟩

theorem realPS_mem_startF (y : ℝ) (i : ℕ) (h : Legal179 y i) : realPS 7 9 y i ∈ startF := by
  obtain ⟨-, hy⟩ := h
  obtain ⟨a0, a1⟩ := cm_bounds 7 (by norm_num) y i
  obtain ⟨b0, b1⟩ := cm_bounds 9 (by norm_num) y i
  obtain ⟨a0', a1'⟩ := cm_bounds 7 (by norm_num) y (i + 1)
  obtain ⟨b0', b1'⟩ := cm_bounds 9 (by norm_num) y (i + 1)
  have colA := col_m 7 y i
  have colB := col_m 9 y i
  have e1 := Int.toNat_of_nonneg a0; have e2 := Int.toNat_of_nonneg b0
  have := dg_le y i; have := dg_le ((7 : ℕ) * y) i; have := dg_le ((9 : ℕ) * y) i
  unfold startF
  refine List.mem_filter.2 ⟨realPS_mem_allPS 7 9 (by norm_num) (by norm_num) y i,
    decide_eq_true ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> dsimp only [realPS]
  · intro h0; omega
  · intro h0; omega
  · intro h0; omega
  · intro h0; omega
  · exact hy

theorem realPS_mem_fwdF (y : ℝ) : ∀ n i,
    (∀ j, i ≤ j → j ≤ i + n → Legal179 y j) → realPS 7 9 y i ∈ fwdF n := by
  intro n
  induction n with
  | zero => intro i h; exact realPS_mem_startF y i (h i le_rfl (by omega))
  | succ n ih =>
    intro i h
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨realPS 7 9 y (i + 1), ih (i + 1) ?_, ?_⟩)
    · intro j hj1 hj2; exact h j (by omega) (by omega)
    · exact realPS_stepF y i (h i le_rfl (by omega))

theorem mem_liveF_window (K : ℕ) (y : ℝ) (lo hi : ℕ)
    (hL : ∀ j, lo ≤ j → j < hi → Legal179 y j) :
    ∀ n i, lo + n ≤ i → i + K + 2 ≤ hi → realPS 7 9 y i ∈ liveF K n := by
  have hf : ∀ i, lo ≤ i → i + K + 2 ≤ hi → realPS 7 9 y i ∈ fwdF K := fun i hi1 hi2 =>
    realPS_mem_fwdF y K i fun j hj1 hj2 => hL j (by omega) (by omega)
  intro n
  induction n with
  | zero => intro i hi1 hi2; exact hf i (by omega) hi2
  | succ n ih =>
    intro i hi1 hi2
    refine List.mem_filter.2 ⟨hf i (by omega) hi2,
      List.any_eq_true.2 ⟨realPS 7 9 y (i - 1), ?_, ?_⟩⟩
    · have := realPS_stepF y (i - 1) (hL (i - 1) (by omega) (by omega))
      rwa [show i - 1 + 1 = i by omega] at this
    · exact decide_eq_true (ih (i - 1) (by omega) (by omega))

/-! ## Classes and the certificate -/

/-- Window classes on `y`, indexed by rank: `0` period `2`, `1` exactly one `1`, otherwise a
constant pair. -/
def winF : ℕ → PS → Bool
  | 0, s => s.y0 == s.y2
  | 1, s => s.y0 + s.y1 + s.y2 == 1
  | _, s => s.y0 == s.y1

theorem per_of_classF (y : ℝ) (k c t : ℕ)
    (h : ∀ j, c ≤ j → j < t → winF k (realPS 7 9 y j) = true) :
    PerSeq (dig y) (perQ k) c t := by
  intro j hj1 hj2
  rw [dig_eq, dig_eq]
  have := dg_le y j; have := dg_le y (j+1); have := dg_le y (j+2); have := dg_le y (j+3)
  rcases k with _ | _ | k
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    simp only [winF, realPS, beq_iff_eq] at w
    simp only [perQ]; exact w
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    have w' := h (j+1) (by omega) (by simp only [perQ] at hj2; omega)
    simp only [winF, realPS, beq_iff_eq] at w w'
    simp only [perQ]
    rw [show j + 1 + 1 = j + 2 by ring, show j + 1 + 2 = j + 3 by ring] at w'
    omega
  · have w := h j hj1 (by simp only [perQ] at hj2; omega)
    simp only [winF, realPS, beq_iff_eq] at w
    simp only [perQ]; exact w

/-- **Rank certificate** for the filtered automaton at `K = 4`, `L = 2`. -/
def CertF (rk : List (PS × ℕ)) : Bool :=
  (liveF 4 2).all fun s => winF (rankP rk s) s &&
    (liveF 4 2).all fun t => !(s ∈ succsF t) || decide (rankP rk t ≤ rankP rk s)

/-- Zero and a transient (rank `2`), the period-`3` cycle (rank `1`), the rest (rank `0`). -/
def rk179 : List (PS × ℕ) :=
  [(⟨0, 0, 0, 0, 0, 0, 0⟩, 2), (⟨0, 0, 0, 0, 0, 1, 1⟩, 2), (⟨1, 1, 0, 0, 1, 0, 0⟩, 1),
   (⟨1, 1, 0, 0, 1, 0, 1⟩, 1), (⟨2, 2, 0, 1, 0, 0, 1⟩, 1), (⟨4, 5, 1, 0, 0, 0, 0⟩, 1)]

theorem cert179 : CertF rk179 = true := by decide +kernel

/-- Teeth: two ranks (the period-`3` cycle merged into the bottom) fail. -/
theorem cert179_teeth : CertF [(⟨0, 0, 0, 0, 0, 0, 0⟩, 1), (⟨0, 0, 0, 0, 0, 1, 1⟩, 1)] = false := by
  decide +kernel

theorem certF_step {rk : List (PS × ℕ)} (hc : CertF rk = true) {s t : PS}
    (hs : s ∈ liveF 4 2) (ht : t ∈ liveF 4 2) (hst : s ∈ succsF t) : rankP rk t ≤ rankP rk s := by
  unfold CertF at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 t ht
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
  rcases this with h | h
  · simp_all
  · exact h

theorem certF_win {rk : List (PS × ℕ)} (hc : CertF rk = true) {s : PS} (hs : s ∈ liveF 4 2) :
    winF (rankP rk s) s = true := by
  unfold CertF at hc
  have h1 := (List.all_eq_true.1 hc) s hs
  simp only [Bool.and_eq_true] at h1
  exact h1.1

theorem rank_lt179 (s : PS) : rankP rk179 s < 3 := by
  unfold rankP
  cases h : rk179.find? (fun p => p.1 == s) with
  | none => simp
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    simp only [Option.map_some, Option.getD_some]
    have hall : ∀ q ∈ rk179, q.2 < 3 := by decide
    exact hall p hp

/-- **Window structure for `{1, 7, 9}`**: at most three periodic blocks. -/
theorem window_segments179 (y : ℝ) (lo hi : ℕ) (h : ∀ j, lo ≤ j → j < hi → Legal179 y j) :
    Segments (dig y) 3 0 3 (lo + 2) (hi - 6) := by
  have alive : ∀ i, lo + 2 ≤ i → i + 6 ≤ hi → realPS 7 9 y i ∈ liveF 4 2 :=
    fun i hi1 hi2 => mem_liveF_window 4 y lo hi h 2 i hi1 hi2
  have step (j : ℕ) (hj0 : lo + 2 ≤ j) (hj : j + 1 < hi - 6) := certF_step cert179
    (alive j hj0 (by omega)) (alive (j+1) (by omega) (by omega))
    (realPS_stepF y j (h j (by omega) (by omega)))
  exact segments_of_mono_gen (dig y) (fun k j => winF k (realPS 7 9 y j) = true) perQ perQ_pos
    (per_of_classF y) (fun j => rankP rk179 (realPS 7 9 y j))
    (fun j => rankP rk179 (realPS 7 9 y j)) (lo + 2) (hi - 6)
    (fun j hj0 hj => step j hj0 hj) (fun _ _ _ e => e)
    (fun j hj0 hj => certF_win cert179 (alive j hj0 (by omega)))
    3 (lo + 2) le_rfl (fun j _ _ => rank_lt179 _)

/-! ## Height windows -/

/-- `11` starts at `i` in `x`, `7x` or `9x`. -/
def Hit179 (x : ℝ) (i : ℕ) : Prop :=
  OccursAt 2 x [1,1] i ∨ OccursAt 2 (7 * x) [1,1] i ∨ OccursAt 2 (9 * x) [1,1] i

theorem legal_of_no_hit {x : ℝ} {j : ℕ} (h : ¬Hit179 x j) : Legal179 x j := by
  unfold Hit179 at h
  push Not at h
  obtain ⟨h1, h7, h9⟩ := h
  have g1 : ¬(dg x j = 1 ∧ dg x (j+1) = 1) := fun H => h1 ((occursAt_pair_iff _ _ _ _).2 H)
  have g7 : ¬(dg (7*x) j = 1 ∧ dg (7*x) (j+1) = 1) := fun H =>
    h7 ((occursAt_pair_iff _ _ _ _).2 H)
  have g9 : ¬(dg (9*x) j = 1 ∧ dg (9*x) (j+1) = 1) := fun H =>
    h9 ((occursAt_pair_iff _ _ _ _).2 H)
  refine ⟨⟨?_, ?_⟩, bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1⟩
  · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g7
  · simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g9

/-- **The `{1, 7, 9}` height window**: `[N, 6N + 5 log₂ H + 151)`. -/
theorem one_seven_nine_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 6 * N + 5 * Nat.log 2 H + 151 ∧ Hit179 x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hy : Irrational (21 * x) := irr21 (k := 1) one_ne_zero (by simpa using hx) 21 (by norm_num)
  have root' : ((a : ℤ) : ℝ) * (21 * x) ^ 2 + ((21 * b : ℤ) : ℝ) * (21 * x) +
      ((441 * c : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination 441 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have hKL : (441 : ℝ) * H ≤ 2 ^ (Nat.log 2 H + 10) := by
    have : (2 : ℝ) ^ (Nat.log 2 H + 10) = 2 ^ (Nat.log 2 H + 1) * 512 := by
      rw [show Nat.log 2 H + 10 = (Nat.log 2 H + 1) + 9 by ring, pow_add]; norm_num
    rw [this]; nlinarith
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 6 * N + 5 * Nat.log 2 H + 151 → Legal179 x j :=
    fun j h1 h2 => legal_of_no_hit (hn j h1 h2)
  have := cut_of_segments (K := 441 * H) hy ha0 root' (by linarith) (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) hKL
    (window_segments179 x N (6 * N + 5 * Nat.log 2 H + 151) legal)
  omega

/-- **Uniform form** (height of `3x`). -/
theorem one_seven_nine_uniform : HeightMenu.Uniform Hit179 6 5 136 := by
  intro x a b c H hy3 ha0 root hH1 ha hb hc N
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hy : Irrational (21 * x) := irr21 (k := 3) (by norm_num) (by simpa using hy3) 7
    (by norm_num)
  have root' : ((a : ℤ) : ℝ) * (21 * x) ^ 2 + ((7 * b : ℤ) : ℝ) * (21 * x) +
      ((49 * c : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination 49 * root
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have hKL : (49 : ℝ) * H ≤ 2 ^ (Nat.log 2 H + 7) := by
    have : (2 : ℝ) ^ (Nat.log 2 H + 7) = 2 ^ (Nat.log 2 H + 1) * 64 := by
      rw [show Nat.log 2 H + 7 = (Nat.log 2 H + 1) + 6 by ring, pow_add]; norm_num
    rw [this]; nlinarith
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 6 * N + 5 * Nat.log 2 H + 136 → Legal179 x j :=
    fun j h1 h2 => legal_of_no_hit (hn j h1 (by exact_mod_cast h2))
  have := cut_of_segments (K := 49 * H) hy ha0 root' (by linarith) (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) hKL
    (window_segments179 x N (6 * N + 5 * Nat.log 2 H + 136) legal)
  omega

theorem hit179_iff (x : ℝ) (i : ℕ) :
    Hit179 x i ↔ ∃ m : ℕ, OneSevenNineLower.member m ∧ OccursAt 2 ((m : ℝ) * x) [1,1] i := by
  unfold Hit179 OneSevenNineLower.member
  constructor
  · rintro (h | h | h)
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨7, Or.inr (Or.inl rfl), by simpa using h⟩
    · exact ⟨9, Or.inr (Or.inr rfl), by simpa using h⟩
  · rintro ⟨m, hm | hm | hm, h⟩ <;> subst hm
    · exact Or.inl (by simpa using h)
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (by simpa using h))

/-- **The `{1, 7, 9}` height coefficient is exactly `5`**, attained at slope `6`. -/
theorem one_seven_nine_exact :
    HeightMenu.Uniform Hit179 6 5 136 ∧ ∀ α β γ : ℝ, HeightMenu.Uniform Hit179 α β γ → 5 ≤ β := by
  refine ⟨one_seven_nine_uniform, fun α β γ h => ?_⟩
  by_contra! hb
  have e : Hit179 = fun x i => ∃ m : ℕ, OneSevenNineLower.member m ∧
      OccursAt 2 ((m : ℝ) * x) [1,1] i := by
    funext x i; exact propext (hit179_iff x i)
  exact OneSevenNineLower.obstruction hb (e ▸ h)

end NormalNumbers.SqrtTwoRoutes.OneSevenNineHeight
