/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskWords
import NormalNumbers.SqrtTwoRoutes.FullDictCheck34
import NormalNumbers.SqrtTwoRoutes.FullDictCheck5A
import NormalNumbers.SqrtTwoRoutes.FullDictCheck5B
import NormalNumbers.SqrtTwoRoutes.FullDictCheck5C
import NormalNumbers.SqrtTwoRoutes.FullDictCheck5D

/-!
# Word diversity in `x` forces a full `w`-bit dictionary in `x`, `3x` or `5x` (`w = 3, 4, 5`)

Write `qk y k n` for the
`k`-bit word of `y` starting at digit `n`.

* `qk_sub`: the internal `w`-bit word of the `k`-bit word at `n`, shifted by `s`, is the `w`-bit
  word at `n + (k − w − s)`.
* `adm_at`: if none of the internal `w`-words of `x, 3x, 5x` inside the `k`-window at `n` equals
  `a, b, c` respectively, then `u = qk x k n` is admissible (`FullDictChecker.admW`), by the carry
  relation `TrioMaskWords.qk_mul` and the seven carry pairs `TrioMaskWords.pair_mem`.
* **Generic forms**, every real `x`, given a certificate `checkW w k B`:
  - `window_count`: if on the start window `[N, E + (k − w))` the numbers `x, 3x, 5x` miss the
    `w`-words `a, b, c`, at most `B` distinct `k`-words of `x` start in `[N, E)`;
    `window_dict`: so `B + 1` distinct `k`-words of `x` starting in `[N, E)` force one of
    `x, 3x, 5x` to show EVERY `w`-word at a start in `[N, E + (k − w))`;
  - `rec_count` / `rec_dict`: the recurring versions (`B + 1` recurring `k`-words force every
    `w`-word to recur in one member; `full_iff`: `#recK y w = 2^w`).
* **Rows** (`FullDictCheck34`, `FullDictCheck5A..D`, `decide +kernel`):
  - `w = 3`, `k = 6`, `B = 39`: `40` six-bit words force all `8` triples (`three_dict`,
    `three_dict_window` with right padding `3`; `three_triples`: `8` recurring triples);
  - `w = 4`, `k = 6`, `B = 55`: `56` six-bit words force all `16` four-bit words (padding `2`);
  - `w = 5`, `k = 7`, `B = 119`: `120` seven-bit words force all `32` five-bit words (padding `2`).
  Teeth: `checkW 3 6 38`, `checkW 4 6 54` and `checkW 5 7 118` are false.

**Weight.**  Finite combinatorics plus carries, every real `x`, no irrationality needed; no novelty
claimed.  `B` is the exact maximum over admissible FINITE
words (reproduced independently, `experiments/trio_masks/full_dict_count.py`, all nine
rows), but even the recurring bound need NOT be sharp: nothing says one real attains it.
The improvement over `x` alone is small at these rows (`44 → 39`, `56 → 55`, `120 → 119`), larger
at larger `k`.  For `√2` the hypotheses (`40` recurring six-bit words, etc.) are NOT proved here.
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictWords

open NormalNumbers TriplePin TwoFrequency TripleCountFive RecurrentComplexity TrioMaskChecker
  TrioMaskWords FullDictChecker

/-! ## The checker -/

theorem avoidW_iff (w k a u : ℕ) :
    avoidW w k a u = true ↔ ∀ s, s + w ≤ k → (u >>> s) % 2 ^ w ≠ a := by
  unfold avoidW
  rw [List.all_eq_true]
  constructor
  · intro h s hs
    have := h s (List.mem_range.mpr (by omega))
    simpa using this
  · intro h s hs
    have := h s (by have := List.mem_range.mp hs; omega)
    simpa using this

theorem filter_staged (w k a b c : ℕ) (l : List ℕ) :
    l.filter (admW w k a b c) = ((l.filter (avoidW w k a)).filter (stage3W w k b)).filter
      (admW w k a b c) := by
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro u _
  cases h : admW w k a b c u
  · simp
  · unfold admW at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h3 : stage3W w k b u = true := by
      unfold stage3W
      obtain ⟨p, hp, hp'⟩ := List.any_eq_true.mp h2
      exact List.any_eq_true.mpr ⟨p, hp, (Bool.and_eq_true_iff.mp hp').1⟩
    simp [h1, h3]

theorem count_le {w k B : ℕ} (hc : checkW w k B = true) {a b c : ℕ} (ha : a < 2 ^ w)
    (hb : b < 2 ^ w) (hc5 : c < 2 ^ w) :
    ((List.range (2 ^ k)).filter (admW w k a b c)).length ≤ B := by
  unfold checkW at hc
  have c1 := List.all_eq_true.mp hc a (List.mem_range.mpr ha)
  unfold checkA checkB at c1
  have c3 := List.all_eq_true.mp c1 b (List.mem_range.mpr hb)
  unfold checkC at c3
  have c5 := List.all_eq_true.mp c3 c (List.mem_range.mpr hc5)
  rw [filter_staged]
  exact Nat.le_of_ble_eq_true c5

/-! ## Words inside words -/

/-- The internal `w`-word of the `k`-word at `n`, shifted by `s`. -/
theorem qk_sub (y : ℝ) {w k s : ℕ} (hs : s + w ≤ k) (n : ℕ) :
    qk y w (n + (k - w - s)) = (qk y k n >>> s) % 2 ^ w := by
  have e := BadComplexityControl.qk_mid y n (k - w - s) w s
  rw [show k - w - s + w + s = k by omega] at e
  rw [e, Nat.shiftRight_eq_div_pow, pow_add, mul_comm, Nat.mod_mul_right_div_self]

/-- **Pointwise admissibility.** -/
theorem adm_at {w k : ℕ} (x : ℝ) (n : ℕ) {a b c : ℕ}
    (h1 : ∀ t, t + w ≤ k → qk x w (n + t) ≠ a)
    (h3 : ∀ t, t + w ≤ k → qk (3 * x) w (n + t) ≠ b)
    (h5 : ∀ t, t + w ≤ k → qk (5 * x) w (n + t) ≠ c) :
    admW w k a b c (qk x k n) = true := by
  have av : ∀ (y : ℝ) (d : ℕ), (∀ t, t + w ≤ k → qk y w (n + t) ≠ d) →
      avoidW w k d (qk y k n) = true := by
    intro y d h
    rw [avoidW_iff]
    intro s hs
    rw [← qk_sub y hs n]
    exact h _ (by omega)
  have p := pair_mem (WindowedBlock.orb_nonneg x (n + k)) (WindowedBlock.orb_lt_one x (n + k))
  have e3 := qk_mul 3 x k n
  have e5 := qk_mul 5 x k n
  push_cast at e3 e5
  unfold admW
  rw [Bool.and_eq_true_iff]
  refine ⟨av x a h1, List.any_eq_true.mpr ⟨_, p, ?_⟩⟩
  rw [Bool.and_eq_true_iff]
  constructor
  · have := av _ b h3; rw [e3] at this; exact this
  · have := av _ c h5; rw [e5] at this; exact this

/-! ## Finite windows -/

/-- **Finite-window count.** -/
theorem window_count {w k B : ℕ} (hc : checkW w k B = true) (x : ℝ) {N E a b c : ℕ}
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc5 : c < 2 ^ w)
    (h1 : ∀ n, N ≤ n → n < E + (k - w) → qk x w n ≠ a)
    (h3 : ∀ n, N ≤ n → n < E + (k - w) → qk (3 * x) w n ≠ b)
    (h5 : ∀ n, N ≤ n → n < E + (k - w) → qk (5 * x) w n ≠ c) :
    ((Finset.Ico N E).image (qk x k)).card ≤ B := by
  classical
  have hsub : (Finset.Ico N E).image (qk x k) ⊆
      ((List.range (2 ^ k)).filter (admW w k a b c)).toFinset := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.mp hn
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_range.mpr (qk_lt x k n), adm_at x n ?_ ?_ ?_⟩
    · exact fun t ht => h1 _ (by omega) (by omega)
    · exact fun t ht => h3 _ (by omega) (by omega)
    · exact fun t ht => h5 _ (by omega) (by omega)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := List.toFinset_card_le _
    _ ≤ B := count_le hc ha hb hc5

/-- **Finite-window dictionary**: `B + 1` distinct `k`-words of `x` starting in `[N, E)` force one
of `x, 3x, 5x` to show every `w`-word at a start in `[N, E + (k − w))`. -/
theorem window_dict {w k B : ℕ} (hc : checkW w k B = true) (x : ℝ) {N E : ℕ}
    (h : B < ((Finset.Ico N E).image (qk x k)).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ v < 2 ^ w,
      ∃ n, N ≤ n ∧ n < E + (k - w) ∧ qk ((m : ℝ) * x) w n = v := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, h1⟩ := hno 1 (by simp)
  obtain ⟨b, hb, h3⟩ := hno 3 (by simp)
  obtain ⟨c, hc5, h5⟩ := hno 5 (by simp)
  simp only [Nat.cast_one, one_mul] at h1
  push_cast at h3 h5
  have := window_count hc x ha hb hc5 h1 h3 h5
  omega

/-! ## Recurring words -/

theorem late_miss {y : ℝ} {w v : ℕ} (h : ¬ RecK y w v) : ∃ N, ∀ n ≥ N, qk y w n ≠ v := by
  unfold RecK at h
  push Not at h
  exact h

/-- **Recurring count.** -/
theorem rec_count {w k B : ℕ} (hc : checkW w k B = true) (x : ℝ) {a b c : ℕ}
    (ha : a < 2 ^ w) (hb : b < 2 ^ w) (hc5 : c < 2 ^ w)
    (h1 : ¬ RecK x w a) (h3 : ¬ RecK (3 * x) w b) (h5 : ¬ RecK (5 * x) w c) :
    (recK x k).card ≤ B := by
  classical
  obtain ⟨N₁, l₁⟩ := late_miss h1
  obtain ⟨N₃, l₃⟩ := late_miss h3
  obtain ⟨N₅, l₅⟩ := late_miss h5
  have hsub : recK x k ⊆ ((List.range (2 ^ k)).filter (admW w k a b c)).toFinset := by
    intro v hv
    obtain ⟨hv2, hrec⟩ := mem_recK.mp hv
    obtain ⟨n, hn, rfl⟩ := hrec (N₁ + N₃ + N₅)
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_range.mpr hv2, adm_at x n ?_ ?_ ?_⟩
    · exact fun t _ => l₁ _ (by omega)
    · exact fun t _ => l₃ _ (by omega)
    · exact fun t _ => l₅ _ (by omega)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := List.toFinset_card_le _
    _ ≤ B := count_le hc ha hb hc5

/-- Every `w`-word recurs iff `#recK y w = 2^w`. -/
theorem full_iff (y : ℝ) (w : ℕ) : (recK y w).card = 2 ^ w ↔ ∀ v < 2 ^ w, RecK y w v := by
  classical
  constructor
  · intro h v hv
    have hsub : recK y w ⊆ Finset.range (2 ^ w) := fun u hu =>
      Finset.mem_range.mpr (mem_recK.mp hu).1
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_range])
    have : v ∈ recK y w := by rw [heq]; exact Finset.mem_range.mpr hv
    exact (mem_recK.mp this).2
  · intro h
    have : recK y w = Finset.range (2 ^ w) := by
      ext v
      rw [Finset.mem_range]
      exact ⟨fun hv => (mem_recK.mp hv).1, fun hv => mem_recK.mpr ⟨hv, h v hv⟩⟩
    rw [this, Finset.card_range]

/-- **Recurring dictionary**: `B + 1` recurring `k`-words of `x` force every `w`-word to recur in
one of `x, 3x, 5x`. -/
theorem rec_dict {w k B : ℕ} (hc : checkW w k B = true) (x : ℝ) (h : B < (recK x k).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), (recK ((m : ℝ) * x) w).card = 2 ^ w := by
  by_contra hno
  push Not at hno
  have g : ∀ m ∈ ({1, 3, 5} : Finset ℕ), ∃ v < 2 ^ w, ¬ RecK ((m : ℝ) * x) w v := by
    intro m hm
    have := mt (full_iff ((m : ℝ) * x) w).mpr (hno m hm)
    push Not at this
    exact this
  obtain ⟨a, ha, h1⟩ := g 1 (by simp)
  obtain ⟨b, hb, h3⟩ := g 3 (by simp)
  obtain ⟨c, hc5, h5⟩ := g 5 (by simp)
  simp only [Nat.cast_one, one_mul] at h1
  push_cast at h3 h5
  have := rec_count hc x ha hb hc5 h1 h3 h5
  omega

/-! ## The three rows -/

theorem check5 : checkW 5 7 119 = true := by
  unfold checkW
  rw [List.all_eq_true]
  intro a ha
  have h := List.mem_range.mp ha
  norm_num at h
  interval_cases a
  exacts [FullDictCheck5A.c0, FullDictCheck5A.c1, FullDictCheck5A.c2, FullDictCheck5A.c3,
    FullDictCheck5A.c4, FullDictCheck5A.c5, FullDictCheck5A.c6, FullDictCheck5A.c7,
    FullDictCheck5B.c8, FullDictCheck5B.c9, FullDictCheck5B.c10, FullDictCheck5B.c11,
    FullDictCheck5B.c12, FullDictCheck5B.c13, FullDictCheck5B.c14, FullDictCheck5B.c15,
    FullDictCheck5C.c16, FullDictCheck5C.c17, FullDictCheck5C.c18, FullDictCheck5C.c19,
    FullDictCheck5C.c20, FullDictCheck5C.c21, FullDictCheck5C.c22, FullDictCheck5C.c23,
    FullDictCheck5D.c24, FullDictCheck5D.c25, FullDictCheck5D.c26, FullDictCheck5D.c27,
    FullDictCheck5D.c28, FullDictCheck5D.c29, FullDictCheck5D.c30, FullDictCheck5D.c31]

/-- Teeth: the bound `118` fails at `w = 5`. -/
theorem not_check5 : checkW 5 7 118 = false := by decide +kernel

/-- **`40` recurring six-bit words force all eight triples to recur in `x`, `3x` or `5x`.** -/
theorem three_dict (x : ℝ) (h : 40 ≤ (recK x 6).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), (recK ((m : ℝ) * x) 3).card = 8 :=
  rec_dict FullDictCheck34.check3 x (by omega)

/-- The same, as eight recurring triples. -/
theorem three_triples (x : ℝ) (h : 40 ≤ (recK x 6).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 8 ≤ (recTriples ((m : ℝ) * x)).card := by
  obtain ⟨m, hm, h8⟩ := three_dict x h
  exact ⟨m, hm, h8 ▸ recK_three_le _⟩

/-- Finite window: `40` distinct six-bit words starting in `[N, E)` force one member to show all
eight triples at starts in `[N, E + 3)`. -/
theorem three_dict_window (x : ℝ) {N E : ℕ} (h : 40 ≤ ((Finset.Ico N E).image (qk x 6)).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ v < 8,
      ∃ n, N ≤ n ∧ n < E + 3 ∧ qk ((m : ℝ) * x) 3 n = v :=
  window_dict FullDictCheck34.check3 x (by omega)

/-- **`56` recurring six-bit words force all sixteen four-bit words to recur in one member.** -/
theorem four_dict (x : ℝ) (h : 56 ≤ (recK x 6).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), (recK ((m : ℝ) * x) 4).card = 16 :=
  rec_dict FullDictCheck34.check4 x (by omega)

theorem four_dict_window (x : ℝ) {N E : ℕ} (h : 56 ≤ ((Finset.Ico N E).image (qk x 6)).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ v < 16,
      ∃ n, N ≤ n ∧ n < E + 2 ∧ qk ((m : ℝ) * x) 4 n = v :=
  window_dict FullDictCheck34.check4 x (by omega)

/-- **`120` recurring seven-bit words force all thirty-two five-bit words to recur in one
member.** -/
theorem five_dict (x : ℝ) (h : 120 ≤ (recK x 7).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), (recK ((m : ℝ) * x) 5).card = 32 :=
  rec_dict check5 x (by omega)

theorem five_dict_window (x : ℝ) {N E : ℕ} (h : 120 ≤ ((Finset.Ico N E).image (qk x 7)).card) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ v < 32,
      ∃ n, N ≤ n ∧ n < E + 2 ∧ qk ((m : ℝ) * x) 5 n = v :=
  window_dict check5 x (by omega)

end NormalNumbers.SqrtTwoRoutes.FullDictWords
