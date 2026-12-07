/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.UniversalEscapeWord

/-!
# Two occurrences of the universal word bracket all eight triples

* **`two_hit_W`** (exact, one stream): if `W = 00010111` occurs in `x` at `p` and
  at `q > p`, every triple has a start in `[p, q)`.  `W` is unbordered (`unbordered`), so
  `q ≥ p + 8`; the six inner triples start in `[p, p + 6)`; `100` is the last `1` before the
  `000` at `q` (start `≤ q - 1`, `last_before_lt`); `110` ends the `111` run before the `0` at `q`
  (start `≤ q - 2`, `end_before_le`).  `two_hit_W'`: the same for `W' = 11101000`.
* `mixed_hit`: an occurrence of `W` and one of `W'` together contain all eight triples.
* Corollaries for a uniform gap: `Window x w N G` says every window `[n, n + G)`, `n ≥ N`, holds
  an occurrence; **`window_W`** / `window_W'` give every triple in every window of length `2G`,
  and `window_keys` gives every one of the 512 keys a hit in `x` itself there.
* `universal_member`: `W` recurring in any one of `x, 3x, 5x` already gives `FullRecurrent x`.  The exact lemma
  needs no uniform gap: consecutive returns `p < q` of `W` bracket all triples whatever `q - p`.

**Weight.**  An explicit transfer: any windowed statement about `W` in a stream (for `√2` none
is known) becomes a windowed trio statement with window `2G + 8`.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.UniversalWindow

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents UniversalEscapeWord

/-- From `N` on every window of length `G` contains `w`. -/
def Window (x : ℝ) (w : List ℕ) (N G : ℕ) : Prop :=
  ∀ n, N ≤ n → ∃ m, n ≤ m ∧ m < n + G ∧ OccursAt 2 x w m

section Bounded

variable (d : ℕ → ℕ)

/-- `last_before` with the position bound `r < q`. -/
theorem last_before_lt {b c : ℕ} (hbc : b ≠ c) (hd : ∀ n, d n = b ∨ d n = c) :
    ∀ k p q, q = p + k → p < q → d p = b → d q = c → d (q + 1) = c → d (q + 2) = c →
      ∃ r, p ≤ r ∧ r < q ∧ d r = b ∧ d (r + 1) = c ∧ d (r + 2) = c := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p q hq hpq hp h0 h1 h2
    rcases hd (p + 1) with h | h
    · have hlt : p + 1 < q := by
        by_contra hc
        have e : q = p + 1 := by omega
        rw [e, h] at h0
        exact hbc h0
      obtain ⟨r, hr, hrq, h'⟩ := ih (k - 1) (by omega) (p + 1) q (by omega) hlt h h0 h1 h2
      exact ⟨r, by omega, hrq, h'⟩
    · rcases hd (p + 2) with h' | h'
      · have hlt : p + 2 < q := by
          by_contra hc
          rcases (show q = p + 2 ∨ q = p + 1 by omega) with e | e
          · rw [e, h'] at h0; exact hbc h0
          · rw [e] at h1; rw [h1] at h'; exact hbc h'.symm
        obtain ⟨r, hr, hrq, h''⟩ := ih (k - 2) (by omega) (p + 2) q (by omega) hlt h' h0 h1 h2
        exact ⟨r, by omega, hrq, h''⟩
      · exact ⟨p, le_rfl, hpq, hp, h, h'⟩

/-- `end_before` with the position bound `r + 2 ≤ z`. -/
theorem end_before_le {b c : ℕ} (hd : ∀ n, d n = b ∨ d n = c) :
    ∀ k p z, z = p + 2 + k → d p = b → d (p + 1) = b → d z = c →
      ∃ r, p ≤ r ∧ r + 2 ≤ z ∧ d r = b ∧ d (r + 1) = b ∧ d (r + 2) = c := by
  intro k
  induction k with
  | zero => intro p z hz hp hp1 hz'; subst hz; exact ⟨p, le_rfl, by omega, hp, hp1, hz'⟩
  | succ k ih =>
    intro p z hz hp hp1 hz'
    rcases hd (p + 2) with h | h
    · obtain ⟨r, hr, hrz, h'⟩ := ih (p + 1) z (by omega) hp1 h hz'
      exact ⟨r, by omega, hrz, h'⟩
    · exact ⟨p, le_rfl, by omega, hp, hp1, h⟩

end Bounded

/-- No proper self-overlap of an 8-bit word with this property. -/
theorem unbordered {x : ℝ} {w : List ℕ} {p q : ℕ} (hw : w.length = 8)
    (hb : ∀ s < 8, 1 ≤ s → ∃ j < 8, j + s < 8 ∧ w.getD (j + s) 0 ≠ w.getD j 0)
    (hp : OccursAt 2 x w p) (hq : OccursAt 2 x w q) (hpq : p < q) : p + 8 ≤ q := by
  by_contra hc
  obtain ⟨j, hj, hjs, hne⟩ := hb (q - p) (by omega) (by omega)
  have h1 := hq j (by omega)
  have h2 := hp (j + (q - p)) (by omega)
  rw [show p + (j + (q - p)) = q + j by omega] at h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hne
  exact hne (h2.symm.trans h1)

theorem W_unb : ∀ s < 8, 1 ≤ s → ∃ j < 8, j + s < 8 ∧ W.getD (j + s) 0 ≠ W.getD j 0 := by
  decide

theorem W'_unb : ∀ s < 8, 1 ≤ s → ∃ j < 8, j + s < 8 ∧ W'.getD (j + s) 0 ≠ W'.getD j 0 := by
  decide

/-- **Two occurrences of `W` at `p < q` bracket all eight triples in `[p, q)`.** -/
theorem two_hit_W {x : ℝ} {p q : ℕ} (hp : OccursAt 2 x W p) (hq : OccursAt 2 x W q)
    (hpq : p < q) : ∀ t < 8, ∃ r, p ≤ r ∧ r < q ∧ OccursAt 2 x (word3 t) r := by
  have h8 := unbordered (by rfl) W_unb hp hq hpq
  have g : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (p + j) = W[j] := hp
  have g2 : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (q + j) = W[j] := hq
  have d0 : digitOf 2 (Int.fract x) p = 0 := by simpa [W] using g 0 (by decide)
  have d1 : digitOf 2 (Int.fract x) (p + 1) = 0 := by simpa [W] using g 1 (by decide)
  have d2 : digitOf 2 (Int.fract x) (p + 2) = 0 := by simpa [W] using g 2 (by decide)
  have d3 : digitOf 2 (Int.fract x) (p + 3) = 1 := by simpa [W] using g 3 (by decide)
  have d4 : digitOf 2 (Int.fract x) (p + 4) = 0 := by simpa [W] using g 4 (by decide)
  have d5 : digitOf 2 (Int.fract x) (p + 5) = 1 := by simpa [W] using g 5 (by decide)
  have d6 : digitOf 2 (Int.fract x) (p + 6) = 1 := by simpa [W] using g 6 (by decide)
  have d7 : digitOf 2 (Int.fract x) (p + 7) = 1 := by simpa [W] using g 7 (by decide)
  have e0 : digitOf 2 (Int.fract x) q = 0 := by simpa [W] using g2 0 (by decide)
  have e1 : digitOf 2 (Int.fract x) (q + 1) = 0 := by simpa [W] using g2 1 (by decide)
  have e2 : digitOf 2 (Int.fract x) (q + 2) = 0 := by simpa [W] using g2 2 (by decide)
  intro t ht
  interval_cases t
  · exact ⟨p, le_rfl, by omega, occ3 d0 d1 d2⟩
  · exact ⟨p + 1, by omega, by omega,
      occ3 d1 (by simpa [add_assoc] using d2) (by simpa [add_assoc] using d3)⟩
  · exact ⟨p + 2, by omega, by omega,
      occ3 d2 (by simpa [add_assoc] using d3) (by simpa [add_assoc] using d4)⟩
  · exact ⟨p + 4, by omega, by omega,
      occ3 d4 (by simpa [add_assoc] using d5) (by simpa [add_assoc] using d6)⟩
  · obtain ⟨r, hr, hrq, h0, h1, h2⟩ := last_before_lt (fun n => digitOf 2 (Int.fract x) n)
      (b := 1) (c := 0) (by norm_num) (fun n => (digit01 x n).symm) (q - (p + 3)) (p + 3) q
      (by omega) (by omega) d3 e0 e1 e2
    exact ⟨r, by omega, hrq, occ3 h0 h1 h2⟩
  · exact ⟨p + 3, by omega, by omega,
      occ3 d3 (by simpa [add_assoc] using d4) (by simpa [add_assoc] using d5)⟩
  · obtain ⟨r, hr, hrz, h0, h1, h2⟩ := end_before_le (fun n => digitOf 2 (Int.fract x) n)
      (b := 1) (c := 0) (fun n => (digit01 x n).symm) (q - (p + 7)) (p + 5) q
      (by omega) d5 (by simpa [add_assoc] using d6) e0
    exact ⟨r, by omega, by omega, occ3 h0 h1 h2⟩
  · exact ⟨p + 5, by omega, by omega,
      occ3 d5 (by simpa [add_assoc] using d6) (by simpa [add_assoc] using d7)⟩

/-- **The same for `W' = 11101000`.** -/
theorem two_hit_W' {x : ℝ} {p q : ℕ} (hp : OccursAt 2 x W' p) (hq : OccursAt 2 x W' q)
    (hpq : p < q) : ∀ t < 8, ∃ r, p ≤ r ∧ r < q ∧ OccursAt 2 x (word3 t) r := by
  have h8 := unbordered (by rfl) W'_unb hp hq hpq
  have g : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (p + j) = W'[j] := hp
  have g2 : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (q + j) = W'[j] := hq
  have d0 : digitOf 2 (Int.fract x) p = 1 := by simpa [W'] using g 0 (by decide)
  have d1 : digitOf 2 (Int.fract x) (p + 1) = 1 := by simpa [W'] using g 1 (by decide)
  have d2 : digitOf 2 (Int.fract x) (p + 2) = 1 := by simpa [W'] using g 2 (by decide)
  have d3 : digitOf 2 (Int.fract x) (p + 3) = 0 := by simpa [W'] using g 3 (by decide)
  have d4 : digitOf 2 (Int.fract x) (p + 4) = 1 := by simpa [W'] using g 4 (by decide)
  have d5 : digitOf 2 (Int.fract x) (p + 5) = 0 := by simpa [W'] using g 5 (by decide)
  have d6 : digitOf 2 (Int.fract x) (p + 6) = 0 := by simpa [W'] using g 6 (by decide)
  have d7 : digitOf 2 (Int.fract x) (p + 7) = 0 := by simpa [W'] using g 7 (by decide)
  have e0 : digitOf 2 (Int.fract x) q = 1 := by simpa [W'] using g2 0 (by decide)
  have e1 : digitOf 2 (Int.fract x) (q + 1) = 1 := by simpa [W'] using g2 1 (by decide)
  have e2 : digitOf 2 (Int.fract x) (q + 2) = 1 := by simpa [W'] using g2 2 (by decide)
  intro t ht
  interval_cases t
  · exact ⟨p + 5, by omega, by omega,
      occ3 d5 (by simpa [add_assoc] using d6) (by simpa [add_assoc] using d7)⟩
  · obtain ⟨r, hr, hrz, h0, h1, h2⟩ := end_before_le (fun n => digitOf 2 (Int.fract x) n)
      (b := 0) (c := 1) (digit01 x) (q - (p + 8)) (p + 6) q
      (by omega) d6 (by simpa [add_assoc] using d7) e0
    exact ⟨r, by omega, by omega, occ3 h0 h1 h2⟩
  · exact ⟨p + 3, by omega, by omega,
      occ3 d3 (by simpa [add_assoc] using d4) (by simpa [add_assoc] using d5)⟩
  · obtain ⟨r, hr, hrq, h0, h1, h2⟩ := last_before_lt (fun n => digitOf 2 (Int.fract x) n)
      (b := 0) (c := 1) (by norm_num) (digit01 x) (q - (p + 3)) (p + 3) q
      (by omega) (by omega) d3 e0 e1 e2
    exact ⟨r, by omega, hrq, occ3 h0 h1 h2⟩
  · exact ⟨p + 4, by omega, by omega,
      occ3 d4 (by simpa [add_assoc] using d5) (by simpa [add_assoc] using d6)⟩
  · exact ⟨p + 2, by omega, by omega,
      occ3 d2 (by simpa [add_assoc] using d3) (by simpa [add_assoc] using d4)⟩
  · exact ⟨p + 1, by omega, by omega,
      occ3 d1 (by simpa [add_assoc] using d2) (by simpa [add_assoc] using d3)⟩
  · exact ⟨p, le_rfl, by omega, occ3 d0 d1 d2⟩

/-- **An occurrence of `W` and one of `W'` contain all eight triples.** -/
theorem mixed_hit {x : ℝ} {p q : ℕ} (hp : OccursAt 2 x W p) (hq : OccursAt 2 x W' q) :
    ∀ t < 8, ∃ r, ((p ≤ r ∧ r < p + 6) ∨ (q ≤ r ∧ r < q + 6)) ∧ OccursAt 2 x (word3 t) r := by
  have g : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (p + j) = W[j] := hp
  have g' : ∀ j (hj : j < 8), digitOf 2 (Int.fract x) (q + j) = W'[j] := hq
  have d0 : digitOf 2 (Int.fract x) p = 0 := by simpa [W] using g 0 (by decide)
  have d1 : digitOf 2 (Int.fract x) (p + 1) = 0 := by simpa [W] using g 1 (by decide)
  have d2 : digitOf 2 (Int.fract x) (p + 2) = 0 := by simpa [W] using g 2 (by decide)
  have d3 : digitOf 2 (Int.fract x) (p + 3) = 1 := by simpa [W] using g 3 (by decide)
  have d4 : digitOf 2 (Int.fract x) (p + 4) = 0 := by simpa [W] using g 4 (by decide)
  have d5 : digitOf 2 (Int.fract x) (p + 5) = 1 := by simpa [W] using g 5 (by decide)
  have d6 : digitOf 2 (Int.fract x) (p + 6) = 1 := by simpa [W] using g 6 (by decide)
  have d7 : digitOf 2 (Int.fract x) (p + 7) = 1 := by simpa [W] using g 7 (by decide)
  have e0 : digitOf 2 (Int.fract x) q = 1 := by simpa [W'] using g' 0 (by decide)
  have e1 : digitOf 2 (Int.fract x) (q + 1) = 1 := by simpa [W'] using g' 1 (by decide)
  have e2 : digitOf 2 (Int.fract x) (q + 2) = 1 := by simpa [W'] using g' 2 (by decide)
  have e3 : digitOf 2 (Int.fract x) (q + 3) = 0 := by simpa [W'] using g' 3 (by decide)
  have e4 : digitOf 2 (Int.fract x) (q + 4) = 1 := by simpa [W'] using g' 4 (by decide)
  have e5 : digitOf 2 (Int.fract x) (q + 5) = 0 := by simpa [W'] using g' 5 (by decide)
  have e6 : digitOf 2 (Int.fract x) (q + 6) = 0 := by simpa [W'] using g' 6 (by decide)
  intro t ht
  interval_cases t
  · exact ⟨p, Or.inl ⟨le_rfl, by omega⟩, occ3 d0 d1 d2⟩
  · exact ⟨p + 1, Or.inl ⟨by omega, by omega⟩,
      occ3 d1 (by simpa [add_assoc] using d2) (by simpa [add_assoc] using d3)⟩
  · exact ⟨p + 2, Or.inl ⟨by omega, by omega⟩,
      occ3 d2 (by simpa [add_assoc] using d3) (by simpa [add_assoc] using d4)⟩
  · exact ⟨p + 4, Or.inl ⟨by omega, by omega⟩,
      occ3 d4 (by simpa [add_assoc] using d5) (by simpa [add_assoc] using d6)⟩
  · exact ⟨q + 4, Or.inr ⟨by omega, by omega⟩,
      occ3 e4 (by simpa [add_assoc] using e5) (by simpa [add_assoc] using e6)⟩
  · exact ⟨p + 3, Or.inl ⟨by omega, by omega⟩,
      occ3 d3 (by simpa [add_assoc] using d4) (by simpa [add_assoc] using d5)⟩
  · exact ⟨q + 1, Or.inr ⟨by omega, by omega⟩,
      occ3 e1 (by simpa [add_assoc] using e2) (by simpa [add_assoc] using e3)⟩
  · exact ⟨p + 5, Or.inl ⟨by omega, by omega⟩,
      occ3 d5 (by simpa [add_assoc] using d6) (by simpa [add_assoc] using d7)⟩

/-- **`W` in every `G`-window gives every triple in every `2G`-window.** -/
theorem window_W {x : ℝ} {N G : ℕ} (h : Window x W N G) :
    ∀ t < 8, Window x (word3 t) N (2 * G) := by
  intro t ht n hn
  obtain ⟨q, hq1, hq2, hW⟩ := h n hn
  obtain ⟨q2, hq3, hq4, hW2⟩ := h (q + 1) (by omega)
  obtain ⟨r, hr1, hr2, ho⟩ := two_hit_W hW hW2 (by omega) t ht
  exact ⟨r, by omega, by omega, ho⟩

/-- **The same for `W'`.** -/
theorem window_W' {x : ℝ} {N G : ℕ} (h : Window x W' N G) :
    ∀ t < 8, Window x (word3 t) N (2 * G) := by
  intro t ht n hn
  obtain ⟨q, hq1, hq2, hW⟩ := h n hn
  obtain ⟨q2, hq3, hq4, hW2⟩ := h (q + 1) (by omega)
  obtain ⟨r, hr1, hr2, ho⟩ := two_hit_W' hW hW2 (by omega) t ht
  exact ⟨r, by omega, by omega, ho⟩

/-- **Every key hits in every `2G`-window**, already in `x` itself. -/
theorem window_keys {x : ℝ} {N G : ℕ} (h : Window x W N G ∨ Window x W' N G) :
    ∀ w, Key w → ∀ n, N ≤ n → ∃ m, n ≤ m ∧ m < n + 2 * G ∧ Hit w x m := by
  intro w hw n hn
  have hT : ∀ t < 8, Window x (word3 t) N (2 * G) := by
    rcases h with h | h
    exacts [window_W h, window_W' h]
  obtain ⟨m, h1, h2, ho⟩ := hT w.1 hw.1 n hn
  exact ⟨m, h1, h2, Or.inl ho⟩

/-- **`W` recurring in ANY one member of `x, 3x, 5x` forces the full trio.** -/
theorem universal_member {x : ℝ}
    (h : (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 x W n) ∨ (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 (3 * x) W n) ∨
      (∀ N, ∃ n, N ≤ n ∧ OccursAt 2 (5 * x) W n)) : FullRecurrent x := by
  rw [full_iff_member]
  rcases h with h | h | h
  exacts [Or.inl (triples_of_W h), Or.inr (Or.inl (triples_of_W h)),
    Or.inr (Or.inr (triples_of_W h))]

end NormalNumbers.SqrtTwoRoutes.UniversalWindow
