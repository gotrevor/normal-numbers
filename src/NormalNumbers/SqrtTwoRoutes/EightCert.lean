/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EightChecker
import NormalNumbers.SqrtTwoRoutes.PowThreeCert
import Mathlib.Tactic

/-!
# Soundness of the single-graph all-eight cover checker

This file proves the soundness half of the checker in `EightChecker.lean`.

* `cellOK_of_chunks` passes from the per-chunk checks `chunkOK` to `cellOK` at every cell.
* `removed_spec` reads off the witness of a removed cell: an odd multiplier `m ≤ cap` with
  `coverOK`.
* `cover_sound`: a sequence of cells following the doubling graph `v → (2v + e) mod Q` either
  visits removed cells arbitrarily late, or is eventually periodic.

The proof of `cover_sound` reads ranks along the walk.  Once the walk stays among kept cells, each
step does not increase the rank, so the rank is eventually constant.  A kept cell has at most one
kept successor of its own rank, so the walk is then eventually deterministic, and
`PowThreeCert.eventually_periodic_of_det` gives periodicity.

`getC` and `coverOK` are treated as opaque functions throughout.
-/

namespace NormalNumbers.SqrtTwoRoutes.EightCert

open NormalNumbers.SqrtTwoRoutes.EightChecker

/-- From the chunk checks to every cell. -/
theorem cellOK_of_chunks {Q w G cap : ℕ} {Wd : List ℕ} {wW : ℕ} {Rd : List ℕ} {wR nc : ℕ}
    (hQ : Q = 1024 * nc) (h : ∀ c < nc, chunkOK Q w G cap Wd wW Rd wR c = true) :
    ∀ i < Q, cellOK Q w G cap Wd wW Rd wR i = true := by
  intro i hi
  have hc := h (i / 1024) (by subst hQ; omega)
  simp only [chunkOK, List.all_eq_true, List.mem_range] at hc
  have := hc (i % 1024) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at this

/-- A removed cell's witness. -/
theorem removed_spec {Q w G cap : ℕ} {Wd : List ℕ} {wW : ℕ} {Rd : List ℕ} {wR i : ℕ}
    (h : cellOK Q w G cap Wd wW Rd wR i = true) (hne : getC Wd wW i ≠ 0) :
    getC Wd wW i % 2 = 1 ∧ getC Wd wW i ≤ cap ∧ coverOK Q w G (getC Wd wW i) i = true := by
  unfold cellOK at h
  rw [if_neg (by simpa only [beq_iff_eq] using hne)] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- The checks at a kept cell. -/
theorem kept_spec {Q w G cap : ℕ} {Wd : List ℕ} {wW : ℕ} {Rd : List ℕ} {wR i : ℕ}
    (h : cellOK Q w G cap Wd wW Rd wR i = true) (hk : getC Wd wW i = 0) :
    succOK Wd wW Rd wR (getC Rd wR i) (2 * i % Q) = true ∧
    succOK Wd wW Rd wR (getC Rd wR i) ((2 * i + 1) % Q) = true ∧
    (sameK Wd wW Rd wR (getC Rd wR i) (2 * i % Q) &&
      sameK Wd wW Rd wR (getC Rd wR i) ((2 * i + 1) % Q)) = false := by
  unfold cellOK at h
  rw [if_pos (by simpa only [beq_iff_eq] using hk)] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **Soundness**: a doubling cell sequence either visits removed cells arbitrarily late or is
eventually periodic. -/
theorem cover_sound {Q w G cap : ℕ} {Wd : List ℕ} {wW : ℕ} {Rd : List ℕ} {wR : ℕ}
    (hall : ∀ i < Q, cellOK Q w G cap Wd wW Rd wR i = true)
    (c : ℕ → ℕ) (hlt : ∀ n, c n < Q)
    (hstep : ∀ n, c (n + 1) = 2 * c n % Q ∨ c (n + 1) = (2 * c n + 1) % Q) :
    (∀ N, ∃ n ≥ N, getC Wd wW (c n) ≠ 0) ∨ (∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n) := by
  classical
  by_cases hL : ∀ N, ∃ n ≥ N, getC Wd wW (c n) ≠ 0
  · exact Or.inl hL
  right
  push Not at hL
  obtain ⟨N, hN⟩ := hL
  -- a kept successor along the walk respects the rank
  have hsucc : ∀ r u, succOK Wd wW Rd wR r u = true → getC Wd wW u = 0 → getC Rd wR u ≤ r := by
    intro r u h hu
    simp only [succOK, Bool.or_eq_true, bne_iff_ne, ne_eq, hu, not_true_eq_false,
      decide_eq_true_eq, false_or] at h
    exact h
  let ρ : ℕ → ℕ := fun n => getC Rd wR (c n)
  have hρ : ∀ n ≥ N, ρ (n + 1) ≤ ρ n := by
    intro n hn
    obtain ⟨h0, h1, -⟩ := kept_spec (hall (c n) (hlt n)) (hN n hn)
    have hk1 := hN (n + 1) (by omega)
    show getC Rd wR (c (n + 1)) ≤ getC Rd wR (c n)
    rcases hstep n with hs | hs
    · rw [hs] at hk1 ⊢; exact hsucc _ _ h0 hk1
    · rw [hs] at hk1 ⊢; exact hsucc _ _ h1 hk1
  -- hence eventually constant, at its minimum value
  have hex : ∃ r, ∃ n, N ≤ n ∧ ρ n = r := ⟨_, N, le_refl _, rfl⟩
  obtain ⟨n₀, hn₀, hρn₀⟩ := Nat.find_spec hex
  have hmin : ∀ n ≥ N, Nat.find hex ≤ ρ n := fun n hn => Nat.find_min' hex ⟨n, hn, rfl⟩
  have hanti : ∀ d, ρ (n₀ + d) ≤ ρ n₀ := by
    intro d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (hρ (n₀ + d) (by omega)) ih
  have hconst : ∀ n ≥ n₀, ρ n = Nat.find hex := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have := hanti d
    have := hmin (n₀ + d) (by omega)
    omega
  -- past `n₀`, two visits to the same cell have the same successor
  have hcross : ∀ a ≥ n₀, ∀ b ≥ n₀, c a = c b → c (a + 1) = 2 * c a % Q →
      c (b + 1) = (2 * c b + 1) % Q → False := by
    intro a ha b hb hc ha1 hb1
    obtain ⟨-, -, hne⟩ := kept_spec (hall (c a) (hlt a)) (hN a (by omega))
    have hs0 : sameK Wd wW Rd wR (getC Rd wR (c a)) (2 * c a % Q) = true := by
      simp only [sameK, Bool.and_eq_true, beq_iff_eq]
      rw [← ha1]
      exact ⟨hN (a + 1) (by omega), (hconst (a + 1) (by omega)).trans (hconst a ha).symm⟩
    have hs1 : sameK Wd wW Rd wR (getC Rd wR (c a)) ((2 * c a + 1) % Q) = true := by
      simp only [sameK, Bool.and_eq_true, beq_iff_eq]
      rw [hc, ← hb1]
      exact ⟨hN (b + 1) (by omega), (hconst (b + 1) (by omega)).trans (hconst b hb).symm⟩
    rw [hs0, hs1] at hne
    exact Bool.noConfusion hne
  have hdet : ∀ n ≥ n₀, ∀ n' ≥ n₀, c n = c n' → c (n + 1) = c (n' + 1) := by
    intro n hn n' hn' hc
    by_contra hne
    rcases hstep n with h1 | h1 <;> rcases hstep n' with h2 | h2
    · exact hne (by rw [h1, h2, hc])
    · exact hcross n hn n' hn' hc h1 h2
    · exact hcross n' hn' n hn hc.symm h2 h1
    · exact hne (by rw [h1, h2, hc])
  exact PowThreeCert.eventually_periodic_of_det (fun n _ => hlt n) hdet

end NormalNumbers.SqrtTwoRoutes.EightCert
