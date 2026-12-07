/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseSibling

/-!
# Transversality over the parameter disk `r ≡ 2 mod 9` (lane G, lap 29, objective B)

The open node `DiskMeanBounded` (`DualSyracuseSibling.lean`) asks that the mean of the sibling unit
second moment `U_n(r)` over the disk `r = 2 + 9s` stay bounded.  By the first-disagreement split
(`U_n = 3 Σ_{a ≠ a'} 2^{-a-a'} C_{n-1}(r^{a'-a})`, the sibling form of `unitMass_succ_succ_eq`), the
disk mean is a sum over *fresh* word pairs of the parameter-collision count

    3^L · P_s( wordVal r w ≡ r^{2e} wordVal r w'  mod 3^L ),   r = 2 + 9s,

and odd gap differences never collide (`r ≡ −1 mod 3`).  For each fixed pair this is a root count
of one integer polynomial `h = wordVal X w − X^{2e} wordVal X w'` on the disk `2 + 9ℤ_3`.

**What is proved here.**
* `int_dvd_sub_of_roots` / `card_disk_roots_le` (**the Hensel count**): if `h'(2) = 3^τ u` with
  `3 ∤ u` and `τ ≤ 1`, any two roots of `h` mod `3^L` on the disk agree mod `3^{L−2−τ}` in `s`, so
  among `s < 3^M` at most `3^{M+2+τ−L}` are roots; and a root exists only if `3^{2+τ} ∣ h(2)`
  (`dvd_eval_two_of_root`).  Hence `3^L P_s ≤ 3^{2+τ}·[3^{2+τ} ∣ h(2)]`.
* `three_dvd_derivative_wordVal`: every word polynomial has derivative divisible by `3`, so
  `h'(2) ≡ −2e·2^{2e−1} mod 3`.
* `card_fresh_collision_le` (**leaf 1 of objective B**): for `3 ∤ e`, at most `3^{M+2−L}` of the
  parameters `s < 3^M` make the pair collide mod `3^L`, and none unless `9 ∣ h(2)`.  So every pair
  with `3 ∤ e` contributes at most `9` to the disk mean, uniformly in the depth.

The probe (`experiments/collatz_mirror/sibling_l2/transv.py`) saw exactly the values `0` and `9`
for `3 ∤ e` (`L = 5..8`), as the theorem predicts.

**What is open.**  The pairs with `3 ∣ e`: then `h'(2) ≡ 0 mod 3` always, and the count is
governed by the valuation of `h'(2)` (and, past `τ = 1`, by higher Taylor coefficients).  See the
open node `DegenerateGapBounded` below (lap 29).
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### The Hensel count on the disk `2 + 9ℤ` -/

/-- **Roots on the disk are clustered.**  If `h'(2) = 3^τ u`, `3 ∤ u`, `τ ≤ 1`, and `h` vanishes
mod `3^L` at `2 + 9s` and at `2 + 9s'`, then `s ≡ s' mod 3^{L−2−τ}`. -/
theorem int_dvd_sub_of_roots (h : ℤ[X]) {τ : ℕ} (hτ : τ ≤ 1) {u : ℤ}
    (hu : h.derivative.eval 2 = 3 ^ τ * u) (hu3 : ¬ (3 : ℤ) ∣ u) {L : ℕ} (hL : 2 + τ ≤ L)
    {s s' : ℤ} (hs : (3 : ℤ) ^ L ∣ h.eval (2 + 9 * s)) (hs' : (3 : ℤ) ^ L ∣ h.eval (2 + 9 * s')) :
    (3 : ℤ) ^ (L - 2 - τ) ∣ s - s' := by
  obtain ⟨k, hk⟩ := h.binomExpansion (2 + 9 * s') (9 * (s - s'))
  have e1 : 2 + 9 * s' + 9 * (s - s') = 2 + 9 * s := by ring
  rw [e1] at hk
  obtain ⟨m, hm⟩ := Polynomial.sub_dvd_eval_sub (2 + 9 * s') 2 h.derivative
  have h9 : (9 : ℤ) = 3 ^ τ * 3 ^ (2 - τ) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num
  set w : ℤ := u + 3 ^ (2 - τ) * (s' * m + k * (s - s')) with hw_def
  have hD' : h.derivative.eval (2 + 9 * s') = 3 ^ τ * u + 9 * s' * m := by
    rw [← hu]; linear_combination hm
  have hdiff : h.eval (2 + 9 * s) - h.eval (2 + 9 * s') = 3 ^ (2 + τ) * ((s - s') * w) := by
    rw [hk, hD', hw_def, pow_add]
    linear_combination (9 * (s - s') * (s' * m + k * (s - s'))) * h9
  have hw3 : ¬ (3 : ℤ) ∣ w := by
    intro hdvd
    apply hu3
    have h3 : (3 : ℤ) ∣ 3 ^ (2 - τ) * (s' * m + k * (s - s')) :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    exact (dvd_add_left h3).1 hdvd
  have hL' : (3 : ℤ) ^ L = 3 ^ (2 + τ) * 3 ^ (L - 2 - τ) := by
    rw [← pow_add]; congr 1; omega
  have hD : (3 : ℤ) ^ (2 + τ) * 3 ^ (L - 2 - τ) ∣ 3 ^ (2 + τ) * ((s - s') * w) := by
    rw [← hL', ← hdiff]; exact dvd_sub hs hs'
  have hD2 : (3 : ℤ) ^ (L - 2 - τ) ∣ (s - s') * w :=
    (mul_dvd_mul_iff_left (by positivity)).1 hD
  have hcop : IsCoprime ((3 : ℤ) ^ (L - 2 - τ)) w :=
    ((Int.prime_three.coprime_iff_not_dvd).2 hw3).pow_left
  exact hcop.dvd_of_dvd_mul_right hD2

/-- A root on the disk forces `3^{2+τ} ∣ h(2)`. -/
theorem dvd_eval_two_of_root (h : ℤ[X]) {τ : ℕ} (hτ : τ ≤ 1) {u : ℤ}
    (hu : h.derivative.eval 2 = 3 ^ τ * u) {L : ℕ} (hL : 2 + τ ≤ L) {s : ℤ}
    (hs : (3 : ℤ) ^ L ∣ h.eval (2 + 9 * s)) : (3 : ℤ) ^ (2 + τ) ∣ h.eval 2 := by
  obtain ⟨k, hk⟩ := h.binomExpansion 2 (9 * s)
  have h9 : (9 : ℤ) = 3 ^ τ * 3 ^ (2 - τ) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num
  have e : h.eval 2 = h.eval (2 + 9 * s) - 3 ^ (2 + τ) * (u * s + 3 ^ (2 - τ) * k * s ^ 2) := by
    rw [hk, hu, pow_add]
    linear_combination (-9 * k * s ^ 2) * h9
  rw [e]
  refine dvd_sub (dvd_trans (pow_dvd_pow 3 hL) hs) (dvd_mul_right _ _)

/-- Elements of `range (3^M)` in one class mod `3^j`: at most `3^{M−j}`. -/
theorem card_le_of_modEq_pow {S : Finset ℕ} {M j : ℕ} (hS : S ⊆ range (3 ^ M))
    (h : ∀ s ∈ S, ∀ s' ∈ S, s % 3 ^ j = s' % 3 ^ j) : S.card ≤ 3 ^ (M - j) := by
  have hmap : ∀ s ∈ S, s / 3 ^ j ∈ range (3 ^ (M - j)) := by
    intro s hs
    have hlt : s < 3 ^ M := mem_range.1 (hS hs)
    rw [mem_range]
    rcases le_or_gt j M with hj | hj
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hj]
      exact hlt
    · have : s < 3 ^ j := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hj.le)
      rw [Nat.div_eq_of_lt this, Nat.sub_eq_zero_of_le hj.le]
      norm_num
  have hinj : Set.InjOn (fun s => s / 3 ^ j) (S : Set ℕ) := by
    intro s hs s' hs' hss
    simp only at hss
    rw [← Nat.mod_add_div s (3 ^ j), ← Nat.mod_add_div s' (3 ^ j), h s hs s' hs', hss]
  calc S.card ≤ (range (3 ^ (M - j))).card := card_le_card_of_injOn _ hmap hinj
    _ = 3 ^ (M - j) := card_range _

/-- **The Hensel count on the disk `2 + 9ℤ`.**  If `h'(2) = 3^τ u` with `3 ∤ u` and `τ ≤ 1`, then
among the parameters `s < 3^M` at most `3^{M+2+τ−L}` make `h(2 + 9s) ≡ 0 mod 3^L`, and none
unless `3^{2+τ} ∣ h(2)`.  Equivalently `3^L·P_s(root) ≤ 3^{2+τ}·[3^{2+τ} ∣ h(2)]`. -/
@[blueprint (title := "Hensel count on the parameter disk r = 2 + 9s: roots of an integer polynomial with h'(2) of valuation at most 1 are clustered")]
theorem card_disk_roots_le (h : ℤ[X]) {τ : ℕ} (hτ : τ ≤ 1) {u : ℤ}
    (hu : h.derivative.eval 2 = 3 ^ τ * u) (hu3 : ¬ (3 : ℤ) ∣ u) {L : ℕ} (hL : 2 + τ ≤ L)
    (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ h.eval (2 + 9 * (s : ℤ)))).card ≤
      if (3 : ℤ) ^ (2 + τ) ∣ h.eval 2 then 3 ^ (M + 2 + τ - L) else 0 := by
  split_ifs with h2
  · have := card_le_of_modEq_pow (S := (range (3 ^ M)).filter
        (fun s : ℕ => (3 : ℤ) ^ L ∣ h.eval (2 + 9 * (s : ℤ)))) (M := M) (j := L - 2 - τ)
        (filter_subset _ _) (by
          intro s hs s' hs'
          have hd := int_dvd_sub_of_roots h hτ hu hu3 hL (mem_filter.1 hs).2 (mem_filter.1 hs').2
          have : s' ≡ s [MOD 3 ^ (L - 2 - τ)] := by
            rw [Nat.modEq_iff_dvd]; push_cast; exact hd
          exact this.symm)
    calc _ ≤ 3 ^ (M - (L - 2 - τ)) := this
      _ ≤ 3 ^ (M + 2 + τ - L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro s _ hs
    exact h2 (dvd_eval_two_of_root h hτ hu hL hs)

/-! ### Word polynomials -/

theorem eval_wordVal (r : ℤ) : ∀ w : List ℕ, (wordVal (X : ℤ[X]) w).eval r = wordVal r w
  | [] => by simp [wordVal]
  | a :: w => by simp [wordVal, eval_wordVal r w]

theorem three_dvd_derivative_wordVal :
    ∀ w : List ℕ, ∃ q : ℤ[X], derivative (wordVal (X : ℤ[X]) w) = 3 * q
  | [] => ⟨0, by simp [wordVal]⟩
  | a :: w => ⟨derivative (X ^ (a + 1) * wordVal (X : ℤ[X]) w), by
      simp only [wordVal, derivative_add, derivative_one, zero_add, mul_assoc]
      rw [derivative_mul]
      simp⟩

theorem wordVal_int_eq (r : ℤ) : ∀ w : List ℕ, ∃ m : ℤ, wordVal r w = 1 + 3 * m
  | [] => ⟨0, by simp [wordVal]⟩
  | a :: w => ⟨r ^ (a + 1) * wordVal r w, by simp only [wordVal]; ring⟩

/-- The collision polynomial of a fresh pair with gap difference `2e`. -/
noncomputable def pairPoly (e : ℕ) (w w' : List ℕ) : ℤ[X] :=
  wordVal (X : ℤ[X]) w - X ^ (2 * e) * wordVal (X : ℤ[X]) w'

theorem eval_pairPoly (e : ℕ) (w w' : List ℕ) (r : ℤ) :
    (pairPoly e w w').eval r = wordVal r w - r ^ (2 * e) * wordVal r w' := by
  simp [pairPoly, eval_wordVal]

/-- For `3 ∤ e` the collision polynomial has a unit derivative at `2`:
`h'(2) ≡ −2e·2^{2e−1} mod 3`. -/
theorem not_three_dvd_derivative_pairPoly {e : ℕ} (he : ¬ 3 ∣ e) (w w' : List ℕ) :
    ¬ (3 : ℤ) ∣ (pairPoly e w w').derivative.eval 2 := by
  obtain ⟨q, hq⟩ := three_dvd_derivative_wordVal w
  obtain ⟨q', hq'⟩ := three_dvd_derivative_wordVal w'
  obtain ⟨m, hm⟩ := wordVal_int_eq 2 w'
  have he1 : 1 ≤ 2 * e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exact absurd (h0 ▸ dvd_zero 3) he
    · omega
  have hX : derivative ((X : ℤ[X]) ^ (2 * e)) = C ((2 * e : ℕ) : ℤ) * X ^ (2 * e - 1) :=
    derivative_X_pow _
  have hval : (pairPoly e w w').derivative.eval 2 =
      3 * q.eval 2 - ((2 * e : ℤ) * 2 ^ (2 * e - 1) * (1 + 3 * m) + 2 ^ (2 * e) * (3 * q'.eval 2))
      := by
    simp only [pairPoly, derivative_sub, derivative_mul, hq, hq', hX, eval_sub, eval_add,
      eval_mul, eval_C, eval_pow, eval_X, eval_wordVal, hm]
    push_cast
    simp
  rw [hval]
  intro hdvd
  have h1 : (3 : ℤ) ∣ (2 * e : ℤ) * 2 ^ (2 * e - 1) * (1 + 3 * m) := by
    have : (2 * e : ℤ) * 2 ^ (2 * e - 1) * (1 + 3 * m) =
        3 * q.eval 2 - 3 * (2 ^ (2 * e) * q'.eval 2) -
          (3 * q.eval 2 - ((2 * e : ℤ) * 2 ^ (2 * e - 1) * (1 + 3 * m) +
            2 ^ (2 * e) * (3 * q'.eval 2))) := by ring
    rw [this]
    exact dvd_sub (dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)) hdvd
  rcases (Int.prime_three.dvd_or_dvd h1) with h2 | h2
  · rcases (Int.prime_three.dvd_or_dvd h2) with h3 | h3
    · apply he; omega
    · have := Int.prime_three.dvd_of_dvd_pow h3
      omega
  · omega

/-- **Leaf 1 of objective B: fresh pairs with `3 ∤ e` are transversal over the disk.**  For a
fresh pair of words with gap difference `2e`, `3 ∤ e`, at most `3^{M+2−L}` of the parameters
`s < 3^M` make `wordVal r w ≡ r^{2e} wordVal r w' mod 3^L` (`r = 2 + 9s`), and none unless
`9 ∣ wordVal 2 w − 4^e wordVal 2 w'`.  So the pair contributes at most `9` to the disk mean of the
collision count `3^L P_s`, uniformly in `L`. -/
@[blueprint (title := "Objective B leaf 1: fresh word pairs with gap difference 2e, 3 not dividing e, collide for at most a 3^(2-L) share of the disk r = 2 + 9s")]
theorem card_fresh_collision_le {e : ℕ} (he : ¬ 3 ∣ e) (w w' : List ℕ) {L : ℕ} (hL : 2 ≤ L)
    (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣
        wordVal (2 + 9 * (s : ℤ)) w - (2 + 9 * (s : ℤ)) ^ (2 * e) * wordVal (2 + 9 * (s : ℤ)) w'
        )).card ≤
      if (9 : ℤ) ∣ wordVal 2 w - 2 ^ (2 * e) * wordVal 2 w' then 3 ^ (M + 2 - L) else 0 := by
  have key := card_disk_roots_le (pairPoly e w w') (τ := 0) (by norm_num)
    (u := (pairPoly e w w').derivative.eval 2) (by simp)
    (not_three_dvd_derivative_pairPoly he w w') (L := L) (by omega) M
  simp only [eval_pairPoly, add_zero] at key
  convert key using 2
  norm_num

end NormalNumbers.CollatzMirror.Sibling
