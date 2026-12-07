/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The numerical budget of the off-resonance sieve 🧮

The target: the asymptotic bookkeeping for the final assembly, separate from
the smoothing and the arithmetic reindexing.  Dyadic parameters throughout, from `L`:

`ℓ = Nat.log 2 L`, `a = 6ℓ`, `z = 4^a`, `t = 6(ℓ + 4) + 1` (odd).

* `tOf_odd`; `aOf_le_eventually` (`a ≤ L` for `L ≥ 64`).
* `card_primeFactors_le`: `Q < 2^(4L+8)` has at most `4L + 8` distinct prime factors.
* `succ_le_pow`: `r ≤ 4L + 8` gives `r + 1 ≤ 2^(ℓ+4)`.
* `prod_le_budget`: a product of at most `t` moduli, each `≤ z`, is `≤ z^t ≤ 2^(200 ℓ²)` (`ℓ ≥ 3`).
* `card_small_le`: `#{T ⊆ P : #T ≤ t} ≤ (t+1)(r+1)^t ≤ 2^(200 ℓ²)` for `#P + 1 ≤ 2^(ℓ+4)`, `ℓ ≥ 1`.
* **`budget_pos`**: for every `c > 0` there is `L0` such that for all `L ≥ L0`, every scale
  `N > 0` (e.g. `2^L`), and all `A0 ε loss : ℝ`, `r rb nS : ℕ` with `N c ≤ A0`, `0 ≤ ε ≤
  N 2^(-400 ℓ²)`, `nS ≤ 2^(200 ℓ²)`, `r, rb ≤ 4L + 8`, `loss ≤ N rb / 2^a`:
  `0 < A0 (1/(r+1) - 2^-(t+1) (r+2)(r+3)/6) - ε nS - loss`.
  The first two terms are exactly the left side of main's `SieveBridge.sieve_bridge` (with
  `P.card = r`, `nS = #{T ⊆ P : #T ≤ t}`, `t = tOf L`); `loss` is the large-prime packing loss.

Proof of `budget_pos` in `X = 2^ℓ`: the bracket is `≥ 1/(16X) - 1/(2^18 X^4) ≥ 1/(32X)`;
`ε nS ≤ N 2^(-200ℓ²) ≤ N/X^5`; `loss ≤ 16 N / X^5`; and `c X^4 > 544` once `2^ℓ > 544/c`.

Composition with `SieveBridge.sieve_bridge` was checked in a scratch file:
`budget_pos + card_small_le + sieve_bridge` give `loss < surviving weight`.

Weight.  Pure bookkeeping, deliberately loose; no arithmetic input.  It closes the asymptotic
budget only: the smoothing, the divisor count, the packing theorem and the per-intersection error
are supplied elsewhere and enter here as hypotheses.
-/

namespace NormalNumbers.SqrtTwoRoutes.SieveBudget

open Finset

/-! ## Parameters -/

/-- `ℓ = log₂ L`. -/
def ell (L : ℕ) : ℕ := Nat.log 2 L
/-- `a = 6ℓ`. -/
def aOf (L : ℕ) : ℕ := 6 * ell L
/-- `z = 4^a`. -/
def zOf (L : ℕ) : ℕ := 4 ^ aOf L
/-- `t = 6(ℓ + 4) + 1`. -/
def tOf (L : ℕ) : ℕ := 6 * (ell L + 4) + 1

lemma tOf_odd (L : ℕ) : tOf L % 2 = 1 := by unfold tOf; omega

lemma lt_two_pow_ell (L : ℕ) : L < 2 ^ (ell L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L

/-- `a ≤ L` eventually. -/
lemma aOf_le_eventually : ∃ L0, ∀ L ≥ L0, aOf L ≤ L := by
  refine ⟨2 ^ 6, fun L hL => ?_⟩
  have hL0 : L ≠ 0 := by have : 0 < 2 ^ 6 := by norm_num
                         omega
  have h1 : 2 ^ ell L ≤ L := Nat.pow_log_le_self 2 hL0
  have h6 : 6 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) hL
  -- `6 ℓ ≤ 2^ℓ` for `ℓ ≥ 6`
  have key : ∀ k, 6 * (k + 6) ≤ 2 ^ (k + 6) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨k, hk⟩ : ∃ k, ell L = k + 6 := ⟨ell L - 6, by omega⟩
  have := key k
  unfold aOf; rw [hk] at h1 ⊢; omega

/-- `Q < 2^(4L+8)` has at most `4L + 8` distinct prime factors. -/
lemma card_primeFactors_le {Q L : ℕ} (hQ : Q < 2 ^ (4 * L + 8)) :
    Q.primeFactors.card ≤ 4 * L + 8 := by
  rcases Nat.eq_zero_or_pos Q with h0 | h0
  · subst h0; simp
  have hdvd : ∏ p ∈ Q.primeFactors, p ∣ Q := Nat.prod_primeFactors_dvd Q
  have hle : ∏ p ∈ Q.primeFactors, p ≤ Q := Nat.le_of_dvd h0 hdvd
  have h2 : 2 ^ Q.primeFactors.card ≤ ∏ p ∈ Q.primeFactors, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have : 2 ^ Q.primeFactors.card < 2 ^ (4 * L + 8) := lt_of_le_of_lt (h2.trans hle) hQ
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le

/-- `r ≤ 4L + 8` gives `r + 1 ≤ 2^(ℓ+4)`. -/
lemma succ_le_pow {r L : ℕ} (hr : r ≤ 4 * L + 8) : r + 1 ≤ 2 ^ (ell L + 4) := by
  have h := lt_two_pow_ell L
  have e : 2 ^ (ell L + 4) = 8 * 2 ^ (ell L + 1) := by rw [show ell L + 4 = 3 + (ell L + 1) by omega, pow_add]; norm_num
  rw [e]
  have : 1 ≤ 2 ^ (ell L + 1) := Nat.one_le_two_pow
  omega

/-- `z^t ≤ 2^(200 ℓ²)` for `ℓ ≥ 3`. -/
lemma zt_le {L : ℕ} (h3 : 3 ≤ ell L) : zOf L ^ tOf L ≤ 2 ^ (200 * ell L ^ 2) := by
  unfold zOf aOf tOf
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

/-- A product of at most `t` moduli in `[1, z]` is at most `2^(200 ℓ²)` (`ℓ ≥ 3`). -/
lemma prod_le_budget {L : ℕ} (h3 : 3 ≤ ell L) (T : Finset ℕ) (hT : T.card ≤ tOf L)
    (hz : ∀ p ∈ T, 1 ≤ p ∧ p ≤ zOf L) : ∏ p ∈ T, p ≤ 2 ^ (200 * ell L ^ 2) := by
  have h1 : ∏ p ∈ T, p ≤ zOf L ^ T.card := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod' fun p hp => (hz p hp).2
  have hz1 : 1 ≤ zOf L := Nat.one_le_pow _ _ (by norm_num)
  have h2 : zOf L ^ T.card ≤ zOf L ^ tOf L := Nat.pow_le_pow_right hz1 hT
  exact h1.trans (h2.trans (zt_le h3))

/-- `#{T ⊆ P : #T ≤ t} ≤ (t+1)(r+1)^t`. -/
lemma card_small_le' (P : Finset ℕ) (t : ℕ) :
    (P.powerset.filter fun T => T.card ≤ t).card ≤ (t + 1) * (P.card + 1) ^ t := by
  have hsub : (P.powerset.filter fun T => T.card ≤ t) ⊆
      (range (t + 1)).biUnion fun k => P.powersetCard k := by
    intro T hT
    simp only [mem_filter, mem_powerset] at hT
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨T.card, by omega, hT.1, rfl⟩
  calc _ ≤ ((range (t + 1)).biUnion fun k => P.powersetCard k).card := card_le_card hsub
    _ ≤ ∑ k ∈ range (t + 1), (P.powersetCard k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (t + 1), (P.card + 1) ^ t := by
        apply sum_le_sum; intro k hk
        rw [card_powersetCard]
        have hk' := mem_range.1 hk
        calc P.card.choose k ≤ P.card ^ k := Nat.choose_le_pow _ _
          _ ≤ (P.card + 1) ^ k := Nat.pow_le_pow_left (by omega) k
          _ ≤ (P.card + 1) ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

/-- `#{T ⊆ P : #T ≤ t} ≤ 2^(200 ℓ²)` when `#P + 1 ≤ 2^(ℓ+4)`, `ℓ ≥ 1`. -/
lemma card_small_le {L : ℕ} (h1 : 1 ≤ ell L) (P : Finset ℕ) (hP : P.card + 1 ≤ 2 ^ (ell L + 4)) :
    (P.powerset.filter fun T => T.card ≤ tOf L).card ≤ 2 ^ (200 * ell L ^ 2) := by
  set l := ell L
  have ht1 : tOf L + 1 ≤ 2 ^ (6 * l + 26) := by
    have := Nat.lt_two_pow_self (n := 6 * l + 26); unfold tOf; simp only [l] at this ⊢; omega
  have hr : (P.card + 1) ^ tOf L ≤ 2 ^ ((l + 4) * (6 * l + 25)) := by
    rw [pow_mul]; unfold tOf
    exact Nat.pow_le_pow_left hP _ |>.trans (le_of_eq (by simp only [l]; ring_nf))
  calc _ ≤ (tOf L + 1) * (P.card + 1) ^ tOf L := card_small_le' P _
    _ ≤ 2 ^ (6 * l + 26) * 2 ^ ((l + 4) * (6 * l + 25)) := Nat.mul_le_mul ht1 hr
    _ = 2 ^ (6 * l + 26 + (l + 4) * (6 * l + 25)) := by rw [← pow_add]
    _ ≤ 2 ^ (200 * l ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-! ## The budget -/

/-- A pointwise budget for densities that may depend on the search length. -/
theorem budget_pos_at {c : ℝ} {L : ℕ} (hc : 0 < c) (hl : 1 ≤ ell L)
    (hcX : 544 < c * ((2 : ℝ) ^ ell L) ^ 4) :
    ∀ (N A0 ε loss : ℝ) (r rb nS : ℕ), 0 < N → N * c ≤ A0 → 0 ≤ ε →
      ε ≤ N * (1 / 2) ^ (400 * ell L ^ 2) → nS ≤ 2 ^ (200 * ell L ^ 2) →
      r ≤ 4 * L + 8 → rb ≤ 4 * L + 8 → loss ≤ N * rb / 2 ^ aOf L →
      0 < A0 * (1 / ((r : ℝ) + 1) - (1 / 2) ^ (tOf L + 1) * (((r : ℝ) + 2) * ((r : ℝ) + 3) / 6)) -
        ε * nS - loss := by
  intro N A0 ε loss r rb nS hN hA0 hε0 hε hnS hr hrb hloss
  set l := ell L
  rw [show 400 * l ^ 2 = 200 * l ^ 2 * 2 by ring] at hε
  set X : ℝ := 2 ^ l
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ (by norm_num)
  have hX0 : (0 : ℝ) < X := by positivity
  -- `r + 1 ≤ 16 X`
  have hR : (r : ℝ) + 1 ≤ 16 * X := by
    have := succ_le_pow hr
    have h' : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ (l + 4) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; rw [pow_add] at h'; simp only [X]; linarith
  have hrb' : (rb : ℝ) ≤ 16 * X := by
    have := succ_le_pow hrb
    have h' : ((rb + 1 : ℕ) : ℝ) ≤ ((2 ^ (l + 4) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; rw [pow_add] at h'; simp only [X]; linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- the bracket
  have ht : (1 / 2 : ℝ) ^ (tOf L + 1) = 1 / (2 ^ 26 * X ^ 6) := by
    unfold tOf; simp only [X, l]
    rw [show 6 * (ell L + 4) + 1 + 1 = 26 + 6 * ell L by ring, pow_add, pow_mul, one_div_pow,
      one_div_pow, one_div_pow, ← pow_mul, ← pow_mul]
    field_simp; ring
  have hq : ((r : ℝ) + 2) * ((r : ℝ) + 3) / 6 ≤ 256 * X ^ 2 := by nlinarith
  have hB : 1 / (32 * X) ≤
      1 / ((r : ℝ) + 1) - (1 / 2) ^ (tOf L + 1) * (((r : ℝ) + 2) * ((r : ℝ) + 3) / 6) := by
    rw [ht]
    have h1 : 1 / (16 * X) ≤ 1 / ((r : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hR
    have h2 : 1 / (2 ^ 26 * X ^ 6) * (((r : ℝ) + 2) * ((r : ℝ) + 3) / 6) ≤
        1 / (2 ^ 26 * X ^ 6) * (256 * X ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
    have h3 : 1 / (2 ^ 26 * X ^ 6) * (256 * X ^ 2) ≤ 1 / (32 * X) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ X ^ 3 := one_le_pow₀ hX1
      nlinarith [pow_pos hX0 3, pow_pos hX0 4]
    have e : 1 / (16 * X) - 1 / (32 * X) = 1 / (32 * X) := by field_simp; ring
    linarith
  -- the error term
  have hεnS : ε * nS ≤ N / X ^ 5 := by
    have hnS' : (nS : ℝ) ≤ 2 ^ (200 * l ^ 2) := by exact_mod_cast hnS
    have e1 : (1 / 2 : ℝ) ^ (200 * l ^ 2 * 2) * 2 ^ (200 * l ^ 2) = (1 / 2) ^ (200 * l ^ 2) := by
      rw [pow_mul, sq, mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow,
        mul_one]
    have e2 : (1 / 2 : ℝ) ^ (200 * l ^ 2) ≤ (1 / 2) ^ (5 * l) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have e3 : (1 / 2 : ℝ) ^ (5 * l) = 1 / X ^ 5 := by
      simp only [X]; rw [one_div_pow, ← pow_mul, mul_comm]
    calc ε * nS ≤ (N * (1 / 2) ^ (200 * l ^ 2 * 2)) * 2 ^ (200 * l ^ 2) :=
          mul_le_mul hε hnS' (Nat.cast_nonneg _) (by positivity)
      _ = N * (1 / 2) ^ (200 * l ^ 2) := by rw [mul_assoc, e1]
      _ ≤ N * (1 / X ^ 5) := mul_le_mul_of_nonneg_left (e2.trans e3.le) hN.le
      _ = N / X ^ 5 := by ring
  -- the packing loss
  have hlossX : loss ≤ 16 * N / X ^ 5 := by
    have ha : ((2 : ℝ) ^ aOf L) = X ^ 6 := by simp only [aOf, X, l]; rw [← pow_mul, mul_comm]
    rw [ha] at hloss
    calc loss ≤ N * rb / X ^ 6 := hloss
      _ ≤ N * (16 * X) / X ^ 6 := by gcongr
      _ = 16 * N / X ^ 5 := by field_simp
  -- the main term
  have hmain : N * c / (32 * X) ≤
      A0 * (1 / ((r : ℝ) + 1) - (1 / 2) ^ (tOf L + 1) * (((r : ℝ) + 2) * ((r : ℝ) + 3) / 6)) := by
    calc N * c / (32 * X) = (N * c) * (1 / (32 * X)) := by ring
      _ ≤ A0 * (1 / (32 * X)) := mul_le_mul_of_nonneg_right hA0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by nlinarith)
  have hfin : 17 * N / X ^ 5 < N * c / (32 * X) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 17 * N * (32 * X) = N * X * 544 := by ring
    have e : N * c * X ^ 5 = N * X * (c * X ^ 4) := by ring
    rw [this, e]
    exact mul_lt_mul_of_pos_left hcX (by positivity)
  have e17 : N / X ^ 5 + 16 * N / X ^ 5 = 17 * N / X ^ 5 := by ring
  linarith

/-- **The sieve survives the packing loss.**  For every `c > 0`, eventually in `L`: for every
scale `N > 0` and all inputs satisfying the stated bounds, the sieve lower bound of
`SieveBridge.sieve_bridge` minus the large-prime loss is positive. -/
theorem budget_pos {c : ℝ} (hc : 0 < c) : ∃ L0 : ℕ, ∀ L ≥ L0,
    ∀ (N A0 ε loss : ℝ) (r rb nS : ℕ), 0 < N → N * c ≤ A0 → 0 ≤ ε →
      ε ≤ N * (1 / 2) ^ (400 * ell L ^ 2) → nS ≤ 2 ^ (200 * ell L ^ 2) →
      r ≤ 4 * L + 8 → rb ≤ 4 * L + 8 → loss ≤ N * rb / 2 ^ aOf L →
      0 < A0 * (1 / ((r : ℝ) + 1) - (1 / 2) ^ (tOf L + 1) * (((r : ℝ) + 2) * ((r : ℝ) + 3) / 6)) -
        ε * nS - loss := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (544 / c) (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 ^ (k + 1), fun L hL => ?_⟩
  have hl : k + 1 ≤ ell L := Nat.le_log_of_pow_le (by norm_num) hL
  apply budget_pos_at hc (by omega)
  have he : k ≤ ell L * 4 := by omega
  have hh := hk.trans_le (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) he)
  rw [pow_mul, div_lt_iff₀ hc] at hh
  linarith

end NormalNumbers.SqrtTwoRoutes.SieveBudget

#print axioms NormalNumbers.SqrtTwoRoutes.SieveBudget.budget_pos
#print axioms NormalNumbers.SqrtTwoRoutes.SieveBudget.card_small_le
#print axioms NormalNumbers.SqrtTwoRoutes.SieveBudget.prod_le_budget
#print axioms NormalNumbers.SqrtTwoRoutes.SieveBudget.card_primeFactors_le
