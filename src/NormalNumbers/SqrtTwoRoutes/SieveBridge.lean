/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The sieve bridge: per-modulus weighted counts to one survivor

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

An elementary lower-bound sieve over a finite set `P` of moduli `p ≥ 2` (in the application, the
small primes dividing a Newton core), with nonnegative weights `w` on a finite candidate set `X`.
`A T` is the weight of the candidates divisible by every `p ∈ T`.

* `bonferroni`: for odd `t`, `Σ_{T ⊆ D, #T ≤ t} (-1)^#T ≤ [D = ∅]` (truncated alternating binomial
  sums).
* `sieve_lower`: the weight of the candidates divisible by no `p ∈ P` is at least
  `Σ_{T ⊆ P, #T ≤ t} (-1)^#T A T`.
* `truncated_mobius`: `Σ_{#T ≤ t} (-1)^#T / Π T ≥ Π (1 - 1/p) - 2^-(t+1) Π (1 + 2/p)`.
* `prod_one_sub_inv`, `prod_one_add_two_inv`: `Π (1 - 1/p) ≥ 1/(r+1)` and
  `Π (1 + 2/p) ≤ (r+2)(r+3)/6` for `r` distinct moduli `≥ 2` (the `i`-th smallest is `≥ i + 1`;
  telescoping, no prime-number estimate).
* **`sieve_bridge`**: if `|A T - A ∅ / Π T| ≤ ε` for every `T ⊆ P` with `#T ≤ t` (`t` odd), the
  surviving weight is at least `A ∅ (1/(r+1) - 2^-(t+1) (r+2)(r+3)/6) - ε · #{T}`.

**POSITIVE (kernel), elementary.**  This is only the combinatorial sieve.  The per-modulus
estimate for the Cantor weights (off-resonance Fourier decay) and the large-prime packing are
separate pieces.
-/

namespace NormalNumbers.SqrtTwoRoutes.SieveBridge

open Finset

/-- Truncated alternating binomial sums, the integer form. -/
theorem trunc_alt (n t : ℕ) (ht : t % 2 = 1) :
    (∑ k ∈ range (n + 1), (if k ≤ t then (-1 : ℤ) ^ k * n.choose k else 0)) ≤
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, if_false]
    by_cases htn : n + 1 ≤ t
    · have : ∀ k ∈ range (n + 1 + 1),
          (if k ≤ t then (-1 : ℤ) ^ k * (n + 1).choose k else 0) = (-1) ^ k * (n + 1).choose k :=
        fun k hk => if_pos (by have := mem_range.1 hk; omega)
      rw [sum_congr rfl this, Int.alternating_sum_range_choose_of_ne (by omega)]
    · have hsplit : (∑ k ∈ range (n + 1 + 1),
          (if k ≤ t then (-1 : ℤ) ^ k * (n + 1).choose k else 0)) =
          ∑ k ∈ range (t + 1), (-1 : ℤ) ^ k * (n + 1).choose k := by
        rw [← sum_filter]
        congr 1
        ext k; simp only [mem_filter, mem_range]; omega
      rw [hsplit, Int.alternating_sum_range_choose_eq_choose]
      have : (-1 : ℤ) ^ t = -1 := by
        rw [← Nat.div_add_mod t 2, ht, pow_add, pow_mul]; norm_num
      rw [this]
      have := Int.natCast_nonneg (n.choose t)
      linarith

/-- **Bonferroni at odd depth.** -/
theorem bonferroni (D : Finset ℕ) (t : ℕ) (ht : t % 2 = 1) :
    (∑ T ∈ D.powerset.filter (fun T => T.card ≤ t), (-1 : ℝ) ^ T.card) ≤
      if D = ∅ then 1 else 0 := by
  have h := trunc_alt D.card t ht
  have e : (∑ T ∈ D.powerset.filter (fun T => T.card ≤ t), (-1 : ℤ) ^ T.card) =
      ∑ k ∈ range (D.card + 1), (if k ≤ t then (-1 : ℤ) ^ k * D.card.choose k else 0) := by
    rw [sum_filter, sum_powerset_apply_card (fun k => if k ≤ t then (-1 : ℤ) ^ k else 0)]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [← e] at h
  have hc : ((∑ T ∈ D.powerset.filter (fun T => T.card ≤ t), (-1 : ℤ) ^ T.card : ℤ) : ℝ) ≤
      ((if D.card = 0 then 1 else 0 : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at hc
  simpa [Finset.card_eq_zero] using hc

/-- Subsets of `P` all of whose members divide `x` are the subsets of `P.filter (· ∣ x)`. -/
theorem powerset_dvd (P : Finset ℕ) (x : ℕ) (t : ℕ) :
    (P.powerset.filter (fun T => T.card ≤ t)).filter (fun T => ∀ p ∈ T, p ∣ x) =
      (P.filter (· ∣ x)).powerset.filter (fun T => T.card ≤ t) := by
  ext T
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun p hp => mem_filter.2 ⟨h1 hp, h3 p hp⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1.trans (filter_subset _ _), h2⟩, fun p hp => (mem_filter.1 (h1 hp)).2⟩

/-- The weight of candidates divisible by every member of `T`. -/
noncomputable def A (X : Finset ℕ) (w : ℕ → ℝ) (T : Finset ℕ) : ℝ :=
  ∑ x ∈ X, if ∀ p ∈ T, p ∣ x then w x else 0

/-- **The lower-bound sieve.** -/
theorem sieve_lower (X P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x) (t : ℕ)
    (ht : t % 2 = 1) :
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ t), (-1 : ℝ) ^ T.card * A X w T) ≤
      ∑ x ∈ X, if ∀ p ∈ P, ¬ p ∣ x then w x else 0 := by
  unfold A
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  have e : (∑ T ∈ P.powerset.filter (fun T => T.card ≤ t),
      (-1 : ℝ) ^ T.card * (if ∀ p ∈ T, p ∣ x then w x else 0)) =
      w x * ∑ T ∈ (P.filter (· ∣ x)).powerset.filter (fun T => T.card ≤ t), (-1 : ℝ) ^ T.card := by
    rw [← powerset_dvd P x t, mul_sum, Finset.sum_filter (fun T => ∀ p ∈ T, p ∣ x)]
    refine sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [e]
  have hb := bonferroni (P.filter (· ∣ x)) t ht
  have hiff : (P.filter (· ∣ x) = ∅) ↔ ∀ p ∈ P, ¬ p ∣ x := by
    rw [filter_eq_empty_iff]
  by_cases h : ∀ p ∈ P, ¬ p ∣ x
  · rw [if_pos (hiff.2 h)] at hb
    rw [if_pos h]
    nlinarith [hw x hx]
  · rw [if_neg (fun h' => h (hiff.1 h'))] at hb
    rw [if_neg h]
    nlinarith [hw x hx]

/-- `Π (1 + f p) = Σ_T Π_T f`. -/
theorem prod_one_add (P : Finset ℕ) (f : ℕ → ℝ) :
    ∏ p ∈ P, (1 + f p) = ∑ T ∈ P.powerset, ∏ p ∈ T, f p := by
  simp_rw [add_comm (1 : ℝ)]
  rw [prod_add]
  simp

/-- **The truncated Möbius sum.** -/
theorem truncated_mobius (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) (t : ℕ) :
    ∏ p ∈ P, (1 - 1 / (p : ℝ)) - (1 / 2) ^ (t + 1) * ∏ p ∈ P, (1 + 2 / (p : ℝ)) ≤
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ t), (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) := by
  have hpos : ∀ T ∈ P.powerset, 0 < ∏ p ∈ T, (p : ℝ) := fun T hT =>
    prod_pos fun p hp => by have := hP p (mem_powerset.1 hT hp); positivity
  have e1 : ∏ p ∈ P, (1 - 1 / (p : ℝ)) =
      ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) := by
    rw [show (fun p : ℕ => 1 - 1 / (p : ℝ)) = fun p : ℕ => 1 + (-1 / (p : ℝ)) by ext; ring,
      prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_div_distrib, prod_const]
  have e2 : ∏ p ∈ P, (1 + 2 / (p : ℝ)) =
      ∑ T ∈ P.powerset, (2 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) := by
    rw [prod_one_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_div_distrib, prod_const]
  rw [e1, e2, ← sum_filter_add_sum_filter_not P.powerset (fun T => T.card ≤ t)]
  have hterm : ∀ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ t),
      (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) ≤
        (1 / 2 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)) := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
    have h0 := hpos T hT1
    have hk : (1 : ℝ) ≤ (1 / 2) ^ (t + 1) * 2 ^ T.card := by
      obtain ⟨k, hk⟩ : ∃ k, T.card = t + 1 + k := ⟨T.card - (t + 1), by omega⟩
      rw [hk, pow_add (2 : ℝ) (t + 1) k, ← mul_assoc, ← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)
    have habs : (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) ≤ 1 / ∏ p ∈ T, (p : ℝ) := by
      rcases neg_one_pow_eq_or ℝ T.card with h | h <;> rw [h]
      have : 0 < 1 / ∏ p ∈ T, (p : ℝ) := by positivity
      rw [neg_div]; linarith
    have : 1 / ∏ p ∈ T, (p : ℝ) ≤ (1 / 2) ^ (t + 1) * ((2 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right h0]; exact hk
    linarith
  have htail1 := sum_le_sum hterm
  have htail2 : (∑ T ∈ P.powerset.filter (fun T => ¬ T.card ≤ t),
      (1 / 2 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ))) ≤
      ∑ T ∈ P.powerset, (1 / 2 : ℝ) ^ (t + 1) * ((2 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T hT _ => by
      have := hpos T hT; positivity
  rw [mul_sum]
  linarith

/-- The `i`-th smallest of `r` distinct moduli `≥ 2` is `≥ i + 1`: `Π (1 - 1/p) ≥ 1/(r+1)`. -/
theorem prod_one_sub_inv (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    1 / ((P.card : ℝ) + 1) ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [prod_insert ha, card_insert_of_notMem ha]
    have hs : ∀ p ∈ s, 2 ≤ p := fun p hp => hP p (mem_insert_of_mem hp)
    have ih' := ih hs
    have hsub : s ⊆ Ico 2 a := fun p hp => mem_Ico.2 ⟨hs p hp, hlt p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have := card_le_card hsub; rw [Nat.card_Ico] at this
      have := hP a (mem_insert_self a s); omega
    have haR : ((s.card : ℝ) + 2) ≤ a := by exact_mod_cast hcard
    have hn : (0 : ℝ) ≤ s.card := by positivity
    have h1 : 1 - 1 / ((s.card : ℝ) + 2) ≤ 1 - 1 / (a : ℝ) := by
      have : 1 / (a : ℝ) ≤ 1 / ((s.card : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) haR
      linarith
    have h0 : 0 ≤ 1 - 1 / ((s.card : ℝ) + 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    calc 1 / (((s.card + 1 : ℕ) : ℝ) + 1)
        = (1 - 1 / ((s.card : ℝ) + 2)) * (1 / ((s.card : ℝ) + 1)) := by
          push_cast; field_simp; ring
      _ ≤ (1 - 1 / (a : ℝ)) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
          mul_le_mul h1 ih' (by positivity) (le_trans h0 h1)

/-- `Π (1 + 2/p) ≤ (r+2)(r+3)/6` for `r` distinct moduli `≥ 2`. -/
theorem prod_one_add_two_inv (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    ∏ p ∈ P, (1 + 2 / (p : ℝ)) ≤ ((P.card : ℝ) + 2) * ((P.card : ℝ) + 3) / 6 := by
  induction P using Finset.induction_on_max with
  | empty => norm_num
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [prod_insert ha, card_insert_of_notMem ha]
    have hs : ∀ p ∈ s, 2 ≤ p := fun p hp => hP p (mem_insert_of_mem hp)
    have ih' := ih hs
    have hsub : s ⊆ Ico 2 a := fun p hp => mem_Ico.2 ⟨hs p hp, hlt p hp⟩
    have hcard : s.card + 2 ≤ a := by
      have := card_le_card hsub; rw [Nat.card_Ico] at this
      have := hP a (mem_insert_self a s); omega
    have haR : ((s.card : ℝ) + 2) ≤ a := by exact_mod_cast hcard
    have hn : (0 : ℝ) ≤ s.card := by positivity
    have h1 : 1 + 2 / (a : ℝ) ≤ 1 + 2 / ((s.card : ℝ) + 2) := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) haR
      linarith
    have hp0 : 0 ≤ ∏ p ∈ s, (1 + 2 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
    calc (1 + 2 / (a : ℝ)) * ∏ p ∈ s, (1 + 2 / (p : ℝ))
        ≤ (1 + 2 / ((s.card : ℝ) + 2)) * (((s.card : ℝ) + 2) * ((s.card : ℝ) + 3) / 6) :=
          mul_le_mul h1 ih' hp0 (by positivity)
      _ = (((s.card + 1 : ℕ) : ℝ) + 2) * (((s.card + 1 : ℕ) : ℝ) + 3) / 6 := by
          push_cast; field_simp; ring

/-- **The sieve bridge.** -/
theorem sieve_bridge (X P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ x ∈ X, 0 ≤ w x)
    (hP : ∀ p ∈ P, 2 ≤ p) (t : ℕ) (ht : t % 2 = 1) (ε : ℝ)
    (hA : ∀ T ∈ P.powerset.filter (fun T => T.card ≤ t),
      |A X w T - A X w ∅ / ∏ p ∈ T, (p : ℝ)| ≤ ε) :
    A X w ∅ * (1 / ((P.card : ℝ) + 1) -
        (1 / 2) ^ (t + 1) * (((P.card : ℝ) + 2) * ((P.card : ℝ) + 3) / 6)) -
      ε * (P.powerset.filter (fun T => T.card ≤ t)).card ≤
      ∑ x ∈ X, if ∀ p ∈ P, ¬ p ∣ x then w x else 0 := by
  have hA0 : 0 ≤ A X w ∅ := sum_nonneg fun x hx => by simp [hw x hx]
  have hlow := sieve_lower X P w hw t ht
  have hmob := truncated_mobius P hP t
  have h1 := prod_one_sub_inv P hP
  have h2 := prod_one_add_two_inv P hP
  set S := P.powerset.filter (fun T => T.card ≤ t)
  -- replace each `A T` by `A ∅ / Π T` at a cost `ε`
  have hcmp : A X w ∅ * ∑ T ∈ S, (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) - ε * S.card ≤
      ∑ T ∈ S, (-1 : ℝ) ^ T.card * A X w T := by
    have hε' : ε * (S.card : ℝ) = ∑ _T ∈ S, ε := by rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [hε', mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun T hT => ?_
    have h := hA T hT
    have habs : |(-1 : ℝ) ^ T.card| = 1 := by simp
    have : |(-1 : ℝ) ^ T.card * A X w T - (-1) ^ T.card * (A X w ∅ / ∏ p ∈ T, (p : ℝ))| ≤ ε := by
      rw [← mul_sub, abs_mul, habs, one_mul]; exact h
    have := neg_abs_le ((-1 : ℝ) ^ T.card * A X w T - (-1) ^ T.card * (A X w ∅ / ∏ p ∈ T, (p : ℝ)))
    have e : A X w ∅ * ((-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ)) =
        (-1) ^ T.card * (A X w ∅ / ∏ p ∈ T, (p : ℝ)) := by ring
    linarith
  have hmain : A X w ∅ * (1 / ((P.card : ℝ) + 1) -
      (1 / 2) ^ (t + 1) * (((P.card : ℝ) + 2) * ((P.card : ℝ) + 3) / 6)) ≤
      A X w ∅ * ∑ T ∈ S, (-1 : ℝ) ^ T.card / ∏ p ∈ T, (p : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    have : (1 / 2 : ℝ) ^ (t + 1) * ∏ p ∈ P, (1 + 2 / (p : ℝ)) ≤
        (1 / 2) ^ (t + 1) * (((P.card : ℝ) + 2) * ((P.card : ℝ) + 3) / 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  linarith

end NormalNumbers.SqrtTwoRoutes.SieveBridge
