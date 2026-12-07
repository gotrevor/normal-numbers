/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomShape

/-!
# The shifted prefix filter (lane G, lap 37)

The `v = 1` strata engines bound a critical-value event by a prefix filter whose steps
`k ≥ k₀` each pass with fresh-letter weight `≤ ρ` (`prefixMass_le`).  At zoom level `L` the event
also forces the first `L` letters to agree (weight `1/3` each), then a few free steps, then the
fresh-letter steps.  `prefixMass_le_prod` is the prefix filter with step-dependent weights, and
`prefixMass_mix_le` its mixed form: agreement for `k < L`, free for `L ≤ k < k₁`, the step `G`
(weight `ρ`) for `k ≥ k₁`; mass `≤ 3^{−L} ρ^{m − k₁}`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

open Classical in
/-- **The prefix filter with step-dependent weights.** -/
theorem prefixMass_le_prod (G : ℕ → List ℕ → List ℕ → Prop) (k₀ : ℕ) (ρ : ℕ → ℝ)
    (hρ0 : ∀ k, 0 ≤ ρ k)
    (hρ : ∀ k, k₀ ≤ k → ∀ l l' : List ℕ, l.length = k → l'.length = k →
      ∑' q : ℕ × ℕ, letG q * (if G k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0) ≤ ρ k) :
    ∀ n m, m ≤ n → prefixMass G k₀ m n ≤ ∏ k ∈ Ico k₀ m, ρ k := by
  intro n
  induction n with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by omega
    simpa using prefixMass_le_one G k₀ 0 0
  | succ n ih =>
    intro m hm
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · rw [prefixMass_succ_of_le G k₀ m n (by omega)]
      exact ih m (by omega)
    · obtain rfl : m = n + 1 := by omega
      rcases Nat.lt_or_ge n k₀ with hk | hk
      · rw [Ico_eq_empty (by omega), prod_empty]
        exact prefixMass_le_one G k₀ (n + 1) (n + 1)
      · calc prefixMass G k₀ (n + 1) (n + 1) ≤ ρ n * prefixMass G k₀ n n :=
              prefixMass_succ_le G k₀ n hk (hρ n hk)
          _ ≤ ρ n * ∏ k ∈ Ico k₀ n, ρ k := mul_le_mul_of_nonneg_left (ih n le_rfl) (hρ0 n)
          _ = ∏ k ∈ Ico k₀ (n + 1), ρ k := by
              rw [prod_Ico_succ_top hk, mul_comm]

/-- The mixed step: letters agree for `k < L`, free for `L ≤ k < k₁`, the step `G` for `k ≥ k₁`. -/
def MixStep (L k₁ : ℕ) (G : ℕ → List ℕ → List ℕ → Prop) (k : ℕ) (l l' : List ℕ) : Prop :=
  if k < L then AgreeStep k l l' else if k < k₁ then True else G k l l'

/-- The mixed weights. -/
noncomputable def mixρ (L k₁ : ℕ) (ρ : ℝ) (k : ℕ) : ℝ :=
  if k < L then 1 / 3 else if k < k₁ then 1 else ρ

open Classical in
theorem tsum_letG_ite_le_one (P : ℕ × ℕ → Prop) :
    ∑' q : ℕ × ℕ, letG q * (if P q then (1 : ℝ) else 0) ≤ 1 := by
  calc _ ≤ ∑' q : ℕ × ℕ, letG q :=
        Summable.tsum_le_tsum (fun q => by
          have := letG_nonneg q; split_ifs <;> simp [this])
          (Summable.of_nonneg_of_le (fun q => by have := letG_nonneg q; split_ifs <;> positivity)
            (fun q => by have := letG_nonneg q; split_ifs <;> simp [this]) summable_letG)
          summable_letG
    _ = 1 := tsum_letG

theorem prod_mixρ (L k₁ : ℕ) (hLk : L ≤ k₁) (ρ : ℝ) :
    ∀ m, ∏ k ∈ range m, mixρ L k₁ ρ k = (1 / 3) ^ min m L * ρ ^ (m - k₁)
  | 0 => by simp
  | m + 1 => by
      rw [prod_range_succ, prod_mixρ L k₁ hLk ρ m]
      unfold mixρ
      rcases Nat.lt_or_ge m L with h | h
      · rw [if_pos h, show min (m + 1) L = min m L + 1 by omega, show m + 1 - k₁ = 0 by omega,
          show m - k₁ = 0 by omega, pow_succ]; ring
      · rw [if_neg (by omega), show min (m + 1) L = min m L by omega]
        rcases Nat.lt_or_ge m k₁ with h' | h'
        · rw [if_pos h', show m + 1 - k₁ = 0 by omega, show m - k₁ = 0 by omega, mul_one]
        · rw [if_neg (by omega), show m + 1 - k₁ = m - k₁ + 1 by omega, pow_succ]; ring

open Classical in
/-- **The mixed prefix filter.**  If the step `G` passes with fresh-letter weight `≤ ρ` at every
`k ≥ k₁`, the mixed event over the steps `k < m` has mass `≤ 3^{−L} ρ^{m − k₁}`. -/
@[blueprint (title := "Shifted prefix filter: agreement on L letters then a fresh-letter step of weight rho from step k1 on has mass at most 3^(-L) rho^(m - k1)")]
theorem prefixMass_mix_le (L k₁ : ℕ) (hLk : L ≤ k₁) (G : ℕ → List ℕ → List ℕ → Prop) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ)
    (hρ : ∀ k, k₁ ≤ k → ∀ l l' : List ℕ, l.length = k → l'.length = k →
      ∑' q : ℕ × ℕ, letG q * (if G k (l ++ [q.1]) (l' ++ [q.2]) then (1 : ℝ) else 0) ≤ ρ)
    (n m : ℕ) (hmn : m ≤ n) (hLm : L ≤ m) :
    prefixMass (MixStep L k₁ G) 0 m n ≤ (1 / 3) ^ L * ρ ^ (m - k₁) := by
  have h := prefixMass_le_prod (MixStep L k₁ G) 0 (mixρ L k₁ ρ)
    (fun k => by unfold mixρ; split_ifs <;> norm_num [hρ0])
    (fun k _ l l' hl hl' => by
      unfold MixStep mixρ
      by_cases h1 : k < L
      · simp only [if_pos h1]; exact agreeStep_weight k l l' hl hl'
      · simp only [if_neg h1]
        by_cases h2 : k < k₁
        · simp only [if_pos h2, if_true, mul_one]; exact tsum_letG.le
        · simp only [if_neg h2]; exact hρ k (by omega) l l' hl hl') n m hmn
  rw [← range_eq_Ico, prod_mixρ L k₁ hLk ρ m, show min m L = L by omega] at h
  exact h

/-- A pair whose first `L` letters agree and which passes `G` at the steps `k₁ ≤ k < m` passes
the mixed event. -/
theorem mixEv_of {L k₁ m : ℕ} {G : ℕ → List ℕ → List ℕ → Prop} {w w' : List ℕ}
    (hagree : w.take L = w'.take L)
    (hG : ∀ k, k₁ ≤ k → k < m → G k (w.take (k + 1)) (w'.take (k + 1))) :
    PrefixEv (MixStep L k₁ G) 0 m w w' := by
  intro k _ hk
  unfold MixStep
  by_cases h1 : k < L
  · rw [if_pos h1]
    exact prefixEv_of_take_eq (v := L) (m := k + 1) (by omega) hagree k (by omega) (by omega)
  · rw [if_neg h1]
    by_cases h2 : k < k₁
    · rw [if_pos h2]; trivial
    · rw [if_neg h2]; exact hG k (by omega) hk

end NormalNumbers.CollatzMirror.Sibling
