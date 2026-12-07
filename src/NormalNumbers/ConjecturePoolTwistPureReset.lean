/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolTwistReset
import NormalNumbers.ConjecturePoolPureReset

/-!
# Theorem R1 for every twist: the pure-reset ceiling is 1/2

strips.md E7.3 (R1), proved there in prose, here in Lean.  For a twist `c` prime to 3, a
*pure-reset site* is a site `(n, j)` with `c·2^n ≡ ±2^a (mod 3^j)` and `2^a·3^r < 3^j`: a run of
`r` digits `0` (or `2`) below position `j` whose residue is a power of two.

* `three_pow_le_of_dvd_two_pow_pm_one`: lifting the exponent, `3^d ∣ 2^m ∓ 1` forces
  `d ≤ 1 + log₃ m`.
* `anchor_unique`: two anchors `c·2^k ≡ ε`, `c·2^k' ≡ ε' (mod 3^(H+1))`, `k, k' ≤ N`,
  `H = 1 + log₃ N`, coincide.  So at most one anchor is deep.
* `twistPureResetSites_card_le`: the structural bound
  `#pure-reset ≤ N(1 + log₃ N) + (N + 1 − k*)·height k*` for some `k* ≤ N`.
* **`four_mul_twistPureResetSites_card_le`**: `4·#pure-reset ≤ 2·#sites + O(N log N)`, i.e.
  the pure-reset share of every twist is at most `1/2 + O(log N / N)`.

With `not_twistRunCeiling_of_lt_half` (the exact resets, which are pure resets) this locates the
ceiling of the pure-reset class at exactly `1/2`.  For the open node `TwistRunCeiling`, the
remaining zone sites are those whose anchor `A` (odd part of the residue) exceeds 1.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter TwistReset

/-- Lifting the exponent at 3 for `2^m ∓ 1`. -/
theorem three_pow_le_of_dvd_two_pow_pm_one {m d : ℕ} (hm : 1 ≤ m)
    (h : (3 : ℤ)^d ∣ 2^m - 1 ∨ (3 : ℤ)^d ∣ 2^m + 1) : d ≤ 1 + Nat.log 3 m := by
  have hX : 1 ≤ 2^m := Nat.one_le_two_pow
  have h4 : ∀ t : ℕ, 1 ≤ t → t ≤ m → 3^d ∣ 4^t - 1 → d ≤ 1 + Nat.log 3 m := by
    intro t ht1 ht2 hd
    have := le_of_three_pow_dvd_four_pow_sub_one (by omega) hd
    have : Nat.log 3 t ≤ Nat.log 3 m := Nat.log_mono_right ht2
    omega
  have hsq : 4^m - 1 = (2^m + 1) * (2^m - 1) := by
    have h4m : (4 : ℕ)^m = 2^m * 2^m := by rw [← mul_pow]; norm_num
    have hXX : 1 ≤ 2^m * 2^m := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h4m]
    zify [hX, hXX]
    ring
  rcases h with h | h
  · have hd : 3^d ∣ 2^m - 1 := by
      have : ((2^m - 1 : ℕ) : ℤ) = 2^m - 1 := by push_cast [hX]; ring
      exact_mod_cast (this ▸ h)
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he : 2^m - 1 = 4^t - 1 := by
        rw [ht, ← two_mul, pow_mul]; norm_num
      exact h4 t (by omega) (by omega) (he ▸ hd)
    · rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · omega
      exfalso
      have h3 : 3 ∣ 2^m - 1 := (dvd_pow_self 3 (by omega)).trans hd
      have he : 2^m = 2 * 4^t := by rw [ht, pow_succ, pow_mul]; norm_num; ring
      have hmod : 4^t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [he] at h3
      omega
  · have hd : 3^d ∣ 2^m + 1 := by exact_mod_cast h
    have hd4 : 3^d ∣ 4^m - 1 := hsq ▸ Dvd.dvd.mul_right hd _
    exact h4 m hm le_rfl hd4

/-- **At most one deep anchor.**  If `c` is prime to 3, `k, k' ≤ N`, `ε, ε' = ±1` and both
`c·2^k − ε`, `c·2^k' − ε'` are divisible by `3^(2 + log₃ N)`, then `(k, ε) = (k', ε')`. -/
theorem anchor_unique {c N k k' : ℕ} {ε ε' : ℤ} (hc : ¬ 3 ∣ c)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hk : k ≤ N) (hk' : k' ≤ N)
    (h : (3 : ℤ)^(2 + Nat.log 3 N) ∣ c * 2^k - ε)
    (h' : (3 : ℤ)^(2 + Nat.log 3 N) ∣ c * 2^k' - ε') : k = k' ∧ ε = ε' := by
  set D := 2 + Nat.log 3 N
  have h3D : (3 : ℤ) ∣ 3^D := dvd_pow_self 3 (by omega)
  -- the same-row case
  have same : ∀ {k : ℕ} {ε ε' : ℤ}, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      (3 : ℤ)^D ∣ c * 2^k - ε → (3 : ℤ)^D ∣ c * 2^k - ε' → ε = ε' := by
    intro k ε ε' hε hε' h h'
    have hd : (3 : ℤ) ∣ ε' - ε := by
      have := dvd_sub h h'
      have h2 : (c * 2^k - ε : ℤ) - (c * 2^k - ε') = ε' - ε := by ring
      exact h3D.trans (h2 ▸ this)
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    all_goals first | rfl | (norm_num at hd) | omega
  -- the cross-row case, for `k < k'`
  have cross : ∀ {k k' : ℕ} {ε ε' : ℤ}, (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) →
      k < k' → k' ≤ N →
      (3 : ℤ)^D ∣ c * 2^k - ε → (3 : ℤ)^D ∣ c * 2^k' - ε' → False := by
    intro k k' ε ε' hε hε' hlt hk'N h h'
    obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
    have hm : 1 ≤ m := by omega
    have hdiff : (3 : ℤ)^D ∣ 2^m * ε - ε' := by
      have := dvd_sub h' (Dvd.dvd.mul_left h (2^m))
      have h2 : (c * 2^(k+m) - ε' : ℤ) - 2^m * (c * 2^k - ε) = 2^m * ε - ε' := by ring
      exact h2 ▸ this
    have hpm : (3 : ℤ)^D ∣ 2^m - 1 ∨ (3 : ℤ)^D ∣ 2^m + 1 := by
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
      · left; simpa using hdiff
      · right; simpa using hdiff
      · right
        have : (2 : ℤ)^m * -1 - 1 = -(2^m + 1) := by ring
        rw [this, dvd_neg] at hdiff; exact hdiff
      · left
        have : (2 : ℤ)^m * -1 - -1 = -(2^m - 1) := by ring
        rw [this, dvd_neg] at hdiff; exact hdiff
    have hle := three_pow_le_of_dvd_two_pow_pm_one hm hpm
    have : Nat.log 3 m ≤ Nat.log 3 N := Nat.log_mono_right (by omega)
    omega
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · exact (cross hε hε' hlt hk' h h').elim
  · exact ⟨rfl, same hε hε' h h'⟩
  · exact (cross hε' hε hgt hk h' h).elim

/-- Pure-reset sites of the twist `c` at run length `r`. -/
noncomputable def twistPureResetSites (c N r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => ∃ a : ℕ, 2^a * 3^r < 3^p.2 ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (3 : ℤ)^p.2 ∣ c * 2^p.1 - ε * 2^a

theorem height_add_le (a k : ℕ) : height (a + k) ≤ height a + height k + 1 := by
  have ha := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^a)
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k)
  have hlt : 2^(a+k) < 3^(height a + height k + 2) := by
    rw [pow_add, show height a + height k + 2 = (height a + 1) + (height k + 1) by ring, pow_add]
    exact Nat.mul_lt_mul'' ha hk
  have := Nat.log_lt_of_lt_pow (by positivity) hlt
  show Nat.log 3 (2^(a+k)) ≤ height a + height k + 1
  omega

/-- The anchor of a pure-reset site. -/
theorem anchor_of_site {c n j a : ℕ} {ε : ℤ} (hsite : 3^j ≤ 2^n) (ha : 2^a < 3^j)
    (h : (3 : ℤ)^j ∣ c * 2^n - ε * 2^a) :
    a < n ∧ (3 : ℤ)^j ∣ c * 2^(n - a) - ε := by
  have han : a < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (ha.trans_le hsite)
  refine ⟨han, ?_⟩
  have hcop : IsCoprime ((3 : ℤ)^j) ((2 : ℤ)^a) :=
    IsCoprime.pow (by norm_num [Int.isCoprime_iff_gcd_eq_one])
  have he : (c * 2^n - ε * 2^a : ℤ) = 2^a * (c * 2^(n - a) - ε) := by
    have : n = (n - a) + a := by omega
    rw [this, pow_add]; simp only [Nat.add_sub_cancel]; ring
  rw [he] at h
  exact hcop.dvd_of_dvd_mul_left h

/-- **Theorem R1, structural form.**  For `c` prime to 3 and `r ≥ 1`, there is `k* ≤ N` with
at most `N (1 + log₃ N) + (N + 1 − k*)·height k*` pure-reset sites through row `N`. -/
theorem twistPureResetSites_card_le {c N r : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) :
    ∃ k ≤ N, (twistPureResetSites c N r).card ≤
      N * (1 + Nat.log 3 N) + (N + 1 - k) * height k := by
  classical
  set H := 1 + Nat.log 3 N
  set S := twistPureResetSites c N r
  -- split into shallow columns and deep columns
  set Sl := S.filter fun p => p.2 ≤ H
  set Sd := S.filter fun p => ¬ p.2 ≤ H
  have hsplit : S.card = Sl.card + Sd.card := (Finset.card_filter_add_card_filter_not _).symm
  have hSl : Sl.card ≤ N * H := by
    calc Sl.card ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 H)).card := by
          apply Finset.card_le_card
          rintro ⟨n, j⟩ hp
          simp only [Sl, S, twistPureResetSites, Finset.mem_filter] at hp
          obtain ⟨⟨hs, -⟩, hj⟩ := hp
          obtain ⟨h1, h2, h3, -, -⟩ := (mem_sites (by norm_num)).mp hs
          simp only [Finset.mem_product, Finset.mem_Icc]
          omega
      _ = N * H := by simp
  -- every deep site has a deep anchor
  have hdeep : ∀ p ∈ Sd, ∃ k ≤ N, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ)^(2 + Nat.log 3 N) ∣ c * 2^k - ε ∧ k ≤ p.1 ∧
      2^(p.1 - k) * 3^r < 3^p.2 := by
    rintro ⟨n, j⟩ hp
    simp only [Sd, S, twistPureResetSites, Finset.mem_filter] at hp
    obtain ⟨⟨hs, a, ha, ε, hε, hdiv⟩, hj⟩ := hp
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    have ha' : 2^a < 3^j := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) ha
    obtain ⟨han, hanc⟩ := anchor_of_site h4 ha' hdiv
    refine ⟨n - a, by omega, ε, hε, ?_, by omega, ?_⟩
    · exact (pow_dvd_pow 3 (by omega)).trans hanc
    · have : n - (n - a) = a := by omega
      simpa [this] using ha
  by_cases hex : ∃ k ≤ N, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (3 : ℤ)^(2 + Nat.log 3 N) ∣ c * 2^k - ε
  · obtain ⟨k, hkN, ε, hε, hkdiv⟩ := hex
    refine ⟨k, hkN, ?_⟩
    have hSd : Sd.card ≤ (N + 1 - k) * height k := by
      calc Sd.card ≤ ((Finset.Icc k N) ×ˢ (Finset.Icc 1 (height k))).card := by
            apply Finset.card_le_card_of_injOn
              (fun p : ℕ × ℕ => (p.1, p.2 - height (p.1 - k) - r))
            · rintro ⟨n, j⟩ hp
              obtain ⟨k', hk'N, ε', hε', hk'div, hk'n, hpow⟩ := hdeep _ hp
              obtain ⟨rfl, -⟩ := anchor_unique hc hε' hε hk'N hkN hk'div hkdiv
              have hp' : (n, j) ∈ Sd := hp
              simp only [Sd, S, twistPureResetSites, Finset.mem_filter] at hp'
              obtain ⟨⟨hs, -⟩, -⟩ := hp'
              obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
              have hjn : j ≤ height n := Nat.le_log_of_pow_le (by decide) h4
              have hlow : height (n - k') + r < j := by
                have h5 : 3^(height (n - k')) * 3^r ≤ 2^(n - k') * 3^r :=
                  Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 (by positivity))
                have h6 : 3^(height (n - k') + r) < 3^j := by
                  rw [pow_add]; exact lt_of_le_of_lt h5 hpow
                exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h6
              have hadd := height_add_le (n - k') k'
              have hnk : n - k' + k' = n := by omega
              rw [hnk] at hadd
              simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
              omega
            · rintro ⟨n, j⟩ hp ⟨n', j'⟩ hp' he
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, he2⟩ := he
              obtain ⟨k₁, hk₁N, ε₁, hε₁, hk₁div, -, hpow₁⟩ := hdeep _ hp
              obtain ⟨k₂, hk₂N, ε₂, hε₂, hk₂div, -, hpow₂⟩ := hdeep _ hp'
              obtain ⟨hk1, -⟩ := anchor_unique hc hε₁ hε hk₁N hkN hk₁div hkdiv
              obtain ⟨hk2, -⟩ := anchor_unique hc hε₂ hε hk₂N hkN hk₂div hkdiv
              rw [hk1] at hpow₁
              rw [hk2] at hpow₂
              have hl1 : height (n - k) + r < j := by
                have h5 : 3^(height (n - k)) * 3^r ≤ 2^(n - k) * 3^r :=
                  Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 (by positivity))
                have h6 : 3^(height (n - k) + r) < 3^j := by
                  rw [pow_add]; exact lt_of_le_of_lt h5 hpow₁
                exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h6
              have hl2 : height (n - k) + r < j' := by
                have h5 : 3^(height (n - k)) * 3^r ≤ 2^(n - k) * 3^r :=
                  Nat.mul_le_mul_right _ (Nat.pow_log_le_self 3 (by positivity))
                have h6 : 3^(height (n - k) + r) < 3^j' := by
                  rw [pow_add]; exact lt_of_le_of_lt h5 hpow₂
                exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h6
              simp only [Prod.mk.injEq, true_and]
              omega
        _ = (N + 1 - k) * height k := by simp
    rw [hsplit]
    exact Nat.add_le_add hSl hSd
  · refine ⟨N, le_rfl, ?_⟩
    have hSd : Sd = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨k, hkN, ε, hε, hdiv, -⟩ := hdeep p hp
      exact hex ⟨k, hkN, ε, hε, hdiv⟩
    rw [hsplit, hSd, Finset.card_empty, add_zero]
    exact hSl.trans (Nat.le_add_right _ _)

theorem height_le_self (n : ℕ) : height n ≤ n := by
  have h1 := Nat.pow_log_le_self 3 (show 2^n ≠ 0 by positivity)
  have h2 : 2^(height n) ≤ 3^(height n) := Nat.pow_le_pow_left (by norm_num) _
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans h1)

/-- The triangle through row `N` has `Σ_{n ≤ N} height n` sites. -/
theorem sites_card_eq (N : ℕ) :
    (sites 2 3 N Set.univ).card = ∑ n ∈ Finset.Icc 1 N, height n := by
  classical
  have : sites 2 3 N Set.univ =
      Finset.map (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding
        ((Finset.Icc 1 N).sigma fun n => Finset.Icc 1 (height n)) := by
    ext ⟨n, j⟩
    simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc, Equiv.toEmbedding_apply,
      Equiv.sigmaEquivProd_apply]
    rw [mem_sites (by norm_num)]
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩
      exact ⟨⟨n, j⟩, ⟨⟨h1, h2⟩, h3, Nat.le_log_of_pow_le (by decide) h4⟩, rfl⟩
    · rintro ⟨⟨n', j'⟩, ⟨⟨h1, h2⟩, h3, h4⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨h1, h2, h3, Nat.pow_le_of_le_log (by positivity) h4, Set.mem_univ _⟩
  rw [this, Finset.card_map, Finset.card_sigma]
  simp

/-- Pairing rows `n` and `N + 1 − n`. -/
theorem mul_height_le_two_mul_sites (N : ℕ) :
    N * height (N + 1) ≤ 2 * (sites 2 3 N Set.univ).card + N := by
  rw [sites_card_eq]
  have hrefl : ∑ n ∈ Finset.Icc 1 N, height n = ∑ n ∈ Finset.Icc 1 N, height (N + 1 - n) := by
    apply Finset.sum_nbij' (fun n => N + 1 - n) (fun n => N + 1 - n)
    · intro n hn; (try simp only [Finset.mem_coe, Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hn ⊢) <;> omega
    · intro n hn; (try simp only [Finset.mem_coe, Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hn ⊢) <;> omega
    · intro n hn; (try simp only [Finset.mem_coe, Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hn) <;> omega
    · intro n hn; (try simp only [Finset.mem_coe, Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hn) <;> omega
    · intro n hn
      (try simp only [Finset.mem_coe, Finset.mem_Icc, Finset.coe_Icc, Set.mem_Icc] at hn)
      congr 1; omega
  have hterm : ∀ n ∈ Finset.Icc 1 N, height (N + 1) ≤ height n + height (N + 1 - n) + 1 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have := height_add_le n (N + 1 - n)
    have he : n + (N + 1 - n) = N + 1 := by omega
    rwa [he] at this
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Finset.sum_add_distrib] at hsum
  rw [← hrefl] at hsum
  have : N + 1 - 1 = N := by omega
  rw [this] at hsum
  linarith

/-- A row of height `height k`, repeated over `N + 1 − k` rows, is at most a quarter of the
square `(N+1)·(height (N+1) + 1)`. -/
theorem four_mul_rows_height_le (N k : ℕ) (hk : k ≤ N) :
    4 * ((N + 1 - k) * height k) ≤ (N + 1) * (height (N + 1) + 1) := by
  -- `height k · (N+1) ≤ (height (N+1) + 1) · k`
  have hlin : height k * (N + 1) ≤ (height (N + 1) + 1) * k := by
    have h1 : 3^(height k * (N + 1)) ≤ 3^((height (N + 1) + 1) * k) := by
      have a1 : 3^(height k) ≤ 2^k := Nat.pow_log_le_self 3 (by positivity)
      have a2 : 2^(N+1) < 3^(height (N + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
      calc 3^(height k * (N + 1)) = (3^(height k))^(N+1) := pow_mul _ _ _
        _ ≤ (2^k)^(N+1) := Nat.pow_le_pow_left a1 _
        _ = (2^(N+1))^k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (3^(height (N + 1) + 1))^k := Nat.pow_le_pow_left a2.le _
        _ = 3^((height (N + 1) + 1) * k) := (pow_mul _ _ _).symm
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  obtain ⟨m, hm⟩ : ∃ m, N + 1 = k + m := ⟨N + 1 - k, by omega⟩
  have hm' : N + 1 - k = m := by omega
  rw [hm']
  rw [hm] at hlin ⊢
  have hamgm : 4 * (k * m) ≤ (k + m) * (k + m) := by nlinarith [sq_nonneg ((k : ℤ) - m)]
  have hpos : 0 < k + m := by omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 4 * (m * height k) * (k + m) = 4 * m * (height k * (k + m)) := by ring
    _ ≤ 4 * m * ((height (k + m) + 1) * k) := Nat.mul_le_mul_left _ hlin
    _ = (height (k + m) + 1) * (4 * (k * m)) := by ring
    _ ≤ (height (k + m) + 1) * ((k + m) * (k + m)) := Nat.mul_le_mul_left _ hamgm
    _ = (k + m) * (height (k + m) + 1) * (k + m) := by ring

/-- **Theorem R1 for every twist (strips.md E7.3).**  For `c` prime to 3 and `r ≥ 1`, the
pure-reset sites through row `N` number at most half the triangle plus `O(N log N)`:
`4·#pure-reset ≤ 2·#sites + 4N(1 + log₃ N) + 2N + height (N+1) + 1`. -/
@[blueprint (title := "Theorem R1 for every twist: pure-reset share at most 1/2 + O(log N / N)")]
theorem four_mul_twistPureResetSites_card_le {c N r : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) :
    4 * (twistPureResetSites c N r).card ≤
      2 * (sites 2 3 N Set.univ).card + 4 * (N * (1 + Nat.log 3 N)) + 2 * N +
        height (N + 1) + 1 := by
  obtain ⟨k, hkN, hk⟩ := twistPureResetSites_card_le hc hr
  have h4 := four_mul_rows_height_le N k hkN
  have hpair := mul_height_le_two_mul_sites N
  have : (N + 1) * (height (N + 1) + 1) = N * height (N + 1) + N + height (N + 1) + 1 := by ring
  omega

end NormalNumbers.ConjecturePoolDigits
