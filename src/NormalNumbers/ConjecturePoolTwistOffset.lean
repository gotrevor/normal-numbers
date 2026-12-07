/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplify
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Anchors of small offset: Theorem R2 and the offset split of `ZoneWeight` for `c = 1`

Companion to `docs/conjecture-pool/strips.md`, E7.3 (Theorem R) and E8.4 (the node `ZoneWeight`).
A near site `(n, j)` of the twist `c` has residue `± 2^a A (mod 3^j)` with `A` odd, `3 ∤ A`; its
*anchor* is `(n - a, A, ±)` and its *offset* is `⌈log₃ A⌉`.  `ConjecturePoolTwistZones` treats
`A = 1` (pure resets, Theorem R1).  This file treats `A < 3^σ₀`.

* `resetSites c N r σ₀`: the `σ₀`-reset sites (anchor `A < 3^σ₀`); `pureReset ⊆ resetSites`.
* `TwoLogBound σ₀ N H`: `v₃(2^m A ∓ A') ≤ H` for distinct odd `A, A' < 3^σ₀` prime to 3 and
  `1 ≤ m ≤ N`.  `twoLogBound_one`: at `σ₀ = 1` it holds vacuously.
* `BugeaudLaurentThree`: the cited p-adic two-logarithm bound (Bugeaud-Laurent 1996, Théorème 3,
  specialized to `p = 3`, `α₁ = 2`, `α₂ = ±A'/A`); `twoLogBound_of_bugeaudLaurent` turns it into
  `TwoLogBound σ₀ N (60 σ₀ (log₂ N + 12)²)`.
* `resetSites_card_le`: **Theorem R2**, the reset ceiling: `#resetSites ≤ max_k height k (N+1-k)
  + (N+1) max(H, σ₀, 1 + log₃ N)`, the same leading term as R1.
* `resetSites_one_card_le`: for `c = 1` there is no deep anchor at all, so
  `#resetSites 1 ≤ (N+1) max(H, σ₀, 1 + log₃ N)`; `pureReset_one_card_le` is the unconditional case.
* `HighOffsetZoneWeight σ₀`: the named Prop that the near sites of the powers of two which are not
  `σ₀(N)`-reset carry a vanishing share.
* `zoneWeight_one_iff_highOffset_one` (unconditional) and
  `zoneWeight_one_iff_highOffset_bugeaudLaurent` (from the cited bound, with
  `σ₀(N) = N / (log₂ N + 12)³`): **`ZoneWeight (natDigits 1)` is exactly the high-offset statement.**
* `exists_dual_reset`: the archimedean dual of a reset, `A = ⌊3^s / 2^t⌋ + 1` has
  `A 2^t mod 3^s < 2^t`.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistOffset

open TwistReset TwistZones TwistAmplify Filter

/-! ### Reset sites of small offset -/

/-- `σ₀`-reset sites: the residue is `± 2^a A` modulo `3^j` with `A` odd, `3 ∤ A`, `A < 3^σ₀`,
and `2^a A 3^r < 3^j`. -/
noncomputable def resetSites (c N r σ₀ : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => ∃ a A : ℕ, Odd A ∧ ¬ 3 ∣ A ∧ A < 3^σ₀ ∧
    2^a * A * 3^r < 3^p.2 ∧
    (((c : ℤ) * 2^p.1 ≡ 2^a * A [ZMOD 3^p.2]) ∨ ((c : ℤ) * 2^p.1 ≡ -(2^a * A) [ZMOD 3^p.2]))

/-- Pure resets are the `A = 1` reset sites. -/
theorem pureReset_subset_resetSites (c N r : ℕ) {σ₀ : ℕ} (hσ : 1 ≤ σ₀) :
    pureReset c N r ⊆ resetSites c N r σ₀ := by
  classical
  intro p hp
  simp only [pureReset, resetSites, Finset.mem_filter] at hp ⊢
  obtain ⟨hs, a, ha, hmod⟩ := hp
  refine ⟨hs, a, 1, odd_one, by norm_num, Nat.one_lt_pow (by omega) (by norm_num),
    by simpa using ha, ?_⟩
  simpa using hmod

/-- The two-logarithm bound at scale `(σ₀, N)` with ceiling `H`: for distinct odd `A, A' < 3^σ₀`
prime to 3 and `1 ≤ m ≤ N`, `3^d ∣ 2^m A ∓ A'` forces `d ≤ H`. -/
def TwoLogBound (σ₀ N H : ℕ) : Prop :=
  ∀ m A A' d : ℕ, 1 ≤ m → m ≤ N → Odd A → Odd A' → ¬ 3 ∣ A → ¬ 3 ∣ A' → A < 3^σ₀ → A' < 3^σ₀ →
    A ≠ A' → ∀ s : ℤ, (s = 1 ∨ s = -1) → (3:ℤ)^d ∣ 2^m * A - s * A' → d ≤ H

/-- At `σ₀ = 1` the only admissible `A` is `1`, so the bound is vacuous. -/
theorem twoLogBound_one (N H : ℕ) : TwoLogBound 1 N H := by
  intro m A A' d _ _ hA hA' _ _ hAσ hA'σ hne
  exfalso
  obtain ⟨k, hk⟩ := hA
  obtain ⟨k', hk'⟩ := hA'
  rw [pow_one] at hAσ hA'σ
  omega

/-- At `σ₀ = 0` there is no admissible `A`. -/
theorem twoLogBound_zero (N H : ℕ) : TwoLogBound 0 N H := by
  intro m A A' d _ _ hA _ _ _ hAσ _ _
  exfalso
  obtain ⟨k, hk⟩ := hA
  rw [pow_zero] at hAσ
  omega

/-! ### Anchors -/

/-- Cancelling `2^a` (as in `TwistZones`). -/
private theorem anchor_of_site' {c n j a : ℕ} {ε : ℤ} (han : a ≤ n)
    (h : (c : ℤ) * 2^n ≡ ε * 2^a [ZMOD 3^j]) : (c : ℤ) * 2^(n-a) ≡ ε [ZMOD 3^j] := by
  have h32 : IsCoprime (3:ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hcop : IsCoprime ((3:ℤ)^j) ((2:ℤ)^a) := IsCoprime.pow h32
  rw [Int.modEq_iff_dvd] at h ⊢
  have hpow : (2:ℤ)^n = 2^(n-a) * 2^a := by rw [← pow_add, Nat.sub_add_cancel han]
  have e : ε * 2^a - (c:ℤ) * 2^n = (ε - (c:ℤ) * 2^(n-a)) * 2^a := by
    rw [hpow]; ring
  rw [e] at h
  exact hcop.dvd_of_dvd_mul_right h

/-- A site whose residue is below `3^j / (2^m 3^r)` sits above column `height m + r`. -/
private theorem col_lower' {m r j : ℕ} (h : 2^m * 3^r < 3^j) : height m + r < j := by
  have h1 : 3^(height m) ≤ 2^m := Nat.pow_log_le_self 3 (by positivity)
  have h2 : 3^(height m + r) < 3^j :=
    calc 3^(height m + r) = 3^(height m) * 3^r := pow_add 3 _ _
      _ ≤ 2^m * 3^r := Nat.mul_le_mul_right _ h1
      _ < 3^j := h
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- `height` is subadditive up to one. -/
private theorem height_add_le' (s t : ℕ) : height (s+t) ≤ height s + height t + 1 := by
  have h1 : 2^s < 3^(height s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^s)
  have h2 : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
  have h3 : 2^(s+t) < 3^(height s + height t + 2) := by
    calc 2^(s+t) = 2^s * 2^t := pow_add 2 s t
      _ ≤ 3^(height s + 1) * 2^t := Nat.mul_le_mul_right _ h1.le
      _ < 3^(height s + 1) * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 3^(height s + height t + 2) := by ring
  have h4 : height (s+t) < height s + height t + 2 := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

/-- Every reset site has an anchor `(k, A, ε)` with `k ≤ n` and depth at least `j`. -/
private theorem exists_reset_anchor {c N r σ₀ : ℕ} {p : ℕ × ℕ} (hp : p ∈ resetSites c N r σ₀) :
    ∃ (k A : ℕ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ Odd A ∧ ¬ 3 ∣ A ∧ A < 3^σ₀ ∧ k ≤ p.1 ∧ p.1 ≤ N ∧
      1 ≤ p.2 ∧ 3^p.2 ≤ 2^p.1 ∧ 2^(p.1-k) * 3^r < 3^p.2 ∧
      (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^p.2] := by
  classical
  obtain ⟨n, j⟩ := p
  simp only [resetSites, Finset.mem_filter] at hp
  obtain ⟨hs, a, A, hA, h3, hAσ, ha, hmod⟩ := hp
  obtain ⟨hn1, hnN, hj1, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
  have hA1 : 1 ≤ A := hA.pos
  have ha' : 2^a * 3^r < 3^j := by
    refine lt_of_le_of_lt ?_ ha
    calc 2^a * 3^r = 2^a * 1 * 3^r := by ring
      _ ≤ 2^a * A * 3^r := by gcongr
  have h2a : 2^a < 2^n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) (lt_of_lt_of_le ha' hpow)
  have han : a < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2a
  have hk : n - (n - a) = a := by omega
  rcases hmod with h | h
  · refine ⟨n - a, A, 1, Or.inl rfl, hA, h3, hAσ, Nat.sub_le _ _, hnN, hj1, hpow, ?_, ?_⟩
    · show 2^(n - (n - a)) * 3^r < 3^j
      rw [hk]; exact ha'
    · show (c : ℤ) * 2^(n - a) ≡ 1 * A [ZMOD 3^j]
      apply anchor_of_site' han.le
      have e : (1 * (A:ℤ)) * 2^a = 2^a * A := by ring
      rw [e]; exact h
  · refine ⟨n - a, A, -1, Or.inr rfl, hA, h3, hAσ, Nat.sub_le _ _, hnN, hj1, hpow, ?_, ?_⟩
    · show 2^(n - (n - a)) * 3^r < 3^j
      rw [hk]; exact ha'
    · show (c : ℤ) * 2^(n - a) ≡ -1 * A [ZMOD 3^j]
      apply anchor_of_site' han.le
      have e : (-1 * (A:ℤ)) * 2^a = -(2^a * A) := by ring
      rw [e]; exact h

/-- Two anchors in different rows `k < k' ≤ N` cannot both be deeper than `max(H, 1 + log₃ N)`:
equal `A` is lifting the exponent, distinct `A` is the two-logarithm bound. -/
private theorem deep_anchor_lt {c k k' N σ₀ H A A' d : ℕ} {ε ε' : ℤ} (hTL : TwoLogBound σ₀ N H)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hA : Odd A) (hA' : Odd A')
    (h3 : ¬ 3 ∣ A) (h3' : ¬ 3 ∣ A') (hAσ : A < 3^σ₀) (hA'σ : A' < 3^σ₀)
    (hkk : k < k') (hk' : k' ≤ N) (hd : H < d) (hdl : 1 + Nat.log 3 N < d)
    (h : (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^d]) (h' : (c : ℤ) * 2^k' ≡ ε' * A' [ZMOD 3^d]) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
  have hm : 1 ≤ m := by omega
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : ε * A * 2^m ≡ ε' * A' [ZMOD 3^d] := by
    have e : (c:ℤ) * 2^(k+m) = (c:ℤ) * 2^k * 2^m := by rw [pow_add, mul_assoc]
    rw [e] at h'
    exact (h.mul_right (2^m)).symm.trans h'
  have h2 : (2:ℤ)^m * A ≡ (ε * ε') * A' [ZMOD 3^d] := by
    have h4 := h1.mul_left ε
    have e1 : ε * (ε * A * 2^m) = (2:ℤ)^m * A := by
      calc ε * (ε * A * 2^m) = (ε * ε) * (2^m * A) := by ring
        _ = 2^m * A := by rw [hsq, one_mul]
    have e2 : ε * (ε' * A') = (ε * ε') * A' := by ring
    rw [e1, e2] at h4
    exact h4
  have hdvd : (3:ℤ)^d ∣ 2^m * A - (ε * ε') * A' := h2.symm.dvd
  have hs : ε * ε' = 1 ∨ ε * ε' = -1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  have hlog : Nat.log 3 m ≤ Nat.log 3 N := Nat.log_mono_right (by omega)
  by_cases hAA : A = A'
  · subst hAA
    have hc : Nat.Coprime 3 A := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
    have hcop : IsCoprime ((3:ℤ)^d) (A:ℤ) := by
      have : IsCoprime ((3:ℕ):ℤ) (A:ℤ) := Nat.isCoprime_iff_coprime.2 hc
      exact (by exact_mod_cast this : IsCoprime (3:ℤ) (A:ℤ)).pow_left
    have e : (2:ℤ)^m * A - (ε * ε') * A = (2^m - ε * ε') * A := by ring
    rw [e] at hdvd
    have hd2 : (3:ℤ)^d ∣ 2^m - ε * ε' := hcop.dvd_of_dvd_mul_right hdvd
    rcases hs with hs | hs
    · rw [hs] at hd2
      have hle : 1 ≤ 2^m := Nat.one_le_two_pow
      have hd' : 3^d ∣ 2^m - 1 := by zify [hle]; exact hd2
      have := three_pow_dvd_two_pow_sub_one_le hm hd'
      omega
    · rw [hs, sub_neg_eq_add] at hd2
      have hd' : 3^d ∣ 2^m + 1 := by zify; exact hd2
      have := three_pow_dvd_two_pow_add_one_le hd'
      omega
  · have := hTL m A A' d hm (by omega) hA hA' h3 h3' hAσ hA'σ hAA (ε * ε') hs hdvd
    omega

/-- Two anchors in the same row deeper than `σ₀` coincide. -/
private theorem deep_anchor_eq {c k σ₀ A A' d : ℕ} {ε ε' : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hA : Odd A) (hA' : Odd A')
    (hAσ : A < 3^σ₀) (hA'σ : A' < 3^σ₀) (hd : σ₀ < d)
    (h : (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^d]) (h' : (c : ℤ) * 2^k ≡ ε' * A' [ZMOD 3^d]) :
    A = A' ∧ ε = ε' := by
  have hdvd : (3:ℤ)^d ∣ ε' * A' - ε * A := (h.symm.trans h').dvd
  have hX : (0:ℤ) < 3^σ₀ := by positivity
  have h3 : (3:ℤ) ≤ 3^(d-σ₀) := by
    calc (3:ℤ) = 3^1 := by norm_num
      _ ≤ 3^(d-σ₀) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM : (2:ℤ) * 3^σ₀ < 3^d := by
    calc (2:ℤ) * 3^σ₀ < 3 * 3^σ₀ := by linarith
      _ ≤ 3^(d-σ₀) * 3^σ₀ := mul_le_mul_of_nonneg_right h3 hX.le
      _ = 3^d := by rw [← pow_add]; congr 1; omega
  have hAσ' : (A:ℤ) < 3^σ₀ := by exact_mod_cast hAσ
  have hA'σ' : (A':ℤ) < 3^σ₀ := by exact_mod_cast hA'σ
  have hA0 : (0:ℤ) < A := by exact_mod_cast hA.pos
  have hA0' : (0:ℤ) < A' := by exact_mod_cast hA'.pos
  have habs : |ε' * A' - ε * A| < 3^d := by
    rw [abs_lt]
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
  rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
  · exact ⟨by omega, rfl⟩
  · exfalso; omega
  · exfalso; omega
  · exact ⟨by omega, rfl⟩

/-- Deep anchors are unique: two anchors of depth `> max(H, σ₀, 1 + log₃ N)` in rows `≤ N`
coincide. -/
private theorem deep_anchor_unique {c k k' N σ₀ H A A' d : ℕ} {ε ε' : ℤ}
    (hTL : TwoLogBound σ₀ N H)
    (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1) (hA : Odd A) (hA' : Odd A')
    (h3 : ¬ 3 ∣ A) (h3' : ¬ 3 ∣ A') (hAσ : A < 3^σ₀) (hA'σ : A' < 3^σ₀)
    (hk : k ≤ N) (hk' : k' ≤ N) (hd : max H (max σ₀ (1 + Nat.log 3 N)) < d)
    (h : (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^d]) (h' : (c : ℤ) * 2^k' ≡ ε' * A' [ZMOD 3^d]) :
    k = k' ∧ A = A' ∧ ε = ε' := by
  simp only [max_lt_iff] at hd
  obtain ⟨hdH, hdσ, hdl⟩ := hd
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact (deep_anchor_lt hTL hε hε' hA hA' h3 h3' hAσ hA'σ hlt hk' hdH hdl h h').elim
  · subst heq
    exact ⟨rfl, deep_anchor_eq hε hε' hA hA' hAσ hA'σ hdσ h h'⟩
  · exact (deep_anchor_lt hTL hε' hε hA' hA h3' h3 hA'σ hAσ hgt hk hdH hdl h' h).elim

/-! ### Theorem R2 -/

/-- **Theorem R2** (E7.3): the reset ceiling for anchors of small offset.  Given the two-logarithm
bound `H`, the `σ₀`-reset sites through row `N` number at most `θN²/4 + (N+1) max(H, σ₀, 1 + log₃ N)`
asymptotically: half the triangle plus the shallow columns.  At `σ₀ = 1` this is Theorem R1. -/
@[blueprint (title := "Theorem R2: the reset ceiling for anchors of small offset, from a two-logarithm bound")]
theorem resetSites_card_le (c N r σ₀ H : ℕ) (hr : 1 ≤ r) (hTL : TwoLogBound σ₀ N H) :
    (resetSites c N r σ₀).card ≤
      (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) +
        (N+1) * max H (max σ₀ (1 + Nat.log 3 N)) := by
  classical
  obtain ⟨H', hH'⟩ : ∃ H', H' = max H (max σ₀ (1 + Nat.log 3 N)) := ⟨_, rfl⟩
  rw [← hH']
  -- shallow sites: columns `j ≤ H'`
  have hshallow : ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => ¬ H' < p.2).card ≤ (N+1) * H' := by
    have hsub : ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => ¬ H' < p.2) ⊆
        Finset.range (N+1) ×ˢ Finset.Icc 1 H' := by
      intro p hp
      obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, A, ε, -, -, -, -, -, hN, hj1, -, -, -⟩ := exists_reset_anchor hpP
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hj1, by omega⟩⟩
    calc ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => ¬ H' < p.2).card
        ≤ (Finset.range (N+1) ×ˢ Finset.Icc 1 H').card := Finset.card_le_card hsub
      _ = (N+1) * H' := by
          rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
  -- deep sites: columns `j > H'`; they share one anchor
  have hdeep : ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2).card ≤
      (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) := by
    rcases Finset.eq_empty_or_nonempty ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2)
      with he | ⟨p0, hp0⟩
    · rw [he, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨hp0P, hp0H⟩ := Finset.mem_filter.mp hp0
    obtain ⟨k0, A0, ε0, hε0, hA0, h30, hA0σ, hk0n, hn0N, -, -, -, hmod0⟩ :=
      exists_reset_anchor hp0P
    have hm0 : (c : ℤ) * 2^k0 ≡ ε0 * A0 [ZMOD 3^(H'+1)] :=
      Int.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hmod0
    have hanchor : ∀ p ∈ (resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2,
        k0 ≤ p.1 ∧ p.1 ≤ N ∧ 3^p.2 ≤ 2^p.1 ∧ 2^(p.1-k0) * 3^r < 3^p.2 := by
      intro p hp
      obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, A, ε, hε, hA, h3, hAσ, hkn, hnN, -, hpow, hlt, hmod⟩ := exists_reset_anchor hpP
      have hm : (c : ℤ) * 2^k ≡ ε * A [ZMOD 3^(H'+1)] :=
        Int.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hmod
      obtain ⟨hk, -, -⟩ := deep_anchor_unique hTL hε hε0 hA hA0 h3 h30 hAσ hA0σ (by omega)
        (by omega) (by rw [← hH']; omega) hm hm0
      subst hk
      exact ⟨hkn, hnN, hpow, hlt⟩
    have hcount : ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2).card ≤
        (Finset.Icc k0 N ×ˢ Finset.Icc 1 (height k0)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 - (height (p.1-k0) + r)))
      · intro p hp
        obtain ⟨hk, hN, hpow, hlt⟩ := hanchor p hp
        have hlow := col_lower' hlt
        have hup : p.2 ≤ height p.1 := Nat.le_log_of_pow_le (by decide) hpow
        have hadd := height_add_le' (p.1-k0) k0
        rw [Nat.sub_add_cancel hk] at hadd
        refine Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk, hN⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩)
        · show 1 ≤ p.2 - (height (p.1-k0) + r)
          omega
        · show p.2 - (height (p.1-k0) + r) ≤ height k0
          omega
      · intro p hp q hq he
        obtain ⟨-, -, -, hlt⟩ := hanchor p hp
        obtain ⟨-, -, -, hlt'⟩ := hanchor q hq
        have hlow := col_lower' hlt
        have hlow' := col_lower' hlt'
        simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        rw [h1] at h2 hlow
        exact Prod.ext h1 (by omega)
    calc ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2).card
        ≤ (Finset.Icc k0 N ×ˢ Finset.Icc 1 (height k0)).card := hcount
      _ = height k0 * (N+1-k0) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_comm]
      _ ≤ (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) :=
          Finset.le_sup (f := fun k => height k * (N+1-k)) (Finset.mem_range.mpr (by omega))
  calc (resetSites c N r σ₀).card
      = ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => H' < p.2).card +
        ((resetSites c N r σ₀).filter fun p : ℕ × ℕ => ¬ H' < p.2).card :=
        (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => H' < p.2)).symm
    _ ≤ (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) + (N+1) * H' :=
        Nat.add_le_add hdeep hshallow

/-- For the powers of two the deep anchor is `(0, 1, +)`, which owns no site, so every reset site
lies in the shallow columns `j ≤ max(H, σ₀, 1 + log₃ N)`. -/
@[blueprint (title := "For the powers of two, reset sites of small offset lie in the bottom columns")]
theorem resetSites_one_card_le (N r σ₀ H : ℕ) (hTL : TwoLogBound σ₀ N H) :
    (resetSites 1 N r σ₀).card ≤ (N+1) * max H (max σ₀ (1 + Nat.log 3 N)) := by
  classical
  obtain ⟨H', hH'⟩ : ∃ H', H' = max H (max σ₀ (1 + Nat.log 3 N)) := ⟨_, rfl⟩
  rw [← hH']
  have hsub : resetSites 1 N r σ₀ ⊆ Finset.range (N+1) ×ˢ Finset.Icc 1 H' := by
    intro p hp
    obtain ⟨k, A, ε, hε, hA, h3, hAσ, hkn, hnN, hj1, hpow, hlt, hmod⟩ := exists_reset_anchor hp
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hj1, ?_⟩⟩
    by_contra hjH
    push_neg at hjH
    have hσ1 : 1 ≤ σ₀ := by
      rcases Nat.eq_zero_or_pos σ₀ with h0 | h0
      · rw [h0, pow_zero] at hAσ
        have := hA.pos
        omega
      · exact h0
    have h1 : (1:ℕ) < 3^σ₀ := Nat.one_lt_pow (by omega) (by norm_num)
    have hm1 : ((1:ℕ) : ℤ) * 2^0 ≡ (1:ℤ) * ((1:ℕ):ℤ) [ZMOD 3^p.2] := by simp [Int.ModEq]
    obtain ⟨hk0, hA1, -⟩ := deep_anchor_unique hTL hε (Or.inl rfl) hA odd_one h3 (by norm_num)
      hAσ h1 (by omega) (Nat.zero_le N) (by rw [← hH']; omega) hmod hm1
    subst hk0
    have hlt' : 2^p.1 * 3^r < 3^p.2 := by simpa using hlt
    have h2 : 2^p.1 ≤ 2^p.1 * 3^r := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  calc (resetSites 1 N r σ₀).card ≤ (Finset.range (N+1) ×ˢ Finset.Icc 1 H').card :=
        Finset.card_le_card hsub
    _ = (N+1) * H' := by
        rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]

/-- E7.3, "for `c = 1` the deep anchor contributes nothing": the pure-reset sites of the powers of
two number at most `(N+1)(1 + log₃ N)`, a share `O(log N / N)`.  Unconditional. -/
theorem pureReset_one_card_le (N r : ℕ) :
    (pureReset 1 N r).card ≤ (N+1) * (1 + Nat.log 3 N) := by
  have h := (Finset.card_le_card (pureReset_subset_resetSites 1 N r (le_refl 1))).trans
    (resetSites_one_card_le N r 1 0 (twoLogBound_one N 0))
  have e : max 0 (max 1 (1 + Nat.log 3 N)) = 1 + Nat.log 3 N := by
    rw [max_eq_right (by omega : 1 ≤ 1 + Nat.log 3 N), max_eq_right (Nat.zero_le _)]
  rwa [e] at h

/-! ### The cited two-logarithm bound -/

/-- **Bugeaud-Laurent, Théorème 3, specialized** (cited, not proved here; a named hypothesis).

Source: Y. Bugeaud, M. Laurent, *Minoration effective de la distance p-adique entre puissances de
nombres algébriques*, J. Number Theory 61 (1996) 311-342, DOI 10.1006/jnth.1996.0152, Théorème 3
(constants as printed in §2 of the authors' preprint).  For multiplicatively independent `α₁, α₂ ∈ U_v`,
`Λ = α₁^(b₁) - α₂^(b₂)`, `b₁, b₂ ≥ 1`:
`v(Λ) ≤ (24 p g / ((p-1)(log p)⁴)) D⁴ max{log b' + log log p + 0.4, 10 log p / D, 10}² log A₁ log A₂`.

Specialization (E7.3 of `strips.md`): `p = 3`, `α₁ = 2`, `b₁ = m`, `α₂ = s A'/A`, `b₂ = 1`;
`D = 1`; `g = 2` (both are `≡ ±1 mod 3`); `log A₁ = log 3`; `log A₂ = σ₀ log 3` (as
`h(A'/A) < σ₀ log 3`); `b' = m/(σ₀ log 3) + 1/log 3 ≤ (N+1)/log 3`, so
`log b' + log log 3 + 0.4 ≤ log(N+1) + 0.5`; the constant is `72/(log 3)² < 60`.  For odd `A ≠ A'`,
`2` and `±A'/A` are multiplicatively independent, and `v₃(2^m A - s A') = v(Λ)` as `3 ∤ A`.

Faithfulness: this Prop is a special case of the printed theorem (weaker than it), modulo the
arithmetic of the specialization above.  The step most in need of an expert check is the
normalisation of `D` and `g` in the preprint against the published version. -/
def BugeaudLaurentThree : Prop :=
  ∀ σ₀ N m A A' d : ℕ, ∀ s : ℤ, 1 ≤ σ₀ → 1 ≤ m → m ≤ N → (s = 1 ∨ s = -1) →
    Odd A → Odd A' → ¬ 3 ∣ A → ¬ 3 ∣ A' → A < 3^σ₀ → A' < 3^σ₀ → A ≠ A' →
    (3:ℤ)^d ∣ 2^m * A - s * A' →
    (d : ℝ) ≤ 60 * σ₀ * (max (Real.log ((N:ℝ) + 1) + 1/2) 11)^2

/-- `log (N+1) ≤ log₂ N + 1`. -/
private theorem log_succ_le (N : ℕ) : Real.log ((N:ℝ) + 1) ≤ (Nat.log 2 N : ℝ) + 1 := by
  have h1 : N + 1 ≤ 2^(Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h1r : (N:ℝ) + 1 ≤ 2^(Nat.log 2 N + 1) := by exact_mod_cast h1
  have h2 := Real.log_le_log (by positivity) h1r
  rw [Real.log_pow] at h2
  have h3 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    linarith
  have h4 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by positivity
  push_cast at h2
  nlinarith

/-- The cited bound in natural-number form: `TwoLogBound σ₀ N (60 σ₀ (log₂ N + 12)²)`. -/
theorem twoLogBound_of_bugeaudLaurent (hBL : BugeaudLaurentThree) (σ₀ N : ℕ) :
    TwoLogBound σ₀ N (60 * (σ₀ * (Nat.log 2 N + 12)^2)) := by
  rcases Nat.eq_zero_or_pos σ₀ with h0 | hσ
  · subst h0
    exact twoLogBound_zero N _
  intro m A A' d hm hmN hA hA' h3 h3' hAσ hA'σ hne s hs hdvd
  have h := hBL σ₀ N m A A' d s hσ hm hmN hs hA hA' h3 h3' hAσ hA'σ hne hdvd
  have hlog := log_succ_le N
  have hL0 : (0:ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  have hmax : max (Real.log ((N:ℝ) + 1) + 1/2) 11 ≤ (Nat.log 2 N : ℝ) + 12 :=
    max_le (by linarith) (by linarith)
  have hmax0 : (0:ℝ) ≤ max (Real.log ((N:ℝ) + 1) + 1/2) 11 :=
    le_trans (by norm_num) (le_max_right _ _)
  have hsq : (max (Real.log ((N:ℝ) + 1) + 1/2) 11)^2 ≤ ((Nat.log 2 N : ℝ) + 12)^2 :=
    pow_le_pow_left₀ hmax0 hmax 2
  have hσ0 : (0:ℝ) ≤ (σ₀:ℝ) := Nat.cast_nonneg _
  have hfin : (d:ℝ) ≤ 60 * ((σ₀:ℝ) * ((Nat.log 2 N : ℝ) + 12)^2) := by
    calc (d:ℝ) ≤ 60 * σ₀ * (max (Real.log ((N:ℝ) + 1) + 1/2) 11)^2 := h
      _ ≤ 60 * σ₀ * ((Nat.log 2 N : ℝ) + 12)^2 := by
          apply mul_le_mul_of_nonneg_left hsq; positivity
      _ = 60 * ((σ₀:ℝ) * ((Nat.log 2 N : ℝ) + 12)^2) := by ring
  exact_mod_cast hfin

/-! ### The offset split of `ZoneWeight` for `c = 1` -/

/-- **High-offset zone weight for the powers of two** (named Prop, not asserted).  The near sites
through row `N` that are not `σ₀(N)`-reset carry a vanishing share.  Up to the boundary sites
`j = r`, these are the near sites whose anchor `2^k ≡ ± A (mod 3^j)` has `A ≥ 3^σ₀(N)`: zero (or
two) blocks of length `≥ r` inside the integers `2^k` that begin at ternary position `≥ σ₀(N)`.
The Prop weakens as `σ₀` grows.  By `zoneWeight_one_iff_highOffset_one` it is equivalent to
`ZoneWeight (natDigits 1)` at `σ₀ = 1`, and by `zoneWeight_one_iff_highOffset_bugeaudLaurent`, given
the cited bound, at `σ₀(N) = N / (log₂ N + 12)³`.  Believed true (it is implied by normality of the
triangle of the powers of two); no mechanism is known (E8.4). -/
def HighOffsetZoneWeight (σ₀ : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop,
    ((nearSites 1 N r \ resetSites 1 N r (σ₀ N)).card : ℝ) ≤ ε * (sites 2 3 N Set.univ).card

/-- `(N+1)(N-3) ≤ 4 #sites`. -/
private theorem card_sites_lower (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤ 2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-- A sublinear row budget is negligible against the triangle. -/
private theorem small_of_sublinear {f : ℕ → ℕ}
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, (f N : ℝ) ≤ δ * N) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      (((N+1) * f N : ℕ) : ℝ) ≤ ε * ((sites 2 3 N Set.univ).card : ℝ) := by
  intro ε hε
  filter_upwards [hf (ε/8) (by positivity), eventually_ge_atTop 6] with N hN hN6
  have hS := card_sites_lower N
  have hN6' : (6:ℝ) ≤ N := by exact_mod_cast hN6
  push_cast
  have h1 : ((N:ℝ) + 1) * (f N : ℝ) ≤ ((N:ℝ) + 1) * (ε/8 * N) :=
    mul_le_mul_of_nonneg_left hN (by positivity)
  have h2 : ((N:ℝ) + 1) * (ε/8 * N) ≤ ε * (((N:ℝ) + 1) * ((N:ℝ) - 3) / 4) := by
    have h5 : (N:ℝ) / 2 ≤ N - 3 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ ε * ((N:ℝ) + 1))]
  have h3 : ε * (((N:ℝ) + 1) * ((N:ℝ) - 3) / 4) ≤ ε * ((sites 2 3 N Set.univ).card : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hε.le
    linarith
  linarith

/-- `log₂ N + K ≤ δ N` eventually. -/
private theorem natLog_add_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (Nat.log 2 N : ℝ) + K ≤ δ * N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (c := δ * Real.log 2 / 2) (by positivity)
  filter_upwards [hlo, eventually_ge_atTop (⌈2 * |K| / δ⌉₊)] with N hN hNK
  have h1 : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    have := Real.natLog_le_logb N 2
    simpa [Real.logb] using this
  have h2 : Real.log N ≤ δ * Real.log 2 / 2 * N := by
    have h := hN
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, Nat.abs_cast] at h
    exact (le_abs_self _).trans h
  have h3 : Real.log N / Real.log 2 ≤ δ / 2 * N := by
    rw [div_le_iff₀ hlog2]
    have e : δ / 2 * (N:ℝ) * Real.log 2 = δ * Real.log 2 / 2 * N := by ring
    linarith
  have h4 : K ≤ δ / 2 * N := by
    have hc : 2 * |K| / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNK)
    have : 2 * |K| ≤ N * δ := (div_le_iff₀ hδ).1 hc
    linarith [le_abs_self K]
  linarith

/-- The split: a two-logarithm bound whose shallow-column budget is sublinear reduces
`ZoneWeight (natDigits 1)` to the high-offset statement. -/
theorem zoneWeight_one_of_highOffset {σ₀ H : ℕ → ℕ}
    (hTL : ∀ᶠ N in atTop, TwoLogBound (σ₀ N) N (H N))
    (hsub : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
      ((max (H N) (max (σ₀ N) (1 + Nat.log 3 N)) : ℕ) : ℝ) ≤ δ * N)
    (hHO : HighOffsetZoneWeight σ₀) : ZoneWeight (natDigits 1) := by
  intro ε hε
  obtain ⟨r, hr, hev⟩ := hHO (ε/2) (by positivity)
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, hTL,
    small_of_sublinear (f := fun N => max (H N) (max (σ₀ N) (1 + Nat.log 3 N))) hsub (ε/2)
      (by positivity)] with N hN hT hS
  rw [digitsVal_natDigits, nearSites_mod]
  have hc := resetSites_one_card_le N r (σ₀ N) (H N) hT
  have hsplit : (nearSites 1 N r).card ≤ (nearSites 1 N r \ resetSites 1 N r (σ₀ N)).card +
      (resetSites 1 N r (σ₀ N)).card := Finset.card_le_card_sdiff_add_card
  have hsplit' : ((nearSites 1 N r).card : ℝ) ≤
      ((nearSites 1 N r \ resetSites 1 N r (σ₀ N)).card : ℝ) +
        ((resetSites 1 N r (σ₀ N)).card : ℝ) := by exact_mod_cast hsplit
  have hc' : ((resetSites 1 N r (σ₀ N)).card : ℝ) ≤
      (((N+1) * max (H N) (max (σ₀ N) (1 + Nat.log 3 N)) : ℕ) : ℝ) := by exact_mod_cast hc
  linarith

/-- The other direction is monotonicity: the high-offset sites are near sites. -/
theorem highOffset_of_zoneWeight_one (σ₀ : ℕ → ℕ) (hZ : ZoneWeight (natDigits 1)) :
    HighOffsetZoneWeight σ₀ := by
  intro ε hε
  obtain ⟨r, hr, hev⟩ := hZ ε hε
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev] with N hN
  rw [digitsVal_natDigits, nearSites_mod] at hN
  have h : (nearSites 1 N r \ resetSites 1 N r (σ₀ N)).card ≤ (nearSites 1 N r).card :=
    Finset.card_le_card Finset.sdiff_subset
  have h' : ((nearSites 1 N r \ resetSites 1 N r (σ₀ N)).card : ℝ) ≤ ((nearSites 1 N r).card : ℝ) := by
    exact_mod_cast h
  linarith

/-- **`ZoneWeight` for the powers of two is a statement about high offsets** (unconditional form):
removing the pure resets changes nothing. -/
@[blueprint (title := "ZoneWeight for the powers of two is equivalent to its high-offset part (offset ≥ 1)")]
theorem zoneWeight_one_iff_highOffset_one :
    ZoneWeight (natDigits 1) ↔ HighOffsetZoneWeight (fun _ => 1) := by
  refine ⟨highOffset_of_zoneWeight_one _, fun h => ?_⟩
  refine zoneWeight_one_of_highOffset (σ₀ := fun _ => 1) (H := fun _ => 0)
    (Eventually.of_forall fun N => twoLogBound_one N 0) ?_ h
  intro δ hδ
  filter_upwards [natLog_add_le 1 hδ] with N hN
  show ((max 0 (max 1 (1 + Nat.log 3 N)) : ℕ) : ℝ) ≤ δ * N
  have hl : Nat.log 3 N ≤ Nat.log 2 N := Nat.log_anti_left (by norm_num) (by norm_num)
  have hm : max 0 (max 1 (1 + Nat.log 3 N)) ≤ Nat.log 2 N + 1 :=
    max_le (Nat.zero_le _) (max_le (by omega) (by omega))
  have hm' : ((max 0 (max 1 (1 + Nat.log 3 N)) : ℕ) : ℝ) ≤ (Nat.log 2 N : ℝ) + 1 := by
    exact_mod_cast hm
  linarith

/-- Under the cited bound, any `σ₀` with `σ₀ (log₂ N + 12)² = o(N)` is admissible. -/
theorem zoneWeight_one_of_highOffset_of_bugeaudLaurent (hBL : BugeaudLaurentThree) {σ₀ : ℕ → ℕ}
    (hσ : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, ((σ₀ N * (Nat.log 2 N + 12)^2 : ℕ) : ℝ) ≤ δ * N)
    (hHO : HighOffsetZoneWeight σ₀) : ZoneWeight (natDigits 1) := by
  refine zoneWeight_one_of_highOffset (H := fun N => 60 * (σ₀ N * (Nat.log 2 N + 12)^2))
    (Eventually.of_forall fun N => twoLogBound_of_bugeaudLaurent hBL (σ₀ N) N) ?_ hHO
  intro δ hδ
  filter_upwards [hσ (δ/122) (by positivity), natLog_add_le 1 (by positivity : 0 < δ/2)]
    with N h1 h2
  show ((max (60 * (σ₀ N * (Nat.log 2 N + 12)^2)) (max (σ₀ N) (1 + Nat.log 3 N)) : ℕ) : ℝ) ≤ δ * N
  have hl : Nat.log 3 N ≤ Nat.log 2 N := Nat.log_anti_left (by norm_num) (by norm_num)
  have hs : σ₀ N ≤ σ₀ N * (Nat.log 2 N + 12)^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hm : max (60 * (σ₀ N * (Nat.log 2 N + 12)^2)) (max (σ₀ N) (1 + Nat.log 3 N)) ≤
      61 * (σ₀ N * (Nat.log 2 N + 12)^2) + (Nat.log 2 N + 1) :=
    max_le (by omega) (max_le (by omega) (by omega))
  have hm' : ((max (60 * (σ₀ N * (Nat.log 2 N + 12)^2)) (max (σ₀ N) (1 + Nat.log 3 N)) : ℕ) : ℝ) ≤
      61 * ((σ₀ N * (Nat.log 2 N + 12)^2 : ℕ) : ℝ) + ((Nat.log 2 N : ℝ) + 1) := by
    have := (Nat.cast_le (α := ℝ)).2 hm
    push_cast at this ⊢
    linarith
  linarith

/-- The concrete admissible offset `σ₀(N) = N / (log₂ N + 12)³`. -/
theorem sigmaBL_sublinear : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
    (((N / (Nat.log 2 N + 12)^3) * (Nat.log 2 N + 12)^2 : ℕ) : ℝ) ≤ δ * N := by
  intro δ hδ
  filter_upwards [eventually_ge_atTop (2^⌈1/δ⌉₊)] with N hN
  have hL : ⌈1/δ⌉₊ ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have ha : 0 < Nat.log 2 N + 12 := by omega
  have h1 : N / (Nat.log 2 N + 12)^3 * (Nat.log 2 N + 12)^2 ≤ N / (Nat.log 2 N + 12) := by
    rw [Nat.le_div_iff_mul_le ha]
    calc N / (Nat.log 2 N + 12)^3 * (Nat.log 2 N + 12)^2 * (Nat.log 2 N + 12)
        = N / (Nat.log 2 N + 12)^3 * (Nat.log 2 N + 12)^3 := by ring
      _ ≤ N := Nat.div_mul_le_self N _
  have h2 : ((N / (Nat.log 2 N + 12) : ℕ) : ℝ) ≤ (N:ℝ) / ((Nat.log 2 N + 12 : ℕ) : ℝ) :=
    Nat.cast_div_le
  have hLr : 1/δ ≤ ((Nat.log 2 N + 12 : ℕ) : ℝ) := by
    have h5 := Nat.le_ceil (1/δ)
    have h6 : (⌈1/δ⌉₊ : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hL
    push_cast
    linarith
  have hpos : (0:ℝ) < ((Nat.log 2 N + 12 : ℕ) : ℝ) := by exact_mod_cast ha
  have h3 : (N:ℝ) / ((Nat.log 2 N + 12 : ℕ) : ℝ) ≤ δ * N := by
    rw [div_le_iff₀ hpos]
    have h7 : 1 ≤ ((Nat.log 2 N + 12 : ℕ) : ℝ) * δ := (div_le_iff₀ hδ).1 hLr
    have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc (((N / (Nat.log 2 N + 12)^3) * (Nat.log 2 N + 12)^2 : ℕ) : ℝ)
      ≤ ((N / (Nat.log 2 N + 12) : ℕ) : ℝ) := Nat.cast_le.mpr h1
    _ ≤ (N:ℝ) / ((Nat.log 2 N + 12 : ℕ) : ℝ) := h2
    _ ≤ δ * N := h3

/-- **`ZoneWeight` for the powers of two is a statement about offsets `≥ N / (log₂ N + 12)³`**,
given the cited two-logarithm bound (E8.4: "the whole open content is the high-offset zones"). -/
@[blueprint (title := "Given Bugeaud-Laurent, ZoneWeight for the powers of two is its part at offsets ≥ N/(log N)³")]
theorem zoneWeight_one_iff_highOffset_bugeaudLaurent (hBL : BugeaudLaurentThree) :
    ZoneWeight (natDigits 1) ↔ HighOffsetZoneWeight (fun N => N / (Nat.log 2 N + 12)^3) :=
  ⟨highOffset_of_zoneWeight_one _,
    zoneWeight_one_of_highOffset_of_bugeaudLaurent hBL sigmaBL_sublinear⟩

/-! ### The archimedean dual of a reset -/

/-- The archimedean dual of a reset (lap-2 finding, E7.5): `A = ⌊3^s / 2^t⌋ + 1` makes
`A 2^t mod 3^s < 2^t`, a zero block of `A 2^t` from position `≈ θt` up to `s`, above `A`'s own
length `≈ s - θt`.  It is paid for by the top digits of `A`, not by a 3-adic coincidence, so
position-based accounting of fresh columns does not reduce `HalfAtom` to integer coincidences. -/
theorem exists_dual_reset {t s : ℕ} (h : 2^t < 3^s) :
    ∃ A, A * 2^t % 3^s < 2^t ∧ A ≤ 3^s / 2^t + 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨3^s, by simp, by simp⟩
  refine ⟨3^s / 2^t + 1, ?_, le_refl _⟩
  have hρ : 3^s % 2^t ≠ 0 := by
    intro h0
    have h2 : 2 ∣ 3^s := (dvd_pow_self 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega
  have hρlt : 3^s % 2^t < 2^t := Nat.mod_lt _ (by positivity)
  have hdm := Nat.div_add_mod (3^s) (2^t)
  have e : (3^s / 2^t + 1) * 2^t = 3^s + (2^t - 3^s % 2^t) := by
    have : (3^s / 2^t + 1) * 2^t = 2^t * (3^s / 2^t) + 2^t := by ring
    omega
  have hlt2 : 2^t - 3^s % 2^t < 3^s := by omega
  rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
  omega

end NormalNumbers.ConjecturePoolDigits.TwistOffset
