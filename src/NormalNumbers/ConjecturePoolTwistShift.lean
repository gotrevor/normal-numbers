/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplify

/-!
# The shift decomposition of a twisted triangle

Companion to `docs/conjecture-pool/strips.md`, E7.1 (the category principle `c ↦ 2c`) and E7.4
(the amplification).  Cut the triangle of the twist `c` through row `N` at row `k`:

* the *history*: rows `< k`, the triangle of `c` through row `k - 1`;
* the *copy*: rows `n ≥ k`, columns `j ≤ height (n - k)`, the triangle of the twist `c 2^k` through
  row `N - k`;
* the *strip*: rows `n ≥ k`, columns `height (n - k) < j ≤ height n`, at most `height k + 1` sites
  per row.

`nearSites_card_le_shift` counts near sites by this cut, and `nearSites_card_le_reset` specializes
it to a reset `c 2^k ≡ q (mod 3^height N)`, where the copy is the triangle of the integer `q`.
Together with `TwistAmplify.amplify_near` (the strip is nearly all near when `q` is small) this is
the two-sided accounting of the amplification: a reset twist's near count is its history, plus a
strip of width `≈ height k`, plus the near count of `q` through row `N - k`.  The optimized
amplification of E7.4 drops the history; any optimality statement (Question (e)) must bound it.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistShift

open TwistReset TwistZones TwistAmplify

theorem mem_nearSites_iff {c N r n j : ℕ} :
    (n, j) ∈ nearSites c N r ↔ (1 ≤ n ∧ n ≤ N ∧ 1 ≤ j ∧ 3^j ≤ 2^n) ∧
      (3^r * ((c*2^n) % 3^j) < 3^j ∨ 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j) := by
  simp only [nearSites, nearZero, nearOne, Finset.mem_union, Finset.mem_filter,
    mem_sites (by decide : 2 ≤ 3), Set.mem_univ, and_true]
  tauto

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

/-- **The shift decomposition**: near sites through row `N` are at most the history (rows `< k`),
plus a strip of `height k + 1` sites per row, plus the near sites of the twist `c 2^k` through row
`N - k`. -/
@[blueprint (title := "Shift decomposition: history plus strip plus the shifted twist")]
theorem nearSites_card_le_shift (c N r k : ℕ) (hk : k ≤ N) :
    (nearSites c N r).card ≤ (nearSites c (k-1) r).card + (N+1-k) * (height k + 1) +
      (nearSites (c * 2^k) (N-k) r).card := by
  classical
  have e1 : (nearSites c N r).card =
      ((nearSites c N r).filter fun p : ℕ × ℕ => p.1 < k).card +
        ((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).card :=
    (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.1 < k)).symm
  have e2 : ((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).card =
      (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
        fun p : ℕ × ℕ => p.2 ≤ height (p.1 - k)).card +
      (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
        fun p : ℕ × ℕ => ¬ p.2 ≤ height (p.1 - k)).card :=
    (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => p.2 ≤ height (p.1 - k))).symm
  -- history
  have h1 : ((nearSites c N r).filter fun p : ℕ × ℕ => p.1 < k).card ≤
      (nearSites c (k-1) r).card := by
    apply Finset.card_le_card
    rintro ⟨n, j⟩ hp
    rw [Finset.mem_filter, mem_nearSites_iff] at hp
    rw [mem_nearSites_iff]
    obtain ⟨⟨⟨h1, -, h3, h4⟩, h5⟩, h6⟩ := hp
    have h6' : n < k := h6
    exact ⟨⟨h1, by omega, h3, h4⟩, h5⟩
  -- copy
  have h2 : (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
      fun p : ℕ × ℕ => p.2 ≤ height (p.1 - k)).card ≤ (nearSites (c * 2^k) (N-k) r).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1 - k, p.2))
    · rintro ⟨n, j⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_nearSites_iff] at hp
      obtain ⟨⟨⟨⟨hn1, hnN, hj1, hpow⟩, hnear⟩, hkn⟩, hjh⟩ := hp
      have hkn' : k ≤ n := by
        have : ¬ n < k := hkn
        omega
      have hjh' : j ≤ height (n - k) := hjh
      have hnk : 1 ≤ n - k := by
        by_contra h0
        have h00 : n - k = 0 := by omega
        rw [h00, height_zero] at hjh'
        omega
      have hpow' : 3^j ≤ 2^(n-k) := Nat.pow_le_of_le_log (by positivity) hjh'
      have hres : (c * 2^k * 2^(n-k)) % 3^j = (c * 2^n) % 3^j := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkn']
      show (n - k, j) ∈ (nearSites (c * 2^k) (N-k) r : Set (ℕ × ℕ))
      rw [Finset.mem_coe, mem_nearSites_iff, hres]
      exact ⟨⟨hnk, by omega, hj1, hpow'⟩, hnear⟩
    · rintro ⟨n, j⟩ hp ⟨n', j'⟩ hq he
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hp hq
      have hkn : ¬ n < k := hp.1.2
      have hkn' : ¬ n' < k := hq.1.2
      simp only [Prod.mk.injEq] at he
      obtain ⟨ha, hb⟩ := he
      exact Prod.ext (show n = n' by omega) hb
  -- strip
  have h3 : (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
      fun p : ℕ × ℕ => ¬ p.2 ≤ height (p.1 - k)).card ≤ (N+1-k) * (height k + 1) := by
    have hsub : (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
        fun p : ℕ × ℕ => ¬ p.2 ≤ height (p.1 - k)).card ≤
        (Finset.Icc k N ×ˢ Finset.range (height k + 1)).card := by
      apply Finset.card_le_card_of_injOn
        (fun p : ℕ × ℕ => (p.1, p.2 - height (p.1 - k) - 1))
      · rintro ⟨n, j⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_nearSites_iff] at hp
        obtain ⟨⟨⟨⟨hn1, hnN, hj1, hpow⟩, -⟩, hkn⟩, hjh⟩ := hp
        have hkn' : k ≤ n := by
          have : ¬ n < k := hkn
          omega
        have hjh' : height (n - k) < j := by
          have : ¬ j ≤ height (n - k) := hjh
          omega
        have hup : j ≤ height n := Nat.le_log_of_pow_le (by decide) hpow
        have hadd := height_add_le' (n - k) k
        rw [Nat.sub_add_cancel hkn'] at hadd
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
        exact ⟨⟨hkn', hnN⟩, show j - height (n - k) - 1 < height k + 1 by omega⟩
      · rintro ⟨n, j⟩ hp ⟨n', j'⟩ hq he
        rw [Finset.mem_coe, Finset.mem_filter] at hp hq
        have hjh : ¬ j ≤ height (n - k) := hp.2
        have hjh' : ¬ j' ≤ height (n' - k) := hq.2
        simp only [Prod.mk.injEq] at he
        obtain ⟨ha, hb⟩ := he
        subst ha
        exact Prod.ext rfl (show j = j' by omega)
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range] at hsub
    exact hsub
  omega

/-- The shift decomposition for a reset `c 2^k ≡ q (mod 3^height N)`: the copy is the triangle of
the integer `q` through row `N - k`.  The matching lower bound (strip nearly all near, for small
`q`) is `TwistAmplify.amplify_near`. -/
theorem nearSites_card_le_reset {c q k N r : ℕ} (hk : k ≤ N)
    (hc : c * 2^k ≡ q [MOD 3^height N]) :
    (nearSites c N r).card ≤ (nearSites c (k-1) r).card + (N+1-k) * (height k + 1) +
      (nearSites q (N-k) r).card := by
  have h := nearSites_card_le_shift c N r k hk
  have hh : height (N - k) ≤ height N :=
    Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le N k))
  have hmod : (c * 2^k) % 3^height (N-k) = q % 3^height (N-k) :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 hh) hc
  have e : nearSites (c * 2^k) (N-k) r = nearSites q (N-k) r := by
    rw [← nearSites_mod (c * 2^k) (N-k) r, hmod, nearSites_mod]
  rw [e] at h
  exact h

end NormalNumbers.ConjecturePoolDigits.TwistShift
