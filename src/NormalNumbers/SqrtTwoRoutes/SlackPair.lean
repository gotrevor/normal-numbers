/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultObstruction

/-!
# One bit of slack: opposite-parity direct pairs for every word, at a price

A companion to `MultObstruction`.  The obstruction lives at
the MINIMAL code width `k = m + h` (`B = 2^h`, `M < B < 2M`), where a target cell of width `B`
holds fewer than two carry-safe multiples of `M`.  One extra bit doubles the cell to `2B ≥ 2M`.

* **`slack_pair`** (every odd `M ≤ 2^h`, every `m`, every `W < 2^m`): at code width
  `K = m + h + 1` the `× M` preimage `v` of the cell corner `2B W` is EVEN (`M` odd), and `v`,
  `v + 1` are both all-carry direct codes for `W` (offsets `0` and `M`, `M + M ≤ 2B`) of
  OPPOSITE parity (`sgnk_succ_of_even`).
* **`slack_freq`** (`m = 5`): for every real `z` and odd `M ≤ 2^h`,
  `N - P_K(z) ≤ 2^K F_W(M z)` at `K = h + 6`, no lag term: the top character `T_K` cancels.

Weight.  Elementary, and it does NOT rescue the method's point.  The premise `P_K` at width
`K = k + 1` contains the width-`k` top characters (`range k ⊊ range K`), exactly the
characters the minimal-width method exempted for the lag / arithmetic input (`SevenPhase`,
`MultPhase.charge_k`).  So the obstruction is precise: at fixed `M`, exempting only the
minimal-width top character fails for the `MultObstruction` words, and one extra bit trades
that exemption away.  Numerics: `experiments/mult_obstruction/slack.py`, `slack_survey.py`
(`M ≤ 15`, `m ≤ 9`: every word has an opposite pair at slack 1; slack-0 known answers `14, 17`
for `M = 3`, none for `M = 7` at `m = 5`).
-/

namespace NormalNumbers.SqrtTwoRoutes.SlackPair

open NormalNumbers TriplePin MultPhase TripleParity ParityWords CarrySound MenuCount

/-- Adding one to an even code flips exactly its last bit, hence its parity. -/
theorem sgnk_succ_of_even {K v : ℕ} (hK : 1 ≤ K) (hv : v % 2 = 0) :
    sgnk K (v + 1) = -sgnk K v := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, v = 2 * w := ⟨v / 2, by omega⟩
  unfold sgnk
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  have hrest : ∏ i ∈ Finset.range K, sg (wk (K + 1) (2 * w + 1) i) =
      ∏ i ∈ Finset.range K, sg (wk (K + 1) (2 * w) i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    unfold wk
    rw [show K + 1 - 1 - i = (K - 1 - i) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, show (2 * w + 1) / 2 = w by omega,
      show 2 * w / 2 = w by omega]
  rw [hrest]
  unfold wk
  simp only [show K + 1 - 1 - K = 0 by omega, pow_zero, Nat.div_one]
  rw [show (2 * w + 1) % 2 = 1 by omega, show 2 * w % 2 = 0 by omega]
  simp [sg]

/-- **Slack-one pair.**  For odd `M ≤ 2^h` and `W < 2^m`, at code width `m + h + 1` there is an
even code `v` such that `v` and `v + 1` both send `W` for every carry, with opposite parity. -/
theorem slack_pair {M h m W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hW : W < 2 ^ m) :
    ∃ v, v + 1 < 2 ^ (m + (h + 1)) ∧ v % 2 = 0 ∧
      SendsG M v (m + (h + 1)) m W ∧ SendsG M (v + 1) (m + (h + 1)) m W ∧
      sgnk (m + (h + 1)) (v + 1) = -sgnk (m + (h + 1)) v := by
  set K := m + (h + 1) with hK
  set Q := 2 ^ K with hQ
  have hQB : Q = 2 ^ m * 2 ^ (h + 1) := by rw [hQ, hK, pow_add]
  have hB : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hcop : Nat.Coprime M Q := by
    rw [hQ]; exact Nat.Coprime.pow_right _ (Nat.coprime_two_left.mpr hM).symm
  have hQ0 : Q ≠ 0 := by positivity
  have hcorner : 2 ^ (h + 1) * W + 2 ^ (h + 1) ≤ Q := by
    rw [hQB]; have : W + 1 ≤ 2 ^ m := hW; nlinarith
  obtain ⟨v, hvQ, hvm⟩ := Nat.exists_mul_mod_eq_of_coprime (2 ^ (h + 1) * W) hcop hQ0
  have hlt : 2 ^ (h + 1) * W < Q := by have := Nat.one_le_two_pow (n := h + 1); omega
  rw [Nat.mod_eq_of_lt hlt] at hvm
  -- `v` is even: `M v ≡ 2^(h+1) W (mod 2^K)`, both sides read mod 2, `M` odd
  have hv2 : v % 2 = 0 := by
    have e := Nat.div_add_mod (M * v) Q
    rw [hvm] at e
    have h2Q : 2 ∣ Q := by rw [hQ, hK]; exact dvd_pow_self 2 (by omega)
    have h2B : 2 ∣ 2 ^ (h + 1) * W := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
    have hMv : 2 ∣ M * v := by rw [← e]; exact dvd_add (Dvd.dvd.mul_right h2Q _) h2B
    obtain ⟨j, hj⟩ := hM
    rcases Nat.even_or_odd v with ⟨i, hi⟩ | ⟨i, hi⟩
    · omega
    · exfalso
      have : M * v = 2 * (2 * j * i + j + i) + 1 := by rw [hj, hi]; ring
      omega
  have hv1 : v + 1 < Q := by
    rcases Nat.lt_or_ge (v + 1) Q with h | h
    · exact h
    · exfalso; have : v = Q - 1 := by omega
      have : (Q - 1) % 2 = 1 := by
        have h2Q : 2 ∣ Q := by rw [hQ, hK]; exact dvd_pow_self 2 (by omega)
        omega
      omega
  refine ⟨v, hv1, hv2, ?_, ?_, sgnk_succ_of_even (by omega) hv2⟩
  · exact direct_sound (t := 0) hW (by rw [hvm]; ring) (by rw [hB]; omega)
  · refine direct_sound (t := M) hW ?_ (by rw [hB]; omega)
    have hsum : M * (v + 1) = M * v + M := by ring
    have hM1 : 1 ≤ M := by obtain ⟨j, hj⟩ := hM; omega
    have hM2 : M < 2 ^ (h + 1) := by rw [hB]; omega
    have hA : M < Q := lt_of_lt_of_le hM2 (le_trans (Nat.le_add_left _ _) hcorner)
    have hA' : 2 ^ (h + 1) * W + M < Q := lt_of_lt_of_le (Nat.add_lt_add_left hM2 _) hcorner
    rw [hsum, Nat.add_mod, hvm, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hA']

/-- **Slack-one frequency bound** for five-bit words: no lag term, but the premise `P_K` at
`K = h + 6` contains the width-`(h + 5)` top characters. -/
theorem slack_freq (z : ℝ) {M h W : ℕ} (hM : Odd M) (hMB : M ≤ 2 ^ h) (hW : W < 32) (N : ℕ) :
    (N : ℤ) - Pk z (5 + (h + 1)) N ≤ 2 ^ (5 + (h + 1)) * FM z M W N := by
  obtain ⟨v, hv1, hv2, hs0, hs1, hsg⟩ := slack_pair hM hMB (m := 5) (by norm_num; exact hW)
  set K := 5 + (h + 1) with hK
  have hM1 : 1 ≤ M := by obtain ⟨j, hj⟩ := hM; omega
  have hK1 : 1 ≤ K := by omega
  have i0 := walsh_lower_k z hK1 v N
  have i1 := walsh_lower_k z hK1 (v + 1) N
  have o0 := occ_le_FM z hM1 (show 5 ≤ K by omega) (wk K v) (valk K v (by omega)) hs0 N
  have o1 := occ_le_FM z hM1 (show 5 ≤ K by omega) (wk K (v + 1)) (valk K (v + 1) hv1) hs1 N
  rw [hsg] at i1
  have hpow : (0 : ℤ) ≤ 2 ^ K := by positivity
  have c0 : (2 : ℤ) ^ K * occW (dg z) K (wk K v) N ≤ 2 ^ K * FM z M W N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast o0) hpow
  have c1 : (2 : ℤ) ^ K * occW (dg z) K (wk K (v + 1)) N ≤ 2 ^ K * FM z M W N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast o1) hpow
  nlinarith

/-- Teeth at slack zero, kernel: at `M = 3`, `h = 2`, code width `7 = 5 + 2`, the word
`W = 14` (`01110`) has all-carry direct codes of ONE parity only. -/
theorem slack_zero_fails : ∀ v < 128, ∀ v' < 128, SendsG 3 v 7 5 14 → SendsG 3 v' 7 5 14 →
    sgnk 7 v = sgnk 7 v' := by
  unfold SendsG; decide +kernel

end NormalNumbers.SqrtTwoRoutes.SlackPair
