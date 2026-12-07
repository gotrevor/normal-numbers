/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolFurstenberg
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Pure resets of the powers of two (Theorem R1 at `c = 1`)

Inside `TwistZeroRuns 1` (`ConjecturePoolFurstenberg.lean`), a run of zeros below position `j`
of `2^n` whose residue is a power of two, `2^n ≡ ±2^a (mod 3^j)` with `2^a < 3^j`, is a *pure
reset* (anchor `A = 1` in `docs/conjecture-pool/strips.md` E7.2–E7.3).  For a general 3-adic
twist these carry up to half the triangle (exact resets).  For `c = 1` they sit in the
columns `j ≤ 1 + log₃ n`, by lifting the exponent at 3, so their share tends to `0`.

* `le_of_three_pow_dvd_four_pow_sub_one`: `3^j ∣ 4^t - 1` forces `j ≤ 1 + log₃ t`.
* `column_le_of_pure_reset`: a pure reset of `2^n` lies in a column `j ≤ 1 + log₃ n`.
* `pureResetSites_card_le`: at most `N (1 + log₃ N)` pure-reset sites through row `N`.
* `eventually_pureResetSites_le`: their share of the triangle tends to `0`.

This is the first `c = 1`-specific leaf of the open node `TwistZeroRuns 1`; the open part is
the runs whose anchor `A` (odd part of the residue) is `> 1`.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- Lifting the exponent at `3`: `v₃(4^t - 1) = 1 + v₃(t) ≤ 1 + log₃ t`. -/
theorem le_of_three_pow_dvd_four_pow_sub_one {j t : ℕ} (ht : t ≠ 0) (h : 3^j ∣ 4^t - 1) :
    j ≤ 1 + Nat.log 3 t := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hv : padicValNat 3 (4^t - 1^t) = padicValNat 3 (4 - 1) + padicValNat 3 t :=
    padicValNat.pow_sub_pow (x := 4) (y := 1) (p := 3) (by decide) (by norm_num) (by norm_num)
      (by norm_num) ht
  have hne : 4^t - 1 ≠ 0 := by
    have : 1 < 4^t := Nat.one_lt_pow ht (by norm_num)
    omega
  have hj := (padicValNat_dvd_iff_le hne).1 h
  rw [one_pow] at hv
  have h3 : padicValNat 3 (4 - 1) = 1 := by norm_num
  have hlog := padicValNat_le_nat_log (p := 3) t
  omega

/-- **A pure reset of `2^n` lies low.**  If `2^n ≡ 2^a` or `2^n ≡ -2^a (mod 3^j)` with
`2^a < 3^j ≤ 2^n`, then `j ≤ 1 + log₃ n`. -/
theorem column_le_of_pure_reset {n j a : ℕ} (hj : 1 ≤ j) (hsite : 3^j ≤ 2^n) (ha : 2^a < 3^j)
    (h : 2^n ≡ 2^a [MOD 3^j] ∨ 3^j ∣ 2^n + 2^a) : j ≤ 1 + Nat.log 3 n := by
  have han : a < n := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (ha.trans_le hsite)
  obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
  have hm : 1 ≤ m := by omega
  have hcop : Nat.Coprime (3^j) (2^a) := Nat.Coprime.pow _ _ (by norm_num)
  have h4 : ∀ t : ℕ, 1 ≤ t → t ≤ a + m → 3^j ∣ 4^t - 1 → j ≤ 1 + Nat.log 3 (a + m) := by
    intro t ht1 ht2 hd
    have := le_of_three_pow_dvd_four_pow_sub_one (by omega) hd
    have : Nat.log 3 t ≤ Nat.log 3 (a + m) := Nat.log_mono_right ht2
    omega
  have hX : 1 ≤ 2^m := Nat.one_le_two_pow
  have hsq : 4^m - 1 = (2^m + 1) * (2^m - 1) := by
    have h4m : (4 : ℕ)^m = 2^m * 2^m := by rw [← mul_pow]; norm_num
    have hXX : 1 ≤ 2^m * 2^m := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [h4m]
    zify [hX, hXX]
    ring
  rcases h with h | h
  · have h1 : 2^m ≡ 1 [MOD 3^j] := by
      apply Nat.ModEq.cancel_left_of_coprime hcop
      rw [mul_one, ← pow_add]; exact h
    have hd : 3^j ∣ 2^m - 1 := (Nat.modEq_iff_dvd' hX).1 h1.symm
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he : 2^m - 1 = 4^t - 1 := by
        rw [ht, ← two_mul, pow_mul]; norm_num
      exact h4 t (by omega) (by omega) (he ▸ hd)
    · exfalso
      have h3 : 3 ∣ 2^m - 1 := (dvd_pow_self 3 (by omega)).trans hd
      have he : 2^m = 2 * 4^t := by rw [ht, pow_succ, pow_mul]; norm_num; ring
      have hmod : 4^t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [he] at h3
      omega
  · have hd : 3^j ∣ 2^m + 1 := by
      apply hcop.dvd_of_dvd_mul_left
      rw [mul_add, mul_one, ← pow_add]; exact h
    have hd4 : 3^j ∣ 4^m - 1 := hsq ▸ Dvd.dvd.mul_right hd _
    exact h4 m hm (by omega) hd4

/-- Pure-reset sites of the powers of two through row `N`. -/
noncomputable def pureResetSites (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => ∃ a, 2^a < 3^p.2 ∧
    (2^p.1 ≡ 2^a [MOD 3^p.2] ∨ 3^p.2 ∣ 2^p.1 + 2^a)

/-- **Theorem R1 at `c = 1`.**  At most `N (1 + log₃ N)` pure-reset sites through row `N`. -/
theorem pureResetSites_card_le (N : ℕ) : (pureResetSites N).card ≤ N * (1 + Nat.log 3 N) := by
  classical
  calc (pureResetSites N).card
      ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 (1 + Nat.log 3 N))).card := by
        apply Finset.card_le_card
        rintro ⟨n, j⟩ hp
        obtain ⟨hs, a, ha, h⟩ := Finset.mem_filter.1 hp
        obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
        have hc := column_le_of_pure_reset h3 h4 ha h
        have : Nat.log 3 n ≤ Nat.log 3 N := Nat.log_mono_right h2
        simp only [Finset.mem_product, Finset.mem_Icc]
        omega
    _ = N * (1 + Nat.log 3 N) := by simp

theorem sq_le_three_pow (k : ℕ) : k^2 ≤ 3^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num
    · have hk2 : (k+1)^2 ≤ 3 * k^2 := by
        have : 2 * k + 1 ≤ 2 * k^2 := by nlinarith
        nlinarith
      calc (k+1)^2 ≤ 3 * k^2 := hk2
        _ ≤ 3 * 3^k := Nat.mul_le_mul_left 3 ih
        _ = 3^(k+1) := by rw [pow_succ]; ring

/-- The pure resets of the powers of two carry a vanishing share of the triangle. -/
theorem eventually_pureResetSites_le {ε : ℚ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((pureResetSites N).card : ℚ) ≤ ε * (sites 2 3 N Set.univ).card := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16384 / ε^2)
  filter_upwards [eventually_ge_atTop (max N₀ 4)] with N hN
  have h4 : 4 ≤ N := le_of_max_le_right hN
  have hN0 : (N₀ : ℚ) ≤ N := by exact_mod_cast le_of_max_le_left hN
  set L := Nat.log 3 N
  have hL : L^2 ≤ N := (sq_le_three_pow L).trans (Nat.pow_log_le_self 3 (by omega))
  have hLQ : ((L : ℚ))^2 ≤ N := by exact_mod_cast hL
  have hmass : (N : ℚ)^2 ≤ 64 * ((sites 2 3 N Set.univ).card : ℚ) := by
    exact_mod_cast ternary_sq_le_mass h4
  have hcard : ((pureResetSites N).card : ℚ) ≤ N * (1 + L) := by
    exact_mod_cast pureResetSites_card_le N
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hbig : 16384 / ε^2 < N := lt_of_lt_of_le hN₀ hN0
  have hbig' : 16384 < ε^2 * N := by
    rw [div_lt_iff₀ (by positivity)] at hbig; linarith
  -- `(1 + L)² ≤ 4N`, so `64 (1 + L) ≤ ε N`.
  have hx : (1 + (L : ℚ))^2 ≤ 4 * N := by
    have h1 : (1 : ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hLL : (L : ℚ) ≤ (L : ℚ)^2 := by exact_mod_cast Nat.le_self_pow two_ne_zero L
    have hexp : (1 + (L : ℚ))^2 = 1 + 2 * L + (L : ℚ)^2 := by ring
    rw [hexp]; linarith
  have hkey : 64 * (1 + (L : ℚ)) ≤ ε * N := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 ≤ ε * N := by positivity
    have hsq : (ε * N) * (ε * N) < (64 * (1 + (L : ℚ))) * (64 * (1 + (L : ℚ))) :=
      mul_self_lt_mul_self hpos hlt
    have h2 : (64 * (1 + (L : ℚ))) * (64 * (1 + (L : ℚ))) = 4096 * (1 + (L : ℚ))^2 := by ring
    have h3 : 16384 * (N : ℚ) < ε^2 * N * N := mul_lt_mul_of_pos_right hbig' hNpos
    have h4 : (ε * N) * (ε * N) = ε^2 * N * N := by ring
    linarith
  calc ((pureResetSites N).card : ℚ) ≤ N * (1 + L) := hcard
    _ ≤ N * (ε * N / 64) := by gcongr; linarith
    _ = ε * (N^2 / 64) := by ring
    _ ≤ ε * (sites 2 3 N Set.univ).card := by gcongr; linarith

end NormalNumbers.ConjecturePoolDigits
