/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolWeakestRung
import NormalNumbers.ConjecturePoolTwistReset

/-!
# The twist-uniform form of the weakest rung (word-decay lane, lap 6)

The crux of the lane, `MiddleZeroRunsD`, has no twist-uniform proof: the twist-uniform
sibling is false (`not_twistMiddleUniform`).  This file asks the same question one rung down,
for `NoRunLimit`.

* `TwistRunCeiling m`: for some run length `r`, every finite twist `c` prime to 3 eventually has
  run share `≤ m` in the triangle through row `N`.  It is the uniform version of `NoRunLimit`.
* `noRunLimit_of_twistRunCeiling`: a ceiling `m < 1` gives `NoRunLimit` at `c = 1`.
* `not_twistRunCeiling_of_lt_half`: no ceiling below `1/2` holds.  The witness is the exact reset
  `c·2^k ≡ 1 (mod 3^height(2k))` of strips.md E7.1, whose zero zone fills half the
  triangle through row `2k`.
* `twistRunCeiling_mono`: ceilings are upward closed.

So the uniform ceiling `m*` lies in `[1/2, 1]`.  Unlike the crux, the weakest rung is **not**
refuted as a twist-uniform statement: no known twist design reaches a share near 1.

**Difficulty check (prose, 2026-12-05).**
* Evidence that `m*` is about `1/2` (`probes/twist_ceiling_probe.py`, preregistered,
  output in `probes/twist_ceiling_probe.out`): annealing over the digits of `c`, seeded with every
  exact reset and with random `c`, found nothing above the best reset at `N = 30, 60, 90`,
  `r = 2, 3`.  The best reset scores `1/2 + (1/2)·2·3^(-r)` up to boundary terms (the zone plus
  random sites outside it).  The control `c = 1` scores near the random value `2·3^(-r)`.
* A proof of any ceiling `m < 1` must still exclude a `δ₀` limit for `c = 1` itself, which is a
  twist.  So `TwistRunCeiling m` (`m < 1`) is at least as hard as `NoRunLimit`, and by the
  amplification of strips.md E7.4 the ceiling `1/2` (Half-Atom) is at least as hard as
  normality of `C₃` under A2.  The budget heuristic of E7.4 predicts `m* = 1/2 + O(3^(-r))`.
  No mechanism bounds the coincidence zones of E7.2.4, so no proof of any `m < 1` is known.
* Structured search (preregistered P2, `probes/twist_ceiling_structured.py`, output `.out`):
  amplified resets `c = q·2^(-k)` (all `q < 400` prime to 3) and two-anchor Gauss-reduced lattice
  designs, `N = 60, 120`, `r = 2, 3`: best margin over the best exact reset `+0.0002`.

**Route status (review lap 7, 2026-12-05): abandoned** (Maze row "Weakest rung through a
twist-uniform run-share ceiling").  Since `c = 1` is a twist, a ceiling proof must bound the
zones of `c = 1`, all of which are coincidences; the weakest rung itself is
`noRunLimit_iff_oneDigitDensity` (`ConjecturePoolOneDigit.lean`).
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-- **Open node: a uniform run-share ceiling over finite twists.**  For some run length `r`,
eventually every twist `c` prime to 3 (read modulo `3^height N` through the definition of
`twistRunSites`) has at most a share `m` of the sites through row `N` at runs of `r` equal
ternary digits `0` or `2`.

Status: false for `m < 1/2` (`not_twistRunCeiling_of_lt_half`); for `m < 1` it implies the
weakest rung `NoRunLimit` (`noRunLimit_of_twistRunCeiling`).  Believed to hold for some
`m < 1` (the budget heuristic of strips.md E7.4 and the preregistered probe both point to
`m* ≈ 1/2 + 3^(-r)`; the risk is structured coincidence zones, E7.2.4).  The case
`m = 1/2 + 3^(-r) + ε` is open (Half-Atom). -/
def TwistRunCeiling (m : ℚ) : Prop :=
  ∃ r : ℕ, ∀ᶠ N in atTop, ∀ c : ℕ, ¬ 3 ∣ c →
    ((twistRunSites c N r).card : ℚ) ≤ m * (sites 2 3 N Set.univ).card

/-- A uniform ceiling below 1 gives the weakest rung at `c = 1`. -/
@[blueprint (title := "A uniform twist run-share ceiling below 1 implies the weakest rung")]
theorem noRunLimit_of_twistRunCeiling {m : ℚ} (hm : m < 1) (h : TwistRunCeiling m) :
    NoRunLimit := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, 1 - m, by linarith, hr.mono fun N hN => ?_⟩
  rw [sub_sub_cancel]
  exact hN 1 (by norm_num)

theorem twistRunCeiling_mono {m m' : ℚ} (hmm : m ≤ m') (h : TwistRunCeiling m) :
    TwistRunCeiling m' := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, hr.mono fun N hN c hc => (hN c hc).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hmm (Nat.cast_nonneg _)

theorem nearZero_subset_twistRunSites (c N r : ℕ) :
    TwistReset.nearZero c N r ⊆ twistRunSites c N r := by
  classical
  intro p hp
  simp only [TwistReset.nearZero, twistRunSites, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, Or.inl hp.2⟩

theorem height_two_mul_add_one_le (k : ℕ) :
    TwistReset.height (2*k+1) ≤ 2 * TwistReset.height k + 2 := by
  have hk := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^k)
  have hlt : 2^(2*k+1) < 3^(2 * TwistReset.height k + 3) := by
    have h1 : 2^(2*k+1) = 2 * (2^k)^2 := by ring
    have h2 : 3^(2 * TwistReset.height k + 3) = 3 * (3^(TwistReset.height k + 1))^2 := by ring
    rw [h1, h2]
    have : (2^k)^2 < (3^(TwistReset.height k + 1))^2 :=
      Nat.pow_lt_pow_left hk (by norm_num)
    omega
  have := Nat.log_lt_of_lt_pow (by positivity) hlt
  show Nat.log 3 (2^(2*k+1)) ≤ 2 * TwistReset.height k + 2
  omega

theorem le_height_two_mul (i : ℕ) : i ≤ TwistReset.height (2*i) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) i

/-- The inverse of `2^k` modulo `3^M`, as a power of 2. -/
theorem exists_reset (k M : ℕ) : ∃ c : ℕ, ¬ 3 ∣ c ∧ c * 2^k ≡ 1 [MOD 3^M] := by
  have hcop : Nat.Coprime (2^k) (3^M) := Nat.Coprime.pow k M (by norm_num)
  have htot : 0 < Nat.totient (3^M) := Nat.totient_pos.2 (by positivity)
  refine ⟨2^(k * (Nat.totient (3^M) - 1)), ?_, ?_⟩
  · intro h
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega
  · have he : 2^(k * (Nat.totient (3^M) - 1)) * 2^k = (2^k)^(Nat.totient (3^M)) := by
      rw [← pow_add, ← pow_mul]
      congr 1
      have : Nat.totient (3^M) - 1 + 1 = Nat.totient (3^M) := Nat.sub_add_cancel htot
      calc k * (Nat.totient (3^M) - 1) + k = k * (Nat.totient (3^M) - 1 + 1) := by ring
        _ = k * Nat.totient (3^M) := by rw [this]
    rw [he]
    exact Nat.ModEq.pow_totient hcop

/-- **No uniform ceiling below 1/2.**  The exact resets of strips.md E7.1 put about half of the
sites through row `2k` into one zero zone, for every run length `r`. -/
@[blueprint (title := "No twist-uniform run-share ceiling below 1/2 (exact resets)")]
theorem not_twistRunCeiling_of_lt_half {m : ℚ} (hm : m < 1/2) : ¬ TwistRunCeiling m := by
  intro h
  set m' : ℚ := max m (1/4) with hm'
  have hm'lt : m' < 1/2 := max_lt hm (by norm_num)
  have hm'0 : 0 ≤ m' := le_trans (by norm_num) (le_max_right m (1/4))
  obtain ⟨r, hr⟩ := twistRunCeiling_mono (le_max_left m (1/4)) h
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hr
  set δ : ℚ := 1/2 - m' with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set H : ℕ := ⌈((r : ℚ) + 1) / (2 * δ)⌉₊ + r + N0 + 1 with hH
  set k : ℕ := 2 * H with hk
  have hkpos : 0 < k := by rw [hk, hH]; omega
  have hhk : H ≤ TwistReset.height k := le_height_two_mul H
  set h0 := TwistReset.height k with hh0
  have hrh : r ≤ h0 := by omega
  obtain ⟨c, hc3, hc⟩ := exists_reset k (TwistReset.height (2*k))
  have hN : N0 ≤ 2*k := by rw [hk, hH]; omega
  have hcap := hN0 (2*k) hN c hc3
  have hreset := TwistReset.reset_count r hc
  have hsub := Finset.card_le_card (nearZero_subset_twistRunSites c (2*k) r)
  have hfull := TwistReset.full_count_le k
  have hht := height_two_mul_add_one_le k
  -- rational bookkeeping
  have hlow : ((k : ℚ) * ((h0 : ℚ) - r)) ≤ (twistRunSites c (2*k) r).card := by
    have : k * (h0 - r) ≤ (twistRunSites c (2*k) r).card := hreset.trans hsub
    have hc' : ((k * (h0 - r) : ℕ) : ℚ) = (k : ℚ) * ((h0 : ℚ) - r) := by
      push_cast [Nat.cast_sub hrh]; ring
    rw [← hc']
    exact_mod_cast this
  have hsites : ((sites 2 3 (2*k) Set.univ).card : ℚ) ≤ (k : ℚ) * (2 * h0 + 2) := by
    have : (sites 2 3 (2*k) Set.univ).card ≤ k * (2 * h0 + 2) :=
      hfull.trans (Nat.mul_le_mul_left _ hht)
    exact_mod_cast this
  have hceil : (((r : ℚ) + 1) / (2 * δ)) ≤ h0 := by
    have h1 := Nat.le_ceil (((r : ℚ) + 1) / (2 * δ))
    have h2 : ((⌈((r : ℚ) + 1) / (2 * δ)⌉₊ : ℕ) : ℚ) ≤ h0 := by
      exact_mod_cast (show ⌈((r : ℚ) + 1) / (2 * δ)⌉₊ ≤ h0 by omega)
    linarith
  have hkey : (r : ℚ) + 1 < 2 * δ * ((h0 : ℚ) + 1) := by
    have h2δ : 0 < 2 * δ := by linarith
    have := (div_le_iff₀ h2δ).1 hceil
    nlinarith
  have hkq : (0 : ℚ) < k := by exact_mod_cast hkpos
  have hstrict : m' * ((k : ℚ) * (2 * h0 + 2)) < (k : ℚ) * ((h0 : ℚ) - r) := by
    have hm'eq : m' = 1/2 - δ := by rw [hδ]; ring
    have : m' * (2 * (h0 : ℚ) + 2) < (h0 : ℚ) - r := by
      rw [hm'eq]; nlinarith
    nlinarith
  have : m' * ((sites 2 3 (2*k) Set.univ).card : ℚ) ≤ m' * ((k : ℚ) * (2 * h0 + 2)) :=
    mul_le_mul_of_nonneg_left hsites hm'0
  linarith

end NormalNumbers.ConjecturePoolDigits
