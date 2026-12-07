/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistUniform

/-!
# The exact shift identity, strip rigidity, and the optimality of `1/2`

`TwistShift.nearSites_card_le_shift` bounds the near sites of a twist by history, strip and copy,
counting the strip in full.  Here the three parts are shown to partition the near sites exactly:

* `stripNear c k N r`: the near sites in rows `n ≥ k` and columns `height (n - k) < j`;
  `stripSites k N` the sites there.
* `nearSites_card_eq_shift`: `#near(c, N) = #near(c, k-1) + #stripNear(c, k, N) + #near(c 2^k, N-k)`.
* `card_sites_eq_shift`: the same identity for the sites (scale `0`).
* `strip_deficit_le`: if `α + ε` bounds the share of every twist prime to 3 from row `N₀` on, the
  deficit of the strip is at most the deficit of the whole triangle:
  `(α + ε) #strip - #stripNear ≤ (α + ε) #sites - #near`.
* `strip_rigidity`: the same from `UniformTwistShareLe α`.  A twist within `η #sites` of the
  bound has near density at least `α + ε` in every strip, up to `η #sites`.
* `nearSites_zero_twist`: the control, every site of the non-unit twist `0` is near.
* `exists_twist_half`: for every `δ > 0` a unit twist has near share `> 1/2 - δ` at every scale
  along cutoffs (nested resets to `1`, with no hypothesis on the powers of two).
* `not_twistShareLe_of_lt_half`, `half_le_of_twistShareLe`: so the constant `1/2` of
  `TwistZones.HalfAtom` cannot be lowered.

Every theorem of this file is proved.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistStripRigidity

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistQuestionE TwistUniform
  Filter

/-- The near sites of the strip cut at row `k`: rows `n ≥ k`, columns `height (n - k) < j`. -/
noncomputable def stripNear (c k N r : ℕ) : Finset (ℕ × ℕ) :=
  (nearSites c N r).filter fun p : ℕ × ℕ => k ≤ p.1 ∧ height (p.1 - k) < p.2

/-- The sites of the strip cut at row `k`. -/
noncomputable def stripSites (k N : ℕ) : Finset (ℕ × ℕ) :=
  (sites 2 3 N Set.univ).filter fun p : ℕ × ℕ => k ≤ p.1 ∧ height (p.1 - k) < p.2

/-- At scale `0` every site is near. -/
theorem nearSites_zero (c N : ℕ) : nearSites c N 0 = sites 2 3 N Set.univ := by
  ext ⟨n, j⟩
  rw [mem_nearSites_iff, mem_sites (by decide : 2 ≤ 3)]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
    exact ⟨h1, h2, h3, h4, Set.mem_univ _⟩
  · rintro ⟨h1, h2, h3, h4, -⟩
    refine ⟨⟨h1, h2, h3, h4⟩, Or.inl ?_⟩
    rw [pow_zero, one_mul]
    exact Nat.mod_lt _ (by positivity)

/-- **Control: the non-unit twist `0`.**  Every site of the twist `0` is near at every scale.  The
invariance of the site measures under `×2` and `×3` holds for every twist, this one included, so
no bound on the atom at `0` can come from invariance alone: it has to use `3 ∤ c`. -/
theorem nearSites_zero_twist (N r : ℕ) : nearSites 0 N r = sites 2 3 N Set.univ := by
  ext ⟨n, j⟩
  rw [mem_nearSites_iff, mem_sites (by decide : 2 ≤ 3)]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, -⟩
    exact ⟨h1, h2, h3, h4, Set.mem_univ _⟩
  · rintro ⟨h1, h2, h3, h4, -⟩
    refine ⟨⟨h1, h2, h3, h4⟩, Or.inl ?_⟩
    rw [zero_mul, Nat.zero_mod, mul_zero]
    positivity

theorem stripNear_zero (c k N : ℕ) : stripNear c k N 0 = stripSites k N := by
  unfold stripNear stripSites
  rw [nearSites_zero]

theorem stripNear_subset_stripSites (c k N r : ℕ) : stripNear c k N r ⊆ stripSites k N := by
  rw [← stripNear_zero c k N]
  unfold stripNear
  exact Finset.filter_subset_filter _ (nearSites_anti c N (Nat.zero_le r))

/-- **The exact shift identity**: cut at row `k`, the near sites of `c` through row `N` are the
history (the triangle of `c` through row `k - 1`), the strip, and the triangle of the twist
`c 2^k` through row `N - k`. -/
@[blueprint (title := "Exact shift identity: near sites are history, strip and the shifted twist")]
theorem nearSites_card_eq_shift (c N r k : ℕ) (hk : k ≤ N) :
    (nearSites c N r).card = (nearSites c (k-1) r).card + (stripNear c k N r).card +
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
  have h1 : ((nearSites c N r).filter fun p : ℕ × ℕ => p.1 < k) = nearSites c (k-1) r := by
    ext ⟨n, j⟩
    rw [Finset.mem_filter, mem_nearSites_iff, mem_nearSites_iff]
    constructor
    · rintro ⟨⟨⟨h1, -, h3, h4⟩, h5⟩, h6⟩
      have h6' : n < k := h6
      exact ⟨⟨h1, by omega, h3, h4⟩, h5⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
      exact ⟨⟨⟨h1, by omega, h3, h4⟩, h5⟩, show n < k by omega⟩
  -- strip
  have h3 : (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
      fun p : ℕ × ℕ => ¬ p.2 ≤ height (p.1 - k)) = stripNear c k N r := by
    unfold stripNear
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    rintro ⟨n, j⟩ -
    show (¬ n < k ∧ ¬ j ≤ height (n - k)) ↔ (k ≤ n ∧ height (n - k) < j)
    omega
  -- copy
  have h2 : (((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
      fun p : ℕ × ℕ => p.2 ≤ height (p.1 - k)).card = (nearSites (c * 2^k) (N-k) r).card := by
    apply Finset.card_bij' (fun (p : ℕ × ℕ) _ => (p.1 - k, p.2)) (fun (p : ℕ × ℕ) _ => (p.1 + k, p.2))
    · rintro ⟨n, j⟩ hp
      rw [Finset.mem_filter, Finset.mem_filter, mem_nearSites_iff] at hp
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
      show (n - k, j) ∈ nearSites (c * 2^k) (N-k) r
      rw [mem_nearSites_iff, hres]
      exact ⟨⟨hnk, by omega, hj1, hpow'⟩, hnear⟩
    · rintro ⟨m, j⟩ hp
      rw [mem_nearSites_iff] at hp
      obtain ⟨⟨hm1, hmN, hj1, hpow⟩, hnear⟩ := hp
      have hres : (c * 2^k * 2^m) % 3^j = (c * 2^(m+k)) % 3^j := by
        rw [mul_assoc, ← pow_add, add_comm k m]
      rw [hres] at hnear
      have hpow' : 3^j ≤ 2^(m+k) :=
        hpow.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right m k))
      have hjh : j ≤ height m := Nat.le_log_of_pow_le (by decide) hpow
      show (m + k, j) ∈ ((nearSites c N r).filter fun p : ℕ × ℕ => ¬ p.1 < k).filter
        fun p : ℕ × ℕ => p.2 ≤ height (p.1 - k)
      rw [Finset.mem_filter, Finset.mem_filter, mem_nearSites_iff]
      refine ⟨⟨⟨⟨by omega, by omega, hj1, hpow'⟩, hnear⟩, show ¬ m + k < k by omega⟩, ?_⟩
      show j ≤ height (m + k - k)
      rw [Nat.add_sub_cancel]
      exact hjh
    · rintro ⟨n, j⟩ hp
      rw [Finset.mem_filter, Finset.mem_filter] at hp
      have hkn : ¬ n < k := hp.1.2
      exact Prod.ext (show n - k + k = n by omega) rfl
    · rintro ⟨m, j⟩ -
      exact Prod.ext (show m + k - k = m by omega) rfl
  rw [e1, e2, h1, h2, h3]
  omega

/-- The shift identity for the sites: history, strip and copy partition the triangle. -/
theorem card_sites_eq_shift (N k : ℕ) (hk : k ≤ N) :
    (sites 2 3 N Set.univ).card = (sites 2 3 (k-1) Set.univ).card + (stripSites k N).card +
      (sites 2 3 (N-k) Set.univ).card := by
  have h := nearSites_card_eq_shift 1 N 0 k hk
  rwa [nearSites_zero, nearSites_zero, nearSites_zero, stripNear_zero] at h

private theorem not_three_dvd_mul_two_pow {Q : ℕ} (hQ : ¬ 3 ∣ Q) (k : ℕ) : ¬ 3 ∣ Q * 2^k := by
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
  · exact hQ h
  · have h2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega

/-- **The strip deficit is at most the total deficit.**  If `α + ε` bounds the near share of every
twist prime to 3 from row `N₀` on, then for a cut `k` with `N₀ ≤ k - 1` and `N₀ ≤ N - k` the strip
is short of density `α + ε` by at most what the whole triangle is. -/
@[blueprint (title := "Strip rigidity: the deficit of a strip is at most the deficit of the triangle")]
theorem strip_deficit_le {α ε : ℝ} {r N₀ : ℕ}
    (hunif : ∀ N, N₀ ≤ N → ∀ Q : ℕ, ¬ 3 ∣ Q →
      ((nearSites Q N r).card : ℝ) ≤ (α + ε) * (sites 2 3 N Set.univ).card)
    {Q k N : ℕ} (hQ : ¬ 3 ∣ Q) (hk : k ≤ N) (h1 : N₀ ≤ k - 1) (h2 : N₀ ≤ N - k) :
    (α + ε) * ((stripSites k N).card : ℝ) - (stripNear Q k N r).card ≤
      (α + ε) * ((sites 2 3 N Set.univ).card : ℝ) - (nearSites Q N r).card := by
  have e1 := nearSites_card_eq_shift Q N r k hk
  have e2 := card_sites_eq_shift N k hk
  have b1 := hunif (k-1) h1 Q hQ
  have b2 := hunif (N-k) h2 (Q * 2^k) (not_three_dvd_mul_two_pow hQ k)
  have e1' : ((nearSites Q N r).card : ℝ) = (nearSites Q (k-1) r).card +
      (stripNear Q k N r).card + (nearSites (Q * 2^k) (N-k) r).card := by exact_mod_cast e1
  have e2' : ((sites 2 3 N Set.univ).card : ℝ) = (sites 2 3 (k-1) Set.univ).card +
      (stripSites k N).card + (sites 2 3 (N-k) Set.univ).card := by exact_mod_cast e2
  rw [e1', e2']
  linarith

/-- Strip rigidity from the uniform share bound: under `UniformTwistShareLe α`, at a suitable
scale every strip of every twist prime to 3 has deficit at most the deficit of its triangle. -/
theorem strip_rigidity {α : ℝ} (h : UniformTwistShareLe α) (ε : ℝ) (hε : 0 < ε) :
    ∃ r, 1 ≤ r ∧ ∃ N₀, ∀ Q k N : ℕ, ¬ 3 ∣ Q → k ≤ N → N₀ ≤ k - 1 → N₀ ≤ N - k →
      (α + ε) * ((stripSites k N).card : ℝ) - (stripNear Q k N r).card ≤
        (α + ε) * ((sites 2 3 N Set.univ).card : ℝ) - (nearSites Q N r).card := by
  obtain ⟨r, hr, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact ⟨r, hr, N₀, fun Q k N hQ hk h1 h2 => strip_deficit_le hN₀ hQ hk h1 h2⟩

/-- The triangle of the powers of two has a near site at every scale. -/
theorem exists_nearSite_one (r : ℕ) : ∃ N₀, ∀ N, N₀ ≤ N → (nearSites 1 N r).Nonempty := by
  obtain ⟨k, hk1, -, hmod⟩ := exists_pow_two_modEq (a := 1) (Q := 1) (B := r+1)
    (by norm_num) (by norm_num) (by omega)
  refine ⟨k, fun N hN => ⟨(k, r+1), ?_⟩⟩
  have hM : 1 < 3^(r+1) := Nat.one_lt_pow (by omega) (by norm_num)
  have hres : (1 * 2^k) % 3^(r+1) = 1 := by
    have := hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hM] at this
    exact this
  have hpow : 3^(r+1) ≤ 2^k := by
    by_contra hlt
    have hlt' : 2^k < 3^(r+1) := by omega
    have h2 : (1 * 2^k) % 3^(r+1) = 2^k := by rw [one_mul, Nat.mod_eq_of_lt hlt']
    have h3 : 2 ≤ 2^k := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk1
    omega
  rw [mem_nearSites_iff]
  refine ⟨⟨hk1, hN, by omega, hpow⟩, Or.inl ?_⟩
  rw [hres, mul_one]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- **Twists with atom `1/2`.**  For every `δ > 0` some unit twist has near share `> 1/2 - δ` at
every scale along cutoffs.  No hypothesis on the powers of two is used: the nested resets to `1`
carry their zero zones whatever the triangle of the powers of two does. -/
@[blueprint (title := "For every δ a unit twist has near share above 1/2 - δ at every scale")]
theorem exists_twist_half {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (1/2 - δ) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  have hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (0:ℝ) * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites 1 N r).card : ℝ) := by
    intro r _
    obtain ⟨N₀, hN₀⟩ := exists_nearSite_one r
    apply Eventually.frequently
    apply eventually_atTop.mpr
    refine ⟨N₀, fun N hN => ?_⟩
    rw [zero_mul]
    exact_mod_cast Finset.card_pos.mpr (hN₀ N hN)
  obtain ⟨d, hd0, hd⟩ := exists_twist_of_nat_atom_sharp (q := 1) (by norm_num) (le_refl (0:ℝ))
    (by norm_num) hδ hfreq
  refine ⟨d, hd0, fun r hr => (hd r hr).mono fun N hN => ?_⟩
  have e : (1:ℝ) / (2 - 0) = 1/2 := by norm_num
  rwa [e] at hN

/-- **The constant `1/2` of Half-Atom is optimal**: no bound below `1/2` holds for every unit
twist. -/
@[blueprint (title := "No share bound below 1/2 holds for every unit twist")]
theorem not_twistShareLe_of_lt_half {α : ℝ} (hα : α < 1/2) : ¬ TwistShareLe α := by
  intro h
  have hδ : 0 < (1/2 - α) / 2 := by linarith
  obtain ⟨d, hd0, hd⟩ := exists_twist_half hδ
  obtain ⟨r, hr, hev⟩ := h d hd0 ((1/2 - α) / 2) hδ
  obtain ⟨N, hN1, hN2⟩ := ((hd r hr).and_eventually hev).exists
  have e : α + (1/2 - α) / 2 = 1/2 - (1/2 - α) / 2 := by ring
  rw [e] at hN2
  linarith

theorem half_le_of_twistShareLe {α : ℝ} (h : TwistShareLe α) : 1/2 ≤ α := by
  by_contra hlt
  exact not_twistShareLe_of_lt_half (not_le.mp hlt) h

/-- `TwistQuestionE.intTwistShareLe_of_twistShareLe` without its hypothesis `1/2 ≤ α`. -/
theorem intTwistShareLe_of_twistShareLe' {α : ℝ} (hα1 : α ≤ 1) (h : TwistShareLe α) :
    IntTwistShareLe (2 - 1/α) :=
  intTwistShareLe_of_twistShareLe (half_le_of_twistShareLe h) hα1 h

end NormalNumbers.ConjecturePoolDigits.TwistStripRigidity
