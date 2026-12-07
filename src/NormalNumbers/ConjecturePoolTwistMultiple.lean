/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistLongRat
import NormalNumbers.ConjecturePoolTwistShift

/-!
# Atoms grow under integer multiples: rational twists inherit from integer twists

If the residue of `c 2^n` modulo `3^j` is within `3^(j-r-w)` of `0`, the residue of `m c 2^n` is
within `3^(j-r)` of `0` for every `m ≤ 3^w`.  So the near sites of a twist `c` at scale `r + w`
are near sites of the twist `m c` at scale `r`, and an atom at `0` of `c` is an atom at `0` of
every integer multiple `m c`.  For a rational twist `p / q` the multiple `q · (p / q)` is the
integer `p`, so the integer twists control the rational ones.

* `nearSites_subset_of_mul`: `nearSites c N (r + w) ⊆ nearSites c' N r` when
  `m c ≡ c' (mod 3^height N)`, `1 ≤ m ≤ 3^w`, `r ≥ 1`.
* `nearSites_subset_of_add`: `nearSites c N (r + 1) ⊆ nearSites c' N r` when
  `c + c' ≡ 0 (mod 3^height N)` and `3 ∤ c` (the two signed neighbourhoods swap).
* `zoneWeight_rat_of_nat`: `ZoneWeight (natDigits |p|) → ZoneWeight d` for the digit sequence `d`
  of `p / q` (no parity condition on `q`, no cited theorem).
* `zoneWeight_rat_of_natTwistNoAtom`: under `NatTwistNoAtom` no rational twist has an atom at `0`.
* `zoneWeight_unitFraction_of_one`: `ZoneWeight (natDigits 1)`, the statement for the powers of
  two, gives `ZoneWeight` for every twist `± 1 / q`.

Every theorem of this file is proved.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistMultiple

open TwistReset TwistZones TwistAmplify TwistShift TwistLongRat Filter

/-- **Near sites of a twist are near sites of its integer multiples**, at a scale coarser by
`w ≥ log₃ m`. -/
@[blueprint (title := "Near sites of a twist are near sites of its integer multiples at a coarser scale")]
theorem nearSites_subset_of_mul {c c' m N r w : ℕ} (hm : 1 ≤ m) (hmw : m ≤ 3^w) (hr : 1 ≤ r)
    (hmod : m * c ≡ c' [MOD 3^height N]) : nearSites c N (r + w) ⊆ nearSites c' N r := by
  rintro ⟨n, j⟩ hp
  rw [mem_nearSites_iff] at hp ⊢
  obtain ⟨⟨hn1, hnN, hj1, hpow⟩, hnear⟩ := hp
  refine ⟨⟨hn1, hnN, hj1, hpow⟩, ?_⟩
  have hjH : j ≤ height N :=
    (Nat.le_log_of_pow_le (by decide) hpow).trans
      (Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hnN))
  have hres : (c' * 2^n) % 3^j = (m * ((c * 2^n) % 3^j)) % 3^j := by
    have h1 : m * c * 2^n ≡ c' * 2^n [MOD 3^j] :=
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 hjH) hmod).mul_right _
    have h2 : m * ((c * 2^n) % 3^j) ≡ m * (c * 2^n) [MOD 3^j] := (Nat.mod_modEq _ _).mul_left _
    have h3 : m * (c * 2^n) = m * c * 2^n := (mul_assoc _ _ _).symm
    rw [h3] at h2
    exact (h2.trans h1).symm
  rw [hres]
  have hM : 0 < 3^j := by positivity
  have hρ : (c * 2^n) % 3^j < 3^j := Nat.mod_lt _ hM
  have h3r : 3 ≤ 3^r := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^r := Nat.pow_le_pow_right (by norm_num) hr
  generalize (c * 2^n) % 3^j = ρ at hnear hρ ⊢
  generalize 3^j = M at hnear hρ hM ⊢
  have hscale : ∀ y : ℕ, 3^r * (m * y) ≤ 3^(r+w) * y := by
    intro y
    rw [pow_add, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmw)
  rcases hnear with h | h
  · left
    have h1 : 3^r * (m * ρ) < M := lt_of_le_of_lt (hscale ρ) h
    have h2 : m * ρ < M := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h1
    rw [Nat.mod_eq_of_lt h2]
    exact h1
  · right
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have he : 3^r * ((m'+1) * (M - ρ)) ≤ M := (hscale (M - ρ)).trans h
    have hme : 3 * ((m'+1) * (M - ρ)) ≤ M := (Nat.mul_le_mul_right _ h3r).trans he
    have hmepos : 0 < (m'+1) * (M - ρ) := Nat.mul_pos (by omega) (by omega)
    have key : (m'+1) * ρ + (m'+1) * (M - ρ) = m' * M + M := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hρ.le]
      ring
    generalize (m'+1) * ρ = X at key ⊢
    generalize (m'+1) * (M - ρ) = Y at key he hme hmepos
    generalize hZ : m' * M = Z at key
    have hX : X = (M - Y) + m' * M := by omega
    rw [hX, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.sub_sub_self (by omega)]
    exact he

/-- **Near sites of `c` are near sites of `-c`**, one scale coarser: the two signed
neighbourhoods swap. -/
theorem nearSites_subset_of_add {c c' N r : ℕ} (hc : ¬ 3 ∣ c)
    (hmod : c + c' ≡ 0 [MOD 3^height N]) : nearSites c N (r + 1) ⊆ nearSites c' N r := by
  rintro ⟨n, j⟩ hp
  rw [mem_nearSites_iff] at hp ⊢
  obtain ⟨⟨hn1, hnN, hj1, hpow⟩, hnear⟩ := hp
  refine ⟨⟨hn1, hnN, hj1, hpow⟩, ?_⟩
  have hjH : j ≤ height N :=
    (Nat.le_log_of_pow_le (by decide) hpow).trans
      (Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hnN))
  have hM : 0 < 3^j := by positivity
  have hρ : (c * 2^n) % 3^j < 3^j := Nat.mod_lt _ hM
  have hρ' : (c' * 2^n) % 3^j < 3^j := Nat.mod_lt _ hM
  -- the residue of a unit twist is not zero
  have hρ0 : (c * 2^n) % 3^j ≠ 0 := by
    intro h0
    have h1 : 3^j ∣ c * 2^n := Nat.dvd_of_mod_eq_zero h0
    have h2 : 3 ∣ c * 2^n := (dvd_pow_self 3 (by omega : j ≠ 0)).trans h1
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h2 with h | h
    · exact hc h
    · have h3 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
      omega
  -- the two residues add up to `3^j`
  have hsum : ((c * 2^n) % 3^j + (c' * 2^n) % 3^j) % 3^j = 0 := by
    have h1 : (c + c') * 2^n ≡ 0 * 2^n [MOD 3^j] :=
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 hjH) hmod).mul_right _
    rw [zero_mul, add_mul] at h1
    rw [← Nat.add_mod]
    exact h1
  have hdvd : 3^j ∣ (c * 2^n) % 3^j + (c' * 2^n) % 3^j := Nat.dvd_of_mod_eq_zero hsum
  have h3r : 3^(r+1) = 3 * 3^r := by rw [pow_succ]; ring
  rw [h3r] at hnear
  generalize (c * 2^n) % 3^j = ρ at hnear hρ hρ0 hdvd ⊢
  generalize (c' * 2^n) % 3^j = ρ' at hρ' hdvd ⊢
  generalize 3^j = M at hnear hρ hρ' hM hdvd ⊢
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : t = 1 := by
    rcases Nat.lt_trichotomy t 1 with h | h | h
    · have h0 : t = 0 := by omega
      rw [h0, mul_zero] at ht
      omega
    · exact h
    · have h2 : M * 2 ≤ M * t := Nat.mul_le_mul_left _ h
      omega
  rw [ht1, mul_one] at ht
  have hρ'eq : ρ' = M - ρ := by omega
  rw [hρ'eq, Nat.sub_sub_self hρ.le]
  generalize hA : 3^r * ρ = A at hnear ⊢
  generalize hB : 3^r * (M - ρ) = B at hnear ⊢
  have hA' : 3 * 3^r * ρ = 3 * A := by rw [← hA]; ring
  have hB' : 3 * 3^r * (M - ρ) = 3 * B := by rw [← hB]; ring
  rw [hA', hB'] at hnear
  rcases hnear with h | h
  · right; omega
  · left; omega

/-- **Rational twists inherit from integer twists**: if the integer twist `|p|` has no atom at
`0`, neither has the rational twist `p / q`.  No parity condition on `q`. -/
@[blueprint (title := "No atom at 0 for the integer twist |p| gives no atom at 0 for every rational twist p/q")]
theorem zoneWeight_rat_of_nat {d : ℕ → Fin 3} (hd : d 0 ≠ 0) {p : ℤ} {q : ℕ} (hq0 : 0 < q)
    (hq : ¬ 3 ∣ q) (hrat : IsRatTwist d p q) (h : ZoneWeight (natDigits p.natAbs)) :
    ZoneWeight d := by
  intro ε hε
  obtain ⟨r, hr, hev⟩ := h ε hε
  have hqw : q ≤ 3^q := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  refine ⟨r + 1 + q, by omega, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  rw [digitsVal_natDigits, nearSites_mod] at hN
  set c := digitsVal d (height N) with hcdef
  have hc3 : ¬ 3 ∣ c := not_three_dvd_digitsVal hd hN2
  have hmodZ : (q:ℤ) * (c:ℤ) ≡ p [ZMOD 3^height N] := hrat (height N)
  have hsub : nearSites c N (r + 1 + q) ⊆ nearSites p.natAbs N r := by
    rcases le_total 0 p with hp | hp
    · -- `q c ≡ |p|`
      have h1 : q * c ≡ p.natAbs [MOD 3^height N] := by
        apply Int.natCast_modEq_iff.mp
        push_cast
        rw [abs_of_nonneg hp]
        exact hmodZ
      exact (nearSites_subset_of_mul hq0 hqw (by omega) h1).trans
        (nearSites_anti _ N (Nat.le_succ r))
    · -- `q c ≡ -|p|`
      have h1 : q * c + p.natAbs ≡ 0 [MOD 3^height N] := by
        apply Int.natCast_modEq_iff.mp
        push_cast
        rw [abs_of_nonpos hp]
        have h2 : (q:ℤ) * (c:ℤ) + -p ≡ p + -p [ZMOD 3^height N] := hmodZ.add_right _
        rw [add_neg_cancel] at h2
        exact h2
      have hqc3 : ¬ 3 ∣ q * c := by
        intro h3
        rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
        · exact hq h
        · exact hc3 h
      exact (nearSites_subset_of_mul hq0 hqw (by omega) (Nat.ModEq.refl _)).trans
        (nearSites_subset_of_add hqc3 h1)
  have hcard : ((nearSites c N (r + 1 + q)).card : ℝ) ≤ (nearSites p.natAbs N r).card := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- Under `NatTwistNoAtom` no rational twist has an atom at `0`. -/
theorem zoneWeight_rat_of_natTwistNoAtom (h : NatTwistNoAtom) {d : ℕ → Fin 3} (hd : d 0 ≠ 0)
    {p : ℤ} {q : ℕ} (hp : ¬ (3:ℤ) ∣ p) (hq0 : 0 < q) (hq : ¬ 3 ∣ q) (hrat : IsRatTwist d p q) :
    ZoneWeight d := by
  apply zoneWeight_rat_of_nat hd hq0 hq hrat
  apply h
  intro h3
  apply hp
  have h4 : (3:ℤ) ∣ (p.natAbs:ℤ) := by exact_mod_cast h3
  exact (Int.dvd_natAbs).mp h4

/-- **The powers of two control the unit fractions**: `ZoneWeight (natDigits 1)` gives
`ZoneWeight` for every twist `1 / q` and `-1 / q`. -/
@[blueprint (title := "No atom at 0 for the powers of two gives no atom at 0 for every twist ±1/q")]
theorem zoneWeight_unitFraction_of_one (h : ZoneWeight (natDigits 1)) {d : ℕ → Fin 3}
    (hd : d 0 ≠ 0) {p : ℤ} {q : ℕ} (hp : p = 1 ∨ p = -1) (hq0 : 0 < q) (hq : ¬ 3 ∣ q)
    (hrat : IsRatTwist d p q) : ZoneWeight d := by
  apply zoneWeight_rat_of_nat hd hq0 hq hrat
  have h1 : p.natAbs = 1 := by
    rcases hp with rfl | rfl <;> rfl
  rw [h1]
  exact h

end NormalNumbers.ConjecturePoolDigits.TwistMultiple
