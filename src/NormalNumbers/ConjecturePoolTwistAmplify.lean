/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistZones
import Mathlib.FieldTheory.Finite.Basic

/-!
# Amplification: Half-Atom forces every integer twist to carry no atom at 0

Companion to `docs/conjecture-pool/strips.md`, Part E7.4 (the amplification).  `ConjecturePoolTwistZones.amplify_count` is the finite count.  This file
carries it to the limit statement, which links the two named Props of that file.

* `card_sites`: the triangle through row `N` has `Σ_{n ≤ N} height n` sites.
* `two_mul_card_sites_le`, `le_two_mul_card_sites`: `2 #sites = (N+1) height N + O(N)`, by pairing
  rows `n` and `N - n`.
* `amplify_near`: the finite count for both signed neighbourhoods.
* `exists_twist_of_nat_atom`: if the integer twist `q` has near share `> ε` at every scale along
  cutoffs, then some unit twist has near share `> 1/2 + ε/8` at every scale along cutoffs.  The
  twist is built from nested resets `c * 2^k ≡ q (mod 3^height (k+T))` with `k = T - O(1)`.
* `zoneWeight_nat_of_halfAtom`: **`HalfAtom` implies `ZoneWeight` for every integer twist prime to
  3**, in particular for `c = 1` (`zoneWeight_one_of_halfAtom`).
* `NatTwistNoAtom`, `AmplificationConverse`: named Props.  The converse (Question (e) of E7.4, in
  qualitative form) is open.

The constant `ε/8` is not optimized; the doc's `1/(2 - β)` needs the cut `N = x k` with
`x - 1 = 1/(1 - β)` and is not formalized here.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistAmplify

open TwistReset TwistZones Filter

/-! ### Row lengths and the site count -/

private theorem hadd (s t : ℕ) : height s + height t ≤ height (s+t) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity)) (Nat.pow_log_le_self 3 (by positivity))

private theorem hmono : Monotone height :=
  fun _ _ h => Nat.log_monotone (Nat.pow_le_pow_right (by decide) h)

private theorem hsub (s t : ℕ) : height (s+t) ≤ height s + height t + 1 := by
  have h1 : 2^s < 3^(height s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^s)
  have h2 : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
  have h3 : 2^(s+t) < 3^(height s + height t + 2) := by
    calc 2^(s+t) = 2^s * 2^t := pow_add 2 s t
      _ ≤ 3^(height s + 1) * 2^t := Nat.mul_le_mul_right _ h1.le
      _ < 3^(height s + 1) * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 3^(height s + height t + 2) := by ring
  have h4 : height (s+t) < height s + height t + 2 := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

theorem height_zero : height 0 = 0 := by simp [height]

theorem height_le (n : ℕ) : height n ≤ n :=
  (Nat.log_mono_right (Nat.pow_le_pow_left (by decide) n)).trans
    (Nat.log_pow (by decide : 1 < 3) n).le

theorem half_le_height (n : ℕ) : n / 2 ≤ height n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc 3^(n/2) ≤ 4^(n/2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^(2*(n/2)) := by rw [pow_mul]; norm_num
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n 2)

/-- The triangle through row `N` has `Σ_{n ≤ N} height n` sites. -/
theorem card_sites (N : ℕ) :
    (sites 2 3 N Set.univ).card = ∑ n ∈ Finset.range (N+1), height n := by
  classical
  have hset : sites 2 3 N Set.univ = (Finset.range (N+1)).biUnion fun n =>
      (Finset.Icc 1 (height n)).image fun j => (n, j) := by
    ext ⟨n, j⟩
    rw [mem_sites (by decide : 2 ≤ 3), Finset.mem_biUnion]
    constructor
    · rintro ⟨hn, hnN, hj, hp, -⟩
      exact ⟨n, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr
        ⟨j, Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide) hp⟩, rfl⟩⟩
    · rintro ⟨n', hn', hmem⟩
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp hmem
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj'
      simp only [Prod.mk.injEq] at he
      obtain ⟨hnn, hjj⟩ := he
      rw [← hnn, ← hjj]
      have hpow : 3^j' ≤ 2^n' := Nat.pow_le_of_le_log (by positivity) hj2
      have hn1 : 1 ≤ n' := by
        by_contra h0
        have h00 : n' = 0 := by omega
        rw [h00, height_zero] at hj2
        omega
      exact ⟨hn1, by have := Finset.mem_range.mp hn'; omega, hj1, hpow, Set.mem_univ _⟩
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    have hinj : Function.Injective (fun j : ℕ => (n, j)) := fun a b h => (Prod.mk.inj h).2
    rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i', _, h⟩ := Finset.mem_image.mp hx'
    exact hab (congrArg Prod.fst h).symm

private theorem sum_height_reflect (N : ℕ) :
    ∑ n ∈ Finset.range (N+1), height (N - n) = ∑ n ∈ Finset.range (N+1), height n := by
  have h := Finset.sum_range_reflect (fun n => height n) (N+1)
  simpa using h

/-- Pairing rows `n` and `N - n`: `2 #sites ≤ (N+1) height N`. -/
theorem two_mul_card_sites_le (N : ℕ) :
    2 * (sites 2 3 N Set.univ).card ≤ (N+1) * height N := by
  rw [card_sites]
  calc 2 * ∑ n ∈ Finset.range (N+1), height n
      = ∑ n ∈ Finset.range (N+1), (height n + height (N - n)) := by
        rw [Finset.sum_add_distrib, sum_height_reflect]; ring
    _ ≤ ∑ _n ∈ Finset.range (N+1), height N := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
        have h := hadd n (N - n)
        rwa [Nat.add_sub_cancel' hn'] at h
    _ = (N+1) * height N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Pairing rows `n` and `N - n`, the other side: `(N+1) height N ≤ 2 #sites + (N+1)`. -/
theorem le_two_mul_card_sites (N : ℕ) :
    (N+1) * height N ≤ 2 * (sites 2 3 N Set.univ).card + (N+1) := by
  rw [card_sites]
  calc (N+1) * height N
      = ∑ _n ∈ Finset.range (N+1), height N := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range (N+1), (height n + height (N - n) + 1) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
        have h := hsub n (N - n)
        rwa [Nat.add_sub_cancel' hn'] at h
    _ = 2 * ∑ n ∈ Finset.range (N+1), height n + (N+1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_height_reflect, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        ring

/-! ### Near sites: dependence on the twist and on the scale -/

private theorem site_res_mod {c N : ℕ} {p : ℕ × ℕ} (hp : p ∈ sites 2 3 N Set.univ) :
    (c % 3^height N * 2^p.1) % 3^p.2 = (c * 2^p.1) % 3^p.2 := by
  obtain ⟨n, j⟩ := p
  obtain ⟨-, hnN, -, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have hj : j ≤ height N := (Nat.le_log_of_pow_le (by decide) hpow).trans (hmono hnN)
  exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 hj) (Nat.mod_modEq c _)).mul_right _

/-- The near sites through row `N` depend on the twist only modulo `3^height N`. -/
theorem nearSites_mod (c N r : ℕ) : nearSites (c % 3^height N) N r = nearSites c N r := by
  have h0 : nearZero (c % 3^height N) N r = nearZero c N r := by
    unfold nearZero
    exact Finset.filter_congr fun p hp => by rw [site_res_mod hp]
  have h1 : nearOne (c % 3^height N) N r = nearOne c N r := by
    unfold nearOne
    exact Finset.filter_congr fun p hp => by rw [site_res_mod hp]
  unfold nearSites
  rw [h0, h1]

/-- A finer scale has fewer near sites. -/
theorem nearSites_anti (c N : ℕ) {r r' : ℕ} (h : r ≤ r') : nearSites c N r' ⊆ nearSites c N r := by
  have hpw : 3^r ≤ 3^r' := Nat.pow_le_pow_right (by decide) h
  unfold nearSites nearZero nearOne
  apply Finset.union_subset_union
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, lt_of_le_of_lt (Nat.mul_le_mul_right _ hpw) hp.2⟩
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, le_trans (Nat.mul_le_mul_right _ hpw) hp.2⟩

/-- The twist with the ternary digits of the natural number `q`. -/
def natDigits (q : ℕ) : ℕ → Fin 3 := fun i => ⟨q / 3^i % 3, Nat.mod_lt _ (by decide)⟩

/-- A digit sequence that agrees with the digits of `c` below `B` has value `c mod 3^B`. -/
theorem digitsVal_eq_mod (d : ℕ → Fin 3) (c B : ℕ) (h : ∀ p < B, (d p : ℕ) = c / 3^p % 3) :
    digitsVal d B = c % 3^B := by
  induction B with
  | zero => simp [digitsVal, Nat.mod_one]
  | succ B ih =>
    have ih' := ih (fun p hp => h p (by omega))
    unfold digitsVal at ih' ⊢
    rw [Finset.sum_range_succ, ih', h B (by omega), Nat.mod_pow_succ]
    ring

theorem digitsVal_natDigits (q B : ℕ) : digitsVal (natDigits q) B = q % 3^B :=
  digitsVal_eq_mod _ q B (fun _ _ => rfl)

private theorem digit_congr {a b m p : ℕ} (h : a ≡ b [MOD 3^m]) (hp : p < m) :
    a / 3^p % 3 = b / 3^p % 3 := by
  have h' : a % (3^p * 3) = b % (3^p * 3) := by
    have h1 : a ≡ b [MOD 3^(p+1)] := Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.succ_le_of_lt hp)) h
    rw [pow_succ] at h1
    exact h1
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h']

/-! ### The finite count for both signed neighbourhoods -/

/-- The `q`-triangle's sites near `1` copy into the reset twist's sites near `1`. -/
theorem nearOne_card_le {q c k T : ℕ} (r : ℕ) (hc : c*2^k ≡ q [MOD 3^height (k+T)]) :
    (nearOne q T r).card ≤ (nearOne c (k+T) r).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (k+p.1, p.2))
  · rintro ⟨t,j⟩ hp
    rw [Finset.mem_coe] at hp ⊢
    obtain ⟨hs, hnear⟩ := Finset.mem_filter.mp hp
    obtain ⟨ht1, htT, hj1, hpow, _⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hjt : j ≤ height t := Nat.le_log_of_pow_le (by decide) hpow
    have hkt : k+t ≤ k+T := by omega
    have hjle : j ≤ height (k+T) := hjt.trans (hmono (by omega))
    have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 hjle) hc).mul_right (2^t)
    have hres : c*2^(k+t) % 3^j = q*2^t % 3^j := by
      simpa only [Nat.ModEq, pow_add, ← Nat.mul_assoc] using hmod
    show (k+t, j) ∈ nearOne c (k+T) r
    apply Finset.mem_filter.mpr
    refine ⟨(mem_sites (by decide)).2 ⟨by omega, hkt, hj1,
      hpow.trans (Nat.pow_le_pow_right (by decide) (by omega)), Set.mem_univ _⟩, ?_⟩
    change 3^r * (3^j - (c*2^(k+t)) % 3^j) ≤ 3^j
    rw [hres]
    exact hnear
  · rintro ⟨t,j⟩ _ ⟨s,l⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have hts : t = s := by omega
    rw [hts, h2]

/-- The amplification count for both signed neighbourhoods: a reset to an integer `q ≤ 3^M`
carries the zero zone together with a disjoint exact copy of the near sites of the `q`-triangle. -/
theorem amplify_near {q c k T M r : ℕ} (hr : 1 ≤ r) (hq : q ≤ 3^M)
    (hc : c*2^k ≡ q [MOD 3^height (k+T)]) :
    T*(height k-(M+r)) + (nearSites q T r).card ≤ (nearSites c (k+T) r).card := by
  classical
  have h0 := amplify_count r hq hc
  have h1 := nearOne_card_le r hc
  have e1 : (nearSites q T r).card = (nearZero q T r).card + (nearOne q T r).card :=
    Finset.card_union_of_disjoint (disjoint_nearZero_nearOne hr)
  have e2 : (nearSites c (k+T) r).card =
      (nearZero c (k+T) r).card + (nearOne c (k+T) r).card :=
    Finset.card_union_of_disjoint (disjoint_nearZero_nearOne hr)
  omega

/-! ### One reset step -/

private theorem share_arith {ε x ℓ C SN ST Z nr : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 1 ≤ x)
    (hℓx : ℓ ≤ x) (hℓ0 : 0 ≤ ℓ) (hbig : 4*(C+3) ≤ ε*ℓ)
    (hZ : x*(ℓ - C) ≤ Z) (hST : (x+1)*(ℓ-1) ≤ 2*ST) (hSN : 2*SN ≤ (2*x+1)*(2*ℓ+1))
    (hnr : ε*ST < nr) : (1/2 + ε/8)*SN < Z + nr := by
  have key : 4*(C+3)*x ≤ ε*ℓ*x := mul_le_mul_of_nonneg_right hbig (by linarith)
  have A : ε*(2*SN) ≤ ε*((2*x+1)*(2*ℓ+1)) := mul_le_mul_of_nonneg_left hSN hε.le
  have B : ε*((x+1)*(ℓ-1)) ≤ ε*(2*ST) := mul_le_mul_of_nonneg_left hST hε.le
  have hεx : ε*x ≤ x := mul_le_of_le_one_left (by linarith) hε1
  have hεℓ : 0 ≤ ε*ℓ := mul_nonneg hε.le hℓ0
  linarith

/-- One reset step.  Given a twist `c₀` modulo `3^B₀` that resets to `q` at row `k₀`, and a scale
`r` at which the `q`-triangle has near share `> ε` along cutoffs, there is a deeper reset
`(k, T, c)` extending `c₀` whose near share through row `k+T` exceeds `1/2 + ε/8`. -/
private theorem reset_step {q : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      ε * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ))
    {r : ℕ} (hr : 1 ≤ r) (k₀ c₀ B₀ : ℕ) (h₀ : c₀ * 2^k₀ ≡ q [MOD 3^B₀]) :
    ∃ k T c, B₀ < height (k+T) ∧ c ≡ c₀ [MOD 3^B₀] ∧ c * 2^k ≡ q [MOD 3^height (k+T)] ∧
      c < 3^height (k+T) ∧
      (1/2 + ε/8) * ((sites 2 3 (k+T) Set.univ).card : ℝ) <
        ((nearSites c (k+T) r).card : ℝ) := by
  -- the period of 2 modulo `3^B₀`
  obtain ⟨P, hPdef⟩ : ∃ P, P = Nat.totient (3^B₀) := ⟨_, rfl⟩
  have hP : 0 < P := by rw [hPdef]; exact Nat.totient_pos.mpr (by positivity)
  have h2P : 2^P ≡ 1 [MOD 3^B₀] := by
    rw [hPdef]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right B₀ (by norm_num))
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = P + 1 + q + r := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = ⌈4 * ((C:ℝ) + 3) / ε⌉₊ + B₀ + 1 := ⟨_, rfl⟩
  have hΛε : 4 * ((C:ℝ) + 3) ≤ ε * Λ := by
    have h1 : 4 * ((C:ℝ) + 3) / ε ≤ (⌈4 * ((C:ℝ) + 3) / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ⌈4 * ((C:ℝ) + 3) / ε⌉₊ ≤ Λ := by omega
    have h2 : (⌈4 * ((C:ℝ) + 3) / ε⌉₊ : ℝ) ≤ Λ := by exact_mod_cast h2'
    have h3 : 4 * ((C:ℝ) + 3) / ε ≤ Λ := h1.trans h2
    rw [div_le_iff₀ hε] at h3
    linarith
  -- a cutoff `T` of the `q`-triangle, far out
  obtain ⟨T, hT, hTnear⟩ := (frequently_atTop.mp (hfreq r hr)) (2*Λ + k₀ + 1)
  -- the reset row `k ≤ T`, congruent to `k₀` modulo the period
  obtain ⟨m, hm⟩ : ∃ m, m = (T - k₀) / P := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (T - k₀) % P := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₀ + P * m := ⟨_, rfl⟩
  have hdm : P * m + δ = T - k₀ := by rw [hm, hδ]; exact Nat.div_add_mod (T - k₀) P
  have hδP : δ < P := by rw [hδ]; exact Nat.mod_lt _ hP
  have hkT : k + δ = T := by omega
  have hkle : k ≤ T := by omega
  have h2k : 2^k ≡ 2^k₀ [MOD 3^B₀] := by
    have h := (h2P.pow m).mul_left (2^k₀)
    rw [one_pow, mul_one] at h
    rw [hk, pow_add, pow_mul]
    exact h
  have hΛT : Λ ≤ height T := le_trans (by omega) (half_le_height T)
  have hTN : height T ≤ height (k+T) := hmono (by omega)
  have hB : B₀ < height (k+T) := by omega
  -- the twist: `c ≡ q * 2^(-k)` modulo `3^height (k+T)`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Nat.totient (3^height (k+T)) := ⟨_, rfl⟩
  have hφpos : 0 < φ := by rw [hφ]; exact Nat.totient_pos.mpr (by positivity)
  have h2φ : 2^φ ≡ 1 [MOD 3^height (k+T)] := by
    rw [hφ]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨c, hcdef⟩ : ∃ c, c = (q * (2^(φ-1))^k) % 3^height (k+T) := ⟨_, rfl⟩
  have hclt : c < 3^height (k+T) := by rw [hcdef]; exact Nat.mod_lt _ (by positivity)
  have hc : c * 2^k ≡ q [MOD 3^height (k+T)] := by
    have h1 : c ≡ q * (2^(φ-1))^k [MOD 3^height (k+T)] := by
      rw [hcdef]; exact Nat.mod_modEq _ _
    have h2 := h1.mul_right (2^k)
    have e : q * (2^(φ-1))^k * 2^k = q * (2^φ)^k := by
      rw [mul_assoc, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hφpos]
    rw [e] at h2
    have h3 := (h2φ.pow k).mul_left q
    rw [one_pow, mul_one] at h3
    exact h2.trans h3
  have hcc : c ≡ c₀ [MOD 3^B₀] := by
    have h1 : c * 2^k ≡ q [MOD 3^B₀] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hB.le) hc
    have h2 : c₀ * 2^k ≡ q [MOD 3^B₀] := (h2k.mul_left c₀).trans h₀
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow B₀ k (by norm_num : Nat.Coprime 3 2)) (h1.trans h2.symm)
  -- the count
  have hq3 : q ≤ 3^q := (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hamp := amplify_near (M := q) hr hq3 hc
  have hS1 := le_two_mul_card_sites T
  have hS2 := two_mul_card_sites_le (k+T)
  have hhk : height T ≤ height k + P := by
    have h1 := hsub k δ
    rw [hkT] at h1
    have h2 := height_le δ
    omega
  have hhN : height (k+T) ≤ 2 * height T + 1 := by
    have h1 := hsub k T
    have h2 : height k ≤ height T := hmono hkle
    omega
  have hS2' : 2 * (sites 2 3 (k+T) Set.univ).card ≤ (2*T+1) * (2 * height T + 1) :=
    hS2.trans (Nat.mul_le_mul (by omega) hhN)
  have hZ : T * height T ≤ T * (height k - (q + r)) + T * C := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left T (by omega)
  -- to the reals
  have hZr : (T:ℝ) * ((height T : ℝ) - C) ≤ ((T * (height k - (q + r)) : ℕ) : ℝ) := by
    have h : ((T * height T : ℕ) : ℝ) ≤ ((T * (height k - (q + r)) + T * C : ℕ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at h ⊢
    linarith
  have hST : ((T:ℝ)+1) * ((height T : ℝ) - 1) ≤ 2 * ((sites 2 3 T Set.univ).card : ℝ) := by
    have h : (((T+1) * height T : ℕ) : ℝ) ≤
        ((2 * (sites 2 3 T Set.univ).card + (T+1) : ℕ) : ℝ) := by exact_mod_cast hS1
    push_cast at h
    linarith
  have hSN : 2 * ((sites 2 3 (k+T) Set.univ).card : ℝ) ≤
      (2*(T:ℝ)+1) * (2*(height T : ℝ)+1) := by
    have h : ((2 * (sites 2 3 (k+T) Set.univ).card : ℕ) : ℝ) ≤
        (((2*T+1) * (2 * height T + 1) : ℕ) : ℝ) := by exact_mod_cast hS2'
    push_cast at h
    linarith
  have hampr : ((T * (height k - (q + r)) : ℕ) : ℝ) + ((nearSites q T r).card : ℝ) ≤
      ((nearSites c (k+T) r).card : ℝ) := by exact_mod_cast hamp
  have hx : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hℓx : (height T : ℝ) ≤ T := by exact_mod_cast height_le T
  have hbig : 4 * ((C:ℝ) + 3) ≤ ε * (height T : ℝ) := by
    have h : (Λ:ℝ) ≤ height T := by exact_mod_cast hΛT
    exact le_trans hΛε (mul_le_mul_of_nonneg_left h hε.le)
  have key := share_arith hε hε1 hx hℓx (Nat.cast_nonneg _) hbig hZr hST hSN hTnear
  exact ⟨k, T, c, hB, hcc, hc, hclt, lt_of_lt_of_le key hampr⟩

/-! ### Nested resets -/

private theorem exists_seq {α : Type*} (G : α → Prop) (R : ℕ → α → α → Prop) (a₀ : α) (h₀ : G a₀)
    (hstep : ∀ i a, G a → ∃ b, G b ∧ R i a b) :
    ∃ f : ℕ → α, ∀ i, G (f i) ∧ R i (f i) (f (i+1)) := by
  classical
  let F : ℕ → {a // G a} := fun n => Nat.rec (motive := fun _ => {a // G a}) ⟨a₀, h₀⟩
    (fun i s => ⟨Classical.choose (hstep i s.1 s.2), (Classical.choose_spec (hstep i s.1 s.2)).1⟩) n
  exact ⟨fun n => (F n).1,
    fun i => ⟨(F i).2, (Classical.choose_spec (hstep i (F i).1 (F i).2)).2⟩⟩

/-- A reset state `(k, T, c)`: the twist `c` resets to `q` at row `k`, valid through row `k+T`. -/
private abbrev Good (q : ℕ) (s : ℕ × ℕ × ℕ) : Prop :=
  s.2.2 * 2^s.1 ≡ q [MOD 3^height (s.1 + s.2.1)]

/-- The next reset state extends the twist, is deeper, and has large near share at scale `i+1`. -/
private abbrev Next (ε : ℝ) (i : ℕ) (a b : ℕ × ℕ × ℕ) : Prop :=
  height (a.1 + a.2.1) < height (b.1 + b.2.1) ∧
  b.2.2 ≡ a.2.2 [MOD 3^height (a.1 + a.2.1)] ∧
  b.2.2 < 3^height (b.1 + b.2.1) ∧
  (1/2 + ε/8) * ((sites 2 3 (b.1 + b.2.1) Set.univ).card : ℝ) <
    ((nearSites b.2.2 (b.1 + b.2.1) (i+1)).card : ℝ)

/-- **Amplification, limit form** (E7.4).  If the integer twist `q`, prime to 3, has near share
`> ε` at every scale along cutoffs, then some unit twist has near share `> 1/2 + ε/8` at every
scale along cutoffs. -/
@[blueprint (title := "Amplification: an atom of an integer twist gives a twist with an atom above 1/2")]
theorem exists_twist_of_nat_atom {q : ℕ} (hq : ¬ 3 ∣ q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      ε * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      (1/2 + ε/8) * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  classical
  have hG0 : Good q (0, 0, 0) := by
    show 0 * 2^0 ≡ q [MOD 3^height (0 + 0)]
    simp [height, Nat.ModEq, Nat.mod_one]
  obtain ⟨f, hf⟩ := exists_seq (Good q) (Next ε) (0, 0, 0) hG0 (by
    rintro i ⟨k₀, T₀, c₀⟩ hG
    obtain ⟨k, T, c, h1, h2, h3, h4, h5⟩ :=
      reset_step hε hε1 hfreq (r := i+1) (by omega) k₀ c₀ (height (k₀ + T₀)) hG
    exact ⟨(k, T, c), h3, h1, h2, h4, h5⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (f i).1 + (f i).2.1 :=
    ⟨fun i => (f i).1 + (f i).2.1, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ i, K i = (f i).1 := ⟨fun i => (f i).1, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (f i).2.2 := ⟨fun i => (f i).2.2, fun _ => rfl⟩
  have hgood : ∀ i, c i * 2^(K i) ≡ q [MOD 3^height (N i)] := by
    intro i; rw [hc, hK, hN]; exact (hf i).1
  have hgrow : ∀ i, height (N i) < height (N (i+1)) := by
    intro i; rw [hN, hN]; exact (hf i).2.1
  have hnest1 : ∀ i, c (i+1) ≡ c i [MOD 3^height (N i)] := by
    intro i; rw [hc, hc, hN]; exact (hf i).2.2.1
  have hlt : ∀ i, c (i+1) < 3^height (N (i+1)) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.1
  have hcount : ∀ i, (1/2 + ε/8) * ((sites 2 3 (N (i+1)) Set.univ).card : ℝ) <
      ((nearSites (c (i+1)) (N (i+1)) (i+1)).card : ℝ) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.2
  have hBmono : Monotone fun i => height (N i) :=
    monotone_nat_of_le_succ fun i => (hgrow i).le
  have hBge : ∀ i, i ≤ height (N i) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hgrow i; omega
  have hnest : ∀ i j, i ≤ j → c j ≡ c i [MOD 3^height (N i)] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hBmono hij)) (hnest1 j)).trans ih
  have hval : ∀ i, 1 ≤ i →
      digitsVal (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (height (N i)) = c i := by
    intro i hi
    have h := digitsVal_eq_mod
      (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) (c i) (height (N i)) (by
        intro p hp
        show c (p+1) / 3^p % 3 = c i / 3^p % 3
        rcases le_total (p+1) i with hle | hle
        · exact (digit_congr (hnest (p+1) i hle)
            (lt_of_lt_of_le (Nat.lt_succ_self p) (hBge (p+1)))).symm
        · exact digit_congr (hnest i (p+1) hle) hp)
    rw [h]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact Nat.mod_eq_of_lt (hlt i')
  refine ⟨fun p => ⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro h0
    have hv : c (0+1) / 3^0 % 3 = 0 := congrArg Fin.val h0
    rw [pow_zero, Nat.div_one] at hv
    have h3 : 3 ∣ c 1 := Nat.dvd_of_mod_eq_zero hv
    have hB1 : 1 ≤ height (N 1) := hBge 1
    have hm : c 1 * 2^(K 1) ≡ q [MOD 3] :=
      Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) (hgood 1)
    exact hq ((hm.dvd_iff (dvd_refl 3)).mp (Dvd.dvd.mul_right h3 _))
  · intro r hr
    rw [frequently_atTop]
    intro a
    refine ⟨N (a + r + 1), ?_, ?_⟩
    · have h1 := hBge (a + r + 1)
      have h2 := height_le (N (a + r + 1))
      omega
    · rw [hval (a + r + 1) (by omega)]
      have h1 := hcount (a + r)
      have h2 := Finset.card_le_card
        (nearSites_anti (c (a + r + 1)) (N (a + r + 1)) (show r ≤ a + r + 1 by omega))
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)

/-! ### The edge between the two named Props -/

/-- **`HalfAtom` implies `ZoneWeight` for every integer twist prime to 3** (E7.4).  Universal
Half-Atom forces every triangle `q * 2^n` to carry no atom at `0`.  So Half-Atom is at least as
hard as "no atom at `0`" for the powers of two themselves. -/
@[blueprint (title := "Half-Atom forces every integer twist to carry no atom at zero")]
theorem zoneWeight_nat_of_halfAtom (hHA : HalfAtom) {q : ℕ} (hq : ¬ 3 ∣ q) :
    ZoneWeight (natDigits q) := by
  by_contra hZ
  have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      ε * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal (natDigits q) (height N)) N r).card : ℝ) := by
    by_contra hne
    apply hZ
    intro ε hε
    by_contra hr
    apply hne
    refine ⟨ε, hε, fun r hr1 => ?_⟩
    by_contra hfr
    apply hr
    exact ⟨r, hr1, (Filter.not_frequently.mp hfr).mono fun N hN => not_lt.mp hN⟩
  obtain ⟨ε, hε, hfr⟩ := hex
  have hfreq : ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      min ε 1 * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites q N r).card : ℝ) := by
    intro r hr
    refine (hfr r hr).mono fun N hN => ?_
    rw [digitsVal_natDigits, nearSites_mod] at hN
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)) hN
  obtain ⟨d, hd0, hd⟩ :=
    exists_twist_of_nat_atom hq (lt_min hε one_pos) (min_le_right _ _) hfreq
  obtain ⟨r, hr, hev⟩ := hHA d hd0 (min ε 1 / 8) (div_pos (lt_min hε one_pos) (by norm_num))
  obtain ⟨N, h1, h2⟩ := ((hd r hr).and_eventually hev).exists
  exact absurd h1 (not_lt.mpr h2)

/-- `HalfAtom` implies that the triangle of the powers of two has no atom at `0`. -/
theorem zoneWeight_one_of_halfAtom (hHA : HalfAtom) : ZoneWeight (natDigits 1) :=
  zoneWeight_nat_of_halfAtom hHA (by decide)

/-- No integer twist prime to 3 has an atom at `0` (a named Prop, not asserted).  For `q = 1` this
is "no limit of the site measures of the powers of two has an atom at `0`". -/
def NatTwistNoAtom : Prop := ∀ q : ℕ, ¬ 3 ∣ q → ZoneWeight (natDigits q)

theorem natTwistNoAtom_of_halfAtom (hHA : HalfAtom) : NatTwistNoAtom :=
  fun _ hq => zoneWeight_nat_of_halfAtom hHA hq

/-- **Question (e)** of E7.4 in qualitative form (a named Prop, open): the amplification is the only
way past `1/2`.  With `natTwistNoAtom_of_halfAtom` it would make `HalfAtom` equivalent to
`NatTwistNoAtom`.  Evidence:
the finite search D7 of `docs/conjecture-pool/strips.md` (every maximizer through `B = 28` is a
single exact reset), which is far too small to bear on the limit.  No mechanism is known: the zones
of an integer `A * 2^t` with `A` of size `3^(θN)` are as free as those of a twist. -/
def AmplificationConverse : Prop := NatTwistNoAtom → HalfAtom

end NormalNumbers.ConjecturePoolDigits.TwistAmplify
