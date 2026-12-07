/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistReset
import NormalNumbers.PadicValNatBridge

/-!
# Zones of a 3-adic twist: the pure-reset ceiling and the counting bound

Companion to `docs/conjecture-pool/strips.md`, Part E7.  A twist is represented, as in
`ConjecturePoolTwistReset`, by a natural number `c` standing for the unit modulo a large power of 3.
Site `(n, j)` of the twisted triangle has residue `(c * 2^n) % 3^j`.

* `nearOne`, `nearSites`: the two signed `3^(-r)`-neighbourhoods of `0` on the circle.  For `r ≥ 1`
  they are disjoint.
* `pureReset`: sites whose residue is `± 2^a` with `2^a * 3^r < 3^j`, i.e. whose anchor has `A = 1`.
* `three_pow_dvd_two_pow_sub_one_le`, `three_pow_dvd_two_pow_add_one_le`: lifting the exponent at 3.
* `anchor_depth_le`: two distinct pure anchors through row `N` cannot both have depth
  `> 1 + log₃ N` (E7.3, R1 step 2).
* `pureReset_card_le`: **Theorem R1**, the pure-reset ceiling
  `#pureReset ≤ max_k height k * (N+1-k) + (N+1) * (1 + log₃ N)`.
* `card_zone_le`: the counting bound: the residues `c mod 3^B` satisfying a list of zone constraints
  number at most `3^(B - |⋃ ranges|)`.
* `amplify_count`: the amplification as a finite count: a reset to an ordinary integer `q`
  carries the zero zone of `small_residue_count` plus a disjoint exact copy of the `q`-triangle.
* `HalfAtom`, `ZoneWeight`: named Props (E7.4, E8.4), not asserted.

Every theorem of this file is proved; the open content is the two named Props.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistZones

open TwistReset

/-- Sites whose residue lies within `3^(j-r)` of `3^j`, i.e. whose top `r` digits are all `2`. -/
noncomputable def nearOne (c N r : ℕ) : Finset (ℕ × ℕ) :=
  (sites 2 3 N Set.univ).filter fun p => 3^r * (3^p.2 - (c*2^p.1) % 3^p.2) ≤ 3^p.2

/-- The near-`0` sites on the circle: within `3^(-r)` of `0` from either side. -/
noncomputable def nearSites (c N r : ℕ) : Finset (ℕ × ℕ) := nearZero c N r ∪ nearOne c N r

/-- For `r ≥ 1` the two signed neighbourhoods are disjoint (at `r = 0` they overlap). -/
theorem disjoint_nearZero_nearOne {c N r : ℕ} (hr : 1 ≤ r) :
    Disjoint (nearZero c N r) (nearOne c N r) := by
  rw [Finset.disjoint_left]
  intro p h0 h1
  simp only [nearZero, nearOne, Finset.mem_filter] at h0 h1
  obtain ⟨-, h0⟩ := h0
  obtain ⟨-, h1⟩ := h1
  have hpos : 0 < 3^p.2 := by positivity
  have hlt : (c*2^p.1) % 3^p.2 < 3^p.2 := Nat.mod_lt _ hpos
  have h3 : 3 ≤ 3^r := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^r := Nat.pow_le_pow_right (by norm_num) hr
  have h0' : 3 * ((c*2^p.1) % 3^p.2) < 3^p.2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) h0
  have h1' : 3 * (3^p.2 - (c*2^p.1) % 3^p.2) ≤ 3^p.2 :=
    le_trans (Nat.mul_le_mul_right _ h3) h1
  generalize (c*2^p.1) % 3^p.2 = ρ at h0' h1' hlt
  generalize 3^p.2 = M at h0' h1' hlt hpos
  omega

/-- Pure-reset sites: the residue is `± 2^a` modulo `3^j` with `2^a * 3^r < 3^j`. -/
noncomputable def pureReset (c N r : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => ∃ a, 2^a * 3^r < 3^p.2 ∧
    (((c : ℤ) * 2^p.1 ≡ 2^a [ZMOD 3^p.2]) ∨ ((c : ℤ) * 2^p.1 ≡ -2^a [ZMOD 3^p.2]))

/-- Every pure-reset site is a near site. -/
theorem pureReset_subset_nearSites (c N r : ℕ) : pureReset c N r ⊆ nearSites c N r := by
  classical
  intro p hp
  simp only [pureReset, Finset.mem_filter] at hp
  obtain ⟨hs, a, ha, hmod⟩ := hp
  simp only [nearSites, nearZero, nearOne, Finset.mem_union, Finset.mem_filter]
  have ha' : 2^a < 3^p.2 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) ha
  have hapos : 0 < 2^a := by positivity
  rcases hmod with h | h
  · left
    refine ⟨hs, ?_⟩
    have hmodN : c*2^p.1 ≡ 2^a [MOD 3^p.2] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact h
    have hres : (c*2^p.1) % 3^p.2 = 2^a := by
      have h' : c*2^p.1 % 3^p.2 = 2^a % 3^p.2 := hmodN
      rw [h', Nat.mod_eq_of_lt ha']
    rw [hres, mul_comm]
    exact ha
  · right
    refine ⟨hs, ?_⟩
    have hmodN : c*2^p.1 ≡ 3^p.2 - 2^a [MOD 3^p.2] := by
      apply Int.natCast_modEq_iff.mp
      rw [Nat.cast_sub ha'.le]
      push_cast
      have h3 : (3:ℤ)^p.2 - 2^a ≡ -2^a [ZMOD 3^p.2] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      exact h.trans h3.symm
    have hres : (c*2^p.1) % 3^p.2 = 3^p.2 - 2^a := by
      have h' : c*2^p.1 % 3^p.2 = (3^p.2 - 2^a) % 3^p.2 := hmodN
      rw [h', Nat.mod_eq_of_lt (by omega)]
    have hsub : 3^p.2 - (3^p.2 - 2^a) = 2^a := by omega
    rw [hres, hsub, mul_comm]
    exact ha.le

/-- Lifting the exponent at 3, minus sign: `v₃(2^m - 1) ≤ 1 + log₃ m` for `m ≥ 1`. -/
theorem three_pow_dvd_two_pow_sub_one_le {d m : ℕ} (hm : 1 ≤ m) (h : 3^d ∣ 2^m - 1) :
    d ≤ 1 + Nat.log 3 m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · omega
  have h3 : 3 ∣ 2^m - 1 := (dvd_pow_self 3 (by omega)).trans h
  have hpos : 1 ≤ 2^m := Nat.one_le_two_pow
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have hk : k ≠ 0 := by omega
    have e : 2^(2*k) - 1 = 4^k - 1^k := by rw [pow_mul, one_pow]; norm_num
    have hval := padicValNat.pow_sub_pow (p := 3) ⟨1, rfl⟩ (x := 4) (y := 1) (by norm_num)
      (by norm_num) (by norm_num) hk
    have h43 : padicValNat 3 (4 - 1) = 1 := by
      rw [show (4 - 1 : ℕ) = 3 from rfl]; exact padicValNat_self
    have hne : 2^(2*k) - 1 ≠ 0 := by
      have : 2^1 < 2^(2*k) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hle := (padicValNat_dvd_iff_le (p := 3) hne).1 h
    rw [e, hval, h43] at hle
    have hlog := padicValNat_le_nat_log (p := 3) k
    have hmono : Nat.log 3 k ≤ Nat.log 3 (2*k) := Nat.log_mono_right (by omega)
    omega
  · exfalso
    have h2 : 2^(2*k+1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    omega

/-- Lifting the exponent at 3, plus sign: `v₃(2^m + 1) ≤ 1 + log₃ m`. -/
theorem three_pow_dvd_two_pow_add_one_le {d m : ℕ} (h : 3^d ∣ 2^m + 1) :
    d ≤ 1 + Nat.log 3 m := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · omega
  have h3 : 3 ∣ 2^m + 1 := (dvd_pow_self 3 (by omega)).trans h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · exfalso
    have h2 : 2^(2*k) % 3 = 1 := by
      rw [pow_mul, Nat.pow_mod]; norm_num
    omega
  · have hval := padicValNat.pow_add_pow (p := 3) ⟨1, rfl⟩ (x := 2) (y := 1) (by norm_num)
      (by norm_num) (n := 2*k+1) ⟨k, rfl⟩
    rw [one_pow] at hval
    have h21 : padicValNat 3 (2 + 1) = 1 := by
      rw [show (2 + 1 : ℕ) = 3 from rfl]; exact padicValNat_self
    have hle := (padicValNat_dvd_iff_le (p := 3) (a := 2^(2*k+1) + 1) (by positivity)).1 h
    rw [hval, h21] at hle
    have hlog := padicValNat_le_nat_log (p := 3) (2*k+1)
    omega

/-- R1 step 2: two pure anchors `(k, ε)`, `(k', ε')` with `k < k' ≤ N` and a common depth `d`
force `d ≤ 1 + log₃ N`. -/
theorem anchor_depth_le {c k k' N d : ℕ} {ε ε' : ℤ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hkk : k < k') (hk' : k' ≤ N)
    (h : (c : ℤ) * 2^k ≡ ε [ZMOD 3^d]) (h' : (c : ℤ) * 2^k' ≡ ε' [ZMOD 3^d]) :
    d ≤ 1 + Nat.log 3 N := by
  obtain ⟨m, rfl⟩ : ∃ m, k' = k + m := ⟨k' - k, by omega⟩
  have hm : 1 ≤ m := by omega
  have key : ε * 2^m ≡ ε' [ZMOD 3^d] := by
    have h1 := h.mul_right (2^m)
    rw [mul_assoc, ← pow_add] at h1
    exact h1.symm.trans h'
  have hlog : Nat.log 3 m ≤ Nat.log 3 N := Nat.log_mono_right (by omega)
  have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have key2 : (2:ℤ)^m ≡ ε * ε' [ZMOD 3^d] := by
    have h1 := key.mul_left ε
    rwa [← mul_assoc, hsq, one_mul] at h1
  have hd : (3:ℤ)^d ∣ 2^m - ε * ε' := key2.symm.dvd
  have hcases : ε * ε' = 1 ∨ ε * ε' = -1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  rcases hcases with e | e
  · rw [e] at hd
    have hle : 1 ≤ 2^m := Nat.one_le_two_pow
    have hd' : 3^d ∣ 2^m - 1 := by zify [hle]; exact hd
    exact (three_pow_dvd_two_pow_sub_one_le hm hd').trans (by omega)
  · rw [e, sub_neg_eq_add] at hd
    have hd' : 3^d ∣ 2^m + 1 := by zify; exact hd
    exact (three_pow_dvd_two_pow_add_one_le hd').trans (by omega)

/-- The same anchor row with both signs has depth 0. -/
theorem anchor_depth_eq_zero_of_signs {c k d : ℕ}
    (h : (c : ℤ) * 2^k ≡ 1 [ZMOD 3^d]) (h' : (c : ℤ) * 2^k ≡ -1 [ZMOD 3^d]) : d = 0 := by
  have h2 : (-1 : ℤ) ≡ 1 [ZMOD 3^d] := h'.symm.trans h
  have hd : (3 : ℤ)^d ∣ 1 - (-1) := h2.dvd
  have e : (1 : ℤ) - (-1) = 2 := by norm_num
  rw [e] at hd
  by_contra hne
  have h3 : (3 : ℤ) ∣ 2 := (dvd_pow_self 3 hne).trans hd
  exact absurd h3 (by decide)

/-- `height` is subadditive up to one: `height (s + t) ≤ height s + height t + 1`. -/
private theorem height_add_le (s t : ℕ) : height (s+t) ≤ height s + height t + 1 := by
  have h1 : 2^s < 3^(height s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^s)
  have h2 : 2^t < 3^(height t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)
  have h3 : 2^(s+t) < 3^(height s + height t + 2) := by
    calc 2^(s+t) = 2^s * 2^t := pow_add 2 s t
      _ ≤ 3^(height s + 1) * 2^t := Nat.mul_le_mul_right _ h1.le
      _ < 3^(height s + 1) * 3^(height t + 1) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
      _ = 3^(height s + height t + 2) := by ring
  have h4 : height (s+t) < height s + height t + 2 := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

/-- A site whose residue is below `3^j / (2^m 3^r)`-scale sits above column `height m + r`. -/
private theorem col_lower {m r j : ℕ} (h : 2^m * 3^r < 3^j) : height m + r < j := by
  have h1 : 3^(height m) ≤ 2^m := Nat.pow_log_le_self 3 (by positivity)
  have h2 : 3^(height m + r) < 3^j :=
    calc 3^(height m + r) = 3^(height m) * 3^r := pow_add 3 _ _
      _ ≤ 2^m * 3^r := Nat.mul_le_mul_right _ h1
      _ < 3^j := h
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2

/-- Cancelling `2^a`: a site congruence `c 2^n ≡ ε 2^a` gives the anchor congruence
`c 2^(n-a) ≡ ε` at the same depth. -/
private theorem anchor_of_site {c n j a : ℕ} {ε : ℤ} (han : a ≤ n)
    (h : (c : ℤ) * 2^n ≡ ε * 2^a [ZMOD 3^j]) : (c : ℤ) * 2^(n-a) ≡ ε [ZMOD 3^j] := by
  have h32 : IsCoprime (3:ℤ) 2 := ⟨1, -1, by norm_num⟩
  have hcop : IsCoprime ((3:ℤ)^j) ((2:ℤ)^a) := IsCoprime.pow h32
  rw [Int.modEq_iff_dvd] at h ⊢
  have hpow : (2:ℤ)^n = 2^(n-a) * 2^a := by rw [← pow_add, Nat.sub_add_cancel han]
  have e : ε * 2^a - (c:ℤ) * 2^n = (ε - (c:ℤ) * 2^(n-a)) * 2^a := by
    rw [hpow]; ring
  rw [e] at h
  exact hcop.dvd_of_dvd_mul_right h

/-- Step 1 of Theorem R1: a pure-reset site `(n, j)` has an anchor `(k, ε)` with `k ≤ n`, depth at
least `j`, and offset `n - k` small against the column. -/
private theorem exists_anchor {c N r : ℕ} {p : ℕ × ℕ} (hp : p ∈ pureReset c N r) :
    ∃ (k : ℕ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ k ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ 3^p.2 ≤ 2^p.1 ∧
      2^(p.1-k) * 3^r < 3^p.2 ∧ (c : ℤ) * 2^k ≡ ε [ZMOD 3^p.2] := by
  classical
  obtain ⟨n, j⟩ := p
  simp only [pureReset, Finset.mem_filter] at hp
  obtain ⟨hs, a, ha, hmod⟩ := hp
  obtain ⟨hn1, hnN, hj1, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
  have h2a : 2^a < 2^n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) (lt_of_lt_of_le ha hpow)
  have han : a < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2a
  have hk : n - (n - a) = a := by omega
  rcases hmod with h | h
  · refine ⟨n - a, 1, Or.inl rfl, Nat.sub_le _ _, hnN, hj1, hpow, ?_, ?_⟩
    · show 2^(n - (n - a)) * 3^r < 3^j
      rw [hk]
      exact ha
    · show (c : ℤ) * 2^(n - a) ≡ 1 [ZMOD 3^j]
      exact anchor_of_site han.le (by rw [one_mul]; exact h)
  · refine ⟨n - a, -1, Or.inr rfl, Nat.sub_le _ _, hnN, hj1, hpow, ?_, ?_⟩
    · show 2^(n - (n - a)) * 3^r < 3^j
      rw [hk]
      exact ha
    · show (c : ℤ) * 2^(n - a) ≡ -1 [ZMOD 3^j]
      exact anchor_of_site han.le (by rw [neg_one_mul]; exact h)

/-- **Theorem R1** (E7.3): the pure-reset ceiling.  Asymptotically the right side is
`θ N²/4 + O(N log N)`, half the triangle. -/
@[blueprint (title := "Theorem R1: the pure-reset ceiling for every 3-adic twist of the triangle")]
theorem pureReset_card_le (c N r : ℕ) (hr : 1 ≤ r) :
    (pureReset c N r).card ≤
      (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) + (N+1) * (1 + Nat.log 3 N) := by
  classical
  obtain ⟨H, hH⟩ : ∃ H, H = 1 + Nat.log 3 N := ⟨_, rfl⟩
  rw [← hH]
  -- shallow sites: columns `j ≤ H`
  have hshallow : ((pureReset c N r).filter fun p : ℕ × ℕ => ¬ H < p.2).card ≤ (N+1) * H := by
    have hsub : ((pureReset c N r).filter fun p : ℕ × ℕ => ¬ H < p.2) ⊆
        Finset.range (N+1) ×ˢ Finset.Icc 1 H := by
      intro p hp
      obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, ε, -, -, hN, hj1, -, -, -⟩ := exists_anchor hpP
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨hj1, by omega⟩⟩
    calc ((pureReset c N r).filter fun p : ℕ × ℕ => ¬ H < p.2).card
        ≤ (Finset.range (N+1) ×ˢ Finset.Icc 1 H).card := Finset.card_le_card hsub
      _ = (N+1) * H := by
          rw [Finset.card_product, Finset.card_range, Nat.card_Icc, Nat.add_sub_cancel]
  -- deep sites: columns `j > H`; they share one anchor row
  have hdeep : ((pureReset c N r).filter fun p : ℕ × ℕ => H < p.2).card ≤
      (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) := by
    rcases Finset.eq_empty_or_nonempty ((pureReset c N r).filter fun p : ℕ × ℕ => H < p.2)
      with he | ⟨p0, hp0⟩
    · rw [he, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨hp0P, hp0H⟩ := Finset.mem_filter.mp hp0
    obtain ⟨k0, ε0, hε0, hk0n, hn0N, -, -, -, hmod0⟩ := exists_anchor hp0P
    have hm0 : (c : ℤ) * 2^k0 ≡ ε0 [ZMOD 3^(H+1)] :=
      Int.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hmod0
    have hanchor : ∀ p ∈ (pureReset c N r).filter fun p : ℕ × ℕ => H < p.2,
        k0 ≤ p.1 ∧ p.1 ≤ N ∧ 3^p.2 ≤ 2^p.1 ∧ 2^(p.1-k0) * 3^r < 3^p.2 := by
      intro p hp
      obtain ⟨hpP, hpH⟩ := Finset.mem_filter.mp hp
      obtain ⟨k, ε, hε, hkn, hnN, -, hpow, hlt, hmod⟩ := exists_anchor hpP
      have hm : (c : ℤ) * 2^k ≡ ε [ZMOD 3^(H+1)] :=
        Int.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) hmod
      have hk : k = k0 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
        · have h1 := anchor_depth_le hε hε0 hlt' (by omega : k0 ≤ N) hm hm0
          omega
        · have h1 := anchor_depth_le hε0 hε hgt' (by omega : k ≤ N) hm0 hm
          omega
      subst hk
      exact ⟨hkn, hnN, hpow, hlt⟩
    have hcount : ((pureReset c N r).filter fun p : ℕ × ℕ => H < p.2).card ≤
        (Finset.Icc k0 N ×ˢ Finset.Icc 1 (height k0)).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 - (height (p.1-k0) + r)))
      · intro p hp
        obtain ⟨hk, hN, hpow, hlt⟩ := hanchor p hp
        have hlow := col_lower hlt
        have hup : p.2 ≤ height p.1 := Nat.le_log_of_pow_le (by decide) hpow
        have hadd := height_add_le (p.1-k0) k0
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
        have hlow := col_lower hlt
        have hlow' := col_lower hlt'
        simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        rw [h1] at h2 hlow
        exact Prod.ext h1 (by omega)
    calc ((pureReset c N r).filter fun p : ℕ × ℕ => H < p.2).card
        ≤ (Finset.Icc k0 N ×ˢ Finset.Icc 1 (height k0)).card := hcount
      _ = height k0 * (N+1-k0) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.mul_comm]
      _ ≤ (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) :=
          Finset.le_sup (f := fun k => height k * (N+1-k)) (Finset.mem_range.mpr (by omega))
  calc (pureReset c N r).card
      = ((pureReset c N r).filter fun p : ℕ × ℕ => H < p.2).card +
        ((pureReset c N r).filter fun p : ℕ × ℕ => ¬ H < p.2).card :=
        (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => H < p.2)).symm
    _ ≤ (Finset.range (N+1)).sup (fun k => height k * (N+1-k)) + (N+1) * H :=
        Nat.add_le_add hdeep hshallow

/-- A zone constraint: the digits of `c * 2^k` at positions `σ, …, b-1` are all `0` (`pos`) or all
`2` (`¬ pos`). -/
def ZoneConstraint (c k σ b : ℕ) (pos : Bool) : Prop :=
  if pos then (c*2^k) % 3^b < 3^σ else 3^b ≤ (c*2^k) % 3^b + 3^σ

instance (c k σ b : ℕ) (pos : Bool) : Decidable (ZoneConstraint c k σ b pos) := by
  unfold ZoneConstraint; split <;> infer_instance

/-- Two naturals in a window `[M - m, M)` that are congruent modulo `m` are equal. -/
private theorem eq_of_modEq_of_window {x x' m M : ℕ} (hx : x ≡ x' [MOD m])
    (h : M ≤ x + m) (h' : M ≤ x' + m) (hlt : x < M) (hlt' : x' < M) : x = x' := by
  apply Nat.ModEq.eq_of_abs_lt hx
  rw [abs_lt]
  constructor <;> omega

/-- One zone constraint makes `c mod 3^b` a function of `c mod 3^σ`: two solutions that agree
modulo `3^σ` agree modulo `3^b`. -/
private theorem zone_modEq {c c' k σ b : ℕ} {pos : Bool} (h : ZoneConstraint c k σ b pos)
    (h' : ZoneConstraint c' k σ b pos) (hcc : c ≡ c' [MOD 3^σ]) : c ≡ c' [MOD 3^b] := by
  rcases le_or_gt b σ with hbσ | hσb
  · exact Nat.ModEq.of_dvd (pow_dvd_pow 3 hbσ) hcc
  have hdvd : 3^σ ∣ 3^b := pow_dvd_pow 3 hσb.le
  have hx : (c*2^k) % 3^b ≡ (c'*2^k) % 3^b [MOD 3^σ] := by
    have h1 : (c*2^k) % 3^b ≡ c*2^k [MOD 3^σ] := Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ _)
    have h2 : (c'*2^k) % 3^b ≡ c'*2^k [MOD 3^σ] := Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ _)
    exact h1.trans ((Nat.ModEq.mul_right _ hcc).trans h2.symm)
  have hlt : (c*2^k) % 3^b < 3^b := Nat.mod_lt _ (by positivity)
  have hlt' : (c'*2^k) % 3^b < 3^b := Nat.mod_lt _ (by positivity)
  have hxeq : (c*2^k) % 3^b = (c'*2^k) % 3^b := by
    cases pos
    · have hf : ¬ ((false : Bool) = true) := by decide
      rw [ZoneConstraint, if_neg hf] at h h'
      exact eq_of_modEq_of_window hx h h' hlt hlt'
    · rw [ZoneConstraint, if_pos rfl] at h h'
      exact Nat.ModEq.eq_of_lt_of_lt hx h h'
  have hmul : c*2^k ≡ c'*2^k [MOD 3^b] := hxeq
  exact Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.pow b k (by norm_num : Nat.Coprime 3 2)) hmul

/-- The ternary digits of `c` at the positions of `F`. -/
private def zoneDigits (F : Finset ℕ) (c : ℕ) : F → Fin 3 :=
  fun p => ⟨c / 3^(p : ℕ) % 3, Nat.mod_lt _ (by decide)⟩

/-- The counting bound (E7.2.3): residues modulo `3^B` satisfying a finite family of zone
constraints, all inside `[0, B)`, number at most `3^(B - |⋃ [σ_i, b_i)|)`. -/
@[blueprint (title := "Counting bound for twists meeting a family of zone constraints")]
theorem card_zone_le {ι : Type*} (I : Finset ι) (K S Bd : ι → ℕ) (P : ι → Bool) {B : ℕ}
    (hB : ∀ i ∈ I, Bd i ≤ B) :
    ((Finset.range (3^B)).filter fun c => ∀ i ∈ I, ZoneConstraint c (K i) (S i) (Bd i) (P i)).card ≤
      3^(B - (I.biUnion fun i => Finset.Ico (S i) (Bd i)).card) := by
  classical
  have hUsub : (I.biUnion fun i => Finset.Ico (S i) (Bd i)) ⊆ Finset.range B := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hpi).2 (hB i hi))
  have hFcard : (Finset.range B \ I.biUnion fun i => Finset.Ico (S i) (Bd i)).card =
      B - (I.biUnion fun i => Finset.Ico (S i) (Bd i)).card := by
    rw [Finset.card_sdiff_of_subset hUsub, Finset.card_range]
  -- a solution is determined by its digits off the union of the ranges
  have hinj : Set.InjOn (zoneDigits (Finset.range B \ I.biUnion fun i => Finset.Ico (S i) (Bd i)))
      (((Finset.range (3^B)).filter fun c =>
        ∀ i ∈ I, ZoneConstraint c (K i) (S i) (Bd i) (P i) : Finset ℕ) : Set ℕ) := by
    intro c hc c' hc' hdig
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hc hc'
    obtain ⟨hcB, hcI⟩ := hc
    obtain ⟨hcB', hcI'⟩ := hc'
    have key : ∀ p, p ≤ B → c ≡ c' [MOD 3^p] := by
      intro p
      induction p with
      | zero =>
        intro _
        rw [pow_zero]
        exact Nat.modEq_one
      | succ p ih =>
        intro hp
        have ihp : c ≡ c' [MOD 3^p] := ih (by omega)
        by_cases hpU : p ∈ I.biUnion fun i => Finset.Ico (S i) (Bd i)
        · obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp hpU
          obtain ⟨hSp, hpBd⟩ := Finset.mem_Ico.mp hpi
          have h1 : c ≡ c' [MOD 3^(S i)] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hSp) ihp
          have h2 : c ≡ c' [MOD 3^(Bd i)] := zone_modEq (hcI i hi) (hcI' i hi) h1
          exact Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h2
        · have hpF : p ∈ Finset.range B \ I.biUnion fun i => Finset.Ico (S i) (Bd i) := by
            rw [Finset.mem_sdiff, Finset.mem_range]
            exact ⟨by omega, hpU⟩
          have hd' : c / 3^p % 3 = c' / 3^p % 3 :=
            congrArg Fin.val (congrFun hdig ⟨p, hpF⟩)
          have hmod : c % 3^p = c' % 3^p := ihp
          show c % 3^(p+1) = c' % 3^(p+1)
          rw [Nat.mod_pow_succ, Nat.mod_pow_succ, hd', hmod]
    exact Nat.ModEq.eq_of_lt_of_lt (key B le_rfl) hcB hcB'
  calc _ ≤ (Finset.univ : Finset ((Finset.range B \ I.biUnion fun i => Finset.Ico (S i) (Bd i) :
          Finset ℕ) → Fin 3)).card :=
        Finset.card_le_card_of_injOn _
          (by intro x _; exact Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 3^(B - (I.biUnion fun i => Finset.Ico (S i) (Bd i)).card) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hFcard]

/-- `height` is superadditive (the private `TwistReset.height_add`, restated for this file). -/
private theorem height_add' (s t : ℕ) : height s + height t ≤ height (s+t) := by
  apply Nat.le_log_of_pow_le (by decide)
  rw [pow_add, pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity)) (Nat.pow_log_le_self 3 (by positivity))

/-- `height` is monotone (the private `TwistReset.height_mono`, restated for this file). -/
private theorem height_mono' : Monotone height :=
  fun _ _ h => Nat.log_monotone (Nat.pow_le_pow_right (by decide) h)

/-- The amplification as a finite count (E7.4).  A reset `c * 2^k ≡ q` to an ordinary
integer `q ≤ 3^M`, valid through row `k+T`, gives the zero zone counted by `small_residue_count`
together with a disjoint exact copy of the `q`-triangle through row `T` (rows `k+t`, columns
`j ≤ height t`). -/
@[blueprint (title := "A reset to an integer q carries a disjoint copy of the q-triangle")]
theorem amplify_count {q c k T M : ℕ} (r : ℕ) (hq : q ≤ 3^M)
    (hc : c*2^k ≡ q [MOD 3^height (k+T)]) :
    T*(height k-(M+r)) + (nearZero q T r).card ≤ (nearZero c (k+T) r).card := by
  classical
  let box := Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r))
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (k+p.1, M+height p.1+r+p.2)
  let g : ℕ × ℕ → ℕ × ℕ := fun p => (k+p.1, p.2)
  -- the rectangle lands in the near-zero set (as in `small_residue_count`)
  have hf : ∀ p ∈ box, f p ∈ nearZero c (k+T) r := by
    rintro ⟨t,i⟩ hp
    change (t,i) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r)) at hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    let j := M+height t+r+i
    have hj : j ≤ height (k+t) := by
      have := height_add' k t
      dsimp [j]
      omega
    have hkt : k+t ≤ k+T := by omega
    have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hj.trans (height_mono' hkt))) hc).mul_right (2^t)
    have ht : q*2^t < 3^(M+(height t+1)) := by
      rw [pow_add]
      exact (Nat.mul_le_mul_right _ hq).trans_lt
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 3) (2^t)) (by positivity))
    have hsmall : q*2^t < 3^j := ht.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega))
    have hres : c*2^(k+t) % 3^j = q*2^t := by
      simpa only [Nat.ModEq, pow_add, ← Nat.mul_assoc, Nat.mod_eq_of_lt hsmall] using hmod
    show (k+t, j) ∈ nearZero c (k+T) r
    apply Finset.mem_filter.mpr
    refine ⟨(mem_sites (by decide)).2 ⟨by omega, hkt, by dsimp [j] at *; omega,
      Nat.pow_le_of_le_log (by positivity) hj, Set.mem_univ _⟩, ?_⟩
    change 3^r * ((c*2^(k+t)) % 3^j) < 3^j
    rw [hres]
    calc
      _ < 3^r * 3^(M+(height t+1)) := Nat.mul_lt_mul_of_pos_left ht (by positivity)
      _ = 3^(r+(M+(height t+1))) := (pow_add ..).symm
      _ ≤ 3^j := Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
  -- the `q`-triangle, shifted down by `k` rows, lands in the near-zero set
  have hg : ∀ p ∈ nearZero q T r, g p ∈ nearZero c (k+T) r := by
    rintro ⟨t,j⟩ hp
    obtain ⟨hs, hnear⟩ := Finset.mem_filter.mp hp
    obtain ⟨ht1, htT, hj1, hpow, _⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hjt : j ≤ height t := Nat.le_log_of_pow_le (by decide) hpow
    have hkt : k+t ≤ k+T := by omega
    have hjle : j ≤ height (k+T) := hjt.trans (height_mono' (by omega))
    have hmod := (Nat.ModEq.of_dvd (pow_dvd_pow 3 hjle) hc).mul_right (2^t)
    have hres : c*2^(k+t) % 3^j = q*2^t % 3^j := by
      simpa only [Nat.ModEq, pow_add, ← Nat.mul_assoc] using hmod
    show (k+t, j) ∈ nearZero c (k+T) r
    apply Finset.mem_filter.mpr
    refine ⟨(mem_sites (by decide)).2 ⟨by omega, hkt, hj1,
      hpow.trans (Nat.pow_le_pow_right (by decide) (by omega)), Set.mem_univ _⟩, ?_⟩
    change 3^r * ((c*2^(k+t)) % 3^j) < 3^j
    rw [hres]
    exact hnear
  have hfinj : Set.InjOn f box := by
    rintro ⟨t,i⟩ _ ⟨s,l⟩ _ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : t = s := by omega
    subst this
    have : i = l := by omega
    subst this
    rfl
  have hginj : Set.InjOn g (nearZero q T r) := by
    rintro ⟨t,j⟩ _ ⟨s,l⟩ _ he
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : t = s := by omega
    subst this
    subst h2
    rfl
  -- in row `k + t` the rectangle sits above column `height t`, the triangle at or below it
  have hdisj : Disjoint (box.image f) ((nearZero q T r).image g) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨t,i⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨s,j⟩, hp', he⟩ := Finset.mem_image.mp hx'
    change (t,i) ∈ Finset.Icc 1 T ×ˢ Finset.Icc 1 (height k-(M+r)) at hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨hs, -⟩ := Finset.mem_filter.mp hp'
    obtain ⟨-, -, -, hpow, _⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hjs : j ≤ height s := Nat.le_log_of_pow_le (by decide) hpow
    simp only [f, g, Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have : s = t := by omega
    subst this
    omega
  have hcard : (box.image f).card = T*(height k-(M+r)) := by
    rw [Finset.card_image_of_injOn hfinj]
    simp [box, Finset.card_product, Nat.card_Icc]
  calc T*(height k-(M+r)) + (nearZero q T r).card
      = (box.image f).card + ((nearZero q T r).image g).card := by
        rw [hcard, Finset.card_image_of_injOn hginj]
    _ = (box.image f ∪ (nearZero q T r).image g).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (nearZero c (k+T) r).card := by
        apply Finset.card_le_card
        apply Finset.union_subset
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact hf p hp
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact hg p hp

/-- The twist with ternary digit sequence `d`, read modulo `3^B`. -/
def digitsVal (d : ℕ → Fin 3) (B : ℕ) : ℕ := ∑ i ∈ Finset.range B, (d i : ℕ) * 3^i

/-- **Half-Atom Conjecture** (E7.4, a named Prop, not asserted): every limit of every unit twist
has mass at most `1/2` at `0`.  Stated in the equivalent finite-share form (closed arcs and
compactness): for every `ε > 0` some scale `r` has eventual near share `≤ 1/2 + ε`.  By the
amplification it implies that `C₃` has no rational mass in any limit. -/
def HalfAtom : Prop :=
  ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in Filter.atTop,
    ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤
      (1/2 + ε) * (sites 2 3 N Set.univ).card

/-- `ZoneWeight` for one twist (E8.4, a named Prop): no limit of the twist has an atom at `0`.
The zones with `A = 1` are bounded by `pureReset_card_le`; the open content is the high-offset
zones. -/
def ZoneWeight (d : ℕ → Fin 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in Filter.atTop,
    ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤ ε * (sites 2 3 N Set.univ).card

end NormalNumbers.ConjecturePoolDigits.TwistZones
