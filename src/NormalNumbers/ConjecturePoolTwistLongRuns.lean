/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistRuns
import NormalNumbers.ConjecturePoolTwistStack

/-!
# The long-run ceiling: long runs hold at most half the triangle, for every unit twist

`ConjecturePoolTwistRuns` shows that one run per column holds at most half the triangle, so that
Half-Atom can fail only through stacked runs.  Here the stacked *long* runs are bounded, for every
unit twist at once, given the `p`-adic Subspace Theorem (`TwistStack.SchlickeweiTwoThree`, a cited
hypothesis): the runs of length `≥ δN` in one column are at most `1/δ + 1` in number, and by
`TwistStack.stack_rows` they are together at most `rowMin j + εN + O(1)` long, which is what one
run can be.  Summing over the columns:

* `longSites_share_le`: **the long-run ceiling**: for `N ≥ N₀(ε, δ)`, every unit twist `c`,
  every scale `r ≥ 1` and every `L ≥ δN`, `#longSites c N r L ≤ (1/2 + ε) #sites`.
* `ShortRunsVanish` (named Prop, open): for every unit twist the near sites on runs shorter than
  `δN` have vanishing share (some `δ > 0`, fine enough scale).
* `halfAtom_of_shortRunsVanish`: **the Subspace Theorem and `ShortRunsVanish` give Half-Atom.**
  What is left of Half-Atom is the short runs only.

## Runs without signs

`dist3 c j n` is the distance from `c 2^n` to the nearest multiple of `3^j` and `sres c j n` the
signed residue of absolute value `dist3` (`sres_modEq`, `abs_sres`).  While
`2 · 2^m dist3 c j κ < 3^j` the distance doubles exactly (`dist3_step`).  The anchor row of row `n`
is `anc c j n = n - v₂(dist3 c j n)`; there the distance is the odd part of `dist3 c j n`
(`anchor_facts`).  A near site is *long* (parameter `L`) when its anchor `κ` has
`3 · 2^L · dist3 c j κ ≤ 3^j`: the run through it, counted from the anchor row at scale `1`, has
more than `L` rows whether or not the triangle is cut off before its end.  Two anchors in one
column cannot be within the run of the earlier one (`anchor_sep`: the later distance would be
even), which gives both the disjointness of the runs and the count `≤ N/(L+1) + 1` of long runs.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistLongRuns

open TwistReset TwistZones TwistAmplify TwistRuns TwistStack Filter

/-! ### Distance to the nearest multiple of `3^j` and the signed residue -/

/-- The distance from `c 2^n` to the nearest multiple of `3^j`. -/
def dist3 (c j n : ℕ) : ℕ := min ((c*2^n) % 3^j) (3^j - (c*2^n) % 3^j)

/-- The signed residue of `c 2^n` modulo `3^j`, in `(-3^j/2, 3^j/2)`. -/
def sres (c j n : ℕ) : ℤ :=
  if 2 * ((c*2^n) % 3^j) ≤ 3^j then (((c*2^n) % 3^j : ℕ) : ℤ)
  else (((c*2^n) % 3^j : ℕ) : ℤ) - ((3^j : ℕ) : ℤ)

private theorem three_pow_odd (j : ℕ) : 3^j % 2 = 1 := by
  rw [Nat.pow_mod]
  norm_num

private theorem res_ne_zero {c n j : ℕ} (hc : ¬ 3 ∣ c) (hj : 1 ≤ j) : (c * 2^n) % 3^j ≠ 0 := by
  intro h0
  have h1 : 3^j ∣ c * 2^n := Nat.dvd_of_mod_eq_zero h0
  have h3 : 3 ∣ c * 2^n := (dvd_pow_self 3 (by omega)).trans h1
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3 with h | h
  · exact hc h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega

theorem two_dist3_lt (c j n : ℕ) : 2 * dist3 c j n < 3^j := by
  unfold dist3
  have h1 : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  have h2 := three_pow_odd j
  generalize (c*2^n) % 3^j = w at h1 ⊢
  generalize 3^j = M at h1 h2 ⊢
  rw [Nat.min_def]
  split_ifs <;> omega

theorem dist3_pos {c j n : ℕ} (hc : ¬ 3 ∣ c) (hj : 1 ≤ j) : 0 < dist3 c j n := by
  unfold dist3
  have h1 := res_ne_zero (n := n) hc hj
  have h2 : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  generalize (c*2^n) % 3^j = w at h1 h2 ⊢
  generalize 3^j = M at h2 ⊢
  rw [Nat.min_def]
  split_ifs <;> omega

theorem abs_sres (c j n : ℕ) : |sres c j n| = (dist3 c j n : ℤ) := by
  unfold sres dist3
  have h1 : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  generalize (c*2^n) % 3^j = w at h1 ⊢
  generalize 3^j = M at h1 ⊢
  rw [Nat.min_def]
  by_cases h : 2 * w ≤ M
  · rw [if_pos h, if_pos (by omega : w ≤ M - w), abs_of_nonneg (by positivity)]
  · rw [if_neg h, if_neg (by omega : ¬ w ≤ M - w), abs_of_nonpos (by omega)]
    omega

theorem sres_modEq (c j n : ℕ) : (c : ℤ) * 2^n ≡ sres c j n [ZMOD 3^j] := by
  have hdiv := Nat.div_add_mod (c*2^n) (3^j)
  have hz : (c:ℤ) * 2^n = 3^j * ((c*2^n / 3^j : ℕ) : ℤ) + (((c*2^n) % 3^j : ℕ) : ℤ) := by
    exact_mod_cast hdiv.symm
  rw [Int.modEq_iff_dvd]
  unfold sres
  split_ifs
  · exact ⟨-((c*2^n / 3^j : ℕ) : ℤ), by rw [hz]; ring⟩
  · exact ⟨-((c*2^n / 3^j : ℕ) : ℤ) - 1, by rw [hz]; push_cast; ring⟩

/-- Two integers congruent modulo `M`, both of absolute value `< M/2`, are equal. -/
theorem eq_of_modEq_small {a b M : ℤ} (h : a ≡ b [ZMOD M]) (ha : 2 * |a| < M)
    (hb : 2 * |b| < M) : a = b := by
  have hd : M ∣ a - b := h.symm.dvd
  have habs : |a - b| < M := by
    have := abs_sub a b
    linarith
  have := Int.eq_zero_of_abs_lt_dvd hd habs
  linarith

/-- While `2 · 2^m dist3 < 3^j`, the signed residue and the distance double exactly. -/
theorem dist3_step {c j κ m : ℕ} (h : 2 * (2^m * dist3 c j κ) < 3^j) :
    sres c j (κ + m) = 2^m * sres c j κ ∧ dist3 c j (κ+m) = 2^m * dist3 c j κ := by
  have h1 : (c:ℤ) * 2^(κ+m) ≡ 2^m * sres c j κ [ZMOD 3^j] := by
    have h0 := (sres_modEq c j κ).mul_left (2^m)
    have e : (2:ℤ)^m * ((c:ℤ) * 2^κ) = (c:ℤ) * 2^(κ+m) := by
      rw [pow_add]
      ring
    rw [e] at h0
    exact h0
  have h2 := (sres_modEq c j (κ+m)).symm.trans h1
  have hs : sres c j (κ+m) = 2^m * sres c j κ := by
    apply eq_of_modEq_small h2
    · rw [abs_sres]
      exact_mod_cast two_dist3_lt c j (κ+m)
    · rw [abs_mul, abs_pow, abs_two, abs_sres]
      exact_mod_cast h
  refine ⟨hs, ?_⟩
  have h3 := congrArg abs hs
  rw [abs_sres, abs_mul, abs_pow, abs_two, abs_sres] at h3
  exact_mod_cast h3

/-! ### Anchors -/

/-- The anchor row of row `n` in column `j`: `n - v₂(dist3 c j n)`. -/
noncomputable def anc (c j n : ℕ) : ℕ := n - padicValNat 2 (dist3 c j n)

/-- At the anchor row the distance is the odd part of the distance at row `n`. -/
theorem anchor_facts {c j n : ℕ} (hc : ¬ 3 ∣ c) (hj : 1 ≤ j)
    (hn : padicValNat 2 (dist3 c j n) ≤ n) :
    dist3 c j n = 2^(n - anc c j n) * dist3 c j (anc c j n) ∧
      ¬ 2 ∣ dist3 c j (anc c j n) := by
  have hD0 : 0 < dist3 c j n := dist3_pos hc hj
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat 2 (dist3 c j n) := ⟨_, rfl⟩
  have hanc : anc c j n = n - v := by
    rw [hv]
    rfl
  rw [← hv] at hn
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = n - v := ⟨_, rfl⟩
  have hnκ : n = κ + v := by omega
  have hdvd : 2^v ∣ dist3 c j n := by
    rw [hv]
    exact pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hdvd
  have hu2 : ¬ 2 ∣ u := by
    rintro ⟨u', rfl⟩
    have h2 : 2^(v+1) ∣ dist3 c j n := ⟨u', by rw [hu]; ring⟩
    rw [hv] at h2
    exact pow_succ_padicValNat_not_dvd hD0.ne' h2
  obtain ⟨s', hs1, hs2⟩ : ∃ s' : ℤ, sres c j n = 2^v * s' ∧ |s'| = (u : ℤ) := by
    have habs := abs_sres c j n
    rw [hu] at habs
    rcases (abs_eq (by positivity : (0:ℤ) ≤ ((2^v * u : ℕ) : ℤ))).mp habs with h | h
    · exact ⟨u, by rw [h]; push_cast; ring, abs_of_nonneg (by positivity)⟩
    · exact ⟨-u, by rw [h]; push_cast; ring, by rw [abs_neg]; exact abs_of_nonneg (by positivity)⟩
  have h1 : (c:ℤ) * 2^n ≡ sres c j κ * 2^v [ZMOD 3^j] := by
    have h0 := (sres_modEq c j κ).mul_right (2^v)
    rw [hnκ, pow_add, ← mul_assoc]
    exact h0
  have h2 : (2:ℤ)^v * s' ≡ sres c j κ * 2^v [ZMOD 3^j] := by
    rw [← hs1]
    exact (sres_modEq c j n).symm.trans h1
  have h3 : (3:ℤ)^j ∣ 2^v * (sres c j κ - s') := by
    have h0 := h2.dvd
    have e : sres c j κ * 2^v - 2^v * s' = 2^v * (sres c j κ - s') := by ring
    rwa [e] at h0
  have hcop : IsCoprime ((3:ℤ)^j) ((2:ℤ)^v) := IsCoprime.pow ⟨1, -1, by norm_num⟩
  have h4 : (3:ℤ)^j ∣ sres c j κ - s' := hcop.dvd_of_dvd_mul_left h3
  have h5 : s' ≡ sres c j κ [ZMOD 3^j] := Int.modEq_iff_dvd.mpr h4
  have hs : s' = sres c j κ := by
    apply eq_of_modEq_small h5
    · rw [hs2]
      have h6 := two_dist3_lt c j n
      rw [hu] at h6
      have h7 : u ≤ 2^v * u := Nat.le_mul_of_pos_left u (by positivity)
      have h8 : 2 * u < 3^j := by omega
      exact_mod_cast h8
    · rw [abs_sres]
      exact_mod_cast two_dist3_lt c j κ
  have hdist : dist3 c j κ = u := by
    have h6 := abs_sres c j κ
    rw [← hs, hs2] at h6
    exact_mod_cast h6.symm
  rw [hanc, ← hκ, hdist]
  refine ⟨?_, hu2⟩
  rw [hu]
  congr 2
  omega

/-- A later anchor row cannot lie inside the doubling range of an earlier row: its distance would
be even. -/
theorem anchor_sep {c j κ κ' : ℕ} (hlt : κ < κ') (hodd : ¬ 2 ∣ dist3 c j κ')
    (h : 2 * (2^(κ'-κ) * dist3 c j κ) < 3^j) : False := by
  have h1 := (dist3_step (c := c) (j := j) (κ := κ) (m := κ'-κ) h).2
  rw [show κ + (κ' - κ) = κ' by omega] at h1
  apply hodd
  rw [h1]
  exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _

/-! ### Near sites and long sites -/

theorem nearSites_subset_sites {c N r : ℕ} : nearSites c N r ⊆ sites 2 3 N Set.univ := by
  intro p hp
  simp only [nearSites, Finset.mem_union, nearZero, nearOne, Finset.mem_filter] at hp
  rcases hp with h | h <;> exact h.1

/-- At a near site (scale `r ≥ 1`) the distance is at most `3^(j-1)`. -/
theorem near_dist {c N r : ℕ} (hr : 1 ≤ r) {p : ℕ × ℕ} (hp : p ∈ nearSites c N r) :
    3 * dist3 c p.2 p.1 ≤ 3^p.2 ∧ 1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ 3^p.2 ≤ 2^p.1 := by
  obtain ⟨n, j⟩ := p
  have h3 : 3 ≤ 3^r := by
    calc 3 = 3^1 := by norm_num
      _ ≤ 3^r := Nat.pow_le_pow_right (by norm_num) hr
  have hs := nearSites_subset_sites hp
  obtain ⟨hn, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
  refine ⟨?_, hn, hnN, hj, hpow⟩
  simp only [nearSites, Finset.mem_union, nearZero, nearOne, Finset.mem_filter] at hp
  have hlt : (c*2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  show 3 * dist3 c j n ≤ 3^j
  unfold dist3
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · have h0 : 3^r * ((c*2^n) % 3^j) < 3^j := h
    have h' : 3 * ((c*2^n) % 3^j) ≤ 3^r * ((c*2^n) % 3^j) := Nat.mul_le_mul_right _ h3
    generalize (c*2^n) % 3^j = w at h0 h' hlt ⊢
    generalize 3^j = M at h0 h' hlt ⊢
    rw [Nat.min_def]
    split_ifs <;> omega
  · have h0 : 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j := h
    have h' : 3 * (3^j - (c*2^n) % 3^j) ≤ 3^r * (3^j - (c*2^n) % 3^j) :=
      Nat.mul_le_mul_right _ h3
    generalize (c*2^n) % 3^j = w at h0 h' hlt ⊢
    generalize 3^j = M at h0 h' hlt ⊢
    rw [Nat.min_def]
    split_ifs <;> omega

/-- **Long sites**: the near sites whose anchor `κ` has `3 · 2^L · dist3 c j κ ≤ 3^j`, i.e. whose
run, counted from its anchor row at scale `1`, has more than `L` rows. -/
noncomputable def longSites (c N r L : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (nearSites c N r).filter fun p =>
    3 * 2^L * dist3 c p.2 (anc c p.2 p.1) ≤ 3^p.2

theorem longSites_subset (c N r L : ℕ) : longSites c N r L ⊆ nearSites c N r := by
  classical
  intro p hp
  simp only [longSites, Finset.mem_filter] at hp
  exact hp.1

theorem long_facts {c N r L : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) {p : ℕ × ℕ}
    (hp : p ∈ longSites c N r L) :
    anc c p.2 p.1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ 3^p.2 ≤ 2^N ∧
      dist3 c p.2 p.1 = 2^(p.1 - anc c p.2 p.1) * dist3 c p.2 (anc c p.2 p.1) ∧
      ¬ 2 ∣ dist3 c p.2 (anc c p.2 p.1) ∧ 3 * dist3 c p.2 p.1 ≤ 3^p.2 ∧
      3 * 2^L * dist3 c p.2 (anc c p.2 p.1) ≤ 3^p.2 := by
  classical
  have hnear := longSites_subset c N r L hp
  simp only [longSites, Finset.mem_filter] at hp
  obtain ⟨-, hlong⟩ := hp
  obtain ⟨h3, h1, hN, hj, hpow⟩ := near_dist hr hnear
  have hD0 := dist3_pos (n := p.1) hc hj
  have hv : padicValNat 2 (dist3 c p.2 p.1) ≤ p.1 := by
    have h2e : 2^(padicValNat 2 (dist3 c p.2 p.1)) ≤ dist3 c p.2 p.1 :=
      Nat.le_of_dvd hD0 pow_padicValNat_dvd
    have hlt : 2^(padicValNat 2 (dist3 c p.2 p.1)) < 2^p.1 := by omega
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt).le
  obtain ⟨hf1, hf2⟩ := anchor_facts hc hj hv
  exact ⟨Nat.sub_le _ _, hN, hj, hpow.trans (Nat.pow_le_pow_right (by norm_num) hN), hf1, hf2,
    h3, hlong⟩

/-! ### The long runs of one column -/

private theorem fibre_far (F : Finset (ℕ × ℕ)) (j κ : ℕ) (hF : F.Nonempty)
    (h : ∀ p ∈ F, p.2 = j ∧ κ ≤ p.1) : ∃ p ∈ F, F.card ≤ p.1 - κ + 1 := by
  by_contra hcon
  push Not at hcon
  have hcard : F.card ≤ (Finset.range (F.card - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 - κ)
    · intro p hp
      have h1 := hcon p (Finset.mem_coe.mp hp)
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (show p.1 - κ < F.card - 1 by omega))
    · intro p hp q hq he
      have h1 := h p (Finset.mem_coe.mp hp)
      have h2 := h q (Finset.mem_coe.mp hq)
      have he' : p.1 - κ = q.1 - κ := he
      exact Prod.ext (by omega) (h1.1.trans h2.1.symm)
  rw [Finset.card_range] at hcard
  have hpos := Finset.card_pos.mpr hF
  omega

/-- **The long runs of one column** (given the cited Subspace Theorem): if `N < K (L+1)`, the long
sites of column `j` number at most `log₂(C 3^j) + 2εN`. -/
theorem long_column_le (hS : SchlickeweiTwoThree) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (c N r L j : ℕ), ¬ 3 ∣ c → 1 ≤ r → N < K * (L+1) →
      (2:ℝ)^(((longSites c N r L).filter (fun p => p.2 = j)).card) ≤
        C * 3^j * ((2:ℝ)^(2*N))^ε := by
  classical
  obtain ⟨C, hC⟩ := stack_rows hS K hε
  refine ⟨C, ?_⟩
  intro c N r L j hc hr hK
  obtain ⟨Lj, hLj⟩ : ∃ Lj, Lj = (longSites c N r L).filter (fun p => p.2 = j) := ⟨_, rfl⟩
  rw [← hLj]
  have hfacts : ∀ p ∈ Lj, p.2 = j ∧ anc c j p.1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ j ∧ 3^j ≤ 2^N ∧
      dist3 c j p.1 = 2^(p.1 - anc c j p.1) * dist3 c j (anc c j p.1) ∧
      ¬ 2 ∣ dist3 c j (anc c j p.1) ∧ 3 * dist3 c j p.1 ≤ 3^j ∧
      3 * 2^L * dist3 c j (anc c j p.1) ≤ 3^j := by
    intro p hp
    rw [hLj, Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h := long_facts hc hr hp1
    rw [hp2] at h
    exact ⟨hp2, h⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = Lj.image (fun p => anc c j p.1) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℕ, ℓ = fun κ => (Lj.filter (fun p => anc c j p.1 = κ)).card :=
    ⟨_, rfl⟩
  -- the facts of one anchor: its own, and a site of its run at least `ℓ κ - 1` rows below it
  have hκfacts : ∀ κ ∈ S, κ ≤ N ∧ 1 ≤ j ∧ 3^j ≤ 2^N ∧ ¬ 2 ∣ dist3 c j κ ∧
      3 * 2^L * dist3 c j κ ≤ 3^j ∧
      ∃ n, κ ≤ n ∧ ℓ κ ≤ n - κ + 1 ∧ dist3 c j n = 2^(n - κ) * dist3 c j κ ∧
        3 * dist3 c j n ≤ 3^j := by
    intro κ hκ
    rw [hSdef, Finset.mem_image] at hκ
    obtain ⟨p₀, hp₀, hp₀κ⟩ := hκ
    obtain ⟨-, h1, h2, h3, h4, -, h6, -, h8⟩ := hfacts p₀ hp₀
    rw [hp₀κ] at h1 h6 h8
    have hFne : (Lj.filter (fun p => anc c j p.1 = κ)).Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀κ⟩⟩
    obtain ⟨p, hp, hpfar⟩ := fibre_far _ j κ hFne (by
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have hq3 := hfacts q hq1
      exact ⟨hq3.1, by rw [← hq2]; exact hq3.2.1⟩)
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨-, g1, -, -, -, g5, -, g7, -⟩ := hfacts p hp1
    rw [hp2] at g1 g5
    refine ⟨by omega, h3, h4, h6, h8, p.1, g1, ?_, g5, g7⟩
    rw [hℓ]
    exact hpfar
  have hcard : S.card ≤ K := by
    have h0 : S.card ≤ (Finset.range K).card := by
      apply Finset.card_le_card_of_injOn (fun κ => κ / (L+1))
      · intro κ hκ
        have h1 := (hκfacts κ (Finset.mem_coe.mp hκ)).1
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          ((Nat.div_lt_iff_lt_mul (by omega : 0 < L + 1)).mpr (lt_of_le_of_lt h1 hK)))
      · intro κ hκ κ' hκ' he
        have he' : κ / (L+1) = κ' / (L+1) := he
        have key : ∀ a ∈ S, ∀ b ∈ S, a / (L+1) = b / (L+1) → a < b → False := by
          intro a ha b hb hab hlt
          obtain ⟨-, -, -, -, ha5, -⟩ := hκfacts a ha
          obtain ⟨-, hj1, -, hb4, -, -⟩ := hκfacts b hb
          have hD := dist3_pos (n := a) hc hj1
          have hdiff : b - a ≤ L := by
            have h1 := Nat.div_add_mod a (L+1)
            have h2 := Nat.div_add_mod b (L+1)
            have h3 := Nat.mod_lt a (by omega : 0 < L + 1)
            have h4 := Nat.mod_lt b (by omega : 0 < L + 1)
            rw [hab] at h1
            generalize (L+1) * (b / (L+1)) = Q at h1 h2
            omega
          apply anchor_sep hlt hb4
          have hpow : 2^(b-a) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hdiff
          have h5 : 2^(b-a) * dist3 c j a ≤ 2^L * dist3 c j a := Nat.mul_le_mul_right _ hpow
          have hpos : 0 < 2^L * dist3 c j a := by positivity
          have e : 3 * 2^L * dist3 c j a = 3 * (2^L * dist3 c j a) := by ring
          omega
        rcases lt_trichotomy κ κ' with h | h | h
        · exact (key κ (Finset.mem_coe.mp hκ) κ' (Finset.mem_coe.mp hκ') he' h).elim
        · exact h
        · exact (key κ' (Finset.mem_coe.mp hκ') κ (Finset.mem_coe.mp hκ) he'.symm h).elim
    rwa [Finset.card_range] at h0
  have hres : ∀ κ, κ ≤ N → (c:ℤ) * 2^N ≡ 2^(N-κ) * sres c j κ [ZMOD 3^j] := by
    intro κ hκ
    have h0 := (sres_modEq c j κ).mul_left (2^(N-κ))
    have e : (2:ℤ)^(N-κ) * ((c:ℤ) * 2^κ) = (c:ℤ) * 2^N := by
      rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hκ]
    rw [e] at h0
    exact h0
  have hmain := hC j N S (sres c j) (dist3 c j) ℓ hcard
    (fun κ hκ => (hκfacts κ hκ).1)
    (fun κ hκ => dist3_pos hc (hκfacts κ hκ).2.1)
    (fun κ _ => abs_sres c j κ)
    (fun κ hκ κ' hκ' =>
      ((hres κ' (hκfacts κ' hκ').1).symm.trans (hres κ (hκfacts κ hκ).1)).dvd)
    (by
      intro κ hκ
      obtain ⟨-, -, -, -, -, n, hn, hfar, hDn, h3n⟩ := hκfacts κ hκ
      calc 2^(ℓ κ) * dist3 c j κ ≤ 2^(n - κ + 1) * dist3 c j κ :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hfar)
        _ = 2 * dist3 c j n := by rw [hDn, pow_succ]; ring
        _ ≤ 3^j := by omega)
    (by
      intro κ hκ κ' hκ' hlt
      by_contra hnot
      obtain ⟨-, hj1, -, -, -, n, hn, hfar, hDn, h3n⟩ := hκfacts κ hκ
      obtain ⟨-, -, -, hodd, -, -⟩ := hκfacts κ' hκ'
      apply anchor_sep hlt hodd
      have hD := dist3_pos (n := n) hc hj1
      have hpow : 2^(κ'-κ) ≤ 2^(n-κ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h5 : 2^(κ'-κ) * dist3 c j κ ≤ 2^(n-κ) * dist3 c j κ := Nat.mul_le_mul_right _ hpow
      omega)
    ((2:ℝ)^(2*N)) (one_le_pow₀ (by norm_num))
    (by
      intro κ hκ
      obtain ⟨hκN, -, h3N, -, -, -⟩ := hκfacts κ hκ
      have h1 := two_dist3_lt c j κ
      have h2 : dist3 c j κ ≤ 2^N := by omega
      have h3 : 2^(N-κ) ≤ 2^N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
      have h4 : 2^(N-κ) * dist3 c j κ ≤ 2^(2*N) := by
        calc 2^(N-κ) * dist3 c j κ ≤ 2^N * 2^N := Nat.mul_le_mul h3 h2
          _ = 2^(2*N) := by rw [← pow_add]; congr 1; omega
      exact_mod_cast h4)
  have hsum : Lj.card = ∑ κ ∈ S, ℓ κ := by
    rw [hSdef, hℓ]
    exact Finset.card_eq_sum_card_image (fun p : ℕ × ℕ => anc c j p.1) Lj
  rw [hsum]
  exact hmain

/-- The long sites of one column number at most `rowMin j + c₀ + ⌈2εN⌉`. -/
theorem long_column_le_nat (hS : SchlickeweiTwoThree) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℕ, ∀ (c N r L j : ℕ), ¬ 3 ∣ c → 1 ≤ r → N < K * (L+1) →
      ((longSites c N r L).filter (fun p => p.2 = j)).card ≤
        rowMin j + c₀ + ⌈2 * (N:ℝ) * ε⌉₊ := by
  obtain ⟨C, hC⟩ := long_column_le hS K hε
  obtain ⟨c₀, hc₀⟩ := pow_unbounded_of_one_lt C (one_lt_two (α := ℝ))
  refine ⟨c₀, ?_⟩
  intro c N r L j hc hr hK
  have h := hC c N r L j hc hr hK
  have hB : ((2:ℝ)^(2*N))^ε ≤ (2:ℝ)^(⌈2 * (N:ℝ) * ε⌉₊) := by
    have e1 : ((2:ℝ)^(2*N))^ε = (2:ℝ)^(2 * (N:ℝ) * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      push_cast
      rfl
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have h3 : ((3:ℝ)^j) ≤ (2:ℝ)^(rowMin j) := by exact_mod_cast rowMin_spec j
  have hB0 : (0:ℝ) ≤ ((2:ℝ)^(2*N))^ε := Real.rpow_nonneg (by positivity) _
  have hle : (2:ℝ)^(((longSites c N r L).filter (fun p => p.2 = j)).card) ≤
      (2:ℝ)^(rowMin j + c₀ + ⌈2 * (N:ℝ) * ε⌉₊) := by
    calc (2:ℝ)^(((longSites c N r L).filter (fun p => p.2 = j)).card)
        ≤ C * 3^j * ((2:ℝ)^(2*N))^ε := h
      _ ≤ (2:ℝ)^c₀ * 3^j * ((2:ℝ)^(2*N))^ε := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact mul_le_mul_of_nonneg_right hc₀.le (by positivity)
      _ ≤ (2:ℝ)^c₀ * (2:ℝ)^(rowMin j) * (2:ℝ)^(⌈2 * (N:ℝ) * ε⌉₊) := by
          apply mul_le_mul _ hB hB0 (by positivity)
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2:ℝ)^(rowMin j + c₀ + ⌈2 * (N:ℝ) * ε⌉₊) := by
          rw [pow_add, pow_add]
          ring
  exact (pow_le_pow_iff_right₀ (one_lt_two (α := ℝ))).mp hle

/-! ### Early sites and the sum over the columns -/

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

private theorem height_le_two_mul_half (n : ℕ) : height n ≤ 2 * height (n/2) + 2 := by
  have h1 := height_add_le' (n/2) (n - n/2)
  have e : n/2 + (n - n/2) = n := by omega
  rw [e] at h1
  have h2 : height (n - n/2) ≤ height (n/2) + 1 := by
    have hle : n - n/2 ≤ n/2 + 1 := by omega
    have hmono : height (n - n/2) ≤ height (n/2 + 1) :=
      Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hle)
    have h10 : height 1 = 0 := by
      show Nat.log 3 (2^1) = 0
      exact Nat.log_of_lt (by norm_num)
    have h3 := height_add_le' (n/2) 1
    omega
  omega

/-- The early sites: the first `rowMin j` rows of each column `j`. -/
noncomputable def earlySites (N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p => p.1 < 2 * rowMin p.2

/-- The early sites are at most half the triangle. -/
theorem two_mul_earlySites_card_le (N : ℕ) :
    2 * (earlySites N).card ≤ (sites 2 3 N Set.univ).card + 2 * (N+1) := by
  classical
  let T : Finset (ℕ × ℕ) := (Finset.range (N+1)).biUnion fun n =>
    (Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)
  have hsub : earlySites N ⊆ T := by
    rintro ⟨n, j⟩ hp
    simp only [earlySites, Finset.mem_filter] at hp
    obtain ⟨hs, hearly⟩ := hp
    have hearly' : n < 2 * rowMin j := hearly
    obtain ⟨-, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    have hup : j ≤ height n := Nat.le_log_of_pow_le (by decide) hpow
    have hlow : height (n/2) < j :=
      Nat.log_lt_of_lt_pow (by positivity) (pow_lt_of_lt_rowMin (by omega))
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨j, Finset.mem_Ioc.mpr ⟨hlow, hup⟩, rfl⟩⟩
  have hT : T.card ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
    calc T.card ≤ ∑ n ∈ Finset.range (N+1),
          ((Finset.Ioc (height (n/2)) (height n)).image fun j => (n, j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) := by
          apply Finset.sum_le_sum
          intro n _
          exact Finset.card_image_le.trans (le_of_eq (Nat.card_Ioc _ _))
  have hsum : 2 * ∑ n ∈ Finset.range (N+1), (height n - height (n/2)) ≤
      (sites 2 3 N Set.univ).card + 2 * (N+1) := by
    rw [card_sites, Finset.mul_sum]
    calc ∑ n ∈ Finset.range (N+1), 2 * (height n - height (n/2))
        ≤ ∑ n ∈ Finset.range (N+1), (height n + 2) := by
          apply Finset.sum_le_sum
          intro n _
          have := height_le_two_mul_half n
          omega
      _ = ∑ n ∈ Finset.range (N+1), height n + 2 * (N+1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring
  have hcard := Finset.card_le_card hsub
  omega

/-- **The long-run ceiling, exact form** (given the cited Subspace Theorem).  If `N < K (L+1)`,
then for every unit twist `2 #longSites ≤ #sites + 2(N+1) + 2 (c₀ + ⌈2εN⌉) height N`. -/
theorem longSites_card_le (hS : SchlickeweiTwoThree) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ : ℕ, ∀ (c N r L : ℕ), ¬ 3 ∣ c → 1 ≤ r → N < K * (L+1) →
      2 * (longSites c N r L).card ≤
        (sites 2 3 N Set.univ).card + 2 * (N+1) +
          2 * ((c₀ + ⌈2 * (N:ℝ) * ε⌉₊) * height N) := by
  classical
  obtain ⟨c₀, hc₀⟩ := long_column_le_nat hS K hε
  refine ⟨c₀, ?_⟩
  intro c N r L hc hr hK
  obtain ⟨E, hE⟩ : ∃ E, E = c₀ + ⌈2 * (N:ℝ) * ε⌉₊ := ⟨_, rfl⟩
  rw [← hE]
  have hcol : ∀ j ∈ Finset.Icc 1 (height N),
      ((longSites c N r L).filter (fun p => p.2 = j)).card ≤
        ((earlySites N).filter (fun p => p.2 = j)).card + E := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hb := hc₀ c N r L j hc hr hK
    by_cases hN : N < 2 * rowMin j
    · have hsub : (longSites c N r L).filter (fun p => p.2 = j) ⊆
          (earlySites N).filter (fun p => p.2 = j) := by
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        obtain ⟨hp1, hp2⟩ := hp
        refine ⟨?_, hp2⟩
        have hnear := longSites_subset c N r L hp1
        obtain ⟨-, -, hpN, -, -⟩ := near_dist hr hnear
        simp only [earlySites, Finset.mem_filter]
        refine ⟨nearSites_subset_sites hnear, ?_⟩
        rw [hp2]
        omega
      have hcard := Finset.card_le_card hsub
      omega
    · have hge : rowMin j ≤ ((earlySites N).filter (fun p => p.2 = j)).card := by
        have hinj : ((Finset.Ico (rowMin j) (2 * rowMin j)).image
            (fun n => ((n, j) : ℕ × ℕ))).card = rowMin j := by
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Ico]
          omega
        rw [← hinj]
        apply Finset.card_le_card
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_Ico] at hn
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        simp only [earlySites, Finset.mem_filter]
        have hpos : 0 < rowMin j := by
          by_contra h0
          have h00 : rowMin j = 0 := by omega
          have h1 := rowMin_spec j
          rw [h00] at h1
          have h2 : 3^1 ≤ 3^j := Nat.pow_le_pow_right (by norm_num) hj.1
          omega
        exact ⟨(mem_sites (by decide : 2 ≤ 3)).2 ⟨by omega, by omega, hj.1,
          le_trans (rowMin_spec j) (Nat.pow_le_pow_right (by norm_num) hn.1), Set.mem_univ _⟩,
          hn.2⟩
      omega
  have hlongfib := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2)
    (s := longSites c N r L) (t := Finset.Icc 1 (height N)) (by
      intro p hp
      obtain ⟨-, -, hpN, hj, hpow⟩ :=
        near_dist hr (longSites_subset c N r L (Finset.mem_coe.mp hp))
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide)
        (hpow.trans (Nat.pow_le_pow_right (by norm_num) hpN))⟩))
  have hearlyfib := Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2)
    (s := earlySites N) (t := Finset.Icc 1 (height N)) (by
      rintro ⟨n, j⟩ hp
      have hp' : (n, j) ∈ earlySites N := Finset.mem_coe.mp hp
      simp only [earlySites, Finset.mem_filter] at hp'
      obtain ⟨-, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp'.1
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj, Nat.le_log_of_pow_le (by decide)
        (hpow.trans (Nat.pow_le_pow_right (by norm_num) hnN))⟩))
  have hsum : (longSites c N r L).card ≤ (earlySites N).card + E * height N := by
    rw [hlongfib, hearlyfib]
    calc ∑ j ∈ Finset.Icc 1 (height N), ((longSites c N r L).filter (fun p => p.2 = j)).card
        ≤ ∑ j ∈ Finset.Icc 1 (height N),
            (((earlySites N).filter (fun p => p.2 = j)).card + E) := Finset.sum_le_sum hcol
      _ = ∑ j ∈ Finset.Icc 1 (height N), ((earlySites N).filter (fun p => p.2 = j)).card
            + E * height N := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            Nat.add_sub_cancel, mul_comm]
  have hearly := two_mul_earlySites_card_le N
  generalize E * height N = X at hsum ⊢
  omega

private theorem card_sites_lower (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤
      2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-- **The long-run ceiling** (given the cited Subspace Theorem).  For every `ε, δ > 0` there is
`N₀` such that for every unit twist `c`, every scale `r ≥ 1`, every `N ≥ N₀` and every `L ≥ δN`
the long sites are at most `(1/2 + ε)` of the triangle.  Uniform in the twist. -/
@[blueprint (title := "The long-run ceiling: runs of length at least delta N hold at most half the triangle, for every unit twist (from the p-adic Subspace Theorem)")]
theorem longSites_share_le (hS : SchlickeweiTwoThree) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ (c N r L : ℕ), ¬ 3 ∣ c → 1 ≤ r → N₀ ≤ N → δ * N ≤ L →
      ((longSites c N r L).card : ℝ) ≤ (1/2 + ε) * (sites 2 3 N Set.univ).card := by
  obtain ⟨c₀, hc₀⟩ := longSites_card_le hS (⌈1/δ⌉₊ + 1) (ε := ε/32) (by positivity)
  refine ⟨⌈8 * (2 * (c₀:ℝ) + 6) / ε⌉₊ + 6, ?_⟩
  intro c N r L hc hr hN hL
  have hK : N < (⌈1/δ⌉₊ + 1) * (L+1) := by
    have h1 : (1/δ : ℝ) ≤ ⌈1/δ⌉₊ := Nat.le_ceil _
    have h2 : (N:ℝ) < ((⌈1/δ⌉₊ : ℝ) + 1) * ((L:ℝ) + 1) := by
      have h3 : (N:ℝ) ≤ (1/δ) * L := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
        linarith
      have h4 : (1/δ) * (L:ℝ) ≤ (⌈1/δ⌉₊ : ℝ) * L :=
        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L)
      have h5 : (0:ℝ) ≤ (⌈1/δ⌉₊ : ℝ) := Nat.cast_nonneg _
      have h6 : (0:ℝ) ≤ (L:ℝ) := Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h2
  have hb := hc₀ c N r L hc hr hK
  have hbr : 2 * ((longSites c N r L).card : ℝ) ≤
      ((sites 2 3 N Set.univ).card : ℝ) + 2 * ((N:ℝ) + 1) +
        2 * (((c₀:ℝ) + (⌈2 * (N:ℝ) * (ε/32)⌉₊ : ℝ)) * (height N : ℝ)) := by
    exact_mod_cast hb
  have hceil : (⌈2 * (N:ℝ) * (ε/32)⌉₊ : ℝ) ≤ 2 * (N:ℝ) * (ε/32) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hq0' : (0:ℝ) ≤ (⌈2 * (N:ℝ) * (ε/32)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hh : (height N : ℝ) ≤ N := by exact_mod_cast height_le N
  have hh0 : (0:ℝ) ≤ (height N : ℝ) := Nat.cast_nonneg _
  have hSl := card_sites_lower N
  have hq : 0 ≤ 8 * (2 * (c₀:ℝ) + 6) / ε := by positivity
  have hNr : 8 * (2 * (c₀:ℝ) + 6) / ε + 6 ≤ N := by
    have h5 := Nat.le_ceil (8 * (2 * (c₀:ℝ) + 6) / ε)
    have h6 : ((⌈8 * (2 * (c₀:ℝ) + 6) / ε⌉₊ + 6 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h6
    linarith
  generalize ((sites 2 3 N Set.univ).card : ℝ) = S at hbr hSl ⊢
  generalize ((longSites c N r L).card : ℝ) = Λ at hbr ⊢
  generalize (height N : ℝ) = h at hbr hh hh0
  generalize (⌈2 * (N:ℝ) * (ε/32)⌉₊ : ℝ) = q at hbr hceil hq0'
  generalize (N:ℝ) = x at hbr hceil hh hSl hNr
  have hc0 : (0:ℝ) ≤ (c₀:ℝ) := Nat.cast_nonneg _
  have hx6 : 6 ≤ x := by linarith
  have hS8 : x^2 ≤ 8 * S := by nlinarith
  have hlin : 8 * (2 * (c₀:ℝ) + 6) ≤ ε * x := by
    have h7 : 8 * (2 * (c₀:ℝ) + 6) / ε ≤ x := by linarith
    have h8 := (div_le_iff₀ hε).mp h7
    linarith
  -- the error term `(c₀ + q) h ≤ (c₀ + εx/16 + 1) x`
  have herr : ((c₀:ℝ) + q) * h ≤ ((c₀:ℝ) + (2 * x * (ε/32) + 1)) * x := by
    have hq0 : 0 ≤ (c₀:ℝ) + q := by linarith
    calc ((c₀:ℝ) + q) * h ≤ ((c₀:ℝ) + q) * x := mul_le_mul_of_nonneg_left hh hq0
      _ ≤ ((c₀:ℝ) + (2 * x * (ε/32) + 1)) * x := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith
  -- `2(x+1) + 2 (c₀ + εx/16 + 1) x ≤ ε x²/4 ≤ 2 ε S`
  have hfin : 2 * (x + 1) + 2 * (((c₀:ℝ) + (2 * x * (ε/32) + 1)) * x) ≤ ε * x^2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hlin (by linarith : (0:ℝ) ≤ x)]
  have hεS : ε * x^2 / 4 ≤ 2 * ε * S := by nlinarith
  linarith

/-! ### Half-Atom from the short runs -/

/-- **Short runs vanish** (named Prop, not asserted): for every unit twist and every `ε > 0` there
are a scale `r` and a `δ > 0` such that, eventually, the near sites that are not `⌈δN⌉`-long
(their run, counted from its anchor, is shorter than `δN`) are at most `ε #sites`.

Open.  With the cited Subspace Theorem it implies `HalfAtom` (`halfAtom_of_shortRunsVanish`), hence
`NatTwistNoAtom` (`natTwistNoAtom_of_shortRunsVanish`: no atom at `0` for `q 2^n` in base `3`), the
pool's open arithmetic input; so it is at least that hard.  No mechanism is known: the Subspace
Theorem bounds a bounded number of runs per column, and short runs are unbounded in number.
Not checked in Lean: that it holds for the exact-reset twists and for almost every twist. -/
def ShortRunsVanish : Prop :=
  ∀ d : ℕ → Fin 3, d 0 ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ᶠ N in atTop,
      ((nearSites (digitsVal d (height N)) N r \
          longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤
        ε * (sites 2 3 N Set.univ).card

private theorem digitsVal_mod_three (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
    digitsVal d B % 3 = d 0 := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold digitsVal
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^(i+1) =
      3 * ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (d 0).isLt

/-- **Half-Atom is a statement about short runs** (given the cited Subspace Theorem): if for every
unit twist the near sites on runs shorter than `δN` have vanishing share, then every limit of
every unit twist has mass at most `1/2` at `0`. -/
@[blueprint (title := "Half-Atom follows from the p-adic Subspace Theorem and the vanishing of short runs")]
theorem halfAtom_of_shortRunsVanish (hS : SchlickeweiTwoThree) (h : ShortRunsVanish) :
    HalfAtom := by
  intro d hd ε hε
  obtain ⟨r, hr, δ, hδ, hev⟩ := h d hd (ε/2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := longSites_share_le hS (ε := ε/2) (δ := δ) (by positivity) hδ
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (max N₀ 2)] with N hN hNge
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hNge
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNge
  have hH : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN2
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  have hc : ¬ 3 ∣ digitsVal d (height N) := by
    rw [Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three d hH]
    exact hd'
  have hlong := hN₀ (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊ hc hr hN0 (Nat.le_ceil _)
  have hsplit : (nearSites (digitsVal d (height N)) N r).card ≤
      (nearSites (digitsVal d (height N)) N r \
        longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card +
      (longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card :=
    Finset.card_le_card_sdiff_add_card
  have hsplitr : ((nearSites (digitsVal d (height N)) N r).card : ℝ) ≤
      ((nearSites (digitsVal d (height N)) N r \
        longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) +
      ((longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- `ShortRunsVanish` contains the pool's arithmetic input: with the cited Subspace Theorem it
gives `NatTwistNoAtom`. -/
theorem natTwistNoAtom_of_shortRunsVanish (hS : SchlickeweiTwoThree) (h : ShortRunsVanish) :
    NatTwistNoAtom :=
  natTwistNoAtom_of_halfAtom (halfAtom_of_shortRunsVanish hS h)

end NormalNumbers.ConjecturePoolDigits.TwistLongRuns
