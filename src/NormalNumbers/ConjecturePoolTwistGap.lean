/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistLongNat

/-!
# The gap after a run, and the middle range of the short runs

A run of near sites at scale `r` in column `j` ends when the distance `2^m D` from `c 2^n` to the
nearest multiple of `3^j` passes `3^(j-r)`.  It keeps doubling until it passes `3^j / 2`, which
takes `r - 1` more rows at least, and no new run can start before then (a new anchor needs an odd
distance).  So every run is followed by a gap of `r - 1` non-near rows.  Runs whose near part has
at most `e` rows therefore hold at most a share `e / (e + r - 1)` of their column.

* `excessSites c N r e`: near sites at scale `r` whose anchor `κ` has `3^r 2^e dist3 c j κ ≤ 3^j`,
  i.e. whose run has more than `e` near rows.
* `column_gap`, `nonExcess_card_le`: **the gap bound**
  `#(near \ excess e) · (e + r - 1) ≤ e · #sites + e (r - 1)(height N + 1)`, for every unit twist.
* `MiddleRunsVanishAt d`: near sites at scale `r` (as fine as wished) whose run has more than
  `εr` near rows and is not `δN`-long have share `≤ ε`.
* `shortRunsVanishAt_iff_middle`: **`ShortRunsVanishAt d ↔ MiddleRunsVanishAt d`** for every unit
  twist.  So the open content of `ShortRunsVanish`, hence of Half-Atom given the cited Subspace
  Theorem, is the runs whose near part is longer than a fixed fraction of the scale and shorter
  than a fixed fraction of the triangle.  `halfAtom_of_middleRunsVanish`, and for the powers of two
  `zoneWeight_one_iff_middle`.

The bulk of the near sites of a random twist at scale `r` lies on runs of length `O(1)` beyond the
threshold, and those are exactly what the gap bound removes; the middle range is atypically long
(but sublinear) runs.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistGap

open TwistReset TwistZones TwistAmplify TwistRuns TwistStack TwistLongRuns TwistLongNat Filter

/-! ### Near sites at scale `r` -/

/-- At a near site of scale `r` the distance is at most `3^(j-r)`. -/
theorem near_dist_scale {c N r : ℕ} {p : ℕ × ℕ} (hp : p ∈ nearSites c N r) :
    3^r * dist3 c p.2 p.1 ≤ 3^p.2 := by
  obtain ⟨n, j⟩ := p
  simp only [nearSites, Finset.mem_union, nearZero, nearOne, Finset.mem_filter] at hp
  show 3^r * dist3 c j n ≤ 3^j
  unfold dist3
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · have h0 : 3^r * ((c*2^n) % 3^j) < 3^j := h
    have hmin : min ((c*2^n) % 3^j) (3^j - (c*2^n) % 3^j) ≤ (c*2^n) % 3^j := min_le_left _ _
    exact (Nat.mul_le_mul_left _ hmin).trans h0.le
  · have h0 : 3^r * (3^j - (c*2^n) % 3^j) ≤ 3^j := h
    have hmin : min ((c*2^n) % 3^j) (3^j - (c*2^n) % 3^j) ≤ 3^j - (c*2^n) % 3^j :=
      min_le_right _ _
    exact (Nat.mul_le_mul_left _ hmin).trans h0

theorem not_mem_nearSites {c N r n j : ℕ} (h : 3^j < 3^r * dist3 c j n) :
    (n, j) ∉ nearSites c N r :=
  fun hp => absurd (near_dist_scale hp) (not_le.mpr h)

/-- **Excess sites**: near sites at scale `r` whose anchor `κ` has `3^r 2^e dist3 c j κ ≤ 3^j`:
their run has more than `e` near rows. -/
noncomputable def excessSites (c N r e : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (nearSites c N r).filter fun p => 3^r * 2^e * dist3 c p.2 (anc c p.2 p.1) ≤ 3^p.2

theorem excessSites_subset (c N r e : ℕ) : excessSites c N r e ⊆ nearSites c N r := by
  classical
  intro p hp
  simp only [excessSites, Finset.mem_filter] at hp
  exact hp.1

/-- The facts of a near site that is not an excess site. -/
theorem gap_facts {c N r e : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) {p : ℕ × ℕ}
    (hp : p ∈ nearSites c N r \ excessSites c N r e) :
    1 ≤ p.2 ∧ p.1 ≤ N ∧ 3^p.2 ≤ 2^p.1 ∧ anc c p.2 p.1 ≤ p.1 ∧
      dist3 c p.2 p.1 = 2^(p.1 - anc c p.2 p.1) * dist3 c p.2 (anc c p.2 p.1) ∧
      ¬ 2 ∣ dist3 c p.2 (anc c p.2 p.1) ∧ 3^r * dist3 c p.2 p.1 ≤ 3^p.2 ∧
      3^p.2 < 3^r * 2^e * dist3 c p.2 (anc c p.2 p.1) := by
  classical
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hnear, hnex⟩ := hp
  have hnex' : ¬ (3^r * 2^e * dist3 c p.2 (anc c p.2 p.1) ≤ 3^p.2) := by
    intro h
    apply hnex
    simp only [excessSites, Finset.mem_filter]
    exact ⟨hnear, h⟩
  obtain ⟨h3, -, hN, hj, hpow⟩ := near_dist hr hnear
  have hD0 := dist3_pos (n := p.1) hc hj
  have hv : padicValNat 2 (dist3 c p.2 p.1) ≤ p.1 := by
    have h2e : 2^(padicValNat 2 (dist3 c p.2 p.1)) ≤ dist3 c p.2 p.1 :=
      Nat.le_of_dvd hD0 pow_padicValNat_dvd
    have hlt : 2^(padicValNat 2 (dist3 c p.2 p.1)) < 2^p.1 := by omega
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt).le
  obtain ⟨hf1, hf2⟩ := anchor_facts hc hj hv
  exact ⟨hj, hN, hpow, Nat.sub_le _ _, hf1, hf2, near_dist_scale hnear, not_le.mp hnex'⟩

/-! ### The gap bound in one column -/

/-- **The gap bound in one column**: the near sites of column `j` at scale `r` whose run has at most
`e` near rows satisfy `#P · (e + r - 1) ≤ e · #column + e (r - 1)`. -/
theorem column_gap {c N r e : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) (j : ℕ) :
    ((nearSites c N r \ excessSites c N r e).filter (fun p => p.2 = j)).card * (e + (r - 1)) ≤
      e * ((sites 2 3 N Set.univ).filter (fun p => p.2 = j)).card + e * (r - 1) := by
  classical
  set P := (nearSites c N r \ excessSites c N r e).filter (fun p => p.2 = j) with hP
  set Col := (sites 2 3 N Set.univ).filter (fun p => p.2 = j) with hCol
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · rw [hPe, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  have hfacts : ∀ p ∈ P, p.2 = j ∧ 1 ≤ j ∧ p.1 ≤ N ∧ 3^j ≤ 2^p.1 ∧ anc c j p.1 ≤ p.1 ∧
      dist3 c j p.1 = 2^(p.1 - anc c j p.1) * dist3 c j (anc c j p.1) ∧
      ¬ 2 ∣ dist3 c j (anc c j p.1) ∧ 3^r * dist3 c j p.1 ≤ 3^j ∧
      3^j < 3^r * 2^e * dist3 c j (anc c j p.1) ∧ p.1 - anc c j p.1 < e := by
    intro p hp
    rw [hP, Finset.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have h := gap_facts hc hr hp1
    rw [hp2] at h
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
    refine ⟨hp2, g1, g2, g3, g4, g5, g6, g7, g8, ?_⟩
    have hD0 := dist3_pos (n := anc c j p.1) hc g1
    have h1 : 3^r * 2^(p.1 - anc c j p.1) * dist3 c j (anc c j p.1) <
        3^r * 2^e * dist3 c j (anc c j p.1) := by
      calc 3^r * 2^(p.1 - anc c j p.1) * dist3 c j (anc c j p.1)
          = 3^r * dist3 c j p.1 := by rw [g5]; ring
        _ ≤ 3^j := g7
        _ < _ := g8
    have h2 : 2^(p.1 - anc c j p.1) < 2^e := by
      have h3 := Nat.lt_of_mul_lt_mul_right h1
      exact Nat.lt_of_mul_lt_mul_left h3
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  obtain ⟨p₀, hp₀⟩ := hPne
  have hj : 1 ≤ j := (hfacts p₀ hp₀).2.1
  -- the anchors
  set S := P.image (fun p => anc c j p.1) with hS
  have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ hp₀⟩
  -- the near length of the run of an anchor
  have hex : ∀ κ, ∃ m, 3^j < 3^r * 2^m * dist3 c j κ := by
    intro κ
    refine ⟨2*j, ?_⟩
    have hD := dist3_pos (n := κ) hc hj
    have h1 : 3^j < 2^(2*j) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h2 : 2^(2*j) ≤ 3^r * 2^(2*j) * dist3 c j κ := by
      have h3 : 1 ≤ 3^r := Nat.one_le_pow _ _ (by norm_num)
      calc 2^(2*j) = 1 * 2^(2*j) * 1 := by ring
        _ ≤ 3^r * 2^(2*j) * dist3 c j κ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) hD
    omega
  let μ : ℕ → ℕ := fun κ => Nat.find (hex κ)
  have hμspec : ∀ κ, 3^j < 3^r * 2^(μ κ) * dist3 c j κ := fun κ => Nat.find_spec (hex κ)
  have hμmin : ∀ κ m, m < μ κ → 3^r * 2^m * dist3 c j κ ≤ 3^j :=
    fun κ m hm => not_lt.mp (Nat.find_min (hex κ) hm)
  -- facts of an anchor
  have hκfacts : ∀ κ ∈ S, ¬ 2 ∣ dist3 c j κ ∧ μ κ ≤ e ∧
      ∃ p ∈ P, anc c j p.1 = κ ∧ p.1 - κ < μ κ := by
    intro κ hκ
    rw [hS, Finset.mem_image] at hκ
    obtain ⟨p, hp, hpκ⟩ := hκ
    obtain ⟨-, -, -, -, -, h5, h6, h7, h8, -⟩ := hfacts p hp
    rw [hpκ] at h5 h6 h8
    refine ⟨h6, Nat.find_min' (hex κ) h8, p, hp, hpκ, ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : 3^r * 2^(μ κ) * dist3 c j κ ≤ 3^r * 2^(p.1 - κ) * dist3 c j κ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcon))
    have h2 : 3^r * 2^(p.1 - κ) * dist3 c j κ = 3^r * dist3 c j p.1 := by
      rw [h5]
      ring
    have := hμspec κ
    omega
  -- the doubling range of an anchor reaches `r - 1` rows past its near part
  have hdouble : ∀ κ ∈ S, ∀ m, m < μ κ + (r - 1) → 2 * (2^m * dist3 c j κ) < 3^j := by
    intro κ hκ m hm
    obtain ⟨-, -, p, hp, hpκ, hpμ⟩ := hκfacts κ hκ
    have hμ1 : 1 ≤ μ κ := by omega
    have h1 : 3^r * 2^(μ κ - 1) * dist3 c j κ ≤ 3^j := hμmin κ _ (by omega)
    have h2 : 2 * 2^m ≤ 2^r * 2^(μ κ - 1) := by
      rw [← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3^r * (2 * (2^m * dist3 c j κ)) ≤ 2^r * 3^j := by
      calc 3^r * (2 * (2^m * dist3 c j κ)) = 3^r * ((2 * 2^m) * dist3 c j κ) := by ring
        _ ≤ 3^r * ((2^r * 2^(μ κ - 1)) * dist3 c j κ) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
        _ = 2^r * (3^r * 2^(μ κ - 1) * dist3 c j κ) := by ring
        _ ≤ 2^r * 3^j := Nat.mul_le_mul_left _ h1
    have h4 : 2^r < 3^r := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have h5 : 2^r * 3^j < 3^r * 3^j := Nat.mul_lt_mul_of_pos_right h4 (by positivity)
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h3 h5)
  -- anchors are separated by the doubling range
  have hsep : ∀ κ ∈ S, ∀ κ' ∈ S, κ < κ' → κ + μ κ + (r - 1) ≤ κ' := by
    intro κ hκ κ' hκ' hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨hodd', -, -⟩ := hκfacts κ' hκ'
    exact anchor_sep hlt hodd' (hdouble κ hκ (κ' - κ) (by omega))
  -- the gap rows
  let G : ℕ → Finset (ℕ × ℕ) := fun κ =>
    (Finset.Ico (μ κ) (μ κ + (r - 1))).image fun m => (κ + m, j)
  have hGcard : ∀ κ, (G κ).card = r - 1 := by
    intro κ
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
    omega
  have hGmem : ∀ κ x, x ∈ G κ → ∃ m, μ κ ≤ m ∧ m < μ κ + (r - 1) ∧ x = (κ + m, j) := by
    intro κ x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hm
    exact ⟨m, hm.1, hm.2, rfl⟩
  -- all anchors but the last
  set κmax := S.max' hSne with hκmax
  set S' := S.erase κmax with hS'
  have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one (Finset.max'_mem S hSne)
  have hS'lt : ∀ κ ∈ S', κ ∈ S ∧ κ < κmax := by
    intro κ hκ
    rw [hS', Finset.mem_erase] at hκ
    exact ⟨hκ.2, lt_of_le_of_ne (Finset.le_max' S κ hκ.2) hκ.1⟩
  -- gap rows lie in the column and are not near
  have hGsub : ∀ κ ∈ S', G κ ⊆ Col := by
    intro κ hκ x hx
    obtain ⟨hκS, hκlt⟩ := hS'lt κ hκ
    obtain ⟨m, hm1, hm2, rfl⟩ := hGmem κ x hx
    obtain ⟨-, -, p, hp, hpκ, hpμ⟩ := hκfacts κ hκS
    obtain ⟨-, -, hpN, hpow, hpanc, -⟩ := hfacts p hp
    obtain ⟨-, -, p', hp', hp'κ, -⟩ := hκfacts κmax (Finset.max'_mem S hSne)
    obtain ⟨-, -, hp'N, -, hp'anc, -⟩ := hfacts p' hp'
    have hs := hsep κ hκS κmax (Finset.max'_mem S hSne) hκlt
    rw [hCol, Finset.mem_filter]
    refine ⟨(mem_sites (by decide : 2 ≤ 3)).2 ⟨by omega, by omega, hj, ?_, trivial⟩, rfl⟩
    exact hpow.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hGdisjP : ∀ κ ∈ S, Disjoint (G κ) P := by
    intro κ hκ
    rw [Finset.disjoint_left]
    intro x hx hxP
    obtain ⟨m, hm1, hm2, rfl⟩ := hGmem κ x hx
    have hstep := (dist3_step (c := c) (j := j) (κ := κ) (m := m) (hdouble κ hκ m hm2)).2
    have hnear : (κ + m, j) ∈ nearSites c N r := by
      rw [hP, Finset.mem_filter, Finset.mem_sdiff] at hxP
      exact hxP.1.1
    apply not_mem_nearSites (N := N) _ hnear
    rw [hstep]
    calc 3^j < 3^r * 2^(μ κ) * dist3 c j κ := hμspec κ
      _ ≤ 3^r * 2^m * dist3 c j κ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hm1))
      _ = 3^r * (2^m * dist3 c j κ) := by ring
  have hGdisj : ∀ κ ∈ S', ∀ κ' ∈ S', κ ≠ κ' → Disjoint (G κ) (G κ') := by
    have key : ∀ κ ∈ S, ∀ κ' ∈ S, κ < κ' → Disjoint (G κ) (G κ') := by
      intro κ hκ κ' hκ' hlt
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨m, hm1, hm2, rfl⟩ := hGmem κ x hx
      obtain ⟨m', hm1', hm2', he⟩ := hGmem κ' _ hx'
      have hs := hsep κ hκ κ' hκ' hlt
      simp only [Prod.mk.injEq] at he
      omega
    intro κ hκ κ' hκ' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key κ (hS'lt κ hκ).1 κ' (hS'lt κ' hκ').1 h
    · exact (key κ' (hS'lt κ' hκ').1 κ (hS'lt κ hκ).1 h).symm
  -- the count
  have hPsub : P ⊆ Col := by
    intro p hp
    rw [hP, Finset.mem_filter, Finset.mem_sdiff] at hp
    rw [hCol, Finset.mem_filter]
    exact ⟨nearSites_subset_sites hp.1.1, hp.2⟩
  have hU : P.card + S'.card * (r - 1) ≤ Col.card := by
    have h1 : (S'.biUnion G).card = S'.card * (r - 1) := by
      rw [Finset.card_biUnion hGdisj]
      simp [hGcard]
    have h2 : Disjoint P (S'.biUnion G) := by
      rw [Finset.disjoint_biUnion_right]
      intro κ hκ
      exact (hGdisjP κ (hS'lt κ hκ).1).symm
    have h3 : P ∪ S'.biUnion G ⊆ Col :=
      Finset.union_subset hPsub (Finset.biUnion_subset.mpr hGsub)
    calc P.card + S'.card * (r - 1) = (P ∪ S'.biUnion G).card := by
          rw [Finset.card_union_of_disjoint h2, h1]
      _ ≤ Col.card := Finset.card_le_card h3
  have hPS : P.card ≤ S.card * e := by
    rw [Finset.card_eq_sum_card_image (fun p : ℕ × ℕ => anc c j p.1) P, ← hS]
    calc ∑ κ ∈ S, (P.filter fun p => anc c j p.1 = κ).card ≤ ∑ _κ ∈ S, e := by
          apply Finset.sum_le_sum
          intro κ _
          calc (P.filter fun p => anc c j p.1 = κ).card ≤ (Finset.range e).card := by
                apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 - κ)
                · intro p hp
                  rw [Finset.mem_coe, Finset.mem_filter] at hp
                  obtain ⟨-, -, -, -, -, -, -, -, -, h10⟩ := hfacts p hp.1
                  rw [hp.2] at h10
                  exact Finset.mem_coe.mpr (Finset.mem_range.mpr h10)
                · intro p hp q hq he
                  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
                  obtain ⟨hp2, -, -, -, hp5, -⟩ := hfacts p hp.1
                  obtain ⟨hq2, -, -, -, hq5, -⟩ := hfacts q hq.1
                  rw [hp.2] at hp5
                  rw [hq.2] at hq5
                  have he' : p.1 - κ = q.1 - κ := he
                  exact Prod.ext (by omega) (hp2.trans hq2.symm)
            _ = e := Finset.card_range e
      _ = S.card * e := by rw [Finset.sum_const, smul_eq_mul]
  -- `#P (e + r - 1) ≤ e #Col + e (r - 1)`
  rw [← hS'card] at hPS
  have h1 := Nat.mul_le_mul_right (r - 1) hPS
  have h2 := Nat.mul_le_mul_left e hU
  nlinarith [h1, h2]

/-! ### The gap bound over the triangle -/

theorem sites_col_le {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ sites 2 3 N Set.univ) : p.2 ≤ height N := by
  obtain ⟨-, hnN, -, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have h1 : p.2 ≤ height p.1 := Nat.le_log_of_pow_le (by decide) hpow
  exact h1.trans (Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) hnN))

/-- **The gap bound**: for every unit twist, the near sites at scale `r` whose run has at most `e`
near rows satisfy `#(near \ excess e) · (e + r - 1) ≤ e · #sites + e (r - 1)(height N + 1)`. -/
@[blueprint (title := "The gap bound: runs with at most e near rows at scale r hold at most a share e/(e+r-1) of the triangle, for every unit twist")]
theorem nonExcess_card_le {c N r e : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) :
    (nearSites c N r \ excessSites c N r e).card * (e + (r - 1)) ≤
      e * (sites 2 3 N Set.univ).card + e * (r - 1) * (height N + 1) := by
  classical
  have hmapP : ((nearSites c N r \ excessSites c N r e : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      Prod.snd (Finset.range (height N + 1)) := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_sdiff] at hp
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (sites_col_le (nearSites_subset_sites hp.1))))
  have hmapS : ((sites 2 3 N Set.univ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      Prod.snd (Finset.range (height N + 1)) := by
    intro p hp
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (sites_col_le (Finset.mem_coe.mp hp))))
  rw [Finset.card_eq_sum_card_fiberwise hmapP, Finset.card_eq_sum_card_fiberwise hmapS,
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ j ∈ Finset.range (height N + 1),
        ((nearSites c N r \ excessSites c N r e).filter (fun p => p.2 = j)).card * (e + (r - 1))
      ≤ ∑ j ∈ Finset.range (height N + 1),
          (e * ((sites 2 3 N Set.univ).filter (fun p => p.2 = j)).card + e * (r - 1)) :=
        Finset.sum_le_sum fun j _ => column_gap hc hr j
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- The gap bound as a share: `#(near \ excess e) ≤ (e / r) #sites + e (N + 1)` for `e ≥ 1`. -/
theorem nonExcess_card_le_real {c N r e : ℕ} (hc : ¬ 3 ∣ c) (hr : 1 ≤ r) (he : 1 ≤ e) :
    ((nearSites c N r \ excessSites c N r e).card : ℝ) ≤
      (e / r) * (sites 2 3 N Set.univ).card + e * ((N:ℝ) + 1) := by
  have h := nonExcess_card_le (c := c) (N := N) (e := e) hc hr
  have hh : height N ≤ N := height_le N
  have h1 : (nearSites c N r \ excessSites c N r e).card * r ≤
      e * (sites 2 3 N Set.univ).card + e * r * (N + 1) := by
    have h2 : (nearSites c N r \ excessSites c N r e).card * r ≤
        (nearSites c N r \ excessSites c N r e).card * (e + (r - 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : e * (r - 1) * (height N + 1) ≤ e * r * (N + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega)
    omega
  have h1r : ((nearSites c N r \ excessSites c N r e).card : ℝ) * r ≤
      e * ((sites 2 3 N Set.univ).card : ℝ) + e * r * ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have e1 : (e:ℝ) * ((sites 2 3 N Set.univ).card : ℝ) / r + e * ((N:ℝ) + 1) -
      ((nearSites c N r \ excessSites c N r e).card : ℝ) =
      (e * ((sites 2 3 N Set.univ).card : ℝ) + e * r * ((N:ℝ) + 1) -
        ((nearSites c N r \ excessSites c N r e).card : ℝ) * r) / r := by
    field_simp
  rw [e1]
  apply div_nonneg _ hr0.le
  linarith

/-! ### The middle range -/

/-- **The middle runs vanish** for the twist `d`: at scales `r` as fine as wished, the near sites
whose run has more than `εr` near rows and is not `δN`-long have share at most `ε`. -/
def MiddleRunsVanishAt (d : ℕ → Fin 3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℕ, ∃ r, R ≤ r ∧ 1 ≤ r ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop,
    ((excessSites (digitsVal d (height N)) N r ⌈ε * r⌉₊ \
        longSites (digitsVal d (height N)) N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤
      ε * (sites 2 3 N Set.univ).card

private theorem digitsVal_mod_three' (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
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

private theorem not_three_dvd_digitsVal {d : ℕ → Fin 3} (hd : d 0 ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    ¬ 3 ∣ digitsVal d (height N) := by
  have hH : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  rw [Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three' d hH]
  exact hd'

private theorem card_sites_lower' (N : ℕ) :
    ((N:ℝ) + 1) * ((N:ℝ) - 3) ≤ 4 * ((sites 2 3 N Set.univ).card : ℝ) := by
  have h1 := le_two_mul_card_sites N
  have h2 := half_le_height N
  have h2' : N ≤ 2 * height N + 1 := by omega
  have h1r : ((N:ℝ) + 1) * (height N : ℝ) ≤
      2 * ((sites 2 3 N Set.univ).card : ℝ) + ((N:ℝ) + 1) := by
    exact_mod_cast h1
  have h2r : (N:ℝ) ≤ 2 * (height N : ℝ) + 1 := by exact_mod_cast h2'
  nlinarith [mul_le_mul_of_nonneg_left h2r (by positivity : (0:ℝ) ≤ (N:ℝ) + 1)]

/-- Short sites at a finer scale are short sites at a coarser scale. -/
theorem short_anti (c N L : ℕ) {r r' : ℕ} (h : r ≤ r') :
    nearSites c N r' \ longSites c N r' L ⊆ nearSites c N r \ longSites c N r L := by
  classical
  intro p hp
  rw [Finset.mem_sdiff] at hp ⊢
  refine ⟨nearSites_anti c N h hp.1, ?_⟩
  intro hl
  apply hp.2
  simp only [longSites, Finset.mem_filter] at hl ⊢
  exact ⟨hp.1, hl.2⟩

/-- **The short runs vanish exactly when the middle runs do**, for every unit twist: the runs whose
near part is at most a fixed fraction of the scale are removed by the gap bound. -/
@[blueprint (title := "Short runs vanish iff the middle runs vanish: runs barely above the scale are paid for by the gap after them")]
theorem shortRunsVanishAt_iff_middle {d : ℕ → Fin 3} (hd : d 0 ≠ 0) :
    ShortRunsVanishAt d ↔ MiddleRunsVanishAt d := by
  classical
  constructor
  · intro h ε hε R
    obtain ⟨r₁, hr₁, δ, hδ, hev⟩ := h ε hε
    refine ⟨max r₁ R, le_max_right _ _, le_trans hr₁ (le_max_left _ _), δ, hδ, ?_⟩
    filter_upwards [hev] with N hN
    have hsub : excessSites (digitsVal d (height N)) N (max r₁ R) ⌈ε * ((max r₁ R : ℕ) : ℝ)⌉₊ \
        longSites (digitsVal d (height N)) N (max r₁ R) ⌈δ * (N:ℝ)⌉₊ ⊆
        nearSites (digitsVal d (height N)) N r₁ \
          longSites (digitsVal d (height N)) N r₁ ⌈δ * (N:ℝ)⌉₊ := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      apply short_anti _ N _ (le_max_left r₁ R)
      rw [Finset.mem_sdiff]
      exact ⟨excessSites_subset _ _ _ _ hp.1, hp.2⟩
    have h1 := Finset.card_le_card hsub
    have h1r : ((excessSites (digitsVal d (height N)) N (max r₁ R)
        ⌈ε * ((max r₁ R : ℕ) : ℝ)⌉₊ \ longSites (digitsVal d (height N)) N (max r₁ R)
        ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤ ((nearSites (digitsVal d (height N)) N r₁ \
          longSites (digitsVal d (height N)) N r₁ ⌈δ * (N:ℝ)⌉₊).card : ℝ) := by
      exact_mod_cast h1
    linarith
  · intro h ε hε
    obtain ⟨r, hrR, hr, δ, hδ, hev⟩ := h (ε/4) (by positivity) (⌈4/ε⌉₊ + 1)
    refine ⟨r, hr, δ, hδ, ?_⟩
    set e := ⌈ε/4 * (r:ℝ)⌉₊ with he
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr
    have he1 : 1 ≤ e := by
      rw [he, Nat.one_le_ceil_iff]
      positivity
    have heR : (e:ℝ) ≤ ε/4 * r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    -- `e / r ≤ ε / 2`
    have hRr : 4/ε + 1 ≤ (r:ℝ) := by
      have h1 : ((⌈4/ε⌉₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hrR
      push_cast at h1
      linarith [Nat.le_ceil (4/ε)]
    have her : (e:ℝ) / r ≤ ε/2 := by
      rw [div_le_iff₀ hr0]
      have h1 : 4 ≤ ε * r := by
        have h2 : 4/ε ≤ r := by linarith
        rw [div_le_iff₀ hε] at h2
        linarith
      nlinarith
    filter_upwards [hev, eventually_ge_atTop (⌈16 * (e:ℝ) / ε⌉₊ + 4)] with N hN hNge
    have hN2 : 2 ≤ N := by omega
    have hc := not_three_dvd_digitsVal hd hN2
    set c := digitsVal d (height N) with hcdef
    set S := ((sites 2 3 N Set.univ).card : ℝ) with hSdef
    have hgap := nonExcess_card_le_real (N := N) (e := e) hc hr he1
    -- split
    have hsplit : nearSites c N r \ longSites c N r ⌈δ * (N:ℝ)⌉₊ ⊆
        (nearSites c N r \ excessSites c N r e) ∪
          (excessSites c N r e \ longSites c N r ⌈δ * (N:ℝ)⌉₊) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      by_cases hx : p ∈ excessSites c N r e
      · exact Or.inr ⟨hx, hp.2⟩
      · exact Or.inl ⟨hp.1, hx⟩
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h1r : ((nearSites c N r \ longSites c N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤
        ((nearSites c N r \ excessSites c N r e).card : ℝ) +
          ((excessSites c N r e \ longSites c N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) := by
      exact_mod_cast h1
    -- the boundary term
    have hSl := card_sites_lower' N
    have hNr : 16 * (e:ℝ) / ε + 4 ≤ N := by
      have h2 := Nat.le_ceil (16 * (e:ℝ) / ε)
      have h3 : ((⌈16 * (e:ℝ) / ε⌉₊ + 4 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNge
      push_cast at h3
      linarith
    have hbd : (e:ℝ) * ((N:ℝ) + 1) ≤ ε/4 * S := by
      have h2 : 16 * (e:ℝ) ≤ ε * ((N:ℝ) - 4) := by
        have h3 : 16 * (e:ℝ) / ε ≤ (N:ℝ) - 4 := by linarith
        rw [div_le_iff₀ hε] at h3
        linarith
      have hN1 : (0:ℝ) ≤ (N:ℝ) + 1 := by positivity
      have h4 : 16 * (e:ℝ) * ((N:ℝ) + 1) ≤ ε * (((N:ℝ) + 1) * ((N:ℝ) - 3)) := by
        nlinarith [mul_le_mul_of_nonneg_right h2 hN1]
      have h5 : ε * (((N:ℝ) + 1) * ((N:ℝ) - 3)) ≤ ε * (4 * S) :=
        mul_le_mul_of_nonneg_left hSl hε.le
      nlinarith
    have hS0 : 0 ≤ S := by positivity
    have herS : (e:ℝ) / r * S ≤ ε/2 * S := mul_le_mul_of_nonneg_right her hS0
    rw [hcdef] at hN
    have hN' : ((excessSites c N r e \ longSites c N r ⌈δ * (N:ℝ)⌉₊).card : ℝ) ≤ ε/4 * S := by
      rw [he]
      exact hN
    linarith

/-- `ShortRunsVanish` is the vanishing of the middle runs of every unit twist. -/
theorem shortRunsVanish_iff_middle :
    ShortRunsVanish ↔ ∀ d : ℕ → Fin 3, d 0 ≠ 0 → MiddleRunsVanishAt d := by
  rw [shortRunsVanish_iff]
  exact forall_congr' fun d => forall_congr' fun hd => shortRunsVanishAt_iff_middle hd

/-- **Half-Atom from the middle runs** (given the cited Subspace Theorem). -/
theorem halfAtom_of_middleRunsVanish (hS : SchlickeweiTwoThree)
    (h : ∀ d : ℕ → Fin 3, d 0 ≠ 0 → MiddleRunsVanishAt d) : HalfAtom :=
  halfAtom_of_shortRunsVanish hS (shortRunsVanish_iff_middle.mpr h)

/-- **The powers of two**: no atom at 0 is exactly the vanishing of their middle runs (given the
cited Subspace Theorem). -/
theorem zoneWeight_one_iff_middle (hS : SchlickeweiTwoThree) :
    ZoneWeight (natDigits 1) ↔ MiddleRunsVanishAt (natDigits 1) := by
  rw [zoneWeight_one_iff_short hS]
  exact shortRunsVanishAt_iff_middle (by decide)

end NormalNumbers.ConjecturePoolDigits.TwistGap
