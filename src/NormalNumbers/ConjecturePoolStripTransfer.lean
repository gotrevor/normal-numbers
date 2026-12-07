/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolBaseTransfer

namespace NormalNumbers.ConjecturePoolDigits

namespace StripTransfer

open Filter

/-- A region selects sites by row and column at a given exponent cutoff. -/
abbrev Region := ℕ → ℕ × ℕ → Prop

noncomputable def regionSites (R : Region) (N : ℕ) (E : Set ℚ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N E).filter (R N)

/-- Enlarging the cutoff by a fixed factor puts every original site inside R. -/
def CoversAt (R : Region) (D : ℕ) : Prop :=
  ∀ N p, p ∈ sites 2 3 N Set.univ → R (D*N) p

theorem count_le_dilated {R : Region} {D : ℕ} (hD : 1 ≤ D) (h : CoversAt R D)
    (N : ℕ) (E : Set ℚ) : (sites 2 3 N E).card ≤ (regionSites R (D*N) E).card := by
  classical
  apply Finset.card_le_card
  rintro ⟨n,j⟩ hp
  obtain ⟨hn, hnN, hj, hpow, he⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have hcut : N ≤ D*N := by simpa using Nat.mul_le_mul_right N hD
  exact Finset.mem_filter.mpr ⟨(mem_sites (by decide)).2 ⟨hn, hnN.trans hcut, hj, hpow, he⟩,
    h N (n,j) ((mem_sites (by decide)).2 ⟨hn, hnN, hj, hpow, Set.mem_univ _⟩)⟩

def IntervalUpper (R : Region) : Prop :=
  ∃ C : ℕ, ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 → ∀ᶠ N : ℕ in atTop,
    ((regionSites R N (Set.Ico l u)).card : ℚ) ≤ C*(u-l)*(N : ℚ)^2

theorem normal_iff_intervalUpper {R : Region} {D : ℕ} (hD : 1 ≤ D) (h : CoversAt R D) :
    IsNormal 3 (concatenation 2 3) ↔ IntervalUpper R := by
  classical
  rw [siteNormalityDictionary 2 3 (by decide) (by decide)]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C, fun l u hl hlu hu => ?_⟩
    filter_upwards [hC l u hl hlu hu] with N hN
    exact le_trans (by exact_mod_cast Finset.card_filter_le (s := sites 2 3 N (Set.Ico l u)) (R N)) hN
  · rintro ⟨C,hC⟩
    refine ⟨C*D^2, fun l u hl hlu hu => ?_⟩
    obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (hC l u hl hlu hu)
    refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    have hcut : N ≤ D*N := by simpa using Nat.mul_le_mul_right N hD
    calc
      _ ≤ ((regionSites R (D*N) (Set.Ico l u)).card : ℚ) := by exact_mod_cast count_le_dilated hD h N _
      _ ≤ _ := h₀ (D*N) (hN.trans hcut)
      _ = _ := by push_cast; ring

/-- Relative interval frequencies in the actual region, using rational endpoints. -/
def Equidistributed (R : Region) : Prop :=
  ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun N => ((regionSites R N (Set.Ico l u)).card : ℚ) /
      (regionSites R N Set.univ).card) atTop (nhds (u-l))

private theorem region_mass_le (R : Region) (N : ℕ) :
    (regionSites R N Set.univ).card ≤ 2*N^2 := by
  classical
  calc
    _ ≤ (sites 2 3 N Set.univ).card := Finset.card_filter_le _ _
    _ ≤ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 (2*N))).card := by
      apply Finset.card_le_card
      intro p hp
      simp only [sites, Finset.mem_filter] at hp
      exact hp.1
    _ = _ := by simp [Finset.card_product, Nat.card_Icc]; ring

theorem normal_of_equidistributed {R : Region} {D : ℕ} (hD : 1 ≤ D) (h : CoversAt R D)
    (he : Equidistributed R) : IsNormal 3 (concatenation 2 3) := by
  classical
  apply (normal_iff_intervalUpper hD h).mpr
  refine ⟨4, fun l u hl hlu hu => ?_⟩
  filter_upwards [(he l u hl hlu hu).eventually_lt_const (show u-l < 2*(u-l) by linarith)] with N hN
  have hmass : ((regionSites R N Set.univ).card : ℚ) ≤ 2*(N : ℚ)^2 := by
    exact_mod_cast region_mass_le R N
  have hsub : regionSites R N (Set.Ico l u) ⊆ regionSites R N Set.univ := by
    rintro ⟨n,j⟩ hp
    obtain ⟨hs,hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hn,hnN,hj,hpow,_⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs
    exact Finset.mem_filter.mpr ⟨(mem_sites (by decide)).2 ⟨hn,hnN,hj,hpow,Set.mem_univ _⟩,hr⟩
  by_cases hzero : (regionSites R N Set.univ).card = 0
  · have hz := Finset.card_le_card hsub
    rw [hzero] at hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero]
    have := sub_nonneg.mpr hlu.le
    positivity
  · have hpos : (0 : ℚ) < (regionSites R N Set.univ).card := by
      exact_mod_cast Nat.pos_of_ne_zero hzero
    have hcount := ((div_lt_iff₀ hpos).mp hN).le
    calc
      _ ≤ _ := hcount
      _ ≤ 2*(u-l)*(2*(N : ℚ)^2) := mul_le_mul_of_nonneg_left hmass (by linarith)
      _ = _ := by push_cast; ring

/-- Word decay measured against the number of sites inside the region. -/
def WordDecay (R : Region) : Prop :=
  ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ k m : ℕ, m < 3^k → ∀ᶠ N : ℕ in atTop,
    ((regionSites R N (Set.Ico ((m : ℚ)/3^k) (((m : ℚ)+1)/3^k))).card : ℝ) ≤
      C*ρ^k*(regionSites R N Set.univ).card

/-- The exponential rate survives dilation.  The fixed loss is in its prefactor. -/
theorem siteWordDecay_of_region {R : Region} {D : ℕ} (hD : 1 ≤ D) (h : CoversAt R D)
    (hw : WordDecay R) : SiteWordDecay := by
  obtain ⟨C,ρ,hC,hρ,hρ₁,hwords⟩ := hw
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨C*(128*D^2), ρ, by positivity, hρ, hρ₁, fun k m hm => ?_⟩
  obtain ⟨N₀,h₀⟩ := eventually_atTop.1 (hwords k m hm)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 4] with N hN h4
  have hcut : N ≤ D*N := by simpa using Nat.mul_le_mul_right N hD
  have hmass : (regionSites R (D*N) Set.univ).card ≤
      128*D^2*(sites 2 3 N Set.univ).card := calc
    _ ≤ 2*(D*N)^2 := region_mass_le _ _
    _ = (2*D^2)*N^2 := by ring
    _ ≤ (2*D^2)*(64*(sites 2 3 N Set.univ).card) :=
      Nat.mul_le_mul_left _ (ternary_sq_le_mass h4)
    _ = _ := by ring
  calc
    _ ≤ ((regionSites R (D*N) _).card : ℝ) := by exact_mod_cast count_le_dilated hD h N _
    _ ≤ _ := h₀ (D*N) (hN.trans hcut)
    _ ≤ C*ρ^k*(128*(D : ℝ)^2*((sites 2 3 N Set.univ).card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hmass) (by positivity)
    _ = _ := by ring

private theorem ternary_depth_bound {n j : ℕ} (h : 3^j ≤ 2^n) : j ≤ n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (h.trans (Nat.pow_le_pow_left (by decide) n))

/-- Fixed reciprocal-width strips along the bottom and along the leading digit. -/
def bottom (d : ℕ) : Region := fun N p => d*p.2 ≤ N

def top (d : ℕ) : Region := fun N p => d*(Nat.log 3 (2^p.1) - p.2) ≤ N

theorem bottom_covers (d : ℕ) : CoversAt (bottom d) d := by
  rintro N ⟨n,j⟩ hp
  obtain ⟨_,hn,_,hpow,_⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  exact Nat.mul_le_mul_left d ((ternary_depth_bound hpow).trans hn)

theorem top_covers (d : ℕ) : CoversAt (top d) d := by
  rintro N ⟨n,j⟩ hp
  obtain ⟨_,hn,_,_,_⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  have hlog := ternary_depth_bound (Nat.pow_log_le_self 3 (by positivity : 2^n ≠ 0))
  exact Nat.mul_le_mul_left d ((Nat.sub_le _ _).trans (hlog.trans hn))

/-- A fixed positive fraction of the cutoff covers the whole triangle after dilation
whenever the coordinate measuring depth is bounded by the row index. -/
theorem fraction_covers {ε : ℝ} (hε : 0 < ε) (depth : ℕ × ℕ → ℕ)
    (hd : ∀ N p, p ∈ sites 2 3 N Set.univ → depth p ≤ N) :
    ∃ D : ℕ, 1 ≤ D ∧ CoversAt (fun N p => (depth p : ℝ) ≤ ε*N) D := by
  obtain ⟨d,hdil⟩ := exists_nat_ge (1 / ε)
  refine ⟨d+1, by omega, ?_⟩
  intro N p hp
  have hone : (1 : ℝ) ≤ ε*(d+1) := by
    have := (div_le_iff₀ hε).mp hdil
    linarith
  have hbound : (depth p : ℝ) ≤ N := by exact_mod_cast hd N p hp
  push_cast
  calc
    _ ≤ (N : ℝ) := hbound
    _ = 1*(N : ℝ) := by ring
    _ ≤ (ε*(d+1))*N := mul_le_mul_of_nonneg_right hone (by positivity)
    _ = _ := by ring

theorem bottom_fraction_covers {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ CoversAt (fun N p => (p.2 : ℝ) ≤ ε*N) D := by
  apply fraction_covers hε Prod.snd
  intro N p hp
  simpa [bottom] using bottom_covers 1 N p hp

theorem top_fraction_covers {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ CoversAt
      (fun N p => ((Nat.log 3 (2^p.1) - p.2 : ℕ) : ℝ) ≤ ε*N) D := by
  apply fraction_covers hε (fun p => Nat.log 3 (2^p.1) - p.2)
  intro N p hp
  simpa [top] using top_covers 1 N p hp

end StripTransfer

end NormalNumbers.ConjecturePoolDigits
