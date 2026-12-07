/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistAmplify

/-!
# Integer twists without an atom at 0 are `NoRationalConcentration`

`ConjecturePoolDigits.NoRationalConcentration` is the pool's arithmetic input: for every `d ≥ 1`
the sites of the triangle of the powers of two do not concentrate near `(1/d)ℤ/ℤ`.
`TwistAmplify.NatTwistNoAtom` says that no integer twist `q * 2^n`, `3 ∤ q`, has an atom at `0`.
They are the same statement, because `d * x_{n,j}` is the site point of the twist `d`
(`strips.md` E7.3, "rational orbits fold in exactly").

* `fract_mul_point`: `fract (d * x_{n,j}) = ((d * 2^n) mod 3^j) / 3^j`.
* `conc_subset_near`, `near_subset_conc`: the two neighbourhoods compare at scales `3^(-r-1)`, `3^(-r)`.
* `nrcAt_three_mul`: a factor 3 in `d` shifts the column by one and costs `N` sites.
* `natTwistNoAtom_iff_noRationalConcentration`: the equivalence.
* `noRationalConcentration_of_halfAtom`: **`HalfAtom → NoRationalConcentration`**.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistConcentration

open TwistReset TwistZones TwistAmplify Filter

/-- `NoRationalConcentration` at one denominator `d`. -/
def NRCat (d : ℕ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ η : ℚ, 0 < η ∧
    ∀ᶠ N in Filter.atTop,
      ((sites 2 3 N {x | min (Int.fract (d*x)) (1 - Int.fract (d*x)) ≤ η}).card : ℚ) ≤
        ε * (sites 2 3 N Set.univ).card

theorem noRationalConcentration_iff : NoRationalConcentration ↔ ∀ d, 1 ≤ d → NRCat d := Iff.rfl

/-- The point `d * x_{n,j}` on the circle is the site point of the integer twist `d`. -/
theorem fract_mul_point (d n j : ℕ) :
    Int.fract ((d : ℚ) * point 2 3 n j) =
      (((d * 2^n) % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) := by
  unfold point
  have h1 : ((2:ℕ) : ℚ)^n / ((3:ℕ) : ℚ)^j = ((2^n : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) := by norm_num
  rw [h1, Int.fract_div_natCast_eq_div_natCast_mod]
  have h2 : (d : ℚ) * (((2^n % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ)) =
      ((d * (2^n % 3^j) : ℕ) : ℚ) / ((3^j : ℕ) : ℚ) := by
    rw [Nat.cast_mul, mul_div_assoc]
  rw [h2, Int.fract_div_natCast_eq_div_natCast_mod, Nat.mul_mod_mod]

theorem mem_conc_iff {d n j : ℕ} {η : ℚ} :
    point 2 3 n j ∈ {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η} ↔
      min ((((d * 2^n) % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ))
        (1 - (((d * 2^n) % 3^j : ℕ) : ℚ) / ((3^j : ℕ) : ℚ)) ≤ η := by
  rw [Set.mem_ofPred_eq, fract_mul_point]

private theorem one_sub_div {ρ M : ℕ} (hM : 0 < M) (hρ : ρ < M) :
    1 - (ρ:ℚ) / M = ((M - ρ : ℕ) : ℚ) / M := by
  have hMq : (M:ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Nat.cast_sub hρ.le, sub_div, div_self hMq]

private theorem conc_to_near {ρ M r : ℕ} (hM : 0 < M) (hρ : ρ < M)
    (h : min ((ρ:ℚ) / M) (1 - (ρ:ℚ) / M) ≤ 1 / 3^(r+1)) :
    3^r * ρ < M ∨ 3^r * (M - ρ) ≤ M := by
  have hMq : (0:ℚ) < M := by exact_mod_cast hM
  have h3 : (0:ℚ) < 3^(r+1) := by positivity
  rcases min_le_iff.mp h with h | h
  · left
    rw [div_le_div_iff₀ hMq h3, one_mul] at h
    have h' : ρ * 3^(r+1) ≤ M := by exact_mod_cast h
    rw [pow_succ] at h'
    have hX : 3 * (3^r * ρ) = ρ * (3^r * 3) := by ring
    omega
  · right
    rw [one_sub_div hM hρ, div_le_div_iff₀ hMq h3, one_mul] at h
    have h' : (M - ρ) * 3^(r+1) ≤ M := by exact_mod_cast h
    rw [pow_succ] at h'
    have hX : 3 * (3^r * (M - ρ)) = (M - ρ) * (3^r * 3) := by ring
    omega

private theorem near_to_conc {ρ M r : ℕ} (hM : 0 < M) (hρ : ρ < M)
    (h : 3^r * ρ < M ∨ 3^r * (M - ρ) ≤ M) :
    min ((ρ:ℚ) / M) (1 - (ρ:ℚ) / M) ≤ 1 / 3^r := by
  have hMq : (0:ℚ) < M := by exact_mod_cast hM
  have h3 : (0:ℚ) < 3^r := by positivity
  rcases h with h | h
  · refine min_le_iff.mpr (Or.inl ?_)
    rw [div_le_div_iff₀ hMq h3, one_mul]
    have h' : ρ * 3^r ≤ M := by rw [mul_comm]; exact h.le
    exact_mod_cast h'
  · refine min_le_iff.mpr (Or.inr ?_)
    rw [one_sub_div hM hρ, div_le_div_iff₀ hMq h3, one_mul]
    have h' : (M - ρ) * 3^r ≤ M := by rw [mul_comm]; exact h
    exact_mod_cast h'

/-- Sites within `3^(-r-1)` of `(1/d)ℤ/ℤ` are near sites of the twist `d` at scale `r`. -/
theorem conc_subset_near (d N r : ℕ) :
    sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ 1/3^(r+1)} ⊆
      nearSites d N r := by
  rintro ⟨n, j⟩ hp
  obtain ⟨hn, hnN, hj, hpow, hmem⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp
  rw [mem_conc_iff] at hmem
  have hs : (n, j) ∈ sites 2 3 N Set.univ :=
    (mem_sites (by decide)).2 ⟨hn, hnN, hj, hpow, Set.mem_univ _⟩
  have hM : 0 < 3^j := by positivity
  rcases conc_to_near hM (Nat.mod_lt _ hM) hmem with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, h⟩)

/-- Near sites of the twist `d` at scale `r` lie within `3^(-r)` of `(1/d)ℤ/ℤ`. -/
theorem near_subset_conc (d N r : ℕ) :
    nearSites d N r ⊆
      sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ 1/3^r} := by
  rintro ⟨n, j⟩ hp
  have hs : (n, j) ∈ sites 2 3 N Set.univ ∧
      (3^r * ((d*2^n) % 3^j) < 3^j ∨ 3^r * (3^j - (d*2^n) % 3^j) ≤ 3^j) := by
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨(Finset.mem_filter.mp h).1, Or.inl (Finset.mem_filter.mp h).2⟩
    · exact ⟨(Finset.mem_filter.mp h).1, Or.inr (Finset.mem_filter.mp h).2⟩
  obtain ⟨hn, hnN, hj, hpow, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hs.1
  have hM : 0 < 3^j := by positivity
  exact (mem_sites (by decide)).2 ⟨hn, hnN, hj, hpow,
    mem_conc_iff.mpr (near_to_conc hM (Nat.mod_lt _ hM) hs.2)⟩

/-- No atom at `0` for the twist `d` gives no concentration at denominator `d`. -/
theorem nrcAt_of_zoneWeight {d : ℕ} (h : ZoneWeight (natDigits d)) : NRCat d := by
  intro ε hε
  obtain ⟨r, -, hev⟩ := h (ε : ℝ) (by exact_mod_cast hε)
  refine ⟨1/3^(r+1), by positivity, hev.mono fun N hN => ?_⟩
  rw [digitsVal_natDigits, nearSites_mod] at hN
  have hsub := Finset.card_le_card (conc_subset_near d N r)
  have h1 : ((sites 2 3 N
      {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ 1/3^(r+1)}).card : ℝ) ≤
      (ε:ℝ) * ((sites 2 3 N Set.univ).card : ℝ) :=
    le_trans (by exact_mod_cast hsub) hN
  exact_mod_cast h1

/-- No concentration at denominator `d` gives no atom at `0` for the twist `d`. -/
theorem zoneWeight_of_nrcAt {d : ℕ} (h : NRCat d) : ZoneWeight (natDigits d) := by
  intro ε hε
  obtain ⟨ε', hε'0, hε'⟩ := exists_rat_btwn hε
  obtain ⟨η, hη, hev⟩ := h ε' (by exact_mod_cast hε'0)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1/3 : ℚ) < 1)
  refine ⟨r+1, by omega, hev.mono fun N hN => ?_⟩
  rw [digitsVal_natDigits, nearSites_mod]
  have hηr : (1:ℚ)/3^(r+1) ≤ η := by
    have h1 : (1:ℚ)/3^(r+1) ≤ 1/3^r :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (1/3 : ℚ)^r = 1/3^r := by rw [div_pow, one_pow]
    rw [h2] at hr
    exact h1.trans hr.le
  have hsub : nearSites d N (r+1) ⊆
      sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η} := by
    rintro ⟨n, j⟩ hp
    have hp' := near_subset_conc d N (r+1) hp
    obtain ⟨hn, hnN, hj, hpow, hmem⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp'
    refine (mem_sites (by decide)).2 ⟨hn, hnN, hj, hpow, ?_⟩
    rw [Set.mem_ofPred_eq] at hmem ⊢
    exact hmem.trans hηr
  have hc := Finset.card_le_card hsub
  have h2 : ((nearSites d N (r+1)).card : ℚ) ≤ ε' * ((sites 2 3 N Set.univ).card : ℚ) :=
    le_trans (by exact_mod_cast hc) hN
  have h1 : ((nearSites d N (r+1)).card : ℝ) ≤
      ((ε' : ℚ) : ℝ) * ((sites 2 3 N Set.univ).card : ℝ) := by exact_mod_cast h2
  exact h1.trans (mul_le_mul_of_nonneg_right hε'.le (Nat.cast_nonneg _))

/-! ### A factor 3 in the denominator -/

private theorem div_three_cancel (X M : ℕ) :
    ((3 * X : ℕ) : ℚ) / ((M * 3 : ℕ) : ℚ) = (X : ℚ) / (M : ℚ) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_comm (M:ℚ) _, mul_div_mul_left]
  norm_num

/-- The sites concentrated at denominator `3d` are those of column 1 together with the sites
concentrated at denominator `d`, shifted up one column. -/
private theorem card_conc_three_mul_le (d N : ℕ) (η : ℚ) :
    (sites 2 3 N {x : ℚ | min (Int.fract (((3*d : ℕ):ℚ)*x))
        (1 - Int.fract (((3*d : ℕ):ℚ)*x)) ≤ η}).card ≤
      N + (sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}).card := by
  classical
  obtain ⟨A, hA⟩ : ∃ A, A = sites 2 3 N {x : ℚ | min (Int.fract (((3*d : ℕ):ℚ)*x))
      (1 - Int.fract (((3*d : ℕ):ℚ)*x)) ≤ η} := ⟨_, rfl⟩
  rw [← hA]
  have h1 : (A.filter fun p : ℕ × ℕ => p.2 = 1).card ≤ N := by
    calc (A.filter fun p : ℕ × ℕ => p.2 = 1).card
        ≤ ((Finset.Icc 1 N).image fun n => (n, 1)).card := by
          apply Finset.card_le_card
          rintro ⟨n, j⟩ hp
          obtain ⟨hpA, hj⟩ := Finset.mem_filter.mp hp
          rw [hA] at hpA
          obtain ⟨hn, hnN, -, -, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hpA
          have hj' : j = 1 := hj
          exact Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, hnN⟩, by rw [hj']⟩
      _ ≤ (Finset.Icc 1 N).card := Finset.card_image_le
      _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have h2 : (A.filter fun p : ℕ × ℕ => ¬ p.2 = 1).card ≤
      (sites 2 3 N {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}).card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 - 1))
    · rintro ⟨n, j⟩ hp
      rw [Finset.mem_coe] at hp ⊢
      obtain ⟨hpA, hj⟩ := Finset.mem_filter.mp hp
      rw [hA] at hpA
      obtain ⟨hn, hnN, hj1, hpow, hmem⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hpA
      have hj' : j ≠ 1 := hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj'1 : 1 ≤ j' := by omega
      rw [mem_conc_iff] at hmem
      show (n, j' + 1 - 1) ∈ sites 2 3 N
        {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}
      rw [Nat.add_sub_cancel]
      refine (mem_sites (by decide)).2 ⟨hn, hnN, hj'1,
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j')) hpow, ?_⟩
      rw [mem_conc_iff]
      have e : (3 * d * 2^n) % 3^(j'+1) = 3 * ((d * 2^n) % 3^j') := by
        rw [pow_succ, mul_comm (3^j') 3, mul_assoc, Nat.mul_mod_mul_left]
      have eq : (((3 * d * 2^n) % 3^(j'+1) : ℕ) : ℚ) / ((3^(j'+1) : ℕ) : ℚ) =
          (((d * 2^n) % 3^j' : ℕ) : ℚ) / ((3^j' : ℕ) : ℚ) := by
        rw [e, pow_succ]
        exact div_three_cancel _ _
      rw [eq] at hmem
      exact hmem
    · rintro ⟨n, j⟩ hp ⟨m, l⟩ hq he
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      have hj : j ≠ 1 := hp'.2
      have hl : l ≠ 1 := hq'.2
      rw [hA] at hp' hq'
      obtain ⟨-, -, hj1, -, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hp'.1
      obtain ⟨-, -, hl1, -, -⟩ := (mem_sites (by decide : 2 ≤ 3)).1 hq'.1
      simp only [Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have e3 : j = l := by omega
      rw [e1, e3]
  have h3 := Finset.card_filter_add_card_filter_not (s := A) (fun p : ℕ × ℕ => p.2 = 1)
  omega

/-- A factor 3 in the denominator shifts the column by one. -/
theorem nrcAt_three_mul {d : ℕ} (h : NRCat d) : NRCat (3*d) := by
  intro ε hε
  obtain ⟨η, hη, hev⟩ := h (ε/2) (by positivity)
  refine ⟨η, hη, ?_⟩
  have hlarge : ∀ᶠ N : ℕ in atTop,
      (N : ℚ) ≤ ε/2 * ((sites 2 3 N Set.univ).card : ℚ) := by
    obtain ⟨K, hK⟩ := exists_nat_gt (8/ε + 4)
    filter_upwards [eventually_ge_atTop K] with N hN
    have h1 := le_two_mul_card_sites N
    have h2 := half_le_height N
    have h2' : ((N:ℚ) - 3)/2 ≤ (height N : ℚ) - 1 := by
      have h2a : N ≤ 2 * height N + 1 := by omega
      have h2b : (N:ℚ) ≤ 2 * (height N : ℚ) + 1 := by exact_mod_cast h2a
      linarith
    have h1' : ((N:ℚ)+1) * (height N : ℚ) ≤
        2 * ((sites 2 3 N Set.univ).card : ℚ) + ((N:ℚ)+1) := by exact_mod_cast h1
    have hNK : (K:ℚ) ≤ N := by exact_mod_cast hN
    have hN0 : (0:ℚ) ≤ (N:ℚ) + 1 := by positivity
    have h8 : ε * (8/ε) = 8 := by field_simp
    have hε8 : 8 ≤ ε * ((N:ℚ) - 3) := by
      have h := mul_le_mul_of_nonneg_left (show 8/ε + 1 ≤ (N:ℚ) - 3 by linarith) hε.le
      rw [mul_add, h8, mul_one] at h
      linarith
    have f0 : ((N:ℚ)+1) * (((N:ℚ) - 3)/2) ≤ ((N:ℚ)+1) * ((height N : ℚ) - 1) :=
      mul_le_mul_of_nonneg_left h2' hN0
    have f1 : ((N:ℚ)+1) * (((N:ℚ) - 3)/2) ≤ 2 * ((sites 2 3 N Set.univ).card : ℚ) := by linarith
    have f2 := mul_le_mul_of_nonneg_left f1 hε.le
    have f3 := mul_le_mul_of_nonneg_left hε8 hN0
    linarith
  filter_upwards [hev, hlarge] with N h1 h2
  have h3 : ((sites 2 3 N {x : ℚ | min (Int.fract (((3*d : ℕ):ℚ)*x))
      (1 - Int.fract (((3*d : ℕ):ℚ)*x)) ≤ η}).card : ℚ) ≤
      (N:ℚ) + ((sites 2 3 N
        {x : ℚ | min (Int.fract ((d:ℚ)*x)) (1 - Int.fract ((d:ℚ)*x)) ≤ η}).card : ℚ) := by
    exact_mod_cast card_conc_three_mul_le d N η
  linarith

/-! ### The equivalence -/

theorem nrcAt_of_natTwistNoAtom (h : NatTwistNoAtom) : ∀ d, 1 ≤ d → NRCat d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases h3 : 3 ∣ d
    · obtain ⟨d', rfl⟩ := h3
      exact nrcAt_three_mul (ih d' (by omega) (by omega))
    · exact nrcAt_of_zoneWeight (h d h3)

/-- **No integer twist has an atom at `0` iff the powers of two have no rational concentration.** -/
@[blueprint (title := "Integer twists without an atom at zero are NoRationalConcentration")]
theorem natTwistNoAtom_iff_noRationalConcentration : NatTwistNoAtom ↔ NoRationalConcentration :=
  ⟨fun h => nrcAt_of_natTwistNoAtom h, fun h q hq => zoneWeight_of_nrcAt (h q (by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exact absurd (dvd_zero 3) hq
    · exact hpos))⟩

/-- **`HalfAtom` implies `NoRationalConcentration`**: the Half-Atom Conjecture for all unit twists
forces the pool's arithmetic input for the powers of two. -/
@[blueprint (title := "Half-Atom implies NoRationalConcentration for the powers of two")]
theorem noRationalConcentration_of_halfAtom (h : HalfAtom) : NoRationalConcentration :=
  natTwistNoAtom_iff_noRationalConcentration.mp (natTwistNoAtom_of_halfAtom h)

end NormalNumbers.ConjecturePoolDigits.TwistConcentration
