/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorSmoothing
import NormalNumbers.SqrtTwoRoutes.SieveBridge
import NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation
import NormalNumbers.SqrtTwoRoutes.AllPhasePell

/-!
# The tent and the count identity (off-resonance sieve)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

For a point `F` of the base-four Cantor set put `y F = ⌊F/√2⌋ + 1`, so `y √2` lies just above `F`
exactly when `frac (F/√2)` is close to `1`.  With `z = F/(d √2)`:

* `d ∣ ⌊d z⌋ + 1 ↔ 1 - 1/d ≤ frac z` (`dvd_floor_succ_iff`), for EVERY weight `w`, so the
  divisor-restricted weight `[d ∣ y] w(F/√2)` is the single function `w_d (F/(d √2))`, where
  `w_d z = [1 - 1/d ≤ frac z] w (d z)` (`count_eq`);
* the `d` translates `z + j/d` meet that window exactly once (`unique_shift`), so for a
  `1`-periodic `w`, `τ_d w_d = w(d ·)/d` (`tavg_wd`), and `A_1/d = Σ τ_d w_d (F/(d√2))`
  (`mean_eq`).

Hence `A_d - A_1/d = Σ (w_d - τ_d w_d)(F/(d√2))`, which `CantorSmoothing.offres_bridge` reduces to
non-resonant exponential sums (`tent_offres`).  The tent `wT η` is supported where
`frac (F/√2) ∈ (1 - η, 1)`; at `η = 2^-(m+3)` a positive tent weight certifies
`AllPhasePell.Good m (F, y F)` (`good_of_tent_pos`).  `A_image` pushes the family forward to the
`SieveBridge.A` interface, and `all_dvd_iff_prod` turns a set `T` of primes into the modulus `∏ T`.

**POSITIVE (kernel), elementary.**  Floors, a residue count and periodicity.  No analytic input.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorTent

open Finset CantorSmoothing

/-! ## The window identity -/

/-- `d ∣ ⌊d z⌋ + 1` iff `frac z` lies in the top window `[1 - 1/d, 1)`. -/
theorem dvd_floor_succ_iff (d : ℕ) (hd : 0 < d) (z : ℝ) :
    (d : ℤ) ∣ ⌊(d : ℝ) * z⌋ + 1 ↔ 1 - 1 / (d : ℝ) ≤ Int.fract z := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hz : (d : ℝ) * z = (d : ℝ) * Int.fract z + ((d * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  have hfl : ⌊(d : ℝ) * z⌋ = ⌊(d : ℝ) * Int.fract z⌋ + d * ⌊z⌋ := by
    rw [hz, Int.floor_add_intCast]
  set k := ⌊(d : ℝ) * Int.fract z⌋ with hk
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (mul_nonneg hdR.le (Int.fract_nonneg z))
  have hkd : k < d := by
    rw [hk, Int.floor_lt]
    push_cast
    nlinarith [Int.fract_lt_one z]
  rw [hfl, show k + d * ⌊z⌋ + 1 = (k + 1) + d * ⌊z⌋ by ring,
    (Int.dvd_add_left (dvd_mul_right _ _))]
  constructor
  · intro h
    have h1 := Int.le_of_dvd (by omega) h
    have hk' : (d : ℤ) - 1 ≤ k := by omega
    rw [hk, Int.le_floor] at hk'
    push_cast at hk'
    have e : 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d := by field_simp
    rw [e, div_le_iff₀ hdR]
    linarith
  · intro h
    have hk' : (d : ℤ) - 1 ≤ k := by
      rw [hk, Int.le_floor]
      push_cast
      have := mul_le_mul_of_nonneg_left h hdR.le
      rw [mul_sub, mul_one, mul_one_div_cancel hdR.ne'] at this
      linarith
    have : k + 1 = d := by omega
    rw [this]

/-- The divisor-restricted weight `w_d z = [1 - 1/d ≤ frac z] w (d z)`. -/
noncomputable def wd (d : ℕ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 1 - 1 / (d : ℝ) ≤ Int.fract z then w (d * z) else 0

theorem dvd_weight (d : ℕ) (hd : 0 < d) (w : ℝ → ℝ) (z : ℝ) :
    (if (d : ℤ) ∣ ⌊(d : ℝ) * z⌋ + 1 then w (d * z) else 0) = wd d w z := by
  unfold wd
  simp only [dvd_floor_succ_iff d hd z]

/-- Exactly one of `a, a + 1, …, a + d - 1` is divisible by `d`. -/
theorem unique_shift (d : ℕ) (hd : 0 < d) (a : ℤ) :
    ((range d).filter (fun j : ℕ => (d : ℤ) ∣ a + j)).card = 1 := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  set r := (-a) % (d : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hdZ.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hdZ
  rw [card_eq_one]
  refine ⟨r.toNat, ?_⟩
  ext j
  simp only [mem_filter, mem_range, mem_singleton]
  have key : ∀ j : ℕ, j < d → ((d : ℤ) ∣ a + j ↔ (j : ℤ) = r) := by
    intro j hj
    have hjm : (j : ℤ) % d = j := Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj)
    constructor
    · intro h
      have : (j : ℤ) ≡ -a [ZMOD d] := by
        rw [Int.modEq_iff_dvd]
        have : -a - (j : ℤ) = -(a + j) := by ring
        rw [this]; exact dvd_neg.2 h
      rw [Int.ModEq, hjm] at this
      exact this
    · intro h
      have : (j : ℤ) ≡ -a [ZMOD d] := by
        rw [Int.ModEq, hjm, h]
      rw [Int.modEq_iff_dvd] at this
      have e : a + (j : ℤ) = -(-a - j) := by ring
      rw [e]; exact dvd_neg.2 this
  constructor
  · rintro ⟨hj, h⟩
    have := (key j hj).1 h
    omega
  · intro h
    have hj : (j : ℤ) = r := by rw [h, Int.toNat_of_nonneg hr0]
    have hjd : j < d := by omega
    exact ⟨hjd, (key j hjd).2 hj⟩

/-- **The translates of `w_d` tile:** `τ_d w_d = w(d ·)/d` for `1`-periodic `w`. -/
theorem tavg_wd (d : ℕ) (hd : 0 < d) (w : ℝ → ℝ) (hw : Function.Periodic w 1) (z : ℝ) :
    tavg d (wd d w) z = w (d * z) / d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold tavg
  have hterm : ∀ j ∈ range d, wd d w (z + j / d) =
      if (d : ℤ) ∣ (⌊(d : ℝ) * z⌋ + 1) + j then w (d * z) else 0 := by
    intro j _
    rw [← dvd_weight d hd]
    have e : (d : ℝ) * (z + j / d) = d * z + (j : ℕ) := by field_simp
    rw [e, Int.floor_add_natCast, (hw.nat_mul j) (d * z) |>.symm.trans (by rw [mul_one])]
    · congr 1
      simp only [eq_iff_iff]
      constructor <;> intro h <;> [skip; skip] <;> (convert h using 1; ring)
  rw [sum_congr rfl hterm, sum_ite, sum_const_zero, add_zero, sum_const, unique_shift d hd]
  simp only [one_smul]
  field_simp

/-! ## The Cantor-family sums -/

/-- `y F = ⌊F/√2⌋ + 1`, the least `y` with `y √2 > F`. -/
noncomputable def yOf (F : ℕ) : ℕ := ⌊(F : ℝ) / √2⌋₊ + 1

theorem yOf_dvd_iff (d : ℕ) (hd : 0 < d) (F : ℕ) :
    d ∣ yOf F ↔ 1 - 1 / (d : ℝ) ≤ Int.fract ((F : ℝ) / (d * √2)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (0 : ℝ) ≤ (F : ℝ) / √2 := by positivity
  rw [← dvd_floor_succ_iff d hd, ← Int.natCast_dvd_natCast, yOf]
  have e : (d : ℝ) * ((F : ℝ) / (d * √2)) = (F : ℝ) / √2 := by field_simp
  rw [e]
  push_cast
  rw [Int.natCast_floor_eq_floor h0]

/-- **The count identity.** -/
theorem count_eq {ι : Type*} (X : Finset ι) (F : ι → ℕ) (d : ℕ) (hd : 0 < d) (w : ℝ → ℝ) :
    ∑ i ∈ X, (if d ∣ yOf (F i) then w ((F i : ℝ) / √2) else 0) =
      ∑ i ∈ X, wd d w ((F i : ℝ) / (d * √2)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine sum_congr rfl fun i _ => ?_
  unfold wd
  have e : (d : ℝ) * ((F i : ℝ) / (d * √2)) = (F i : ℝ) / √2 := by field_simp
  rw [e]
  exact if_congr (yOf_dvd_iff d hd _) rfl rfl

/-- **The mean identity:** `A_1/d = Σ τ_d w_d`. -/
theorem mean_eq {ι : Type*} (X : Finset ι) (F : ι → ℕ) (d : ℕ) (hd : 0 < d) (w : ℝ → ℝ)
    (hw : Function.Periodic w 1) :
    (∑ i ∈ X, w ((F i : ℝ) / √2)) / d = ∑ i ∈ X, tavg d (wd d w) ((F i : ℝ) / (d * √2)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [tavg_wd d hd w hw]
  congr 2
  field_simp

/-- **`A_d - A_1/d` through the bridge:** only non-resonant exponential sums remain. -/
theorem tent_offres {ι : Type*} (X : Finset ι) (F : ι → ℕ) (d : ℕ) (hd : 0 < d) (w : ℝ → ℝ)
    (hw : Function.Periodic w 1) (Qs : Finset ℤ) (c : ℤ → ℂ) (κ : ℝ)
    (hP : ∀ x, ‖(wd d w x : ℂ) - ∑ q ∈ Qs, c q * eC (q * x)‖ ≤ κ) :
    |∑ i ∈ X, (if d ∣ yOf (F i) then w ((F i : ℝ) / √2) else 0) -
        (∑ i ∈ X, w ((F i : ℝ) / √2)) / d| ≤
      2 * X.card * κ + ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q),
        ‖c q‖ * ‖∑ i ∈ X, eC (q * ((F i : ℝ) / (d * √2)))‖ := by
  rw [count_eq X F d hd w, mean_eq X F d hd w hw]
  exact offres_bridge X (fun i => (F i : ℝ) / (d * √2)) (wd d w) d hd Qs c κ hP

/-! ## The tent and the `Good` certificate -/

/-- The tent of width `η` on the circle, peak `1` at `1 - η/2`, support `frac ∈ (1 - η, 1)`. -/
noncomputable def wT (η : ℝ) (x : ℝ) : ℝ := max 0 (1 - |2 * Int.fract x - (2 - η)| / η)

theorem wT_periodic (η : ℝ) : Function.Periodic (wT η) 1 := by
  intro x; unfold wT; rw [Int.fract_add_one]

theorem wT_nonneg (η x : ℝ) : 0 ≤ wT η x := le_max_left _ _

theorem wT_le_one (η : ℝ) (hη : 0 < η) (x : ℝ) : wT η x ≤ 1 := by
  unfold wT
  refine max_le zero_le_one ?_
  have : 0 ≤ |2 * Int.fract x - (2 - η)| / η := by positivity
  linarith

theorem fract_of_wT_pos (η : ℝ) (hη : 0 < η) (x : ℝ) (h : 0 < wT η x) :
    1 - η < Int.fract x := by
  unfold wT at h
  have ha : 0 < 1 - |2 * Int.fract x - (2 - η)| / η := by
    by_contra hc
    rw [max_eq_left (not_lt.1 hc)] at h
    exact lt_irrefl _ h
  have hlt : |2 * Int.fract x - (2 - η)| < η := by
    rw [sub_pos, div_lt_one hη] at ha; exact ha
  have := neg_abs_le (2 * Int.fract x - (2 - η))
  linarith

/-- **A positive tent weight at `η = 2^-(m+3)` is a `Good m` certificate.** -/
theorem good_of_tent_pos (m : ℕ) (S : Finset ℕ)
    (h : 0 < wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2)) :
    AllPhasePell.Good m (∑ i ∈ S, (4 : ℕ) ^ i, yOf (∑ i ∈ S, (4 : ℕ) ^ i)) := by
  set F := ∑ i ∈ S, (4 : ℕ) ^ i with hF
  set η : ℝ := (1 / 2) ^ (m + 3) with hη
  have hη0 : 0 < η := by positivity
  have hs : (0 : ℝ) < √2 := by positivity
  have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set x : ℝ := (F : ℝ) / √2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hfr := fract_of_wT_pos η hη0 x h
  have hy : (yOf F : ℝ) = x + (1 - Int.fract x) := by
    rw [yOf, Nat.cast_add, Nat.cast_one, natCast_floor_eq_intCast_floor hx0, Int.fract]
    ring
  have hxs : x * √2 = F := by rw [hx]; field_simp
  have hgap : (yOf F : ℝ) * √2 - F = √2 * (1 - Int.fract x) := by
    rw [hy, ← hxs]; ring
  have hpos : 0 < 1 - Int.fract x := by linarith [Int.fract_lt_one x]
  refine ⟨Nat.succ_pos _, CantorSubsetRotation.sum_four_no_pair S, ?_, ?_⟩
  · have : 0 < (yOf F : ℝ) * √2 - F := by rw [hgap]; positivity
    linarith
  · simp only
    rw [hgap]
    have h2m : (2 : ℝ) ^ m * η = 1 / 8 := by
      rw [hη, pow_add, ← mul_assoc, ← mul_pow]; norm_num
    have hlt : 1 - Int.fract x < η := by linarith
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    calc (2 : ℝ) ^ m * (√2 * (1 - Int.fract x)) < 2 ^ m * (√2 * η) := by
          gcongr
      _ = √2 * (2 ^ m * η) := by ring
      _ = √2 / 8 := by rw [h2m]; ring
      _ < 1 / 4 := by linarith

/-! ## Interface to `SieveBridge` -/

/-- **Pushforward:** the sieve weight of `y`-values is the family sum over `F`. -/
theorem A_image {ι : Type*} (X : Finset ι) (g : ι → ℕ) (v : ι → ℝ) (T : Finset ℕ) :
    SieveBridge.A (X.image g) (fun x => ∑ i ∈ X.filter (fun i => g i = x), v i) T =
      ∑ i ∈ X, if ∀ p ∈ T, p ∣ g i then v i else 0 := by
  classical
  unfold SieveBridge.A
  rw [← sum_fiberwise_of_maps_to (g := g) (t := X.image g) (fun i hi => mem_image_of_mem g hi)]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.1 hi).2, if_pos hx]
  · refine (sum_eq_zero fun i hi => ?_).symm
    rw [(mem_filter.1 hi).2, if_neg hx]

/-- A set of primes divides jointly iff its product does. -/
theorem all_dvd_iff_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (y : ℕ) :
    (∀ p ∈ T, p ∣ y) ↔ ∏ p ∈ T, p ∣ y :=
  ⟨fun h => Finset.prod_primes_dvd y (fun p hp => (hT p hp).prime) h,
    fun h _ hp => (dvd_prod_of_mem _ hp).trans h⟩

/-- **A sieve survivor with positive weight.** -/
theorem exists_survivor {ι : Type*} (X : Finset ι) (g : ι → ℕ) (v : ι → ℝ) (P : Finset ℕ)
    (h : 0 < ∑ x ∈ X.image g, if ∀ p ∈ P, ¬ p ∣ x then
      ∑ i ∈ X.filter (fun i => g i = x), v i else 0) :
    ∃ i ∈ X, 0 < v i ∧ ∀ p ∈ P, ¬ p ∣ g i := by
  classical
  by_contra hne
  push Not at hne
  have hle : (∑ x ∈ X.image g, if ∀ p ∈ P, ¬ p ∣ x then
      ∑ i ∈ X.filter (fun i => g i = x), v i else 0) ≤ 0 := by
    refine sum_nonpos fun x _ => ?_
    split_ifs with hP
    · refine sum_nonpos fun i hi => ?_
      by_contra hv
      obtain ⟨p, hp, hpd⟩ := hne i (mem_filter.1 hi).1 (lt_of_not_ge hv)
      exact hP p hp ((mem_filter.1 hi).2 ▸ hpd)
    · exact le_refl 0
  linarith

end NormalNumbers.SqrtTwoRoutes.CantorTent
