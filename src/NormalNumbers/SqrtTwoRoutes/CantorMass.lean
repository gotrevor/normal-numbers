/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorJackson

/-!
# The tent mass with a rate (off-resonance sieve, growing gap)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

The compactness mass (`CantorTentMass.tent_mass`) has no rate in the width.  Here the
mass comes from the same Jackson approximant as the per-divisor error: if
`P = Σ_{|k| ≤ D} c_k e(k ·)` is within `κ` of the tent `wT η` (`η = 1/E`), then

* `grid_mean`: on the grid `j/M`, `M = 4 E (D + 1)`, the average of `P` is exactly `c_0`
  (`CantorSmoothing.translate_average` kills every mode `0 < |k| ≤ D < M`);
* `grid_tent`: the `2 (D + 1) + 1` grid points with `frac ∈ [1 - 3η/4, 1 - η/4]` carry tent `≥ 1/2`,
  so the grid average of `wT η` is at least `η/4`, hence `Re c_0 ≥ η/4 - κ`;
* `mass_lower`: `Σ_F wT η (F/√2) ≥ #X (η/4 - 2κ) - (2D + 1) B` whenever every `d = 1` exponential
  sum `Σ_F e(k F/√2)`, `0 < |k| ≤ D`, is at most `B`.

No integral is computed.  **POSITIVE (kernel), elementary**; the exponential-sum bound is a
hypothesis (`CantorOffResonant.mean_norm_le` + `big_count` is the intended input).
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorMass

open Finset CantorSmoothing CantorTent CantorJackson

/-- The tent is at least `1/2` on the middle half of its support. -/
theorem wT_ge_half (η : ℝ) (hη : 0 < η) (x : ℝ) (h1 : 1 - 3 * η / 4 ≤ Int.fract x)
    (h2 : Int.fract x ≤ 1 - η / 4) : 1 / 2 ≤ wT η x := by
  unfold wT
  refine le_max_of_le_right ?_
  have : |2 * Int.fract x - (2 - η)| ≤ η / 2 := by
    rw [abs_le]; constructor <;> linarith
  have : |2 * Int.fract x - (2 - η)| / η ≤ 1 / 2 := by
    rw [div_le_iff₀ hη]; linarith
  linarith

/-- The grid average of the tent `wT (1/E)` at `M = 4 E n` is at least `1/(4E)`. -/
theorem grid_tent (E n : ℕ) (hE : 0 < E) (hn : 0 < n) :
    1 / (4 * E : ℝ) ≤ 1 / ((4 * E * n : ℕ) : ℝ) *
      ∑ j ∈ range (4 * E * n), wT (1 / E) ((j : ℝ) / (4 * E * n : ℕ)) := by
  set M := 4 * E * n with hM
  have hER : (0 : ℝ) < E := by exact_mod_cast hE
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMR : (0 : ℝ) < M := by rw [hM]; push_cast; positivity
  have hsub : Icc (M - 3 * n) (M - n) ⊆ range M := by
    intro j hj; rw [mem_Icc] at hj; rw [mem_range]
    have : n ≤ M := by rw [hM]; nlinarith
    omega
  have hpt : ∀ j ∈ Icc (M - 3 * n) (M - n), 1 / 2 ≤ wT (1 / E) ((j : ℝ) / M) := by
    intro j hj
    rw [mem_Icc] at hj
    have h3n : 3 * n ≤ M := by rw [hM]; nlinarith
    have hjM : j < M := by omega
    have hfr : Int.fract ((j : ℝ) / M) = (j : ℝ) / M := by
      rw [Int.fract_eq_self]
      exact ⟨by positivity, by rw [div_lt_one hMR]; exact_mod_cast hjM⟩
    have hjlo : ((M - 3 * n : ℕ) : ℝ) ≤ j := by exact_mod_cast hj.1
    have hjhi : (j : ℝ) ≤ ((M - n : ℕ) : ℝ) := by exact_mod_cast hj.2
    rw [Nat.cast_sub h3n] at hjlo
    rw [Nat.cast_sub (by omega)] at hjhi
    have hMe : (M : ℝ) = 4 * E * n := by rw [hM]; push_cast; ring
    apply wT_ge_half _ (by positivity) _ <;> rw [hfr]
    · rw [le_div_iff₀ hMR]
      have : (1 - 3 * (1 / (E : ℝ)) / 4) * M = M - 3 * n := by rw [hMe]; field_simp
      push_cast at hjlo
      linarith
    · rw [div_le_iff₀ hMR]
      have : (1 - 1 / (E : ℝ) / 4) * M = M - n := by rw [hMe]; field_simp
      linarith
  have hsum : (n : ℝ) ≤ ∑ j ∈ range M, wT (1 / E) ((j : ℝ) / M) := by
    calc (n : ℝ) ≤ ∑ _j ∈ Icc (M - 3 * n) (M - n), (1 / 2 : ℝ) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          have h3n : 3 * n ≤ M := by rw [hM]; nlinarith
          have : M - n + 1 - (M - 3 * n) = 2 * n + 1 := by omega
          rw [this]; push_cast; linarith
      _ ≤ ∑ j ∈ Icc (M - 3 * n) (M - n), wT (1 / E) ((j : ℝ) / M) := sum_le_sum hpt
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wT_nonneg _ _
  have hMe : (M : ℝ) = 4 * E * n := by rw [hM]; push_cast; ring
  calc 1 / (4 * E : ℝ) = 1 / (M : ℝ) * n := by rw [hMe]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The grid average of a trigonometric polynomial of degree `< M` is its constant term. -/
theorem grid_mean (D M : ℕ) (hDM : D < M) (c : ℤ → ℂ) :
    (1 / (M : ℂ)) * ∑ j ∈ range M, ∑ k ∈ Icc (-(D : ℤ)) D, c k * eC (k * ((j : ℝ) / M)) =
      c 0 := by
  have hM : 0 < M := by omega
  rw [sum_comm, mul_sum]
  have hterm : ∀ k ∈ Icc (-(D : ℤ)) D, (1 / (M : ℂ)) * ∑ j ∈ range M, c k * eC (k * ((j : ℝ) / M)) =
      if k = 0 then c 0 else 0 := by
    intro k hk
    rw [← mul_sum, mul_left_comm]
    have ht := translate_average k M hM 0
    simp only [zero_add, mul_zero] at ht
    rw [ht]
    have hiff : (M : ℤ) ∣ k ↔ k = 0 := by
      constructor
      · intro hd
        rw [mem_Icc] at hk
        exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      · rintro rfl; exact dvd_zero _
    by_cases hk0 : k = 0
    · subst hk0; simp [eC]
    · rw [if_neg (fun h => hk0 (hiff.1 h)), if_neg hk0, mul_zero]
  rw [sum_congr rfl hterm, sum_ite_eq']
  simp

/-- **The tent mass with a rate.** -/
theorem mass_lower {ι : Type*} (X : Finset ι) (F : ι → ℕ) (E : ℕ) (hE : 0 < E) (D : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hdec : ∀ k ∈ Icc (-(D : ℤ)) D, k ≠ 0 → ‖∑ i ∈ X, eC (k * ((F i : ℝ) / √2))‖ ≤ B) :
    X.card * (1 / (4 * E) - 2 * (1 / (1 / (E : ℝ) / 2 * Real.sqrt (D + 1)))) - (2 * D + 1) * B ≤
      ∑ i ∈ X, wT (1 / E) ((F i : ℝ) / √2) := by
  set η : ℝ := 1 / E with hη
  have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; exact hER
  set κ := 1 / (η / 2 * Real.sqrt (D + 1)) with hκ
  obtain ⟨c, hc, hmass⟩ := jackson_tent (η / 2) (by positivity) D
  set P : ℝ → ℂ := fun x => ∑ k ∈ Icc (-(D : ℤ)) D, c k * eC (k * x) with hPdef
  have hre : ∀ x, wT η x - κ ≤ (P x).re := by
    intro x
    have h := hc x
    rw [← wT_eq_tentC η hη0 hη1] at h
    have h2 := Complex.abs_re_le_norm (((wT η x : ℝ) : ℂ) - P x)
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have := (abs_le.1 (h2.trans h)).2
    linarith
  -- the constant term
  set M := 4 * E * (D + 1) with hM
  have hDM : D < M := by rw [hM]; nlinarith
  have hc0 : (c 0).re ≥ η / 4 - κ := by
    have hg := grid_mean D M hDM c
    have hgt := grid_tent E (D + 1) hE (by omega)
    rw [← hM] at hgt
    have hMR : (0 : ℝ) < M := by rw [hM]; push_cast; positivity
    have e1 : (c 0).re = 1 / (M : ℝ) * ∑ j ∈ range M, (P ((j : ℝ) / M)).re := by
      rw [← hg]
      rw [show (1 / (M : ℂ)) = ((1 / (M : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
        Complex.re_sum]
    rw [e1, ge_iff_le]
    have hlow : ∑ j ∈ range M, (wT η ((j : ℝ) / M) - κ) ≤ ∑ j ∈ range M, (P ((j : ℝ) / M)).re :=
      sum_le_sum fun j _ => hre _
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hlow
    have hη4 : η / 4 = 1 / (4 * E : ℝ) := by rw [hη]; field_simp
    have := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / M)
    rw [mul_sub, show 1 / (M : ℝ) * (M * κ) = κ by field_simp] at this
    linarith
  -- the family sum
  have hsplit : ∑ i ∈ X, P ((F i : ℝ) / √2) = (X.card : ℂ) * c 0 +
      ∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, c k * ∑ i ∈ X, eC (k * ((F i : ℝ) / √2)) := by
    simp only [hPdef]
    rw [sum_comm]
    simp_rw [← mul_sum]
    rw [← add_sum_erase _ _ (by simp : (0 : ℤ) ∈ Icc (-(D : ℤ)) D)]
    congr 1
    simp [eC, mul_comm]
  have herr : ‖∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, c k * ∑ i ∈ X, eC (k * ((F i : ℝ) / √2))‖ ≤
      (2 * D + 1) * B := by
    calc _ ≤ ∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, ‖c k‖ * B := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hdec k (mem_erase.1 hk).2 (mem_erase.1 hk).1)
            (norm_nonneg _)
      _ = (∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, ‖c k‖) * B := by rw [sum_mul]
      _ ≤ (2 * D + 1) * B := mul_le_mul_of_nonneg_right hmass hB
  have hreS : (X.card : ℝ) * (c 0).re - (2 * D + 1) * B ≤ (∑ i ∈ X, P ((F i : ℝ) / √2)).re := by
    rw [hsplit, Complex.add_re, show (X.card : ℂ) = ((X.card : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have := Complex.abs_re_le_norm
      (∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, c k * ∑ i ∈ X, eC (k * ((F i : ℝ) / √2)))
    have := neg_abs_le
      ((∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, c k * ∑ i ∈ X, eC (k * ((F i : ℝ) / √2))).re)
    linarith
  have hw : (∑ i ∈ X, P ((F i : ℝ) / √2)).re - X.card * κ ≤
      ∑ i ∈ X, wT η ((F i : ℝ) / √2) := by
    rw [Complex.re_sum]
    have : ∑ i ∈ X, (P ((F i : ℝ) / √2)).re ≤ ∑ i ∈ X, (wT η ((F i : ℝ) / √2) + κ) :=
      sum_le_sum fun i _ => by linarith [hre ((F i : ℝ) / √2), hc ((F i : ℝ) / √2),
        (show (P ((F i : ℝ) / √2)).re ≤ wT η ((F i : ℝ) / √2) + κ from by
          have h := hc ((F i : ℝ) / √2)
          rw [← wT_eq_tentC η hη0 hη1] at h
          have h2 := Complex.abs_re_le_norm (((wT η ((F i : ℝ) / √2) : ℝ) : ℂ) - P ((F i : ℝ) / √2))
          rw [Complex.sub_re, Complex.ofReal_re] at h2
          have := (abs_le.1 (h2.trans h)).1
          linarith)]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at this
    linarith
  have hN : (0 : ℝ) ≤ X.card := by positivity
  have hη4 : η / 4 = 1 / (4 * E : ℝ) := by rw [hη]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hc0 hN]

/-- **The mass at a concrete budget:** if `√(D+1) ≥ 32 E²` and every `d = 1` exponential sum with
`0 < |k| ≤ D` is at most `#X/(16 E (2D + 1))`, the tent `wT (1/E)` has mass at least `#X/(16 E)`. -/
theorem mass_budget {ι : Type*} (X : Finset ι) (F : ι → ℕ) (E : ℕ) (hE : 0 < E) (D : ℕ)
    (hD : 32 * (E : ℝ) ^ 2 ≤ Real.sqrt (D + 1))
    (hdec : ∀ k ∈ Icc (-(D : ℤ)) D, k ≠ 0 →
      ‖∑ i ∈ X, eC (k * ((F i : ℝ) / √2))‖ ≤ X.card / (16 * E * (2 * D + 1))) :
    X.card / (16 * E : ℝ) ≤ ∑ i ∈ X, wT (1 / E) ((F i : ℝ) / √2) := by
  have hER : (1 : ℝ) ≤ E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by linarith
  have hD0 : (0 : ℝ) < 2 * D + 1 := by positivity
  have hN : (0 : ℝ) ≤ X.card := by positivity
  have h := mass_lower X F E hE D _ (by positivity) hdec
  have hs : (0 : ℝ) < Real.sqrt (D + 1) := lt_of_lt_of_le (by positivity) hD
  have hκ : 2 * (1 / (1 / (E : ℝ) / 2 * Real.sqrt (D + 1))) ≤ 1 / (8 * E) := by
    have e : 2 * (1 / (1 / (E : ℝ) / 2 * Real.sqrt (D + 1))) = 4 * E / Real.sqrt (D + 1) := by
      field_simp; norm_num
    rw [e, div_le_div_iff₀ hs (by positivity)]
    nlinarith
  have e2 : (2 * (D : ℝ) + 1) * (X.card / (16 * E * (2 * D + 1))) = X.card / (16 * E) := by
    field_simp
  rw [e2] at h
  have : (X.card : ℝ) * (1 / (8 * E)) ≤
      X.card * (1 / (4 * E) - 2 * (1 / (1 / (E : ℝ) / 2 * Real.sqrt (D + 1)))) := by
    refine mul_le_mul_of_nonneg_left ?_ hN
    have : 1 / (4 * E : ℝ) = 2 * (1 / (8 * E)) := by field_simp; ring
    linarith
  have e3 : (X.card : ℝ) * (1 / (8 * E)) - X.card / (16 * E) = X.card / (16 * E) := by
    field_simp; ring
  linarith

end NormalNumbers.SqrtTwoRoutes.CantorMass
