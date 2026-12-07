/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorTent
import NormalNumbers.G4EntropyJackson

/-!
# The Jackson step for the restricted tent (off-resonance sieve)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

* `wd_wT`: for `0 < η ≤ 1` the divisor-restricted tent is again
  a tent, `w_d (wT η) = wT (η/d)`, because on the last cell `frac (d z) = d frac z - (d - 1)` is
  affine.
* `wT_eq_tentC`: `wT η x = tentC (η/2) x`, the circle tent `max 0 (1 - ‖y + ρ‖/ρ)`, which is
  `1/ρ`-Lipschitz for the circle distance by the triangle inequality (`tentC_lip`).
* `jackson_tent`: `G4Entropy.jackson_of_dAvLipschitz` on `Torus 1` gives coefficients `c` on
  `[-D, D]` with uniform error `1/(ρ √(D+1))` and nonzero-mode mass at most `2D + 1`.
* `per_divisor`: with `CantorTent.tent_offres`, `|A_d - A_1/d| ≤ 2 #X κ + (2D+1) B` whenever every
  non-resonant exponential sum `Σ_F e(k F/(d √2))`, `|k| ≤ D`, is at most `B`;
  `per_divisor_budget` fixes `D = 4^(600 ℓ² + m + 6)` and reads off the normalized error
  `2^-(400 ℓ²)` for `d ≤ 2^(200 ℓ²)`, the interface of `SieveBudget.budget_pos`.

**POSITIVE (kernel).**  The exponential-sum bound is a hypothesis here;
`CantorOffResonant.mean_uniform` is the intended input.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorJackson

open Finset CantorSmoothing CantorTent NormalNumbers.G4 NormalNumbers.G4Entropy

/-! ## The restricted tent is a tent -/

theorem fract_last_cell (d : ℕ) (hd : 0 < d) (z : ℝ) (h : 1 - 1 / (d : ℝ) ≤ Int.fract z) :
    Int.fract ((d : ℝ) * z) = d * Int.fract z - (d - 1) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, d * ⌊z⌋ + (d - 1), ?_⟩
  · have := mul_le_mul_of_nonneg_left h hdR.le
    rw [mul_sub, mul_one, mul_one_div_cancel hdR.ne'] at this
    linarith
  · nlinarith [Int.fract_lt_one z]
  · rw [Int.fract]; push_cast; ring

/-- **The identity:** `w_d (wT η) = wT (η/d)`. -/
theorem wd_wT (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (d : ℕ) (hd : 0 < d) (z : ℝ) :
    wd d (wT η) z = wT (η / d) z := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hηd : 0 < η / d := by positivity
  unfold wd wT
  split_ifs with h
  · rw [fract_last_cell d hd z h]
    congr 2
    have e : 2 * ((d : ℝ) * Int.fract z - (d - 1)) - (2 - η) =
        d * (2 * Int.fract z - (2 - η / d)) := by field_simp; ring
    rw [e, abs_mul, abs_of_pos hdR]
    field_simp
  · push Not at h
    symm
    refine max_eq_left ?_
    rw [sub_nonpos, le_div_iff₀ hηd, one_mul]
    have h2 : 2 / (d : ℝ) < 2 - 2 * Int.fract z := by
      have : 2 * Int.fract z < 2 * (1 - 1 / d) := by linarith
      linarith [show 2 * (1 - 1 / (d : ℝ)) = 2 - 2 / d by ring]
    have h3 : 2 * η / d ≤ 2 / d := div_le_div_of_nonneg_right (by linarith) hdR.le
    have h4 : 2 * η / d = 2 * (η / d) := by ring
    rw [abs_of_neg (by linarith)]
    linarith

/-! ## The circle tent -/

/-- The tent of half-width `ρ` on the circle, centred at `-ρ`. -/
noncomputable def tentC (ρ : ℝ) (y : UnitAddCircle) : ℝ :=
  max 0 (1 - ‖y + ((ρ : ℝ) : UnitAddCircle)‖ / ρ)

theorem wT_eq_tentC (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (x : ℝ) :
    wT η x = tentC (η / 2) (x : UnitAddCircle) := by
  unfold wT tentC
  rw [← AddCircle.coe_add, AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  set s := x + η / 2 with hs
  set n := ⌊x⌋ with hn
  have hη2 : 0 < η / 2 := by positivity
  have hfr : Int.fract x = x - n := rfl
  have e : |2 * Int.fract x - (2 - η)| / η = |s - ((n + 1 : ℤ) : ℝ)| / (η / 2) := by
    rw [hfr, hs]; push_cast
    rw [show 2 * (x - n) - (2 - η) = 2 * (x + η / 2 - (n + 1)) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    field_simp
  rw [e]
  by_cases hc : |s - round s| < η / 2
  · have hk : round s = n + 1 := by
      have h1 := abs_lt.1 hc
      have hxn : (n : ℝ) ≤ x := Int.floor_le x
      have hxn' : x < n + 1 := Int.lt_floor_add_one x
      have a1 : (n : ℝ) < round s := by linarith
      have a2 : ((round s : ℤ) : ℝ) < n + 2 := by linarith
      have b1 : n < round s := by exact_mod_cast a1
      have b2 : round s < n + 2 := by exact_mod_cast a2
      omega
    rw [hk]
  · push Not at hc
    have h1 : |s - round s| ≤ |s - ((n + 1 : ℤ) : ℝ)| := round_le s (n + 1)
    rw [max_eq_left, max_eq_left]
    · rw [sub_nonpos, le_div_iff₀ hη2, one_mul]; exact hc
    · rw [sub_nonpos, le_div_iff₀ hη2, one_mul]; exact hc.trans h1

theorem tentC_nonneg (ρ : ℝ) (y : UnitAddCircle) : 0 ≤ tentC ρ y := le_max_left _ _

theorem tentC_le_one (ρ : ℝ) (hρ : 0 < ρ) (y : UnitAddCircle) : tentC ρ y ≤ 1 := by
  unfold tentC
  refine max_le zero_le_one ?_
  have : 0 ≤ ‖y + ((ρ : ℝ) : UnitAddCircle)‖ / ρ := by positivity
  linarith

theorem tentC_lip (ρ : ℝ) (hρ : 0 < ρ) (y y' : UnitAddCircle) :
    |tentC ρ y - tentC ρ y'| ≤ dist y y' / ρ := by
  unfold tentC
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  rw [show 1 - ‖y + ((ρ : ℝ) : UnitAddCircle)‖ / ρ - (1 - ‖y' + ((ρ : ℝ) : UnitAddCircle)‖ / ρ) =
    -((‖y + ((ρ : ℝ) : UnitAddCircle)‖ - ‖y' + ((ρ : ℝ) : UnitAddCircle)‖) / ρ) by ring,
    abs_neg, abs_div, abs_of_pos hρ, dist_eq_norm]
  rw [div_le_div_iff_of_pos_right hρ]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  congr 1; abel

theorem tentC_continuous (ρ : ℝ) : Continuous (tentC ρ) := by
  unfold tentC
  fun_prop

/-! ## Jackson on `Torus 1` -/

theorem sum_box_one {M : Type*} [AddCommMonoid M] (D : ℕ) (g : (Fin 1 → ℤ) → M) :
    ∑ q ∈ fourierBox 1 D, g q = ∑ k ∈ Icc (-(D : ℤ)) D, g (fun _ => k) := by
  refine sum_nbij' (fun q => q 0) (fun k => fun _ => k) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have := (mem_fourierBox.1 (mem_coe.1 hq)) 0
    simpa [mem_Icc] using abs_le.1 this
  · intro k hk
    refine mem_coe.2 (mem_fourierBox.2 fun ν => abs_le.2 ?_)
    simpa [mem_Icc] using hk
  · intro q _; funext ν; rw [Subsingleton.elim ν 0]
  · intro k _; rfl
  · intro q _; congr; funext ν; rw [Subsingleton.elim ν 0]

theorem torusChar_one (k : ℤ) (x : ℝ) :
    torusChar (fun _ : Fin 1 => k) (fun _ => (x : UnitAddCircle)) = eC (k * x) := by
  unfold torusChar eC
  rw [Fin.prod_univ_one, fourier_coe_apply]
  push_cast; ring_nf

/-- **Jackson for the circle tent.** -/
theorem jackson_tent (ρ : ℝ) (hρ : 0 < ρ) (D : ℕ) :
    ∃ c : ℤ → ℂ, (∀ x : ℝ, ‖((tentC ρ (x : UnitAddCircle) : ℝ) : ℂ) -
        ∑ k ∈ Icc (-(D : ℤ)) D, c k * eC (k * x)‖ ≤ 1 / (ρ * Real.sqrt (D + 1))) ∧
      ∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, ‖c k‖ ≤ 2 * D + 1 := by
  set f : Torus 1 → ℝ := fun y => tentC ρ (y 0) with hf
  have hcont : Continuous f := (tentC_continuous ρ).comp (continuous_apply 0)
  have hlip : ∀ y y' : Torus 1, |f y - f y'| ≤ dAv y y' / ρ := by
    intro y y'
    have : dAv y y' = dist (y 0) (y' 0) := by
      unfold dAv; simp
    rw [this]; exact tentC_lip ρ hρ _ _
  obtain ⟨c0, hc0, hmass⟩ := jackson_of_dAvLipschitz (D := D) hcont
    (fun y => tentC_nonneg ρ _) (fun y => tentC_le_one ρ hρ _) hρ hlip
  refine ⟨fun k => c0 (fun _ => k), fun x => ?_, ?_⟩
  · have h := hc0 (fun _ => (x : UnitAddCircle))
    rw [sum_box_one] at h
    simp_rw [torusChar_one] at h
    rw [norm_sub_rev]
    exact h
  · have h0 : (0 : Fin 1 → ℤ) ∈ fourierBox 1 D :=
      mem_fourierBox.2 fun ν => by simp
    have h0' : (0 : ℤ) ∈ Icc (-(D : ℤ)) D := by simp
    rw [sum_erase_eq_sub h0, sum_box_one] at hmass
    rw [sum_erase_eq_sub h0']
    simp only
    have e : (c0 fun _ : Fin 1 => (0 : ℤ)) = c0 0 := rfl
    rw [e]
    push_cast at hmass
    linarith

/-! ## The per-divisor error -/

/-- **Per-divisor error from non-resonant exponential sums.** -/
theorem per_divisor {ι : Type*} (X : Finset ι) (F : ι → ℕ) (d : ℕ) (hd : 0 < d) (η : ℝ)
    (hη : 0 < η) (hη1 : η ≤ 1) (D : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdec : ∀ k ∈ Icc (-(D : ℤ)) D, ¬ (d : ℤ) ∣ k →
      ‖∑ i ∈ X, eC (k * ((F i : ℝ) / (d * √2)))‖ ≤ B) :
    |∑ i ∈ X, (if d ∣ yOf (F i) then wT η ((F i : ℝ) / √2) else 0) -
        (∑ i ∈ X, wT η ((F i : ℝ) / √2)) / d| ≤
      2 * X.card * (1 / (η / (2 * d) * Real.sqrt (D + 1))) + (2 * D + 1) * B := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ : 0 < η / (2 * d) := by positivity
  obtain ⟨c, hc, hmass⟩ := jackson_tent (η / (2 * d)) hρ D
  have hP : ∀ x, ‖(wd d (wT η) x : ℂ) - ∑ k ∈ Icc (-(D : ℤ)) D, c k * eC (k * x)‖ ≤
      1 / (η / (2 * d) * Real.sqrt (D + 1)) := by
    intro x
    have hηd1 : η / d ≤ 1 := (div_le_one hdR).2 (hη1.trans hd1)
    rw [wd_wT η hη hη1 d hd, wT_eq_tentC (η / d) (by positivity) hηd1,
      show η / d / 2 = η / (2 * d) by ring]
    exact hc x
  refine (tent_offres X F d hd (wT η) (wT_periodic η) _ c _ hP).trans ?_
  gcongr
  calc ∑ k ∈ (Icc (-(D : ℤ)) D).filter (fun k => ¬ (d : ℤ) ∣ k),
        ‖c k‖ * ‖∑ i ∈ X, eC (k * ((F i : ℝ) / (d * √2)))‖
      ≤ ∑ k ∈ (Icc (-(D : ℤ)) D).filter (fun k => ¬ (d : ℤ) ∣ k), ‖c k‖ * B :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (hdec k (mem_filter.1 hk).1 (mem_filter.1 hk).2) (norm_nonneg _)
    _ ≤ ∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, ‖c k‖ * B := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro k hk
        refine mem_erase.2 ⟨?_, (mem_filter.1 hk).1⟩
        rintro rfl
        exact (mem_filter.1 hk).2 (dvd_zero _)
    _ = (∑ k ∈ (Icc (-(D : ℤ)) D).erase 0, ‖c k‖) * B := by rw [sum_mul]
    _ ≤ (2 * D + 1) * B := mul_le_mul_of_nonneg_right hmass hB

/-- The Jackson degree for the budget: `D = 4^(600 ℓ² + m + 6)`. -/
def Dof (ℓ m : ℕ) : ℕ := 4 ^ (600 * ℓ ^ 2 + m + 6)

/-- The smoothing error at degree `Dof`: `2 κ ≤ 2^-(400 ℓ² + 1)` for `d ≤ 2^(200 ℓ²)`. -/
theorem kappa_budget (ℓ m d : ℕ) (hd : 0 < d) (hdl : d ≤ 2 ^ (200 * ℓ ^ 2)) :
    2 * (1 / ((1 / 2 : ℝ) ^ (m + 3) / (2 * d) * Real.sqrt (Dof ℓ m + 1))) ≤
      (1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) := by
  set M := 600 * ℓ ^ 2 + m + 6 with hM
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hD : ((Dof ℓ m : ℕ) : ℝ) = ((2 : ℝ) ^ M) ^ 2 := by
    rw [Dof, ← hM]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hs : (2 : ℝ) ^ M ≤ Real.sqrt (Dof ℓ m + 1) := by
    calc (2 : ℝ) ^ M = Real.sqrt (((2 : ℝ) ^ M) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (Dof ℓ m + 1) := Real.sqrt_le_sqrt (by rw [hD]; linarith)
  have hs0 : (0 : ℝ) < Real.sqrt (Dof ℓ m + 1) := lt_of_lt_of_le (by positivity) hs
  have hdl' : (d : ℝ) ≤ 2 ^ (200 * ℓ ^ 2) := by exact_mod_cast hdl
  have e1 : 2 * (1 / ((1 / 2 : ℝ) ^ (m + 3) / (2 * d) * Real.sqrt (Dof ℓ m + 1))) =
      4 * d * 2 ^ (m + 3) / Real.sqrt (Dof ℓ m + 1) := by
    have h12 : (1 / 2 : ℝ) ^ (m + 3) * 2 ^ (m + 3) = 1 := by rw [← mul_pow]; norm_num
    field_simp
    linear_combination (-4 : ℝ) * h12
  rw [e1, div_le_iff₀ hs0]
  have e2 : (1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) * 2 ^ M = 2 ^ (200 * ℓ ^ 2 + m + 5) := by
    rw [show M = (400 * ℓ ^ 2 + 1) + (200 * ℓ ^ 2 + m + 5) by rw [hM]; ring, pow_add (2 : ℝ),
      ← mul_assoc, ← mul_pow]
    norm_num
  calc 4 * (d : ℝ) * 2 ^ (m + 3) ≤ 4 * 2 ^ (200 * ℓ ^ 2) * 2 ^ (m + 3) := by gcongr
    _ = 2 ^ (200 * ℓ ^ 2 + m + 5) := by
        ring
    _ = (1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) * 2 ^ M := e2.symm
    _ ≤ (1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) * Real.sqrt (Dof ℓ m + 1) := by gcongr

/-- **The normalized per-divisor error** at width `2^-(m+3)`: if every non-resonant exponential
sum with `|k| ≤ Dof ℓ m` is at most `#X 2^-(400 ℓ² + 1)/(2 Dof + 1)`, then
`|A_d - A_1/d| ≤ #X 2^-(400 ℓ²)` for every `d ≤ 2^(200 ℓ²)`. -/
theorem per_divisor_budget {ι : Type*} (X : Finset ι) (F : ι → ℕ) (ℓ m d : ℕ) (hd : 0 < d)
    (hdl : d ≤ 2 ^ (200 * ℓ ^ 2))
    (hdec : ∀ k ∈ Icc (-(Dof ℓ m : ℤ)) (Dof ℓ m), ¬ (d : ℤ) ∣ k →
      ‖∑ i ∈ X, eC (k * ((F i : ℝ) / (d * √2)))‖ ≤
        X.card * ((1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) / (2 * Dof ℓ m + 1))) :
    |∑ i ∈ X, (if d ∣ yOf (F i) then wT ((1 / 2) ^ (m + 3)) ((F i : ℝ) / √2) else 0) -
        (∑ i ∈ X, wT ((1 / 2) ^ (m + 3)) ((F i : ℝ) / √2)) / d| ≤
      X.card * (1 / 2 : ℝ) ^ (400 * ℓ ^ 2) := by
  have hη : (0 : ℝ) < (1 / 2) ^ (m + 3) := by positivity
  have hη1 : ((1 : ℝ) / 2) ^ (m + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hD : (0 : ℝ) < 2 * Dof ℓ m + 1 := by positivity
  refine (per_divisor X F d hd _ hη hη1 (Dof ℓ m) _ (by positivity) hdec).trans ?_
  have hk := kappa_budget ℓ m d hd hdl
  have hN : (0 : ℝ) ≤ X.card := by positivity
  have e : (2 * (Dof ℓ m : ℝ) + 1) * (X.card * ((1 / 2 : ℝ) ^ (400 * ℓ ^ 2 + 1) /
      (2 * Dof ℓ m + 1))) = X.card * (1 / 2) ^ (400 * ℓ ^ 2 + 1) := by
    field_simp
  rw [e]
  have e2 : (X.card : ℝ) * (1 / 2) ^ (400 * ℓ ^ 2) =
      X.card * (1 / 2) ^ (400 * ℓ ^ 2 + 1) + X.card * (1 / 2) ^ (400 * ℓ ^ 2 + 1) := by
    rw [pow_succ]; ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left hk hN
  nlinarith

end NormalNumbers.SqrtTwoRoutes.CantorJackson
