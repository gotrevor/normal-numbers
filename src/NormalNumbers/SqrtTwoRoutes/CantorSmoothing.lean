/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The smoothing bridge: resonant modes cancel at the polynomial level

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

For a `1`-periodic weight `f` and `d ≥ 1`, the translate average
`τ_d f (z) = (1/d) Σ_{j<d} f (z + j/d)` keeps exactly the Fourier modes `q` with `d ∣ q`
(`translate_average`).  So if a finite trigonometric polynomial `P = Σ_q c_q e(q z)` is uniformly
within `κ` of `f`, then over any finite point set

  `|Σ f(z_F) - Σ τ_d f(z_F)| ≤ 2 #X κ + Σ_{d ∤ q} |c_q| |Σ_F e(q z_F)|`  (`offres_bridge`),

with no Fourier-series convergence: only the NON-resonant exponential sums enter.  In the
application `f` is the tent `w_d`, `τ_d w_d = w(d ·)/d`, `z_F = F/(d √2)`, and the left side is
`A_d - A_1/d`; the uniform approximant comes from Fejér smoothing (`G4EntropyJackson`) and the
exponential sums from the off-resonant decay (`ChangeRecip`).

**POSITIVE (kernel), elementary.**  An identity and a triangle inequality; the analytic inputs are
hypotheses.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorSmoothing

open Complex Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * x)

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; push_cast; rw [← Complex.exp_add]; ring_nf

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

/-- `e(q/d) = 1` iff `d ∣ q`. -/
theorem eC_div_eq_one (q : ℤ) (d : ℕ) (hd : 0 < d) :
    eC ((q : ℝ) / d) = 1 ↔ (d : ℤ) ∣ q := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((q : ℝ) / d : ℂ) = n := by
      push_cast at hn
      have := mul_left_cancel₀ hpi (by rw [hn]; ring : 2 * (Real.pi : ℂ) * I * ((q : ℂ) / d) =
        2 * Real.pi * I * n)
      exact_mod_cast this
    have h2 : (q : ℂ) = d * n := by
      push_cast at this; field_simp at this; exact this
    exact_mod_cast (show (q : ℂ) = ((d : ℤ) : ℂ) * (n : ℂ) by rw [h2]; push_cast; ring)
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

/-- **Translate average of a mode.** -/
theorem translate_average (q : ℤ) (d : ℕ) (hd : 0 < d) (z : ℝ) :
    (1 / (d : ℂ)) * ∑ j ∈ range d, eC (q * (z + j / d)) =
      if (d : ℤ) ∣ q then eC (q * z) else 0 := by
  have hsplit : ∀ j : ℕ, eC (q * (z + j / d)) = eC (q * z) * eC ((q : ℝ) / d) ^ j := by
    intro j
    rw [mul_add, eC_add]
    congr 1
    unfold eC
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  simp_rw [hsplit, ← mul_sum]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  split_ifs with h
  · have h1 := (eC_div_eq_one q d hd).2 h
    rw [h1]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have h1 : eC ((q : ℝ) / d) ≠ 1 := fun h' => h ((eC_div_eq_one q d hd).1 h')
    have hpow : eC ((q : ℝ) / d) ^ d = 1 := by
      unfold eC
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨q, ?_⟩
      push_cast
      field_simp
    rw [geom_sum_eq h1, hpow, sub_self, zero_div, mul_zero, mul_zero]

/-- The translate average `τ_d f`. -/
noncomputable def tavg (d : ℕ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ j ∈ range d, f (z + j / d)

/-- **The off-resonance bridge.** -/
theorem offres_bridge {ι : Type*} (X : Finset ι) (z : ι → ℝ) (f : ℝ → ℝ) (d : ℕ) (hd : 0 < d)
    (Qs : Finset ℤ) (c : ℤ → ℂ) (κ : ℝ)
    (hP : ∀ x, ‖(f x : ℂ) - ∑ q ∈ Qs, c q * eC (q * x)‖ ≤ κ) :
    |∑ F ∈ X, f (z F) - ∑ F ∈ X, tavg d f (z F)| ≤
      2 * X.card * κ + ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q),
        ‖c q‖ * ‖∑ F ∈ X, eC (q * z F)‖ := by
  set P : ℝ → ℂ := fun x => ∑ q ∈ Qs, c q * eC (q * x) with hPdef
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  -- the polynomial part: `P - τP` keeps only the non-resonant modes
  have hτP : ∀ x, (1 / (d : ℂ)) * ∑ j ∈ range d, P (x + j / d) =
      ∑ q ∈ Qs.filter (fun q => (d : ℤ) ∣ q), c q * eC (q * x) := by
    intro x
    simp only [hPdef]
    rw [sum_comm, mul_sum, sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum, mul_left_comm, translate_average q d hd x]
    split_ifs <;> simp
  have hPτ : ∀ x, P x - (1 / (d : ℂ)) * ∑ j ∈ range d, P (x + j / d) =
      ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q), c q * eC (q * x) := by
    intro x
    rw [hτP x, hPdef]
    simp only
    rw [← sum_filter_add_sum_filter_not Qs (fun q => (d : ℤ) ∣ q)]
    ring
  -- the error part: `|E - τE| ≤ 2κ` pointwise
  have hE : ∀ x, ‖((f x - tavg d f x : ℝ) : ℂ) -
      (P x - (1 / (d : ℂ)) * ∑ j ∈ range d, P (x + j / d))‖ ≤ 2 * κ := by
    intro x
    have h1 := hP x
    have h2 : ‖(1 / (d : ℂ)) * ∑ j ∈ range d, (((f (x + j / d) : ℝ) : ℂ) - P (x + j / d))‖ ≤ κ := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc 1 / (d : ℝ) * ‖∑ j ∈ range d, (((f (x + j / d) : ℝ) : ℂ) - P (x + j / d))‖
          ≤ 1 / (d : ℝ) * ∑ j ∈ range d, ‖((f (x + j / d) : ℝ) : ℂ) - P (x + j / d)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ 1 / (d : ℝ) * ∑ _j ∈ range d, κ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hP _) (by positivity)
        _ = κ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    have e : ((f x - tavg d f x : ℝ) : ℂ) - (P x - (1 / (d : ℂ)) * ∑ j ∈ range d, P (x + j / d)) =
        (((f x : ℝ) : ℂ) - P x) - (1 / (d : ℂ)) * ∑ j ∈ range d,
          (((f (x + j / d) : ℝ) : ℂ) - P (x + j / d)) := by
      unfold tavg; push_cast; rw [sum_sub_distrib]; ring
    rw [e]
    calc _ ≤ ‖((f x : ℝ) : ℂ) - P x‖ + ‖(1 / (d : ℂ)) * ∑ j ∈ range d,
          (((f (x + j / d) : ℝ) : ℂ) - P (x + j / d))‖ := norm_sub_le _ _
      _ ≤ κ + κ := add_le_add h1 h2
      _ = 2 * κ := by ring
  -- assemble over the points
  have hsum : ((∑ F ∈ X, f (z F) - ∑ F ∈ X, tavg d f (z F) : ℝ) : ℂ) =
      ∑ F ∈ X, (((f (z F) - tavg d f (z F) : ℝ) : ℂ) -
        (P (z F) - (1 / (d : ℂ)) * ∑ j ∈ range d, P (z F + j / d))) +
      ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q), c q * ∑ F ∈ X, eC (q * z F) := by
    have hpt : ∀ F, ((f (z F) - tavg d f (z F) : ℝ) : ℂ) =
        (((f (z F) - tavg d f (z F) : ℝ) : ℂ) -
          (P (z F) - (1 / (d : ℂ)) * ∑ j ∈ range d, P (z F + j / d))) +
        ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q), c q * eC (q * z F) := by
      intro F; rw [← hPτ]; ring
    rw [← sum_sub_distrib, Complex.ofReal_sum, sum_congr rfl (fun F _ => hpt F), sum_add_distrib]
    congr 1
    rw [sum_comm]
    simp_rw [mul_sum]
  have habs : |∑ F ∈ X, f (z F) - ∑ F ∈ X, tavg d f (z F)| =
      ‖((∑ F ∈ X, f (z F) - ∑ F ∈ X, tavg d f (z F) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hsum]
  calc _ ≤ ‖∑ F ∈ X, (((f (z F) - tavg d f (z F) : ℝ) : ℂ) -
          (P (z F) - (1 / (d : ℂ)) * ∑ j ∈ range d, P (z F + j / d)))‖ +
        ‖∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q), c q * ∑ F ∈ X, eC (q * z F)‖ := norm_add_le _ _
    _ ≤ ∑ _F ∈ X, 2 * κ + ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q),
          ‖c q‖ * ‖∑ F ∈ X, eC (q * z F)‖ := by
        refine add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun F _ => hE _)) ?_
        refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
        rw [norm_mul]
    _ = 2 * X.card * κ + ∑ q ∈ Qs.filter (fun q => ¬ (d : ℤ) ∣ q),
          ‖c q‖ * ‖∑ F ∈ X, eC (q * z F)‖ := by
        rw [sum_const, nsmul_eq_mul]; ring

end NormalNumbers.SqrtTwoRoutes.CantorSmoothing
