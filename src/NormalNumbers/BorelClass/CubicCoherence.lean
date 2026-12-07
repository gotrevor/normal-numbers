/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AntipodalFourier
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # A growing-height obstruction at short Fourier horizons

The roots of `X³ + a X² + b X - 1`, for `M ≤ a,b < 2M`, give `M²`
distinct irrational points at height `2M`. All their phases remain close
to one when `16 R 2^N ≤ M`. This tests the actual full root/mode statistic;
it does not refute an estimate starting at a positive polynomial horizon.
-/

namespace NormalNumbers.BorelClass.CubicCoherence

open Polynomial NormalNumbers AffineFourier DecayAeNormal
open scoped BigOperators

set_option maxHeartbeats 800000

noncomputable def equation (a b : ℕ) : ℤ[X] := Polynomial.ofFn 4 ![-1, b, a, 1]

lemma equation_degree (a b : ℕ) : (equation a b).natDegree ≤ 3 := by
  have := Polynomial.ofFn_natDegree_lt (by decide : 1 ≤ 4) (![-1, (b : ℤ), a, 1])
  exact Nat.le_of_lt_succ this

lemma equation_monic (a b : ℕ) : (equation a b).Monic := by
  apply Polynomial.monic_of_degree_le 3
  · exact Polynomial.degree_le_of_natDegree_le (equation_degree a b)
  · simp [equation]

lemma equation_eval (a b : ℕ) (x : ℝ) :
    aeval x (equation a b) = x^3 + a*x^2 + b*x - 1 := by
  rw [Polynomial.aeval_eq_sum_range' (by have := equation_degree a b; omega :
    (equation a b).natDegree < 4)]
  simp [equation, Finset.sum_range_succ]
  ring

lemma equation_height {a b H : ℕ} (hH : 1 ≤ H) (ha : a ≤ H) (hb : b ≤ H) (i : ℕ) :
    |(equation a b).coeff i| ≤ (H : ℤ) := by
  by_cases hi : i < 4
  · interval_cases i <;> simp [equation] <;> omega
  · simp [equation, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega : 4 ≤ i)]

lemma exists_root (a b : ℕ) (hb : 0 < b) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x^3 + a*x^2 + b*x - 1 = 0 := by
  have hcont : Continuous (fun x : ℝ => x^3 + a*x^2 + b*x - 1) := by fun_prop
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc
      ((0:ℝ)^3 + a*0^2 + b*0 - 1) ((1:ℝ)^3 + a*1^2 + b*1 - 1) by
        constructor
        · norm_num
        · simp only [one_pow, mul_one]
          linarith only [(show (0:ℝ) ≤ a from Nat.cast_nonneg a), hbR])
  refine ⟨x, ?_, ?_, he⟩
  · have hne : x ≠ 0 := by intro h; subst x; norm_num at he
    exact lt_of_le_of_ne hx.1 (Ne.symm hne)
  · have hne : x ≠ 1 := by intro h; subst x; simp only [one_pow, mul_one] at he; linarith
    exact lt_of_le_of_ne hx.2 hne

lemma irrational_of_equation {a b : ℕ} {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (he : x^3 + a*x^2 + b*x - 1 = 0) : Irrational x := by
  have hint : IsIntegral ℤ x := ⟨equation a b, equation_monic a b, by
    change aeval x (equation a b) = 0
    rwa [equation_eval]⟩
  intro hr
  obtain ⟨z, hz⟩ := hint.mem_range_ratCast_iff.mp hr
  rw [← hz] at hx0 hx1
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hx0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hx1
  omega

/-- The chosen root is always taken from the open unit interval. -/
noncomputable def root (a b : ℕ) (hb : 0 < b) : ℝ := (exists_root a b hb).choose

lemma root_spec (a b : ℕ) (hb : 0 < b) :
    0 < root a b hb ∧ root a b hb < 1 ∧
      (root a b hb)^3 + a*(root a b hb)^2 + b*root a b hb - 1 = 0 :=
  (exists_root a b hb).choose_spec

lemma root_irrational (a b : ℕ) (hb : 0 < b) : Irrational (root a b hb) :=
  irrational_of_equation (root_spec a b hb).1 (root_spec a b hb).2.1
    (root_spec a b hb).2.2

lemma root_mul_le_one (a b : ℕ) (hb : 0 < b) : (b : ℝ) * root a b hb ≤ 1 := by
  have hx := root_spec a b hb
  have hx0 := hx.1
  have hp : 0 ≤ (root a b hb)^3 := by positivity
  have hq : 0 ≤ (a : ℝ) * (root a b hb)^2 := by positivity
  linarith only [hx.2.2, hp, hq]

/-- Two equations sharing the same irrational nonzero root have the same
coefficient pair. No polynomial representatives are counted twice. -/
lemma root_injective {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (heq : root a b hb = root c d hd) : a = c ∧ b = d := by
  let x := root a b hb
  have hx : 0 < x := (root_spec a b hb).1
  have hirr : Irrational x := root_irrational a b hb
  have h1 := (root_spec a b hb).2.2
  have h2 := (root_spec c d hd).2.2
  rw [← heq] at h2
  change x^3 + (a:ℝ)*x^2 + b*x - 1 = 0 at h1
  change x^3 + (c:ℝ)*x^2 + d*x - 1 = 0 at h2
  have hlin : ((a:ℝ) - c) * x + ((b:ℝ) - d) = 0 := by
    have hm : x * (((a:ℝ) - c) * x + ((b:ℝ) - d)) = 0 := by nlinarith only [h1, h2]
    exact (mul_eq_zero.mp hm).resolve_left hx.ne'
  have hac : a = c := by
    by_contra hne
    have hden : ((a:ℤ) - c) ≠ 0 := by omega
    apply (irrational_iff_ne_rational x).mp hirr ((d:ℤ) - b) ((a:ℤ) - c) hden
    have hdenR : (a:ℝ) - c ≠ 0 := by exact_mod_cast hden
    apply (eq_div_iff (by exact_mod_cast hden : (((a:ℤ) - c : ℤ) : ℝ) ≠ 0)).mpr
    push_cast
    linarith only [hlin]
  subst c
  have hbd : (b:ℝ) = d := by simpa only [sub_self, zero_mul, zero_add, sub_eq_zero] using hlin
  exact ⟨rfl, by exact_mod_cast hbd⟩



/-- The pointwise Lipschitz estimate keeps all signed modes. -/
lemma phase_close_to_one {M R N n : ℕ} {x : ℝ} {h : ℤ}
    (hx : 0 ≤ x) (hMx : (M : ℝ) * x ≤ 1) (hn : n < N)
    (hh : h.natAbs ≤ R) (hscale : 16 * R * 2^N ≤ M) :
    ‖ee ((h : ℝ) * 2^n * x) - 1‖ ≤ 1/2 := by
  have hp : (2 : ℝ)^n ≤ 2^N := pow_le_pow_right₀ (by norm_num) hn.le
  have hhR : |(h : ℝ)| ≤ R := by
    have hi : |h| ≤ (R:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hh
    exact_mod_cast hi
  have hs : (16 : ℝ) * R * 2^N ≤ M := by exact_mod_cast hscale
  have hphase : |(h : ℝ) * 2^n * x| ≤ (R : ℝ) * 2^N * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^n), abs_of_nonneg hx]
    gcongr
  have hscale' := mul_le_mul_of_nonneg_right hs hx
  have hclose := AntipodalFourier.norm_ee_sub_le ((h : ℝ) * 2^n * x) 0
  rw [show ee 0 = 1 from by simp [ee], sub_zero] at hclose
  nlinarith only [hclose, hphase, hscale', hMx]

lemma mean_close_to_one {M R N : ℕ} {x : ℝ} {h : ℤ}
    (hx : 0 ≤ x) (hMx : (M : ℝ) * x ≤ 1) (hN : 0 < N)
    (hh : h.natAbs ≤ R) (hscale : 16 * R * 2^N ≤ M) :
    ‖fourierMean (orbit 2 x) h N - 1‖ ≤ 1/2 := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : fourierMean (orbit 2 x) h N - 1 =
      (∑ n ∈ Finset.range N, (ee ((h : ℝ) * 2^n * x) - 1)) / N := by
    rw [fourierMean_orbit_eq_rawMean, rawMean, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self hNC]
    norm_num only [Nat.cast_ofNat]
  rw [he, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ Finset.range N, (1/2 : ℝ) := Finset.sum_le_sum fun n hn =>
      phase_close_to_one hx hMx (Finset.mem_range.mp hn) hh hscale
    _ = (1/2 : ℝ) * N := by simp [mul_comm]

lemma mean_norm_lower {M R N : ℕ} {x : ℝ} {h : ℤ}
    (hx : 0 ≤ x) (hMx : (M : ℝ) * x ≤ 1) (hN : 0 < N)
    (hh : h.natAbs ≤ R) (hscale : 16 * R * 2^N ≤ M) :
    1/2 ≤ ‖fourierMean (orbit 2 x) h N‖ := by
  have hc := mean_close_to_one hx hMx hN hh hscale
  have ht := norm_sub_norm_le (1 : ℂ) (fourierMean (orbit 2 x) h N)
  rw [norm_one, norm_sub_rev] at ht
  linarith

noncomputable def familyPoint (M : ℕ) (hM : 0 < M) (i : Fin M × Fin M) : ℝ :=
  root (M + i.1.val) (M + i.2.val) (by omega)

lemma familyPoint_injective (M : ℕ) (hM : 0 < M) :
    Function.Injective (familyPoint M hM) := by
  intro i j he
  obtain ⟨ha, hb⟩ := root_injective (by omega) (by omega) he
  apply Prod.ext <;> apply Fin.ext <;> omega

noncomputable def family (M : ℕ) (hM : 0 < M) : Finset ℝ :=
  Finset.univ.image (familyPoint M hM)

lemma card_family (M : ℕ) (hM : 0 < M) : (family M hM).card = M^2 := by
  classical
  rw [family, Finset.card_image_of_injective _ (familyPoint_injective M hM)]
  simp [pow_two]

lemma familyPoint_mem_roots (M : ℕ) (hM : 0 < M) (i : Fin M × Fin M) :
    familyPoint M hM i ∈ GenericAffine.badPoints (fun _ => False) 3 (2*M) := by
  have hx := root_spec (M+i.1.val) (M+i.2.val) (by omega)
  refine ⟨root_irrational _ _ _, hx.1, hx.2.1, by simp, equation (M+i.1.val) (M+i.2.val),
    (equation_monic _ _).ne_zero, equation_degree _ _, ?_, ?_⟩
  · exact equation_height (by omega) (by omega) (by omega)
  · rw [equation_eval]
    exact hx.2.2

lemma familyPoint_mean_lower {M R N : ℕ} (hM : 0 < M) (i : Fin M × Fin M)
    (hN : 0 < N) (h : ℤ) (hh : h.natAbs ≤ R) (hscale : 16 * R * 2^N ≤ M) :
    1/2 ≤ ‖fourierMean (orbit 2 (familyPoint M hM i)) h N‖ := by
  have hx := root_spec (M+i.1.val) (M+i.2.val) (by omega)
  apply mean_norm_lower hx.1.le ?_ hN hh hscale
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right M i.2.val)
    hx.1.le).trans (root_mul_le_one _ _ _)

/-- A quadratic number of actual bounded-height exceptions, uniformly over
every short positive horizon. The witness mode is one. -/
@[blueprint (title := "Growing cubic height has quadratically many short-horizon Fourier exceptions")]
theorem fourierBadPoints_lower {M N R : ℕ} (hM : 0 < M) (hN : 0 < N) (hR : 0 < R)
    (hscale : 16 * R * 2^N ≤ M) :
    M^2 ≤ (GenericFourier.fourierBadPoints 2 3 N R (1/2) (2*M)).ncard := by
  classical
  rw [← card_family M hM, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (GenericFourier.fourierBadPoints_finite _ _ _ _ _ _)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨familyPoint_mem_roots M hM i, 1, by norm_num, by norm_num; omega, ?_⟩
  exact familyPoint_mean_lower hM i hN 1 (by norm_num; omega) hscale

/-- Each allowed mode, including the negative modes, has the same lower
second-moment cost over the full distinct-root set. -/
theorem moment_lower {M N R : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hscale : 16 * R * 2^N ≤ M) (h : ℤ) (hh : h.natAbs ≤ R) :
    (M : ℝ)^2 / 4 ≤ AffineSecondMoment.moment
      (GenericAffine.badPoints_finite (fun _ => False) 3 (2*M)).toFinset 2 N h := by
  classical
  have hsub : family M hM ⊆
      (GenericAffine.badPoints_finite (fun _ => False) 3 (2*M)).toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa using familyPoint_mem_roots M hM i
  calc
    _ = ∑ _x ∈ family M hM, (1/4 : ℝ) := by simp [card_family]; ring
    _ ≤ ∑ x ∈ family M hM, ‖fourierMean (orbit 2 x) h N‖^2 := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hc := familyPoint_mean_lower hM i hN h hh hscale
      nlinarith only [hc]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

@[blueprint (title := "The full signed cubic Fourier moment has a growing-height coherence floor")]
theorem full_moment_lower {M N R : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hscale : 16 * R * 2^N ≤ M) :
    (R : ℝ) * M^2 / 2 ≤ ∑ h ∈ AffineSecondMoment.modes R,
      AffineSecondMoment.moment
        (GenericAffine.badPoints_finite (fun _ => False) 3 (2*M)).toFinset 2 N h := by
  classical
  have hcard : (AffineSecondMoment.modes R).card = 2*R := by
    have hz : (0:ℤ) ∈ Finset.Icc (-(R:ℤ)) R := by simp
    rw [AffineSecondMoment.modes, Finset.card_erase_of_mem hz, Int.card_Icc]
    omega
  calc
    _ = ∑ _h ∈ AffineSecondMoment.modes R, (M:ℝ)^2 / 4 := by simp [hcard]; ring
    _ ≤ _ := Finset.sum_le_sum fun h hh =>
      moment_lower hM hN hscale h ((AffineSecondMoment.mem_modes R h).mp hh).2

/-- Known-answer control: without the small-phase premise, two binary
observations can cancel exactly. -/
theorem rational_control : fourierMean (orbit 2 (1/2)) 1 2 = 0 := by
  rw [fourierMean_orbit_eq_rawMean, rawMean]
  have hone : ee 1 = 1 := by simpa using ee_intCast 1
  norm_num [Finset.sum_range_succ, AntipodalFourier.ee_half, hone]



/-- At `T = 2^(L+5)` and horizon `L`, the lower count is exactly `T²/4`.
This is a growing-height, growing-horizon statement. -/
@[blueprint (title := "Logarithmic horizons retain a quadratic number of cubic Fourier exceptions")]
theorem dyadic_horizon_lower (L : ℕ) (hL : 0 < L) :
    2^(2*L+8) ≤ (GenericFourier.fourierBadPoints 2 3 L 1 (1/2) (2^(L+5))).ncard := by
  have h := fourierBadPoints_lower (M := 2^(L+4)) (N := L) (R := 1)
    (by positivity) hL (by decide) (by simp [pow_add]; omega)
  have hp : (2^(L+4) : ℕ)^2 = 2^(2*L+8) := by
    rw [← pow_mul]
    congr 1
    omega
  have hh : 2 * (2^(L+4) : ℕ) = 2^(L+5) := by
    calc
      _ = 2^(L+4) * 2 := Nat.mul_comm _ _
      _ = 2^((L+4)+1) := (pow_succ 2 (L+4)).symm
      _ = _ := by rfl
  simpa only [hp, hh] using h

/-- A subquadratic height bound cannot hold at any fixed positive horizon.
The constant and horizon are arbitrary; this is not a finite-table test. -/
@[blueprint (title := "No fixed horizon supports a subquadratic cubic Fourier count")]
theorem not_fixed_horizon_bound (N R C : ℕ) (hN : 0 < N) (hR : 0 < R)
    {theta : ℝ} (ht0 : 0 ≤ theta) (ht : theta < 2) :
    ¬ ∀ T : ℕ, ((GenericFourier.fourierBadPoints 2 3 N R (1/2) T).ncard : ℝ) ≤
      C * (T : ℝ)^theta := by
  intro hbound
  have hbudget : (1:ℝ)*theta + 0 < 2 := by simpa using ht
  have hevent := GenericFourier.eventually_power_budget
    (d := 1) (H := 1) (K := 1) (C := (C:ℝ)) (rho := 0) (by norm_num) hbudget
  obtain ⟨M, hsmall, hlarge⟩ :=
    (hevent.and (Filter.eventually_ge_atTop (max 1 (16*R*2^N)))).exists
  have hM : 0 < M := by omega
  have hscale : 16*R*2^N ≤ M := by omega
  have hlower := fourierBadPoints_lower hM hN hR hscale
  have hlowerR : (M:ℝ)^2 ≤
      ((GenericFourier.fourierBadPoints 2 3 N R (1/2) (2*M)).ncard : ℝ) := by
    exact_mod_cast hlower
  have hheight : (2*M : ℕ) ≤ GenericAffine.height 1 1 M := by
    simp [GenericAffine.height]; omega
  have hmono : (C:ℝ) * ((2*M:ℕ):ℝ)^theta ≤
      C * (GenericAffine.height 1 1 M : ℝ)^theta := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hheight) ht0
  simp only [Real.rpow_zero, mul_one] at hsmall
  exact (not_lt_of_ge hlowerR) ((hbound (2*M)).trans_lt (hmono.trans_lt hsmall))

/-- Applied to the degree-three, threshold-half component of the proposed
power-count estimate, the horizon exponent must be positive. This does not
exclude any positive polynomial horizon. -/
theorem positive_horizon_exponent {theta rho : ℝ} {kappa C : ℕ}
    (ht0 : 0 ≤ theta) (ht : theta < 2) (hC : 0 < C)
    (hbound : ∀ T R N : ℕ, C * (T+R+2)^kappa ≤ N →
      ((GenericFourier.fourierBadPoints 2 3 N R (1/2) T).ncard : ℝ) ≤
        C * (T : ℝ)^theta * (R : ℝ)^rho) : 0 < kappa := by
  by_contra hn
  have hk : kappa = 0 := by omega
  apply not_fixed_horizon_bound C 1 C hC (by decide) ht0 ht
  intro T
  simpa using hbound T 1 C (by simp [hk])

end NormalNumbers.BorelClass.CubicCoherence
