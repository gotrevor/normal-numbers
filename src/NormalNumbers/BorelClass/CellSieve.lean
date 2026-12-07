/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# A large-sieve inequality for dyadic cells

For a finite point set `x_a ∈ [0, 1)` and `Q` cells `[k/Q, (k+1)/Q)`, the second moment of the
cell counts about the mean `N/Q` is bounded by a weighted second moment of the exponential sums
`S(h) = ∑_a e(h x_a)`, with weights `min (2/Q) (1/h)`, up to a factor `O(log P)` and two
error terms (`cell_sieve`).

The proof is finite throughout.  Points are rounded to the grid `ℤ/R`, `R = Q P`, which
preserves the cells exactly; each cell indicator is squeezed between two discrete trapezoids
(averages of `W` shifted windows); finite Fourier inversion on `ℤ/R` writes the trapezoid
counts as `∑_h c(h) e(-hk/Q) T(h)`; grouping `h` by its class mod `Q` (aliasing) and Parseval on
`ℤ/Q` give `Q · max_r (∑_{h ≡ r} |c h|) · ∑_{h ≠ 0} |c h| |T h|²`.  The rounding costs
`|T h - S h| ≤ 2π h N / R`, which the `R/(4 W h²)` decay of the trapezoid coefficients absorbs.
-/

namespace NormalNumbers.BorelClass.CellSieve

open Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_intCast (m : ℤ) : ee m = 1 := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

lemma ee_natCast (m : ℕ) : ee m = 1 := by
  simpa using ee_intCast m

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_neg (x : ℝ) : ee (-x) = (starRingEnd ℂ) (ee x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast; ring

lemma ee_nat_mul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring

lemma ee_eq_one_iff (x : ℝ) : ee x = 1 ↔ ∃ m : ℤ, x = m := by
  constructor
  · intro h
    unfold ee at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (x : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, rfl⟩
    exact ee_intCast m

/-- **Orthogonality on `ℤ/R`.** -/
theorem sum_ee_mul_div (R : ℕ) (hR : 0 < R) (m : ℤ) :
    ∑ h ∈ range R, ee ((h : ℝ) * m / R) = if (R : ℤ) ∣ m then (R : ℂ) else 0 := by
  have hpow : ∀ h : ℕ, ee ((h : ℝ) * m / R) = ee ((m : ℝ) / R) ^ h := by
    intro h
    rw [← ee_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hRR : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have : ee (((R * q : ℤ) : ℝ) / R) = 1 := by
      rw [show (((R * q : ℤ) : ℝ) / R) = ((q : ℤ) : ℝ) by push_cast; field_simp]
      exact ee_intCast q
    rw [this]; simp
  · have hne : ee ((m : ℝ) / R) ≠ 1 := by
      intro h
      obtain ⟨q, hq⟩ := (ee_eq_one_iff _).mp h
      apply hdvd
      refine ⟨q, ?_⟩
      have : (m : ℝ) = R * q := by
        rw [div_eq_iff hRR] at hq; rw [hq]; ring
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : ee ((m : ℝ) / R) ^ R = 1 := by
      rw [← ee_nat_mul, show (R : ℝ) * (m / R) = ((m : ℤ) : ℝ) by field_simp]
      exact ee_intCast m
    rw [this]; simp

/-- `‖e(t) - 1‖² = 4 sin²(πt)`. -/
lemma norm_ee_sub_one_sq (t : ℝ) : ‖ee t - 1‖ ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
  have hz : ee t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [ee]; congr 1; push_cast; ring
  rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show ((Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I - 1)
      = ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hc : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  have hs : Real.sin (2 * Real.pi * t) =
      2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul]
  rw [hc, hs]
  have := Real.sin_sq_add_cos_sq (Real.pi * t)
  nlinarith [this]

/-- Jordan: `|sin(π h / R)| ≥ 2 min(h, R - h) / R` for `h ≤ R`. -/
lemma two_mul_min_le_abs_sin (R h : ℕ) (hR : 0 < R) (hh : h ≤ R) :
    2 * (min h (R - h) : ℕ) / (R : ℝ) ≤ |Real.sin (Real.pi * (h / R))| := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have key : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ Real.sin (Real.pi * s) := by
    intro s hs1 hs2
    have := Real.mul_le_sin (x := Real.pi * s) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
    linarith
  rcases le_total h (R - h) with hle | hle
  · rw [min_eq_left hle]
    have hs : (h : ℝ) / R ≤ 1 / 2 := by
      rw [div_le_iff₀ hRpos]
      have : (2 * h : ℕ) ≤ R := by omega
      have : (2 * h : ℝ) ≤ R := by exact_mod_cast this
      linarith
    have := key (h / R) (by positivity) hs
    rw [abs_of_nonneg (by linarith [show 0 ≤ 2 * ((h : ℝ) / R) by positivity])]
    calc 2 * ((h : ℕ) : ℝ) / R = 2 * (h / R) := by ring
      _ ≤ _ := this
  · rw [min_eq_right hle]
    have hRh : ((R - h : ℕ) : ℝ) = R - h := by rw [Nat.cast_sub hh]
    have hs : ((R - h : ℕ) : ℝ) / R ≤ 1 / 2 := by
      rw [div_le_iff₀ hRpos]
      have : (2 * (R - h) : ℕ) ≤ R := by omega
      have : ((2 * (R - h) : ℕ) : ℝ) ≤ R := by exact_mod_cast this
      push_cast at this
      linarith
    have := key ((R - h : ℕ) / R) (by positivity) hs
    have hsin : Real.sin (Real.pi * (((R - h : ℕ) : ℝ) / R)) =
        Real.sin (Real.pi * (h / R)) := by
      rw [hRh, show Real.pi * ((R - h) / R) = Real.pi - Real.pi * (h / R) by field_simp,
        Real.sin_pi_sub]
    rw [hsin] at this
    rw [abs_of_nonneg (by linarith [show 0 ≤ 2 * (((R - h : ℕ) : ℝ) / R) by positivity])]
    calc 2 * ((R - h : ℕ) : ℝ) / R = 2 * ((R - h : ℕ) / R) := by ring
      _ ≤ _ := this

/-- **Geometric sums.**  `‖∑_{u < L} e(-h u / R)‖ ≤ R / (2 min(h, R - h))` for `0 < h < R`. -/
theorem norm_geom_le (R L h : ℕ) (hh : 0 < h) (hhR : h < R) :
    ‖∑ u ∈ range L, ee (-((h : ℝ) * u / R))‖ ≤ R / (2 * (min h (R - h) : ℕ)) := by
  have hR : 0 < R := by omega
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set ζ := ee (-((h : ℝ) / R)) with hζ
  have hpow : ∀ u : ℕ, ee (-((h : ℝ) * u / R)) = ζ ^ u := by
    intro u; rw [hζ, ← ee_nat_mul]; congr 1; ring
  simp_rw [hpow]
  have hd : 0 < min h (R - h) := by omega
  have hdR : (0 : ℝ) < (min h (R - h) : ℕ) := by exact_mod_cast hd
  have hsin := two_mul_min_le_abs_sin R h hR hhR.le
  have hnorm : 4 * ((min h (R - h) : ℕ) : ℝ) / R ≤ ‖ζ - 1‖ := by
    have hsq := norm_ee_sub_one_sq (-((h : ℝ) / R))
    rw [← hζ, show Real.pi * -((h : ℝ) / R) = -(Real.pi * (h / R)) by ring, Real.sin_neg,
      neg_sq] at hsq
    have h0 : 0 ≤ 2 * ((min h (R - h) : ℕ) : ℝ) / R := by positivity
    have : (4 * ((min h (R - h) : ℕ) : ℝ) / R) ^ 2 ≤ ‖ζ - 1‖ ^ 2 := by
      rw [hsq]
      have := mul_le_mul hsin hsin h0 (abs_nonneg _)
      rw [abs_mul_abs_self] at this
      rw [show (4 * ((min h (R - h) : ℕ) : ℝ) / R) ^ 2 =
        4 * (2 * ((min h (R - h) : ℕ) : ℝ) / R * (2 * ((min h (R - h) : ℕ) : ℝ) / R)) by ring,
        sq (Real.sin _)]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp this
  have hne : ζ ≠ 1 := by
    intro h1
    have : ‖ζ - 1‖ = 0 := by rw [h1]; simp
    have : (0 : ℝ) < 4 * ((min h (R - h) : ℕ) : ℝ) / R := by positivity
    linarith
  have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖ζ ^ L - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hζ, norm_ee]; norm_num
  calc ‖ζ ^ L - 1‖ / ‖ζ - 1‖ ≤ 2 / ‖ζ - 1‖ := by gcongr
    _ ≤ 2 / (4 * ((min h (R - h) : ℕ) : ℝ) / R) := by gcongr
    _ = R / (2 * (min h (R - h) : ℕ)) := by field_simp; ring

theorem norm_geom_le_card (R L h : ℕ) :
    ‖∑ u ∈ range L, ee (-((h : ℝ) * u / R))‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

/-- Reindex `ℤ/(Q P)` as residue `r < Q` plus `Q j`, `j < P`. -/
lemma sum_range_mul_eq {M : Type*} [AddCommMonoid M] (Q P : ℕ) (f : ℕ → M) :
    ∑ h ∈ range (Q * P), f h = ∑ r ∈ range Q, ∑ j ∈ range P, f (r + Q * j) := by
  induction P with
  | zero => simp
  | succ P ih =>
      rw [show Q * (P + 1) = Q * P + Q by ring, Finset.sum_range_add, ih]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by rw [add_comm]

/-- Weighted Cauchy–Schwarz: `(∑ a b)² ≤ (∑ a) (∑ a b²)` for `a ≥ 0`. -/
lemma sq_sum_mul_le_sum_mul {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * b i)
  have e1 : ∀ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * b i) = a i * b i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (a i) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (a i) * b i) ^ 2 = a i * b i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

/-- **Parseval on `ℤ/Q`.** -/
lemma sum_norm_sq_dft (Q : ℕ) (hQ : 0 < Q) (B : ℕ → ℂ) :
    ∑ k ∈ range Q, ‖∑ r ∈ range Q, ee (-((r : ℝ) * k / Q)) * B r‖ ^ 2
      = Q * ∑ r ∈ range Q, ‖B r‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj']
  simp_rw [map_sum, map_mul, ← ee_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  have horth : ∀ r ∈ range Q, ∀ r' ∈ range Q,
      ∑ k ∈ range Q, ee (-((r : ℝ) * k / Q)) * B r * (ee ((r' : ℝ) * k / Q) *
        (starRingEnd ℂ) (B r')) = if r = r' then (Q : ℂ) * (B r * (starRingEnd ℂ) (B r)) else 0 := by
    intro r hr r' hr'
    have : ∀ k : ℕ, ee (-((r : ℝ) * k / Q)) * B r * (ee ((r' : ℝ) * k / Q) *
        (starRingEnd ℂ) (B r')) = ee ((k : ℝ) * ((r' : ℤ) - r : ℤ) / Q) *
          (B r * (starRingEnd ℂ) (B r')) := by
      intro k
      rw [show ((k : ℝ) * (((r' : ℤ) - r : ℤ) : ℝ) / Q) = -((r : ℝ) * k / Q) + (r' : ℝ) * k / Q by
        push_cast; ring, ee_add]
      ring
    simp_rw [this]
    rw [← Finset.sum_mul, sum_ee_mul_div Q hQ]
    have hr1 := Finset.mem_range.mp hr
    have hr2 := Finset.mem_range.mp hr'
    by_cases hrr : r = r'
    · subst hrr; simp
    · rw [if_neg, if_neg hrr, zero_mul]
      rintro ⟨q, hq⟩
      apply hrr
      have : (r' : ℤ) - r = 0 := by
        rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
        · nlinarith
        · subst hq0; simpa using hq
        · nlinarith
      omega
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => horth r hr r' hr']
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range.mp hr]

/-- **Aliasing and Parseval on `ℤ/Q`.**  For any coefficients `c` and transforms `T` on
`ℤ/(Q P)`, the `Q` samples `F_k = ∑_h c h T h e(-hk/Q)` deviate from the zero mode by at most
`Q · M · ∑_{h ≠ 0} ‖c h‖ ‖T h‖²` in square mean, where `M` bounds every class sum
`∑_{h ≡ r (Q), h ≠ 0} ‖c h‖`. -/
theorem sum_norm_sq_alias (Q P : ℕ) (hQ : 0 < Q) (hP : 0 < P) (c T : ℕ → ℂ) (M : ℝ)
    (hM : ∀ r < Q, ∑ j ∈ range P, (if r + Q * j = 0 then 0 else ‖c (r + Q * j)‖) ≤ M) :
    ∑ k ∈ range Q,
        ‖(∑ h ∈ range (Q * P), c h * T h * ee (-((h : ℝ) * k / Q))) - c 0 * T 0‖ ^ 2
      ≤ Q * M * ∑ h ∈ (range (Q * P)).erase 0, ‖c h‖ * ‖T h‖ ^ 2 := by
  classical
  let g : ℕ → ℂ := fun h => if h = 0 then 0 else c h * T h
  let a : ℕ → ℝ := fun h => if h = 0 then 0 else ‖c h‖
  let B : ℕ → ℂ := fun r => ∑ j ∈ range P, g (r + Q * j)
  have h0mem : 0 ∈ range (Q * P) := Finset.mem_range.mpr (Nat.mul_pos hQ hP)
  have hstep1 : ∀ k : ℕ, (∑ h ∈ range (Q * P), c h * T h * ee (-((h : ℝ) * k / Q))) - c 0 * T 0
      = ∑ h ∈ range (Q * P), g h * ee (-((h : ℝ) * k / Q)) := by
    intro k
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem]
    simp only [g, if_pos rfl, zero_mul, zero_add, Nat.cast_zero, zero_mul, zero_div, neg_zero,
      ee_zero, mul_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [if_neg (Finset.ne_of_mem_erase hh)]
  have hstep2 : ∀ k : ℕ, ∑ h ∈ range (Q * P), g h * ee (-((h : ℝ) * k / Q))
      = ∑ r ∈ range Q, ee (-((r : ℝ) * k / Q)) * B r := by
    intro k
    rw [sum_range_mul_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [B, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    rw [show -((((r + Q * j : ℕ) : ℝ)) * k / Q) = -((r : ℝ) * k / Q) + ((-(j * k : ℤ) : ℤ) : ℝ) by
      push_cast; field_simp; ring, ee_add, ee_intCast]
    ring
  have hnormB : ∀ r ∈ range Q, ‖B r‖ ^ 2 ≤
      M * ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ ^ 2 := by
    intro r hr
    have ha : ∀ j ∈ range P, 0 ≤ a (r + Q * j) := by
      intro j _; simp only [a]; split_ifs <;> simp
    have h1 : ‖B r‖ ≤ ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      simp only [g, a]
      split_ifs <;> simp
    have h2 := sq_sum_mul_le_sum_mul (range P) (fun j => a (r + Q * j))
      (fun j => ‖T (r + Q * j)‖) ha
    have hsum0 : 0 ≤ ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ :=
      Finset.sum_nonneg fun j hj => mul_nonneg (ha j hj) (norm_nonneg _)
    have hrest0 : 0 ≤ ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ ^ 2 :=
      Finset.sum_nonneg fun j hj => mul_nonneg (ha j hj) (by positivity)
    calc ‖B r‖ ^ 2 ≤ (∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ M * ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM r (Finset.mem_range.mp hr)) hrest0
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ (hM 0 hQ)
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp
  have hback : ∑ r ∈ range Q, ∑ j ∈ range P, a (r + Q * j) * ‖T (r + Q * j)‖ ^ 2
      = ∑ h ∈ (range (Q * P)).erase 0, ‖c h‖ * ‖T h‖ ^ 2 := by
    rw [← sum_range_mul_eq Q P (fun h => a h * ‖T h‖ ^ 2), ← Finset.add_sum_erase _ _ h0mem]
    simp only [a, if_pos rfl, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [if_neg (Finset.ne_of_mem_erase hh)]
  simp_rw [hstep1, hstep2]
  rw [sum_norm_sq_dft Q hQ B, ← hback, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hnormB r hr) (Nat.cast_nonneg Q)

section Windows

variable {ι : Type*} (A : Finset ι) (y : ι → ℕ) (R : ℕ)

open Classical in
/-- Points of `ℤ/R` in the window `[t, t + L)`. -/
noncomputable def win (t : ℤ) (L : ℕ) : ℝ :=
  ∑ a ∈ A, ∑ u ∈ range L, if (R : ℤ) ∣ ((y a : ℤ) - t - u) then (1 : ℝ) else 0

/-- The exponential sum of the grid points. -/
noncomputable def TT (h : ℕ) : ℂ := ∑ a ∈ A, ee ((h : ℝ) * y a / R)

/-- The window transform `∑_{u < M} e(-h u / R)`. -/
noncomputable def GG (M h : ℕ) : ℂ := ∑ u ∈ range M, ee (-((h : ℝ) * u / R))

open Classical in
lemma ind_eq_sum (hR : 0 < R) (m : ℤ) :
    ((if (R : ℤ) ∣ m then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (1 / R : ℂ) * ∑ h ∈ range R, ee ((h : ℝ) * m / R) := by
  rw [sum_ee_mul_div R hR m]
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  split_ifs <;> field_simp <;> simp

/-- **Fourier expansion of a window count.** -/
theorem win_fourier (hR : 0 < R) (t : ℤ) (L : ℕ) :
    (win A y R t L : ℂ) = ∑ h ∈ range R,
      (1 / R : ℂ) * GG R L h * ee (-((h : ℝ) * t / R)) * TT A y R h := by
  classical
  let F : ι → ℕ → ℕ → ℂ := fun a u h =>
    (1 / R : ℂ) * (ee ((h : ℝ) * y a / R) * ee (-((h : ℝ) * t / R)) * ee (-((h : ℝ) * u / R)))
  have hl : (win A y R t L : ℂ) = ∑ a ∈ A, ∑ u ∈ range L, ∑ h ∈ range R, F a u h := by
    unfold win
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
    rw [ind_eq_sum R hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [F]
    rw [← ee_add, ← ee_add]; congr 2; push_cast; ring
  have hr : ∀ h, (1 / R : ℂ) * GG R L h * ee (-((h : ℝ) * t / R)) * TT A y R h
      = ∑ u ∈ range L, ∑ a ∈ A, F a u h := by
    intro h
    unfold GG TT
    simp only [Finset.mul_sum, Finset.sum_mul, F]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hl, Finset.sum_congr rfl fun h _ => hr h]
  calc ∑ a ∈ A, ∑ u ∈ range L, ∑ h ∈ range R, F a u h
      = ∑ a ∈ A, ∑ h ∈ range R, ∑ u ∈ range L, F a u h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ h ∈ range R, ∑ a ∈ A, ∑ u ∈ range L, F a u h := Finset.sum_comm
    _ = ∑ h ∈ range R, ∑ u ∈ range L, ∑ a ∈ A, F a u h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm

/-- The trapezoid: an average of `W` windows of length `L`, starting at `k P + s - off`. -/
noncomputable def smooth (P W L : ℕ) (off : ℤ) (k : ℕ) : ℝ :=
  (1 / W : ℝ) * ∑ s ∈ range W, win A y R ((k * P + s : ℕ) - off) L

/-- **Fourier expansion of a trapezoid count**, with `R = Q P`. -/
theorem smooth_fourier (Q P W L : ℕ) (hQ : 0 < Q) (hP : 0 < P) (off : ℤ) (k : ℕ) :
    (smooth A y (Q * P) P W L off k : ℂ) = ∑ h ∈ range (Q * P),
      ((1 / ((Q * P : ℕ) * W) : ℂ) * GG (Q * P) L h * GG (Q * P) W h *
        ee ((h : ℝ) * off / (Q * P : ℕ))) * TT A y (Q * P) h * ee (-((h : ℝ) * k / Q)) := by
  have hR : 0 < Q * P := Nat.mul_pos hQ hP
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hP0 : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  let F : ℕ → ℕ → ℂ := fun s h => (1 / W : ℂ) * ((1 / (Q * P : ℕ) : ℂ) * GG (Q * P) L h *
    ee (-((h : ℝ) * (((k * P + s : ℕ) : ℤ) - off : ℤ) / (Q * P : ℕ))) * TT A y (Q * P) h)
  have hl : (smooth A y (Q * P) P W L off k : ℂ) = ∑ s ∈ range W, ∑ h ∈ range (Q * P), F s h := by
    unfold smooth
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := win_fourier A y (Q * P) hR (((k * P + s : ℕ) : ℤ) - off) L
    push_cast at this ⊢
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [F]
    push_cast
    ring
  have e : ∀ h s : ℕ, ee (-((h : ℝ) * (((k * P + s : ℕ) : ℤ) - off : ℤ) / (Q * P : ℕ))) =
      ee (-((h : ℝ) * k / Q)) * ee (-((h : ℝ) * s / (Q * P : ℕ))) *
        ee ((h : ℝ) * off / (Q * P : ℕ)) := by
    intro h s
    rw [← ee_add, ← ee_add]; congr 1; push_cast; field_simp; ring
  have hr : ∀ h, ((1 / ((Q * P : ℕ) * W) : ℂ) * GG (Q * P) L h * GG (Q * P) W h *
        ee ((h : ℝ) * off / (Q * P : ℕ))) * TT A y (Q * P) h * ee (-((h : ℝ) * k / Q))
      = ∑ s ∈ range W, F s h := by
    intro h
    rw [show GG (Q * P) W h = ∑ s ∈ range W, ee (-((h : ℝ) * s / (Q * P : ℕ))) from rfl,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [F]
    rw [e h s]
    have hW : (W : ℂ) = W := rfl
    by_cases hW0 : (W : ℂ) = 0
    · simp [hW0]
    · field_simp
  rw [hl, Finset.sum_congr rfl fun h _ => hr h]
  exact Finset.sum_comm

open Classical in
lemma ind_sum_le_one (L : ℕ) (hL : L ≤ R) (m : ℤ) :
    ∑ u ∈ range L, (if (R : ℤ) ∣ m - u then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((range L).filter fun u : ℕ => (R : ℤ) ∣ m - u).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hu hv
    have hd : (R : ℤ) ∣ (v : ℤ) - u := by
      have := dvd_sub hu.2 hv.2
      rwa [show m - (u : ℤ) - (m - v) = (v : ℤ) - u by ring] at this
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  exact_mod_cast this

lemma ind_nonneg (m : ℤ) : (0 : ℝ) ≤ if (R : ℤ) ∣ m then (1 : ℝ) else 0 := by
  split_ifs <;> norm_num

lemma win_nonneg (t : ℤ) (L : ℕ) : 0 ≤ win A y R t L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg R _

open Classical in
/-- **Majorant.**  The trapezoid of length `P + W`, ramps `W`, dominates the cell count. -/
theorem card_cell_le_smooth (P W k : ℕ) (hP : 0 < P) (hW : 0 < W) :
    ((A.filter fun a => y a / P = k).card : ℝ) ≤ smooth A y R P W (P + W) W k := by
  have hwin : ∀ s ∈ range W, ((A.filter fun a => y a / P = k).card : ℝ) ≤
      win A y R ((k * P + s : ℕ) - (W : ℤ)) (P + W) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    unfold win
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun a => y a / P = k) A)
      fun a _ _ => Finset.sum_nonneg fun _ _ => ind_nonneg R _)
    refine Finset.sum_le_sum fun a ha => ?_
    have hk := (Finset.mem_filter.mp ha).2
    have h1 : k * P ≤ y a := by
      rw [← hk]; exact Nat.div_mul_le_self _ _
    have h2 : y a < k * P + P := by
      rw [← hk]
      have := Nat.lt_div_mul_add (a := y a) hP
      linarith
    refine le_trans ?_ (Finset.single_le_sum (fun u _ => ind_nonneg R _)
      (Finset.mem_range.mpr (show y a - k * P + W - s < P + W by omega)))
    simp only [Nat.cast_one]
    rw [if_pos]
    refine ⟨0, ?_⟩
    push_cast
    have : ((y a - k * P + W - s : ℕ) : ℤ) = (y a : ℤ) - k * P + W - s := by
      omega
    rw [this]; ring
  unfold smooth
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  calc ((A.filter fun a => y a / P = k).card : ℝ)
      = (1 / W : ℝ) * ∑ s ∈ range W, ((A.filter fun a => y a / P = k).card : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwin) (by positivity)

open Classical in
/-- **Minorant.**  The trapezoid of length `P - W`, ramps `W`, is dominated by the cell count. -/
theorem smooth_le_card_cell (Q P W k : ℕ) (hk : k < Q) (hW : 0 < W) (hWP : W ≤ P)
    (hy : ∀ a ∈ A, y a < Q * P) :
    smooth A y (Q * P) P W (P - W) 0 k ≤ ((A.filter fun a => y a / P = k).card : ℝ) := by
  have hwin : ∀ s ∈ range W, win A y (Q * P) ((k * P + s : ℕ) - (0 : ℤ)) (P - W) ≤
      ((A.filter fun a => y a / P = k).card : ℝ) := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    unfold win
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    split_ifs with hcell
    · simp only [Nat.cast_one]
      have := ind_sum_le_one (Q * P) (P - W)
        (le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_left P (by omega)))
        ((y a : ℤ) - ((k * P + s : ℕ) - (0 : ℤ)))
      simpa [sub_sub] using this
    · simp only [Nat.cast_zero]
      refine le_of_eq (Finset.sum_eq_zero fun u hu => ?_)
      rw [if_neg]
      intro hdvd
      have hu' := Finset.mem_range.mp hu
      have hya := hy a ha
      have hkP : k * P + P ≤ Q * P := by nlinarith
      have hlt : k * P + s + u < Q * P := by omega
      have hltZ : ((k * P + s + u : ℕ) : ℤ) < ((Q * P : ℕ) : ℤ) := by exact_mod_cast hlt
      have hyZ : ((y a : ℕ) : ℤ) < ((Q * P : ℕ) : ℤ) := by exact_mod_cast hya
      push_cast at hltZ hyZ
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
        rw [abs_lt]; push_cast; constructor <;> nlinarith [(y a).cast_nonneg (α := ℤ), s.cast_nonneg (α := ℤ),
          u.cast_nonneg (α := ℤ), k.cast_nonneg (α := ℤ), P.cast_nonneg (α := ℤ)])
      have heq : y a = k * P + (s + u) := by push_cast at h0; omega
      apply hcell
      rw [heq, show k * P + (s + u) = (s + u) + P * k by ring, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
  unfold smooth
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  calc (1 / W : ℝ) * ∑ s ∈ range W, win A y (Q * P) ((k * P + s : ℕ) - (0 : ℤ)) (P - W)
      ≤ (1 / W : ℝ) * ∑ s ∈ range W, ((A.filter fun a => y a / P = k).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwin) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

end Windows

/-- The trapezoid coefficient `c(h) = G_L(h) G_W(h) e(h · off / R) / (R W)`. -/
noncomputable def coef (R W L : ℕ) (off : ℤ) (h : ℕ) : ℂ :=
  (1 / ((R : ℂ) * W)) * GG R L h * GG R W h * ee ((h : ℝ) * off / R)

lemma norm_coef (R W L : ℕ) (off : ℤ) (h : ℕ) :
    ‖coef R W L off h‖ = ‖GG R L h‖ * ‖GG R W h‖ / (R * W) := by
  unfold coef
  rw [norm_mul, norm_mul, norm_mul, norm_ee, norm_div, norm_one, norm_mul]
  simp only [Complex.norm_natCast]
  ring

lemma coef_zero (R W L : ℕ) (hR : 0 < R) (hW : 0 < W) (off : ℤ) :
    coef R W L off 0 = (L : ℂ) / R := by
  unfold coef GG
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have : (W : ℂ) ≠ 0 := by exact_mod_cast hW.ne'
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp

/-- `‖c h‖ ≤ min (2/Q) (1/(2d))` and `‖c h‖ ≤ R / (4 W d²)`, `d = min h (R - h)`. -/
lemma norm_coef_le (Q P W L : ℕ) (hQ : 0 < Q) (hP : 0 < P) (hW : 0 < W) (hL : L ≤ 2 * P)
    (off : ℤ) (h : ℕ) (hh : 0 < h) (hhR : h < Q * P) :
    ‖coef (Q * P) W L off h‖ ≤ min (2 / (Q : ℝ)) (1 / (2 * (min h (Q * P - h) : ℕ))) ∧
      ‖coef (Q * P) W L off h‖ ≤ (Q * P : ℕ) / (4 * W * ((min h (Q * P - h) : ℕ) : ℝ) ^ 2) := by
  rw [norm_coef]
  have hR : (0 : ℝ) < (Q * P : ℕ) := by exact_mod_cast Nat.mul_pos hQ hP
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hd : (0 : ℝ) < (min h (Q * P - h) : ℕ) := by exact_mod_cast (by omega : 0 < min h (Q * P - h))
  set d : ℝ := ((min h (Q * P - h) : ℕ) : ℝ)
  have gL1 := norm_geom_le_card (Q * P) L h
  have gL2 := norm_geom_le (Q * P) L h hh hhR
  have gW1 := norm_geom_le_card (Q * P) W h
  have gW2 := norm_geom_le (Q * P) W h hh hhR
  unfold GG
  set gL := ‖∑ u ∈ range L, ee (-((h : ℝ) * u / (Q * P : ℕ)))‖
  set gW := ‖∑ u ∈ range W, ee (-((h : ℝ) * u / (Q * P : ℕ)))‖
  have h0L : 0 ≤ gL := norm_nonneg _
  have h0W : 0 ≤ gW := norm_nonneg _
  have hLR : (L : ℝ) ≤ 2 * P := by exact_mod_cast hL
  have hQPc : ((Q * P : ℕ) : ℝ) = Q * P := by push_cast; ring
  refine ⟨le_min ?_ ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    calc gL * gW ≤ L * W := mul_le_mul gL1 gW1 h0W (by positivity)
      _ ≤ (2 * P) * W := by gcongr
      _ = 2 / Q * ((Q * P : ℕ) * W) := by rw [hQPc]; field_simp
  · rw [div_le_iff₀ (by positivity)]
    calc gL * gW ≤ ((Q * P : ℕ) / (2 * d)) * W := mul_le_mul gL2 gW1 h0W (by positivity)
      _ = 1 / (2 * d) * ((Q * P : ℕ) * W) := by field_simp
  · rw [div_le_iff₀ (by positivity)]
    calc gL * gW ≤ ((Q * P : ℕ) / (2 * d)) * ((Q * P : ℕ) / (2 * d)) :=
          mul_le_mul gL2 gW2 h0W (by positivity)
      _ = (Q * P : ℕ) / (4 * W * d ^ 2) * ((Q * P : ℕ) * W) := by field_simp; ring

/-- The harmonic bound `∑_{j < P} g j ≤ (2 + (1 + log P)/2)/Q`, `g 0 = 2/Q`, `g j = 1/(2Qj)`. -/
lemma sum_g_le (Q P : ℕ) (hQ : 0 < Q) (hP : 0 < P) :
    ∑ j ∈ range P, (if j = 0 then 2 / (Q : ℝ) else 1 / (2 * Q * j)) ≤
      (2 + (1 + Real.log P) / 2) / Q := by
  obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
  rw [Finset.sum_range_succ', if_pos rfl]
  simp only [Nat.succ_ne_zero, if_false]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : ∑ i ∈ range P', (1 : ℝ) / (2 * Q * ((i + 1 : ℕ) : ℝ)) =
      (1 / (2 * Q)) * (harmonic P' : ℝ) := by
    rw [harmonic]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hH]
  have h1 := harmonic_le_one_add_log P'
  have h2 : Real.log P' ≤ Real.log ((P' + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos P' with h0 | h0
    · subst h0; simp
    · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
  have : (1 / (2 * Q)) * (harmonic P' : ℝ) ≤ (1 / (2 * Q)) * (1 + Real.log ((P' + 1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc (1 / (2 * Q)) * (harmonic P' : ℝ) + 2 / Q
      ≤ (1 / (2 * Q)) * (1 + Real.log ((P' + 1 : ℕ) : ℝ)) + 2 / Q := by linarith
    _ = _ := by field_simp; ring

/-- **The class sums.**  For `r < Q`, `∑_{j < P, r + Q j ≠ 0} min (2/Q) (1/(2 d)) ≤ (5 + log P)/Q`. -/
lemma class_sum_le (Q P : ℕ) (hQ : 0 < Q) (hP : 0 < P) (r : ℕ) (hr : r < Q) :
    ∑ j ∈ range P, (if r + Q * j = 0 then 0 else
      min (2 / (Q : ℝ)) (1 / (2 * (min (r + Q * j) (Q * P - (r + Q * j)) : ℕ))))
      ≤ (5 + Real.log P) / Q := by
  let g : ℕ → ℝ := fun j => if j = 0 then 2 / (Q : ℝ) else 1 / (2 * Q * j)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hg0 : ∀ j, 0 ≤ g j := by intro j; simp only [g]; split_ifs <;> positivity
  have hpt : ∀ j ∈ range P, (if r + Q * j = 0 then 0 else
      min (2 / (Q : ℝ)) (1 / (2 * (min (r + Q * j) (Q * P - (r + Q * j)) : ℕ))))
      ≤ g j + g (P - 1 - j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs with h0
    · exact add_nonneg (hg0 _) (hg0 _)
    have hlt : r + Q * j < Q * P := by nlinarith
    rcases le_total (r + Q * j) (Q * P - (r + Q * j)) with hle | hle
    · rw [min_eq_left hle]
      refine le_trans ?_ (le_add_of_nonneg_right (hg0 _))
      simp only [g]
      split_ifs with hj0
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans ?_
        have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (Q : ℝ) * j ≤ ((r + Q * j : ℕ) : ℝ) := by push_cast; linarith [(r.cast_nonneg : (0:ℝ) ≤ r)]
        nlinarith
    · rw [min_eq_right hle]
      refine le_trans ?_ (le_add_of_nonneg_left (hg0 _))
      simp only [g]
      split_ifs with hj0
      · exact min_le_left _ _
      · refine (min_le_right _ _).trans ?_
        have hjpos : (0 : ℝ) < ((P - 1 - j : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
        have hpos : (0 : ℝ) < ((Q * P - (r + Q * j) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < Q * P - (r + Q * j))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hge : Q * (P - 1 - j) ≤ Q * P - (r + Q * j) := by
          have : Q * (P - 1 - j) + Q * j + Q = Q * P := by
            rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
          omega
        have : (Q : ℝ) * ((P - 1 - j : ℕ) : ℝ) ≤ ((Q * P - (r + Q * j) : ℕ) : ℝ) := by
          exact_mod_cast hge
        nlinarith
  calc _ ≤ ∑ j ∈ range P, (g j + g (P - 1 - j)) := Finset.sum_le_sum hpt
    _ = 2 * ∑ j ∈ range P, g j := by
        rw [Finset.sum_add_distrib, Finset.sum_range_reflect g P]; ring
    _ ≤ 2 * ((2 + (1 + Real.log P) / 2) / Q) := by
        have := sum_g_le Q P hQ hP
        simp only [g] at this ⊢
        linarith
    _ = (5 + Real.log P) / Q := by field_simp; ring

/-- **Folding `h ↔ R - h`.** -/
lemma fold_sum (R : ℕ) (F G : ℕ → ℝ) (hF : ∀ h, 0 ≤ F h) (hG : ∀ h, 0 ≤ G h)
    (hsym : ∀ h, 0 < h → h < R → G (R - h) = G h) :
    ∑ h ∈ (range R).erase 0, F (min h (R - h)) * G h ≤ 2 * ∑ h ∈ Icc 1 (R / 2), F h * G h := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun h => h ≤ R / 2)]
  have h1 : ∑ h ∈ ((range R).erase 0).filter (fun h => h ≤ R / 2), F (min h (R - h)) * G h
      ≤ ∑ h ∈ Icc 1 (R / 2), F h * G h := by
    apply le_of_eq_of_le (b := ∑ h ∈ ((range R).erase 0).filter (fun h => h ≤ R / 2), F h * G h)
    · refine Finset.sum_congr rfl fun h hh => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      rw [min_eq_left (by omega)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => mul_nonneg (hF h) (hG h)
      intro h hh
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      simp only [Finset.mem_Icc]; omega
  have h2 : ∑ h ∈ ((range R).erase 0).filter (fun h => ¬ h ≤ R / 2), F (min h (R - h)) * G h
      ≤ ∑ h ∈ Icc 1 (R / 2), F h * G h := by
    set S := ((range R).erase 0).filter (fun h => ¬ h ≤ R / 2)
    have hinj : Set.InjOn (fun h => R - h) S := by
      intro a ha b hb hab
      simp only [S, Finset.coe_filter, Finset.mem_erase, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only at hab; omega
    calc ∑ h ∈ S, F (min h (R - h)) * G h = ∑ h ∈ S, F (R - h) * G (R - h) := by
          refine Finset.sum_congr rfl fun h hh => ?_
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
          rw [min_eq_right (by omega), hsym h (by omega) hh.1.2]
      _ = ∑ h ∈ S.image (fun h => R - h), F h * G h := (Finset.sum_image (f := fun h => F h * G h) hinj).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ => mul_nonneg (hF h) (hG h)
          intro h hh
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh
          simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hg
          simp only [Finset.mem_Icc]; omega
  linarith

/-- `‖e(s) - e(t)‖ ≤ 2π |s - t|`. -/
lemma norm_ee_sub_ee_le (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * Real.pi * |s - t| := by
  have e : ee s - ee t = ee t * (ee (s - t) - 1) := by
    rw [mul_sub, ← ee_add]; ring_nf
  rw [e, norm_mul, norm_ee, one_mul]
  have hsq := norm_ee_sub_one_sq (s - t)
  have hsin := Real.abs_sin_le_abs (x := Real.pi * (s - t))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  have h0 : 0 ≤ 2 * Real.pi * |s - t| := by positivity
  rw [← abs_of_nonneg (norm_nonneg (ee (s - t) - 1)), ← abs_of_nonneg h0]
  apply sq_le_sq.mp
  rw [hsq, mul_pow, mul_pow]
  have : Real.sin (Real.pi * (s - t)) ^ 2 ≤ (Real.pi * |s - t|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith [this]

/-- **Rounding to the grid.**  With `y = ⌊R x⌋₊`, `‖T h - S h‖ ≤ 2π h N / R`. -/
lemma norm_TT_sub_le {ι : Type*} (A : Finset ι) (x : ι → ℝ) (hx0 : ∀ a ∈ A, 0 ≤ x a)
    (R : ℕ) (hR : 0 < R) (h : ℕ) :
    ‖TT A (fun a => ⌊(R : ℝ) * x a⌋₊) R h - ∑ a ∈ A, ee (h * x a)‖ ≤
      2 * Real.pi * h * A.card / R := by
  unfold TT
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hpt : ∀ a ∈ A, ‖ee ((h : ℝ) * (⌊(R : ℝ) * x a⌋₊ : ℕ) / R) - ee (h * x a)‖ ≤
      2 * Real.pi * h / R := by
    intro a ha
    refine (norm_ee_sub_ee_le _ _).trans ?_
    have hfl := Nat.floor_le (mul_nonneg hR0.le (hx0 a ha))
    have hfl2 := Nat.lt_floor_add_one ((R : ℝ) * x a)
    have : |(h : ℝ) * (⌊(R : ℝ) * x a⌋₊ : ℕ) / R - h * x a| ≤ h / R := by
      rw [abs_le]
      have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      constructor
      · rw [show (h : ℝ) * (⌊(R : ℝ) * x a⌋₊ : ℕ) / R - h * x a =
          (h / R) * ((⌊(R : ℝ) * x a⌋₊ : ℕ) - R * x a) by field_simp]
        have : (h : ℝ) / R * (-1) ≤ (h / R) * ((⌊(R : ℝ) * x a⌋₊ : ℕ) - R * x a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      · rw [show (h : ℝ) * (⌊(R : ℝ) * x a⌋₊ : ℕ) / R - h * x a =
          (h / R) * ((⌊(R : ℝ) * x a⌋₊ : ℕ) - R * x a) by field_simp]
        have : (h / R) * ((⌊(R : ℝ) * x a⌋₊ : ℕ) - R * x a) ≤ (h : ℝ) / R * 0 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : (0 : ℝ) ≤ h / R := by positivity
        linarith
    calc 2 * Real.pi * |(h : ℝ) * (⌊(R : ℝ) * x a⌋₊ : ℕ) / R - h * x a|
        ≤ 2 * Real.pi * (h / R) := by gcongr
      _ = 2 * Real.pi * h / R := by ring
  calc _ ≤ ∑ a ∈ A, 2 * Real.pi * h / R := Finset.sum_le_sum hpt
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma TT_reflect {ι : Type*} (A : Finset ι) (y : ι → ℕ) (R h : ℕ) (hR : 0 < R) (hh : h ≤ R) :
    ‖TT A y R (R - h)‖ = ‖TT A y R h‖ := by
  have : TT A y R (R - h) = (starRingEnd ℂ) (TT A y R h) := by
    unfold TT
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [← ee_neg, show (((R - h : ℕ) : ℝ) * y a / R) = -((h : ℝ) * y a / R) + ((y a : ℤ) : ℝ) by
      rw [Nat.cast_sub hh]; push_cast; field_simp; ring, ee_add, ee_intCast, mul_one]
  rw [this, Complex.norm_conj]

/-- **One trapezoid family.**  Variance of the trapezoid counts about their mean. -/
theorem smooth_variance_le {ι : Type*} (A : Finset ι) (x : ι → ℝ) (hx0 : ∀ a ∈ A, 0 ≤ x a)
    (Q P W L : ℕ) (hQ : 0 < Q) (hP : 0 < P) (hW : 0 < W) (hL : L ≤ 2 * P) (off : ℤ) :
    ∑ k ∈ range Q, (smooth A (fun a => ⌊((Q * P : ℕ) : ℝ) * x a⌋₊) (Q * P) P W L off k
        - L * A.card / (Q * P : ℕ)) ^ 2 ≤
      (5 + Real.log P) *
        (4 * ∑ h ∈ Icc 1 (Q * P / 2), min (2 / (Q : ℝ)) (1 / h) * ‖∑ a ∈ A, ee (h * x a)‖ ^ 2
          + 20 * (A.card : ℝ) ^ 2 / W) := by
  set R := Q * P with hRdef
  have hR : 0 < R := Nat.mul_pos hQ hP
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  set y : ι → ℕ := fun a => ⌊(R : ℝ) * x a⌋₊ with hy
  set N : ℝ := (A.card : ℝ)
  set S : ℕ → ℂ := fun h => ∑ a ∈ A, ee (h * x a)
  set E := ∑ h ∈ Icc 1 (R / 2), min (2 / (Q : ℝ)) (1 / h) * ‖S h‖ ^ 2
  have hT0 : TT A y R 0 = (A.card : ℂ) := by
    unfold TT; simp [ee_zero]
  -- step 1: Fourier + aliasing
  have hM : ∀ r < Q, ∑ j ∈ range P,
      (if r + Q * j = 0 then 0 else ‖coef R W L off (r + Q * j)‖) ≤ (5 + Real.log P) / Q := by
    intro r hr
    refine le_trans (Finset.sum_le_sum fun j hj => ?_) (class_sum_le Q P hQ hP r hr)
    split_ifs with h0
    · exact le_refl _
    · have hj := Finset.mem_range.mp hj
      exact (norm_coef_le Q P W L hQ hP hW hL off (r + Q * j) (by omega) (by nlinarith)).1
  have halias := sum_norm_sq_alias Q P hQ hP (coef R W L off) (TT A y R) _ hM
  have hlhs : ∀ k ∈ range Q,
      (smooth A y R P W L off k - L * A.card / R) ^ 2 =
      ‖(∑ h ∈ range R, coef R W L off h * TT A y R h * ee (-((h : ℝ) * k / Q))) -
        coef R W L off 0 * TT A y R 0‖ ^ 2 := by
    intro k _
    have hf : (smooth A y R P W L off k : ℂ) =
        ∑ h ∈ range R, coef R W L off h * TT A y R h * ee (-((h : ℝ) * k / Q)) :=
      smooth_fourier A y Q P W L hQ hP off k
    rw [← hf, coef_zero R W L hR hW off, hT0]
    rw [show ((smooth A y R P W L off k : ℝ) : ℂ) - (L : ℂ) / R * (A.card : ℂ) =
      ((smooth A y R P W L off k - L * A.card / R : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl hlhs]
  refine halias.trans ?_
  have hQM : (Q : ℝ) * ((5 + Real.log P) / Q) = 5 + Real.log P := by field_simp
  rw [hQM]
  have hlog : 0 ≤ 5 + Real.log P := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP); linarith
  refine mul_le_mul_of_nonneg_left ?_ hlog
  -- step 2: fold and rounding
  let F : ℕ → ℝ := fun d => min (min (2 / (Q : ℝ)) (1 / (2 * (d : ℝ)))) ((R : ℝ) / (4 * W * (d : ℝ) ^ 2))
  let G : ℕ → ℝ := fun h => ‖TT A y R h‖ ^ 2
  have hF0 : ∀ d, 0 ≤ F d := fun d => le_min (le_min (by positivity) (by positivity)) (by positivity)
  have hstep : ∑ h ∈ (range R).erase 0, ‖coef R W L off h‖ * ‖TT A y R h‖ ^ 2 ≤
      ∑ h ∈ (range R).erase 0, F (min h (R - h)) * G h := by
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' := Finset.mem_erase.mp hh
    have hb := norm_coef_le Q P W L hQ hP hW hL off h (Nat.pos_of_ne_zero hh'.1)
      (Finset.mem_range.mp hh'.2)
    exact mul_le_mul_of_nonneg_right (le_min hb.1 hb.2) (by positivity)
  have hfold := fold_sum R F G hF0 (fun h => by positivity)
    (fun h _ hhR => by simp only [G]; rw [TT_reflect A y R h hR hhR.le])
  have hpt : ∀ h ∈ Icc 1 (R / 2), F h * G h ≤
      2 * (min (2 / (Q : ℝ)) (1 / h) * ‖S h‖ ^ 2) + 2 * Real.pi ^ 2 * N ^ 2 / (W * R) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hhpos : (0 : ℝ) < h := by exact_mod_cast hh1
    have hround := norm_TT_sub_le A x hx0 R hR h
    have hG : G h ≤ 2 * ‖S h‖ ^ 2 + 2 * ‖TT A y R h - S h‖ ^ 2 := by
      simp only [G]
      have := norm_add_le (S h) (TT A y R h - S h)
      rw [add_sub_cancel] at this
      have h2 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [sq_nonneg (‖S h‖ - ‖TT A y R h - S h‖)]
    have hF1 : F h ≤ min (2 / (Q : ℝ)) (1 / h) := by
      refine (min_le_left _ _).trans (min_le_min_left _ ?_)
      exact one_div_le_one_div_of_le hhpos (by linarith)
    have hF2 : F h ≤ (R : ℝ) / (4 * W * (h : ℝ) ^ 2) := min_le_right _ _
    have hd2 : ‖TT A y R h - S h‖ ^ 2 ≤ (2 * Real.pi * h * N / R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hround 2
    calc F h * G h ≤ F h * (2 * ‖S h‖ ^ 2 + 2 * ‖TT A y R h - S h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hG (hF0 h)
      _ = 2 * (F h * ‖S h‖ ^ 2) + 2 * (F h * ‖TT A y R h - S h‖ ^ 2) := by ring
      _ ≤ 2 * (min (2 / (Q : ℝ)) (1 / h) * ‖S h‖ ^ 2) +
            2 * ((R : ℝ) / (4 * W * (h : ℝ) ^ 2) * (2 * Real.pi * h * N / R) ^ 2) := by
          gcongr
      _ = 2 * (min (2 / (Q : ℝ)) (1 / h) * ‖S h‖ ^ 2) + 2 * Real.pi ^ 2 * N ^ 2 / (W * R) := by
          field_simp; ring
  have hsumpt := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul] at hsumpt
  have hcard : ((R / 2 + 1 - 1 : ℕ) : ℝ) ≤ R / 2 := by
    rw [Nat.add_sub_cancel]
    have := Nat.div_mul_le_self R 2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast this
  have hpi : Real.pi ^ 2 ≤ 10 := by
    have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have herr : ((R / 2 + 1 - 1 : ℕ) : ℝ) * (2 * Real.pi ^ 2 * N ^ 2 / (W * R)) ≤ 10 * N ^ 2 / W := by
    calc ((R / 2 + 1 - 1 : ℕ) : ℝ) * (2 * Real.pi ^ 2 * N ^ 2 / (W * R))
        ≤ (R / 2) * (2 * 10 * N ^ 2 / (W * R)) := by
          apply mul_le_mul hcard _ (by positivity) (by positivity)
          gcongr
      _ = 10 * N ^ 2 / W := by field_simp
  calc _ ≤ ∑ h ∈ (range R).erase 0, F (min h (R - h)) * G h := hstep
    _ ≤ 2 * ∑ h ∈ Icc 1 (R / 2), F h * G h := hfold
    _ ≤ 2 * (2 * E + 10 * N ^ 2 / W) := by
        have : ∑ h ∈ Icc 1 (R / 2), F h * G h ≤ 2 * E + 10 * N ^ 2 / W := by
          simp only [E]; linarith
        linarith
    _ = 4 * E + 20 * N ^ 2 / W := by ring

/-- **The cell sieve.**  `N` points in `[0, 1)`, `Q` cells, any `1 ≤ W ≤ P`. -/
theorem cell_sieve {ι : Type*} (A : Finset ι) (x : ι → ℝ) (hx0 : ∀ a ∈ A, 0 ≤ x a)
    (hx1 : ∀ a ∈ A, x a < 1) (Q P W : ℕ) (hQ : 0 < Q) (hW : 0 < W) (hWP : W ≤ P) :
    ∑ k ∈ range Q, (((A.filter fun a => ⌊(Q : ℝ) * x a⌋₊ = k).card : ℝ) - A.card / Q) ^ 2 ≤
      (30 + 6 * Real.log P) *
          (4 * ∑ h ∈ Icc 1 (Q * P / 2), min (2 / (Q : ℝ)) (1 / h) *
              ‖∑ a ∈ A, ee (h * x a)‖ ^ 2 + 20 * (A.card : ℝ) ^ 2 / W)
        + 3 * Q * ((A.card : ℝ) * W / (Q * P)) ^ 2 := by
  classical
  have hP : 0 < P := lt_of_lt_of_le hW hWP
  have hR : 0 < Q * P := Nat.mul_pos hQ hP
  have hR0 : (0 : ℝ) < (Q * P : ℕ) := by exact_mod_cast hR
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  set y : ι → ℕ := fun a => ⌊((Q * P : ℕ) : ℝ) * x a⌋₊ with hy
  set N : ℝ := (A.card : ℝ)
  set B := (5 + Real.log P) *
        (4 * ∑ h ∈ Icc 1 (Q * P / 2), min (2 / (Q : ℝ)) (1 / h) * ‖∑ a ∈ A, ee (h * x a)‖ ^ 2
          + 20 * (A.card : ℝ) ^ 2 / W)
  have hcell : ∀ k, (A.filter fun a => ⌊(Q : ℝ) * x a⌋₊ = k) = A.filter fun a => y a / P = k := by
    intro k
    refine Finset.filter_congr fun a ha => ?_
    simp only [hy]
    rw [← Nat.floor_div_natCast]
    have : ((Q * P : ℕ) : ℝ) * x a / P = Q * x a := by push_cast; field_simp
    rw [this]
  have hyR : ∀ a ∈ A, y a < Q * P := by
    intro a ha
    simp only [hy]
    rw [Nat.floor_lt (mul_nonneg hR0.le (hx0 a ha))]
    have := hx1 a ha
    nlinarith
  set Np : ℕ → ℝ := fun k => smooth A y (Q * P) P W (P + W) W k
  set Nm : ℕ → ℝ := fun k => smooth A y (Q * P) P W (P - W) 0 k
  have hVp := smooth_variance_le A x hx0 Q P W (P + W) hQ hP hW (by omega) W
  have hVm := smooth_variance_le A x hx0 Q P W (P - W) hQ hP hW (by omega) 0
  set e : ℝ := N * W / (Q * P : ℕ)
  have hpt : ∀ k ∈ range Q, (((A.filter fun a => ⌊(Q : ℝ) * x a⌋₊ = k).card : ℝ) - N / Q) ^ 2
      ≤ 3 * ((Np k - (P + W : ℕ) * N / (Q * P : ℕ)) ^ 2 + (Nm k - (P - W : ℕ) * N / (Q * P : ℕ)) ^ 2
        + e ^ 2) := by
    intro k hk
    rw [hcell k]
    have hup := card_cell_le_smooth A y (Q * P) P W k hP hW
    have hlo := smooth_le_card_cell A y Q P W k (Finset.mem_range.mp hk) hW hWP hyR
    set z := ((A.filter fun a => y a / P = k).card : ℝ)
    have hmu : N / Q = P * N / (Q * P : ℕ) := by push_cast; field_simp
    have hcp : ((P + W : ℕ) : ℝ) * N / (Q * P : ℕ) = N / Q + e := by
      rw [hmu]; simp only [e]; push_cast; ring
    have hcm : ((P - W : ℕ) : ℝ) * N / (Q * P : ℕ) = N / Q - e := by
      rw [hmu]; simp only [e]; rw [Nat.cast_sub hWP]; push_cast; ring
    rw [hcp, hcm]
    have h1 : z - N / Q ≤ (Np k - (N / Q + e)) + e := by simp only [Np]; linarith
    have h2 : (Nm k - (N / Q - e)) - e ≤ z - N / Q := by simp only [Nm]; linarith
    rcases le_total 0 (z - N / Q) with h0 | h0
    · nlinarith [sq_nonneg (Np k - (N / Q + e) - e), sq_nonneg (Nm k - (N / Q - e))]
    · nlinarith [sq_nonneg (Nm k - (N / Q - e) + e), sq_nonneg (Np k - (N / Q + e))]
  calc _ ≤ ∑ k ∈ range Q, 3 * ((Np k - (P + W : ℕ) * N / (Q * P : ℕ)) ^ 2 +
        (Nm k - (P - W : ℕ) * N / (Q * P : ℕ)) ^ 2 + e ^ 2) := Finset.sum_le_sum hpt
    _ = 3 * (∑ k ∈ range Q, (Np k - (P + W : ℕ) * N / (Q * P : ℕ)) ^ 2 +
          ∑ k ∈ range Q, (Nm k - (P - W : ℕ) * N / (Q * P : ℕ)) ^ 2 + Q * e ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ ≤ 3 * (B + B + Q * e ^ 2) := by
        gcongr
    _ = (30 + 6 * Real.log P) *
          (4 * ∑ h ∈ Icc 1 (Q * P / 2), min (2 / (Q : ℝ)) (1 / h) *
              ‖∑ a ∈ A, ee (h * x a)‖ ^ 2 + 20 * (A.card : ℝ) ^ 2 / W)
        + 3 * Q * ((A.card : ℝ) * W / (Q * P)) ^ 2 := by
        simp only [B, e, N]; push_cast; ring

end NormalNumbers.BorelClass.CellSieve
