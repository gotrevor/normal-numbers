/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FejerShort

/-!
# The short-frequency transfer for an arbitrary finite support

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`FejerShort.fejerTransferShort` is stated for the `2^|I|` subset-sum points of `I`.  Nothing in
the argument uses that structure: here the points are `x u` for `u` in an arbitrary nonempty
finite index set `U`, with mass `#U`.  `fejerTransferGen`: if
`∑_(1 ≤ d < 2n) |∑_U e(d x_u)| ≤ #U · η` with `η ≤ 1/4`, `n ≥ 1`, `n δ ≥ 1`, then for EVERY
center `z` some `x_u` lies within `δ` of `z` mod 1.  The intended use is a filtered support
(subset sums whose numerator is prime), whose coefficients have no product formula.
-/

namespace NormalNumbers.SqrtTwoRoutes.FejerGeneral

open Finset EscapeBlocks EffectiveWitness FejerAverage FejerShort

variable {ι : Type*}

/-- Off-diagonal coefficient sizes, `0` at `d = 0`. -/
noncomputable def Gg (U : Finset ι) (x : ι → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ‖∑ u ∈ U, ee ((k : ℝ) * x u)‖

theorem Gg_nonneg (U : Finset ι) (x : ι → ℝ) (k : ℕ) : 0 ≤ Gg U x k := by
  unfold Gg; split_ifs
  · exact le_rfl
  · exact norm_nonneg _

theorem Gg_zero (U : Finset ι) (x : ι → ℝ) : Gg U x 0 = 0 := by simp [Gg]

theorem coef_norm_neg_gen (U : Finset ι) (x : ι → ℝ) (d : ℝ) :
    ‖∑ u ∈ U, ee (-d * x u)‖ = ‖∑ u ∈ U, ee (d * x u)‖ := by
  have e : ∀ u, ee (-d * x u) = (starRingEnd ℂ) (ee (d * x u)) := fun u => by
    rw [← ee_neg]; ring_nf
  simp only [e]
  rw [← map_sum, Complex.norm_conj]

theorem pair_dev_gen (U : Finset ι) (x : ι → ℝ) (z : ℝ) (j k : ℕ) :
    |∑ u ∈ U, Real.cos (2 * Real.pi * (((j : ℝ) - k) * (x u - z))) -
        U.card * (if j = k then 1 else 0)| ≤ Gg U x (j - k) + Gg U x (k - j) := by
  by_cases he : j = k
  · subst he
    simp [Gg_zero]
  · simp only [he, if_false, mul_zero, sub_zero]
    set d : ℝ := (j : ℝ) - k
    have hre : ∑ u ∈ U, Real.cos (2 * Real.pi * (d * (x u - z))) =
        (ee (-(d * z)) * ∑ u ∈ U, ee (d * x u)).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [← ee_add, re_ee]; congr 1; ring
    have hcd : ‖∑ u ∈ U, ee (d * x u)‖ = Gg U x (j - k) + Gg U x (k - j) := by
      rcases lt_or_gt_of_ne he with hlt | hgt
      · have h1 : j - k = 0 := by omega
        have h2 : k - j ≠ 0 := by omega
        simp only [Gg, h1, h2, if_true, if_false, zero_add]
        have : d = -(((k - j : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hlt.le]; ring
        rw [this]
        exact coef_norm_neg_gen U x _
      · have h1 : k - j = 0 := by omega
        have h2 : j - k ≠ 0 := by omega
        simp only [Gg, h1, h2, if_true, if_false, add_zero]
        rw [Nat.cast_sub hgt.le]
    rw [hre, ← hcd]
    have hb := Complex.abs_re_le_norm (ee (-(d * z)) * ∑ u ∈ U, ee (d * x u))
    rw [norm_mul, norm_ee, one_mul] at hb
    exact hb

/-- **Quadratic-form deviation, arbitrary support.** -/
theorem quad_dev_gen (U : Finset ι) (x : ι → ℝ) (z : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    |∑ u ∈ U, ‖∑ j ∈ range K, (a j : ℂ) * ee (j * (x u - z))‖ ^ 2 -
        U.card * ∑ j ∈ range K, a j ^ 2| ≤
      2 * (∑ d ∈ range K, Gg U x d) * ∑ j ∈ range K, a j ^ 2 := by
  set T : ℕ → ℕ → ℝ := fun j k => ∑ u ∈ U,
    Real.cos (2 * Real.pi * (((j : ℝ) - k) * (x u - z))) with hT
  set W : ℕ → ℕ → ℝ := fun j k => Gg U x (j - k) + Gg U x (k - j) with hW
  have hexp : ∑ u ∈ U, ‖∑ j ∈ range K, (a j : ℂ) * ee (j * (x u - z))‖ ^ 2 -
      U.card * ∑ j ∈ range K, a j ^ 2 =
      ∑ j ∈ range K, ∑ k ∈ range K,
        a j * a k * (T j k - U.card * (if j = k then 1 else 0)) := by
    simp only [norm_sq_wsum]
    rw [sum_comm]
    have h1 : ∀ j ∈ range K, ∑ u ∈ U, ∑ k ∈ range K,
        a j * a k * Real.cos (2 * Real.pi * (((j : ℝ) - k) * (x u - z))) =
        ∑ k ∈ range K, a j * a k * T j k := fun j _ => by
      rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [hT, mul_sum]
    rw [sum_congr rfl h1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hj]
    ring
  rw [hexp]
  have hWsym : ∀ j k, W j k = W k j := fun j k => by simp only [hW]; ring
  calc |∑ j ∈ range K, ∑ k ∈ range K, a j * a k * (T j k - U.card * (if j = k then 1 else 0))|
      ≤ ∑ j ∈ range K, ∑ k ∈ range K, (a j ^ 2 + a k ^ 2) / 2 * W j k := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have hd := pair_dev_gen U x z j k
        have hab : |a j * a k| ≤ (a j ^ 2 + a k ^ 2) / 2 := by
          rw [abs_mul]
          nlinarith [sq_nonneg (|a j| - |a k|), sq_abs (a j), sq_abs (a k)]
        exact mul_le_mul hab hd (abs_nonneg _) (by positivity)
    _ = ∑ j ∈ range K, ∑ k ∈ range K, a j ^ 2 * W j k := by
        have e : ∀ j k, (a j ^ 2 + a k ^ 2) / 2 * W j k =
            a j ^ 2 * W j k / 2 + a k ^ 2 * W j k / 2 :=
          fun j k => by ring
        simp only [e, sum_add_distrib]
        have hswap : ∑ j ∈ range K, ∑ k ∈ range K, a k ^ 2 * W j k / 2 =
            ∑ j ∈ range K, ∑ k ∈ range K, a j ^ 2 * W j k / 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hWsym]
        rw [hswap, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by
          rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ j ∈ range K, a j ^ 2 * (2 * ∑ d ∈ range K, Gg U x d) := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (off_sum (Gg U x) (Gg_nonneg U x) (Gg_zero U x) K j (mem_range.1 hj)) (sq_nonneg _)
    _ = 2 * (∑ d ∈ range K, Gg U x d) * ∑ j ∈ range K, a j ^ 2 := by
        rw [← sum_mul]; ring

theorem Gg_sum (U : Finset ι) (x : ι → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ range K, Gg U x d = ∑ d ∈ Ico 1 K, ‖∑ u ∈ U, ee ((d : ℝ) * x u)‖ := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) hK]
  simp only [Nat.Ico_zero_eq_range, range_one, sum_singleton, Gg_zero, zero_add]
  exact sum_congr rfl fun d hd => by
    simp only [Gg, show d ≠ 0 by have := (mem_Ico.1 hd).1; omega, if_false]

/-- **The short-frequency transfer, arbitrary nonempty finite support**. -/
theorem fejerTransferGen (U : Finset ι) (x : ι → ℝ) (n : ℕ) (η δ z : ℝ) (hU : U.Nonempty)
    (hn : 0 < n) (hδ : 0 < δ) (hnδ : 1 ≤ n * δ)
    (havg : ∑ d ∈ Ico 1 (2 * n), ‖∑ u ∈ U, ee ((d : ℝ) * x u)‖ ≤ U.card * η) (hη : η ≤ 1 / 4) :
    ∃ u ∈ U, dn (x u - z) < δ := by
  by_contra hcon
  push Not at hcon
  set v : ι → ℝ := fun u => x u - z with hv
  have hG : ∑ d ∈ range (2 * n), Gg U x d ≤ U.card * η := by
    rw [Gg_sum U x (2 * n) (by omega)]; exact havg
  have h2N : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hη0 : 0 ≤ η := by
    have := (sum_nonneg fun d (_ : d ∈ range (2 * n)) => Gg_nonneg U x d).trans hG
    nlinarith
  set sa : ℕ → ℝ := fun j => (sq_coef n j : ℝ)
  have hpS : ∀ u, ∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u) =
      (∑ i ∈ range n, ee (v u) ^ i) ^ 2 := fun u => by
    simp only [ee_nat_mul]; exact sq_poly n _
  have hpB : ∀ u, ∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u) =
      (1 - ee (v u)) * (∑ i ∈ range n, ee (v u) ^ i) ^ 2 := fun u => by
    simp only [ee_nat_mul]; exact diff_poly n _
  have hdom : ∀ u ∈ U, 16 * δ ^ 2 *
      ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u)‖ ^ 2 ≤
      ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u)‖ ^ 2 := fun u hu => by
    rw [hpS, hpB, norm_mul, mul_pow]
    have hc := chord (v u)
    have hd := hcon u hu
    have h4 : 4 * δ ≤ ‖1 - ee (v u)‖ := by rw [norm_sub_rev]; linarith
    have : (4 * δ) ^ 2 ≤ ‖1 - ee (v u)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg ‖(∑ i ∈ range n, ee (v u) ^ i) ^ 2‖]
  have qS := quad_dev_gen U x z sa (2 * n)
  have qB := quad_dev_gen U x z (diff_coef n) (2 * n)
  have hs3 := sq_coef_sq n hn
  rw [diff_coef_sq] at qB
  have hsum : 16 * δ ^ 2 * ∑ u ∈ U, ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u)‖ ^ 2 ≤
      ∑ u ∈ U, ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u)‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum hdom
  set ES := ∑ u ∈ U, ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u)‖ ^ 2
  set EB := ∑ u ∈ U, ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u)‖ ^ 2
  set Q := ∑ j ∈ range (2 * n), sa j ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hG2 : 2 * ∑ d ∈ range (2 * n), Gg U x d ≤ U.card / 2 := by nlinarith
  have hlo : U.card * Q / 2 ≤ ES := by
    have := (abs_le.1 qS).1
    have := mul_le_mul_of_nonneg_right hG2 hQ0
    nlinarith
  have hhi : EB ≤ U.card * (3 * n) := by
    have := (abs_le.1 qB).2
    have hn' : (0 : ℝ) ≤ 2 * n := by positivity
    have := mul_le_mul_of_nonneg_right hG2 hn'
    nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : (n : ℝ) ^ 3 / 2 ≤ Q := hs3
  have key : 16 * δ ^ 2 * (U.card * ((n : ℝ) ^ 3 / 2) / 2) ≤ U.card * (3 * n) := by
    have h1 : U.card * ((n : ℝ) ^ 3 / 2) / 2 ≤ ES :=
      le_trans (by gcongr) hlo
    nlinarith [sq_nonneg δ]
  have : 4 * ((n : ℝ) * δ) ^ 2 ≤ 3 := by
    have hn0 : (0 : ℝ) < n := by linarith
    have := key
    rw [show 16 * δ ^ 2 * (U.card * ((n : ℝ) ^ 3 / 2) / 2) =
        U.card * n * (4 * (n * δ) ^ 2) by ring,
      show (U.card : ℝ) * (3 * n) = U.card * n * 3 by ring] at this
    exact le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- Sanity check: the subset-sum case recovers `FejerShort.fejerTransferShort`. -/
theorem recovers_short (I : Finset ℕ) (θ : ℕ → ℝ) (n : ℕ) (η δ z : ℝ) (hn : 0 < n)
    (hδ : 0 < δ) (hnδ : 1 ≤ n * δ)
    (havg : ∑ d ∈ Ico 1 (2 * n), ‖∑ S ∈ I.powerset, ee ((d : ℝ) * ∑ i ∈ S, θ i)‖ ≤
      2 ^ I.card * η) (hη : η ≤ 1 / 4) :
    ∃ S ∈ I.powerset, dn (∑ i ∈ S, θ i - z) < δ :=
  fejerTransferGen I.powerset (fun S => ∑ i ∈ S, θ i) n η δ z ⟨∅, empty_mem_powerset I⟩ hn hδ
    hnδ (by rw [card_powerset]; push_cast; exact havg) hη

theorem norm_geom_le (n : ℕ) (u : ℝ) : ‖∑ i ∈ range n, ee u ^ i‖ ≤ n := by
  calc ‖∑ i ∈ range n, ee u ^ i‖ ≤ ∑ i ∈ range n, ‖ee u ^ i‖ := norm_sum_le _ _
    _ = n := by simp [norm_pow, norm_ee]

open scoped Classical in
/-- **Quantitative transfer**.  Under the hypotheses of `fejerTransferGen`, at least
a `1/(16n)` fraction of the support lies within `δ` of the center:
`#U ≤ 16 n · #{u : ‖x_u - z‖ < δ}`.  Outside the arc the difference polynomial dominates
(`E[|S|²; outside] ≤ 3n/(16δ²) ≤ 3n³/16`), inside `|S|² ≤ n⁴`, and `E|S|² ≥ n³/4`. -/
theorem fejerMassGen (U : Finset ι) (x : ι → ℝ) (n : ℕ) (η δ z : ℝ)
    (hn : 0 < n) (hδ : 0 < δ) (hnδ : 1 ≤ n * δ)
    (havg : ∑ d ∈ Ico 1 (2 * n), ‖∑ u ∈ U, ee ((d : ℝ) * x u)‖ ≤ U.card * η) (hη : η ≤ 1 / 4) :
    (U.card : ℝ) ≤ 16 * n * (U.filter fun u => dn (x u - z) < δ).card := by
  set v : ι → ℝ := fun u => x u - z with hv
  set I := U.filter fun u => dn (x u - z) < δ with hI
  set O := U.filter fun u => ¬ dn (x u - z) < δ with hO
  have hG : ∑ d ∈ range (2 * n), Gg U x d ≤ U.card * η := by
    rw [Gg_sum U x (2 * n) (by omega)]; exact havg
  have hc0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  set sa : ℕ → ℝ := fun j => (sq_coef n j : ℝ)
  have hpS : ∀ u, ∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u) =
      (∑ i ∈ range n, ee (v u) ^ i) ^ 2 := fun u => by
    simp only [ee_nat_mul]; exact sq_poly n _
  have hpB : ∀ u, ∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u) =
      (1 - ee (v u)) * (∑ i ∈ range n, ee (v u) ^ i) ^ 2 := fun u => by
    simp only [ee_nat_mul]; exact diff_poly n _
  set Sq : ι → ℝ := fun u => ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * v u)‖ ^ 2 with hSq
  set Bq : ι → ℝ := fun u =>
    ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * v u)‖ ^ 2 with hBq
  have hdom : ∀ u ∈ O, 16 * δ ^ 2 * Sq u ≤ Bq u := fun u hu => by
    simp only [hSq, hBq]
    rw [hpS, hpB, norm_mul, mul_pow]
    have hc := chord (v u)
    have hd : δ ≤ dn (v u) := by
      have := (mem_filter.1 hu).2; push Not at this; exact this
    have h4 : 4 * δ ≤ ‖1 - ee (v u)‖ := by rw [norm_sub_rev]; linarith
    have : (4 * δ) ^ 2 ≤ ‖1 - ee (v u)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg ‖(∑ i ∈ range n, ee (v u) ^ i) ^ 2‖]
  have hin : ∀ u, Sq u ≤ (n : ℝ) ^ 4 := fun u => by
    simp only [hSq]
    rw [hpS, norm_pow]
    have h := norm_geom_le n (v u)
    have h0 : 0 ≤ ‖∑ i ∈ range n, ee (v u) ^ i‖ := norm_nonneg _
    have : ‖∑ i ∈ range n, ee (v u) ^ i‖ ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith [sq_nonneg (‖∑ i ∈ range n, ee (v u) ^ i‖ ^ 2)]
  have qS := quad_dev_gen U x z sa (2 * n)
  have qB := quad_dev_gen U x z (diff_coef n) (2 * n)
  have hs3 := sq_coef_sq n hn
  rw [diff_coef_sq] at qB
  set Q := ∑ j ∈ range (2 * n), sa j ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hη0 : 0 ≤ U.card * η :=
    (sum_nonneg fun d (_ : d ∈ range (2 * n)) => Gg_nonneg U x d).trans hG
  have hG2 : 2 * ∑ d ∈ range (2 * n), Gg U x d ≤ U.card / 2 := by nlinarith
  have hES : U.card * Q / 2 ≤ ∑ u ∈ U, Sq u := by
    have := (abs_le.1 qS).1
    have := mul_le_mul_of_nonneg_right hG2 hQ0
    simp only [hSq] at *
    nlinarith
  have hEB : ∑ u ∈ U, Bq u ≤ U.card * (3 * n) := by
    have := (abs_le.1 qB).2
    have hn' : (0 : ℝ) ≤ 2 * n := by positivity
    have := mul_le_mul_of_nonneg_right hG2 hn'
    simp only [hBq] at *
    nlinarith
  have hsplitS : ∑ u ∈ U, Sq u = ∑ u ∈ I, Sq u + ∑ u ∈ O, Sq u :=
    (sum_filter_add_sum_filter_not U _ Sq).symm
  have hsplitB : ∑ u ∈ O, Bq u ≤ ∑ u ∈ U, Bq u :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hOut : 16 * δ ^ 2 * ∑ u ∈ O, Sq u ≤ U.card * (3 * n) := by
    rw [mul_sum]; exact (sum_le_sum hdom).trans (hsplitB.trans hEB)
  have hIn : ∑ u ∈ I, Sq u ≤ I.card * (n : ℝ) ^ 4 := by
    have := sum_le_sum fun u (_ : u ∈ I) => hin u
    simpa [sum_const, nsmul_eq_mul] using this
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hQ : (n : ℝ) ^ 3 / 2 ≤ Q := hs3
  -- 16 δ² ≥ 16/n², so the outside mass is at most 3 n³ #U / 16
  have hδn : (1 : ℝ) ≤ n ^ 2 * δ ^ 2 := by nlinarith
  have hOut' : 16 * ∑ u ∈ O, Sq u ≤ 3 * n ^ 3 * U.card := by
    have hO0 : 0 ≤ ∑ u ∈ O, Sq u := sum_nonneg fun _ _ => sq_nonneg _
    have : 16 * ∑ u ∈ O, Sq u ≤ n ^ 2 * (16 * δ ^ 2 * ∑ u ∈ O, Sq u) := by nlinarith
    nlinarith
  have key : (U.card : ℝ) * n ^ 3 / 4 ≤ I.card * n ^ 4 + 3 * n ^ 3 * U.card / 16 := by
    have : (U.card : ℝ) * (n ^ 3 / 2) / 2 ≤ U.card * Q / 2 := by
      have := mul_le_mul_of_nonneg_left hQ hc0; linarith
    nlinarith
  have : (U.card : ℝ) * n ^ 3 ≤ 16 * n * I.card * n ^ 3 := by nlinarith
  have hn3 : (0 : ℝ) < n ^ 3 := by positivity
  nlinarith

end NormalNumbers.SqrtTwoRoutes.FejerGeneral
