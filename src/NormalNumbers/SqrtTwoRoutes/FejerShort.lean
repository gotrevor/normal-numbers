/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FejerAverage

/-!
# The short-frequency transfer: cutoff `2n`, `n δ ≥ 1` (the two-polynomial argument)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").
`FejerAverage.fejerTransferL1` needs the averaged coefficients up to `H ≈ 1/δ²`; this needs them
only up to `2n` with `n δ ≥ 1`.

* `quad_dev`: for any real coefficient vector `a` on `[0, K)`,
  `|Σ_S |Σ_j a_j e(j(x_S - z))|² - 2^|I| Σ a_j²| ≤ 2 (Σ_(1≤d<K) |C(d)|) Σ a_j²`, where
  `C(d) = Σ_S e(d x_S)` (each pair `(j, k)` is charged to `d = |j - k|`, `FejerAverage.off_sum`).
* `fejerTransferShort`: if `Σ_(1 ≤ d < 2n) |C(d)| ≤ 2^|I| η` with `η ≤ 1/4`, `n ≥ 1` and
  `n δ ≥ 1`, some `x_S` is within `δ` of `z` mod `1`.  Proof: `S(w) = (1 + … + w^(n-1))²` has
  coefficients `s_j` with `Σ s_j = n²` on `2n` slots, so `Σ s_j² ≥ n³/2`; `(1 - w) S(w)` has `n`
  coefficients `+1` and `n` coefficients `-1`; off the arc `|1 - w| ≥ 4δ` (`chord`).  So
  `16δ² (1/2)(n³/2) ≤ (3/2)(2n)`, contradicting `n δ ≥ 1`.
* `AvgDecayShort K` (named, OPEN) and `linear_height_of_avgDecayShort`: the same linear-height
  conclusion as `FejerAverage.linear_height_of_avgDecay`, with frequencies only below
  `32·2^m P` instead of `128·4^m P²`.

**POSITIVE (kernel) transfer, CONDITIONAL edge.**  Independent of `√2`; no independence of phases
is assumed.  `AvgDecayShort` is weaker than `AvgDecay` (fewer frequencies) but still open.
-/

namespace NormalNumbers.SqrtTwoRoutes.FejerShort

open Finset EscapeBlocks EffectiveWitness FejerAverage

/-- Off-diagonal coefficient sizes, `0` at `d = 0`. -/
noncomputable def Gc (I : Finset ℕ) (θ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ‖∑ S ∈ I.powerset, ee ((k : ℝ) * ∑ i ∈ S, θ i)‖

theorem Gc_nonneg (I : Finset ℕ) (θ : ℕ → ℝ) (k : ℕ) : 0 ≤ Gc I θ k := by
  unfold Gc; split_ifs
  · exact le_rfl
  · exact norm_nonneg _

theorem Gc_zero (I : Finset ℕ) (θ : ℕ → ℝ) : Gc I θ 0 = 0 := by simp [Gc]

/-- The chord bound `|e(u) - 1| ≥ 4‖u‖`. -/
theorem chord (u : ℝ) : 4 * dn u ≤ ‖ee u - 1‖ := by
  have h1 := one_sub_cos_ge u
  have h2 := norm_ee_sub_one_sq u
  have h0 : 0 ≤ ‖ee u - 1‖ := norm_nonneg _
  have hd : 0 ≤ dn u := abs_nonneg _
  nlinarith

/-- Weighted squared sum as a real double sum. -/
theorem norm_sq_wsum (a : ℕ → ℝ) (K : ℕ) (u : ℝ) :
    ‖∑ j ∈ range K, (a j : ℂ) * ee (j * u)‖ ^ 2 =
      ∑ j ∈ range K, ∑ k ∈ range K,
        a j * a k * Real.cos (2 * Real.pi * (((j : ℝ) - k) * u)) := by
  set w := ∑ j ∈ range K, (a j : ℂ) * ee (j * u)
  have hw : (‖w‖ ^ 2 : ℝ) = (w * (starRingEnd ℂ) w).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hw, map_sum, sum_mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal,
    show (a j : ℂ) * ee (j * u) * ((a k : ℂ) * (starRingEnd ℂ) (ee (k * u))) =
      ((a j * a k : ℝ) : ℂ) * (ee (j * u) * (starRingEnd ℂ) (ee (k * u))) by push_cast; ring,
    ← ee_neg, ← ee_add, Complex.re_ofReal_mul, re_ee]
  congr 2; ring

/-- One pair `(j, k)` of the expanded square, summed over subsets. -/
theorem pair_dev (I : Finset ℕ) (θ : ℕ → ℝ) (z : ℝ) (j k : ℕ) :
    |∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (((j : ℝ) - k) * (∑ i ∈ S, θ i - z))) -
        2 ^ I.card * (if j = k then 1 else 0)| ≤ Gc I θ (j - k) + Gc I θ (k - j) := by
  by_cases he : j = k
  · subst he
    simp only [sub_self, zero_mul, mul_zero, Real.cos_zero, sum_const, card_powerset,
      if_true, nsmul_eq_mul, mul_one, Nat.sub_self, Gc_zero, add_zero]
    push_cast; simp
  · simp only [he, if_false, mul_zero, sub_zero]
    set d : ℝ := (j : ℝ) - k
    have hre : ∑ S ∈ I.powerset, Real.cos (2 * Real.pi * (d * (∑ i ∈ S, θ i - z))) =
        (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * ∑ i ∈ S, θ i)).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun S _ => ?_
      rw [← ee_add, re_ee]; congr 1; ring
    have hcd : ‖∑ S ∈ I.powerset, ee (d * ∑ i ∈ S, θ i)‖ = Gc I θ (j - k) + Gc I θ (k - j) := by
      rcases lt_or_gt_of_ne he with hlt | hgt
      · have h1 : j - k = 0 := by omega
        have h2 : k - j ≠ 0 := by omega
        simp only [Gc, h1, h2, if_true, if_false, zero_add]
        have : d = -(((k - j : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hlt.le]; ring
        rw [this]
        exact coef_norm_neg I θ _
      · have h1 : k - j = 0 := by omega
        have h2 : j - k ≠ 0 := by omega
        simp only [Gc, h1, h2, if_true, if_false, add_zero]
        rw [Nat.cast_sub hgt.le]
    rw [hre, ← hcd]
    have hb := Complex.abs_re_le_norm (ee (-(d * z)) * ∑ S ∈ I.powerset, ee (d * ∑ i ∈ S, θ i))
    rw [norm_mul, norm_ee, one_mul] at hb
    exact hb

/-- **Quadratic-form deviation.** -/
theorem quad_dev (I : Finset ℕ) (θ : ℕ → ℝ) (z : ℝ) (a : ℕ → ℝ) (K : ℕ) :
    |∑ S ∈ I.powerset, ‖∑ j ∈ range K, (a j : ℂ) * ee (j * (∑ i ∈ S, θ i - z))‖ ^ 2 -
        2 ^ I.card * ∑ j ∈ range K, a j ^ 2| ≤
      2 * (∑ d ∈ range K, Gc I θ d) * ∑ j ∈ range K, a j ^ 2 := by
  set T : ℕ → ℕ → ℝ := fun j k => ∑ S ∈ I.powerset,
    Real.cos (2 * Real.pi * (((j : ℝ) - k) * (∑ i ∈ S, θ i - z))) with hT
  set W : ℕ → ℕ → ℝ := fun j k => Gc I θ (j - k) + Gc I θ (k - j) with hW
  have hexp : ∑ S ∈ I.powerset, ‖∑ j ∈ range K, (a j : ℂ) * ee (j * (∑ i ∈ S, θ i - z))‖ ^ 2 -
      2 ^ I.card * ∑ j ∈ range K, a j ^ 2 =
      ∑ j ∈ range K, ∑ k ∈ range K,
        a j * a k * (T j k - 2 ^ I.card * (if j = k then 1 else 0)) := by
    simp only [norm_sq_wsum]
    rw [sum_comm]
    have h1 : ∀ j ∈ range K, ∑ S ∈ I.powerset, ∑ k ∈ range K,
        a j * a k * Real.cos (2 * Real.pi * (((j : ℝ) - k) * (∑ i ∈ S, θ i - z))) =
        ∑ k ∈ range K, a j * a k * T j k := fun j _ => by
      rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [hT, mul_sum]
    rw [sum_congr rfl h1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, if_pos hj]
    ring
  rw [hexp]
  have hWnn : ∀ j k, 0 ≤ W j k := fun j k => add_nonneg (Gc_nonneg _ _ _) (Gc_nonneg _ _ _)
  have hWsym : ∀ j k, W j k = W k j := fun j k => by simp only [hW]; ring
  calc |∑ j ∈ range K, ∑ k ∈ range K, a j * a k * (T j k - 2 ^ I.card * (if j = k then 1 else 0))|
      ≤ ∑ j ∈ range K, ∑ k ∈ range K, (a j ^ 2 + a k ^ 2) / 2 * W j k := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        have hd := pair_dev I θ z j k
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
    _ ≤ ∑ j ∈ range K, a j ^ 2 * (2 * ∑ d ∈ range K, Gc I θ d) := by
        refine sum_le_sum fun j hj => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (off_sum (Gc I θ) (Gc_nonneg I θ) (Gc_zero I θ) K j (mem_range.1 hj)) (sq_nonneg _)
    _ = 2 * (∑ d ∈ range K, Gc I θ d) * ∑ j ∈ range K, a j ^ 2 := by
        rw [← sum_mul]; ring

theorem Gc_sum (I : Finset ℕ) (θ : ℕ → ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ∑ d ∈ range K, Gc I θ d = ∑ d ∈ Ico 1 K, ‖∑ S ∈ I.powerset, ee ((d : ℝ) * ∑ i ∈ S, θ i)‖ := by
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) hK]
  simp only [Nat.Ico_zero_eq_range, range_one, sum_singleton, Gc_zero, zero_add]
  exact sum_congr rfl fun d hd => by
    simp only [Gc, show d ≠ 0 by have := (mem_Ico.1 hd).1; omega, if_false]

/-- Coefficients of `(1 + w + … + w^(n-1))²`. -/
def sq_coef (n j : ℕ) : ℕ := ((range n ×ˢ range n).filter fun p => p.1 + p.2 = j).card

theorem sq_poly (n : ℕ) (w : ℂ) :
    ∑ j ∈ range (2 * n), ((sq_coef n j : ℝ) : ℂ) * w ^ j = (∑ i ∈ range n, w ^ i) ^ 2 := by
  rw [sq, sum_mul_sum, ← sum_product']
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (2 * n))
    (fun p hp => by
      rw [mem_product, mem_range, mem_range] at hp
      exact mem_range.2 (by omega))]
  refine sum_congr rfl fun j _ => ?_
  rw [sq_coef, show ((((range n ×ˢ range n).filter fun p => p.1 + p.2 = j).card : ℝ) : ℂ) =
    (((range n ×ˢ range n).filter fun p => p.1 + p.2 = j).card : ℂ) by push_cast; rfl,
    ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun p hp => by rw [← (mem_filter.1 hp).2, pow_add]

theorem sq_coef_sum (n : ℕ) : ∑ j ∈ range (2 * n), (sq_coef n j : ℝ) = n ^ 2 := by
  have h := card_eq_sum_card_fiberwise (s := range n ×ˢ range n) (t := range (2 * n))
    (f := fun p : ℕ × ℕ => p.1 + p.2) (fun p hp => by
      simp only [coe_product, Set.mem_prod, coe_range, Set.mem_Iio] at hp ⊢
      omega)
  rw [card_product, card_range] at h
  have : ((n * n : ℕ) : ℝ) = ∑ j ∈ range (2 * n), (sq_coef n j : ℝ) := by
    rw [h]; push_cast; rfl
  rw [← this]; push_cast; ring

theorem sq_coef_sq (n : ℕ) (hn : 0 < n) :
    (n : ℝ) ^ 3 / 2 ≤ ∑ j ∈ range (2 * n), (sq_coef n j : ℝ) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (2 * n)) (f := fun j => (sq_coef n j : ℝ))
  rw [sq_coef_sum, card_range] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast at h
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-- Coefficients of `(1 - w)(1 + … + w^(n-1))²`. -/
noncomputable def diff_coef (n j : ℕ) : ℝ := if j < n then 1 else -1

theorem diff_poly (n : ℕ) (w : ℂ) :
    ∑ j ∈ range (2 * n), ((diff_coef n j : ℝ) : ℂ) * w ^ j =
      (1 - w) * (∑ i ∈ range n, w ^ i) ^ 2 := by
  rw [show 2 * n = n + n by ring, ← sum_range_add_sum_Ico _ (show n ≤ n + n by omega),
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have h1 : ∑ j ∈ range n, ((diff_coef n j : ℝ) : ℂ) * w ^ j = ∑ j ∈ range n, w ^ j :=
    sum_congr rfl fun j hj => by simp [diff_coef, mem_range.1 hj]
  have h2 : ∑ k ∈ range n, ((diff_coef n (n + k) : ℝ) : ℂ) * w ^ (n + k) =
      -(w ^ n * ∑ k ∈ range n, w ^ k) := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [diff_coef, show ¬ (n + k < n) by omega, if_false, pow_add]
    push_cast; ring
  rw [h1, h2, sq, ← mul_assoc, mul_neg_geom_sum]
  ring

theorem diff_coef_sq (n : ℕ) : ∑ j ∈ range (2 * n), diff_coef n j ^ 2 = 2 * n := by
  have : ∀ j ∈ range (2 * n), diff_coef n j ^ 2 = 1 := fun j _ => by
    unfold diff_coef; split_ifs <;> norm_num
  rw [sum_congr rfl this, sum_const, card_range]; simp

/-- **The short-frequency transfer**. -/
theorem fejerTransferShort (I : Finset ℕ) (θ : ℕ → ℝ) (n : ℕ) (η δ z : ℝ) (hn : 0 < n)
    (hδ : 0 < δ) (hnδ : 1 ≤ n * δ)
    (havg : ∑ d ∈ Ico 1 (2 * n), ‖∑ S ∈ I.powerset, ee ((d : ℝ) * ∑ i ∈ S, θ i)‖ ≤
      2 ^ I.card * η) (hη : η ≤ 1 / 4) :
    ∃ S ∈ I.powerset, dn (∑ i ∈ S, θ i - z) < δ := by
  by_contra hcon
  push Not at hcon
  set u : Finset ℕ → ℝ := fun S => ∑ i ∈ S, θ i - z with hu
  have hG : ∑ d ∈ range (2 * n), Gc I θ d ≤ 2 ^ I.card * η := by
    rw [Gc_sum I θ (2 * n) (by omega)]; exact havg
  have h2N : (0 : ℝ) < 2 ^ I.card := by positivity
  have hη0 : 0 ≤ η := by
    have := (sum_nonneg fun d (_ : d ∈ range (2 * n)) => Gc_nonneg I θ d).trans hG
    nlinarith
  set sa : ℕ → ℝ := fun j => (sq_coef n j : ℝ)
  -- polynomial identities at each subset
  have hpS : ∀ S, ∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * u S) =
      (∑ i ∈ range n, ee (u S) ^ i) ^ 2 := fun S => by
    simp only [ee_nat_mul]; exact sq_poly n _
  have hpB : ∀ S, ∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * u S) =
      (1 - ee (u S)) * (∑ i ∈ range n, ee (u S) ^ i) ^ 2 := fun S => by
    simp only [ee_nat_mul]; exact diff_poly n _
  -- off the arc, the difference polynomial dominates
  have hdom : ∀ S ∈ I.powerset, 16 * δ ^ 2 *
      ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * u S)‖ ^ 2 ≤
      ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * u S)‖ ^ 2 := fun S hS => by
    rw [hpS, hpB, norm_mul, mul_pow]
    have hc := (chord (u S))
    have hd := hcon S hS
    have h4 : 4 * δ ≤ ‖1 - ee (u S)‖ := by rw [norm_sub_rev]; linarith
    have : (4 * δ) ^ 2 ≤ ‖1 - ee (u S)‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg ‖(∑ i ∈ range n, ee (u S) ^ i) ^ 2‖]
  have qS := quad_dev I θ z sa (2 * n)
  have qB := quad_dev I θ z (diff_coef n) (2 * n)
  have hs3 := sq_coef_sq n hn
  rw [diff_coef_sq] at qB
  have hsum : 16 * δ ^ 2 * ∑ S ∈ I.powerset,
      ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * u S)‖ ^ 2 ≤
      ∑ S ∈ I.powerset, ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * u S)‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum hdom
  set ES := ∑ S ∈ I.powerset, ‖∑ j ∈ range (2 * n), (sa j : ℂ) * ee (j * u S)‖ ^ 2
  set EB := ∑ S ∈ I.powerset, ‖∑ j ∈ range (2 * n), (diff_coef n j : ℂ) * ee (j * u S)‖ ^ 2
  set Q := ∑ j ∈ range (2 * n), sa j ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hG2 : 2 * ∑ d ∈ range (2 * n), Gc I θ d ≤ 2 ^ I.card / 2 := by nlinarith
  have hlo : 2 ^ I.card * Q / 2 ≤ ES := by
    have := (abs_le.1 qS).1
    have := mul_le_mul_of_nonneg_right hG2 hQ0
    nlinarith
  have hhi : EB ≤ 2 ^ I.card * (3 * n) := by
    have := (abs_le.1 qB).2
    have hn' : (0 : ℝ) ≤ 2 * n := by positivity
    have := mul_le_mul_of_nonneg_right hG2 hn'
    nlinarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hQ : (n : ℝ) ^ 3 / 2 ≤ Q := hs3
  have key : 16 * δ ^ 2 * (2 ^ I.card * ((n : ℝ) ^ 3 / 2) / 2) ≤ 2 ^ I.card * (3 * n) := by
    have h1 : 2 ^ I.card * ((n : ℝ) ^ 3 / 2) / 2 ≤ ES :=
      le_trans (by gcongr) hlo
    nlinarith [sq_nonneg δ]
  have : 4 * ((n : ℝ) * δ) ^ 2 ≤ 3 := by
    have hn0 : (0 : ℝ) < n := by linarith
    have := key
    rw [show 16 * δ ^ 2 * (2 ^ I.card * ((n : ℝ) ^ 3 / 2) / 2) =
        2 ^ I.card * n * (4 * (n * δ) ^ 2) by ring,
      show (2 : ℝ) ^ I.card * (3 * n) = 2 ^ I.card * n * 3 by ring] at this
    exact le_of_mul_le_mul_left this (by positivity)
  nlinarith

/-- **Short-frequency averaged attenuation (named, OPEN).**  As `FejerAverage.AvgDecay`, with the
frequency cutoff `32·2^m P` in place of `128·4^m P²`. -/
def AvgDecayShort (K : ℕ) : Prop :=
  ∀ m P : ℕ, 0 < P → ∃ B, B ≤ K * (m + (Nat.log 2 P + 1)) ∧
    ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m * P) : ℕ),
        ‖∑ S ∈ (Ico B (B + K * (m + (Nat.log 2 P + 1)))).powerset,
          ee ((d : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
      2 ^ (K * (m + (Nat.log 2 P + 1))) * (1 / 4)

theorem avgDecayShort_of_avgDecay {K : ℕ} (h : AvgDecay K) : AvgDecayShort K := by
  intro m P hP
  obtain ⟨B, hB, hs⟩ := h m P hP
  refine ⟨B, hB, le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => norm_nonneg _) hs⟩
  intro d hd
  rw [mem_Ico] at hd ⊢
  refine ⟨hd.1, lt_of_lt_of_le hd.2 ?_⟩
  have h1 : 1 ≤ 2 ^ m * P := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h3 : P ≤ P ^ 2 := by nlinarith
  calc 2 * (16 * 2 ^ m * P) = 32 * (2 ^ m * P) := by ring
    _ ≤ 128 * (4 ^ m * P ^ 2) := by nlinarith
    _ = 128 * 4 ^ m * P ^ 2 := by ring

/-- **Linear height from short-frequency attenuation.** -/
theorem linear_height_of_avgDecayShort {K : ℕ} (hK : AvgDecayShort K) (m P : ℕ) (hP : 0 < P) :
    ∃ F y : ℕ, F &&& (F >>> 1) = 0 ∧ F < 4 ^ (2 * K * (m + (Nat.log 2 P + 1))) ∧ 0 < y ∧
      (∃ k : ℕ, y = 1 + P * k) ∧ (F : ℝ) < y * √2 ∧ (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4 := by
  set T := K * (m + (Nat.log 2 P + 1)) with hT
  obtain ⟨B, hB, havg⟩ := hK m P hP
  have hcard : (Ico B (B + T)).card = T := by rw [Nat.card_Ico]; omega
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hnδ : (1 : ℝ) ≤ ((16 * 2 ^ m * P : ℕ) : ℝ) * (1 / (8 * √2 * 2 ^ m * P)) := by
    push_cast
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [show (16 : ℝ) * 2 ^ m * P * (1 / (8 * √2 * 2 ^ m * P)) = 2 / √2 by field_simp; ring,
      le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨S, hS, hdn⟩ := fejerTransferShort (Ico B (B + T))
    (fun j => ((4 ^ j : ℕ) : ℝ) / (P * √2)) (16 * 2 ^ m * P) (1 / 4) (1 / (8 * √2 * 2 ^ m * P))
    ((1 - 1 / (4 * 2 ^ m * √2) / 2) / P) (by positivity) (by positivity) hnδ
    (by rw [hcard]; exact havg) le_rfl
  obtain ⟨F, y, hfib, -, hFt, hy, hk, hlo, hhi⟩ := witness_of_hit P m B (B + T) hP S hS hdn
  refine ⟨F, y, hfib, hFt.trans_le (Nat.pow_le_pow_right (by norm_num) ?_), hy, hk, hlo, hhi⟩
  rw [mul_assoc, two_mul]; omega

end NormalNumbers.SqrtTwoRoutes.FejerShort
