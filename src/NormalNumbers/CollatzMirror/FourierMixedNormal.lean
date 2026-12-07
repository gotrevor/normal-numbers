/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeNormal
import NormalNumbers.CollatzMirror.FourierExit
import NormalNumbers.WallRational
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Normality of almost every Collatz mirror in every base `2^i 3^j`, with no cited input

Lane G, lap 11.  Bases `2^a`
(lap 10) and `3^a` (lap 11, `FourierThreeNormal`) are done; this file treats `b = 2^i 3^j` with
`i, j ≥ 1`.

For an integer `K` the lattice walk `F x y = ν̂(K 2^x 3^y)` obeys the step rule
`F(x+1, y+1) = ½F(x, y+1) + ½F(x, y)` (the phase `e(K 2^x 3^y)` is `1`), so the abstract exit
formula `BinomialLocal.exit_formula_of_step` writes `F(x, y)` through the axis values
`ν̂(K 2^{x'})` and `ν̂(K 3^{y'})`.  Every exit weight at `(x, y)` with `x, y ≥ r` is at most
`1/√r` (`choose_div_two_pow_le`), so

    ‖ν̂(K b^m)‖ ≤ (C_K + A_K)/√m,     Σ_{m<N} ‖ν̂(K b^m)‖ ≤ 1 + 2√N (C_K + A_K),

with the uniform axis bounds `C_K ≤ M + 2 v_3(K)` (lap 10) and `A_K ≤ M + v_2(K)` (lap 11).  For
`K = h(b^d - 1)`, `v_2(K) = v_2(h)` and `v_3(K) = v_3(h)` because `6 ∣ b`.  The second moment of
`Σ_{k<N} e(h b^k x)` under `ν` is `O(N^{3/2})`; DEL along `(j+1)^4` gives normality of `ν`-almost
every `x`, and `isNormal_rat_mul_add` passes it to `hMap x = (x + 1)/3`, the mirror.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

theorem exp_int_phase (n : ℤ) : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = 1 := by
  rw [show (2 * Real.pi * Complex.I * ((n : ℝ) : ℂ)) = (n : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- One step of the lattice walk at an integer twist. -/
theorem nuHat_int_lattice_step {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (K : ℤ) (x y : ℕ) :
    nuHat ν ((K : ℝ) * 2 ^ (x + 1) * 3 ^ (y + 1))
      = (1 / 2 : ℂ) * nuHat ν ((K : ℝ) * 2 ^ x * 3 ^ (y + 1))
        + (1 / 2 : ℂ) * nuHat ν ((K : ℝ) * 2 ^ x * 3 ^ y) := by
  rw [nuHat_selfSimilar hν]
  have h2 : (K : ℝ) * 2 ^ (x + 1) * 3 ^ (y + 1) / 2 = K * 2 ^ x * 3 ^ (y + 1) := by ring
  have h6 : (K : ℝ) * 2 ^ (x + 1) * 3 ^ (y + 1) / 6 = ((K * 2 ^ x * 3 ^ y : ℤ) : ℝ) := by
    push_cast; ring
  rw [h2, h6, exp_int_phase]
  push_cast
  ring

/-- **The twisted exit formula.** -/
theorem nuHat_int_exit_formula {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (K : ℤ) (x y : ℕ)
    (hy : 1 ≤ y) :
    nuHat ν ((K : ℝ) * 2 ^ x * 3 ^ y)
      = ∑ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') *
          nuHat ν ((K : ℝ) * 2 ^ x' * 3 ^ 0)
        + ∑ y' ∈ Icc 1 y, (x.choose (y - y') : ℂ) / 2 ^ x * nuHat ν ((K : ℝ) * 2 ^ 0 * 3 ^ y') :=
  BinomialLocal.exit_formula_of_step (fun x y => nuHat ν ((K : ℝ) * 2 ^ x * 3 ^ y))
    (fun x y => nuHat_int_lattice_step hν K x y) x y hy

theorem norm_natCast_div_two_pow (c e : ℕ) : ‖((c : ℂ) / 2 ^ e)‖ = (c : ℝ) / 2 ^ e := by
  have : ((c : ℂ) / 2 ^ e) = (((c : ℝ) / 2 ^ e : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem inv_sqrt_anti {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) : 1 / √(n : ℝ) ≤ 1 / √(r : ℝ) := by
  have h0 : 0 < √(r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  exact one_div_le_one_div_of_le h0 (Real.sqrt_le_sqrt (by exact_mod_cast hrn))

/-- Row exit weight. -/
theorem row_weight_le {x x' y r : ℕ} (hx' : x' < x) (hr : 1 ≤ r) (hry : r ≤ y) :
    ((x - x' - 1).choose (y - 1) : ℝ) / 2 ^ (x - x') ≤ 1 / √(r : ℝ) := by
  set n := x - x' - 1 with hn
  have hxn : x - x' = n + 1 := by omega
  rw [hxn]
  by_cases hk : n < y - 1
  · rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_div]; positivity
  · have h1 := BinomialLocal.choose_div_two_pow_le n (y - 1)
    have h2 : 1 / √((n : ℝ) + 1) ≤ 1 / √(r : ℝ) := by
      have := inv_sqrt_anti (n := n + 1) hr (by omega)
      simpa using this
    have h3 : ((n.choose (y - 1) : ℕ) : ℝ) / 2 ^ (n + 1) =
        (((n.choose (y - 1) : ℕ) : ℝ) / 2 ^ n) / 2 := by rw [pow_succ]; ring
    rw [h3]
    have h4 : 0 ≤ ((n.choose (y - 1) : ℕ) : ℝ) / 2 ^ n := by positivity
    linarith

/-- Column exit weight. -/
theorem col_weight_le {x k r : ℕ} (hr : 1 ≤ r) (hrx : r ≤ x) :
    ((x.choose k : ℕ) : ℝ) / 2 ^ x ≤ 1 / √(r : ℝ) := by
  refine (BinomialLocal.choose_div_two_pow_le x k).trans ?_
  have := inv_sqrt_anti (n := x + 1) hr (by omega)
  simpa using this

/-- **Interior values are `1/√r` times the axis sums.** -/
theorem norm_nuHat_int_le_exit {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (K : ℤ) (x y r : ℕ)
    (hr : 1 ≤ r) (hrx : r ≤ x) (hry : r ≤ y) :
    ‖nuHat ν ((K : ℝ) * 2 ^ x * 3 ^ y)‖ ≤ (1 / √(r : ℝ)) *
      (∑ x' ∈ range x, ‖nuHat ν ((K : ℝ) * 2 ^ x')‖ +
        ∑ y' ∈ range (y + 1), ‖nuHat ν ((K : ℝ) * 3 ^ y')‖) := by
  rw [nuHat_int_exit_formula hν K x y (by omega), mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x' hx' => ?_
    rw [mem_range] at hx'
    rw [norm_mul, pow_zero, mul_one, norm_natCast_div_two_pow]
    exact mul_le_mul_of_nonneg_right (row_weight_le hx' hr hry) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Icc 1 y) (t := range (y + 1))
      (fun y' hy' => by simp only [mem_Icc, mem_range] at hy' ⊢; omega)
      (fun _ _ _ => mul_nonneg (by positivity) (norm_nonneg _)))
    refine sum_le_sum fun y' _ => ?_
    rw [norm_mul, pow_zero, mul_one, norm_natCast_div_two_pow]
    exact mul_le_mul_of_nonneg_right (col_weight_le hr hrx) (norm_nonneg _)

/-- `Σ_{m<N} 1/√(m+1) ≤ 2√N`. -/
theorem sum_inv_sqrt_le : ∀ N : ℕ, ∑ m ∈ range N, 1 / √((m : ℝ) + 1) ≤ 2 * √(N : ℝ)
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ]
    have ih := sum_inv_sqrt_le N
    set a := √(N : ℝ) with ha
    set c := √((N : ℝ) + 1) with hc
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hc0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = N := Real.sq_sqrt (by positivity)
    have hc2 : c ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hkey : 1 / c ≤ 2 * c - 2 * a := by
      rw [div_le_iff₀ hc0]
      nlinarith [sq_nonneg (a - c)]
    have : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    rw [this]
    linarith

/-- **The `b^m` row for `b = 2^i 3^j`**, given axis bounds. -/
theorem sum_nuHat_int_mixed_pow_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (K : ℤ) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {CK AK : ℝ}
    (hC : ∀ n : ℕ, ∑ x ∈ range n, ‖nuHat ν ((K : ℝ) * 2 ^ x)‖ ≤ CK)
    (hA : ∀ n : ℕ, ∑ y ∈ range n, ‖nuHat ν ((K : ℝ) * 3 ^ y)‖ ≤ AK) (N : ℕ) :
    ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * 2 ^ (i * m) * 3 ^ (j * m))‖ ≤
      1 + 2 * √(N : ℝ) * (CK + AK) := by
  have hB : 0 ≤ CK + AK := by
    have h1 := hC 0; have h2 := hA 0; simp at h1 h2; linarith
  have hpt : ∀ m : ℕ, ‖nuHat ν ((K : ℝ) * 2 ^ (i * (m + 1)) * 3 ^ (j * (m + 1)))‖ ≤
      (1 / √((m : ℝ) + 1)) * (CK + AK) := by
    intro m
    have h := norm_nuHat_int_le_exit hν K (i * (m + 1)) (j * (m + 1)) (m + 1) (by omega)
      (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
    refine h.trans ?_
    have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC _) (hA _)) (by positivity)
  rcases N with _ | N
  · simp
  rw [sum_range_succ']
  have h0 : ‖nuHat ν ((K : ℝ) * 2 ^ (i * 0) * 3 ^ (j * 0))‖ ≤ 1 := norm_nuHat_le_one hν _
  have hs : ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * 2 ^ (i * (m + 1)) * 3 ^ (j * (m + 1)))‖ ≤
      2 * √(N : ℝ) * (CK + AK) := by
    refine (sum_le_sum fun m _ => hpt m).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_inv_sqrt_le N) hB
  have hmono : √(N : ℝ) ≤ √((N + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
  have : 2 * √(N : ℝ) * (CK + AK) ≤ 2 * √((N + 1 : ℕ) : ℝ) * (CK + AK) := by gcongr
  linarith

/-- **Uniform axis bounds at an integer twist**: `Σ_{x<n} ‖ν̂(K 2^x)‖ ≤ M + 2 v_3(K)` and
`Σ_{y<n} ‖ν̂(K 3^y)‖ ≤ M + v_2(K)`. -/
theorem exists_uniform_axes_int : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ K : ℤ, K ≠ 0 →
      (∀ n : ℕ, ∑ x ∈ range n, ‖nuHat ν ((K : ℝ) * 2 ^ x)‖ ≤ M + 2 * padicValNat 3 K.natAbs) ∧
      (∀ n : ℕ, ∑ y ∈ range n, ‖nuHat ν ((K : ℝ) * 3 ^ y)‖ ≤ M + padicValNat 2 K.natAbs) := by
  obtain ⟨M2, hM2⟩ := exists_uniform_sum_nuHat_twist
  obtain ⟨M3, hM30, hM3⟩ := exists_uniform_sum_nuHat_int_three_pow_div_three
  refine ⟨max M2 0 + M3, by positivity, fun ν hν K hK => ⟨fun n => ?_, fun n => ?_⟩⟩
  · have hn : K.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hK
    obtain ⟨s, c, hc, hKc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by norm_num)
    have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero 3)
    have hv : padicValNat 3 K.natAbs = s := by
      rw [hKc, padicValNat.mul (pow_ne_zero _ (by norm_num)) hc0, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hc, add_zero]
    have hMc : ∀ N : ℕ, ∑ x ∈ range N, ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ max M2 0 :=
      fun N => (hM2 ν hν c hc N).trans (le_max_left _ _)
    have habs : ∀ x : ℕ, ‖nuHat ν ((K : ℝ) * 2 ^ x)‖ = ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ := by
      intro x
      rcases Int.natAbs_eq K with h | h
      · rw [h, hKc]; push_cast; ring_nf
      · rw [h, hKc, ← norm_nuHat_neg]; push_cast; ring_nf
    simp_rw [habs, hv]
    have := sum_nuHat_three_pow_le hν hMc s n
    linarith
  · have h := hM3 ν hν K hK (n + 1)
    rw [sum_range_succ'] at h
    have e : ∀ m : ℕ, (K : ℝ) * 3 ^ (m + 1) / 3 = (K : ℝ) * 3 ^ m := fun m => by
      rw [pow_succ]; ring
    simp_rw [e] at h
    have h0 := norm_nonneg (nuHat ν ((K : ℝ) * 3 ^ 0 / 3))
    have : 0 ≤ max M2 0 := le_max_right _ _
    linarith

end NormalNumbers.ConjecturePoolCollatzFourier

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

open NormalNumbers.DecayAeNormal in
theorem integral_ee_mul_eq_nuHat (ν : Measure ℝ) (ξ : ℝ) :
    ∫ x, ee (ξ * x) ∂ν = nuHat ν ξ := by
  unfold nuHat ee
  congr 1
  funext x
  push_cast
  ring_nf

open NormalNumbers.DecayAeNormal in
/-- **The second moment for `G = id`, expanded.** -/
theorem secondMoment_id_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (b : ℕ) (h : ℤ) (N : ℕ) :
    ∫ x, ‖∑ k ∈ Finset.range N, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ n - b ^ m))‖ := by
  have : IsProbabilityMeasure ν := hν.1
  have hint : ∀ ξ : ℝ, Integrable (fun x => ee (ξ * x)) ν := fun ξ =>
    Integrable.of_bound ((measurable_ee.comp (measurable_const_mul ξ)).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => (norm_ee _).le)
  have hexp : ∀ x, ((‖∑ k ∈ Finset.range N, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ee ((h * ((b : ℝ) ^ n - b ^ m)) * x) := by
    intro x
    rw [sq_norm_sum_ee (fun k => h * (b : ℝ) ^ k * x)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  have hI : ((∫ x, ‖∑ k ∈ Finset.range N, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ∫ x, ee ((h * ((b : ℝ) ^ n - b ^ m)) * x) ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => hint _]
  have := congrArg Complex.re hI
  rw [Complex.ofReal_re] at this
  rw [this]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun m _ => le_of_eq ?_
  rw [integral_ee_mul_eq_nuHat]

/-- The mixed gap frequency. -/
theorem gap_freq_mixed (h : ℤ) (i j m d : ℕ) :
    (h : ℝ) * (((2 ^ i * 3 ^ j : ℕ) : ℝ) ^ (m + 1 + d) - ((2 ^ i * 3 ^ j : ℕ) : ℝ) ^ m) =
      (((h * (((2 ^ i * 3 ^ j) ^ (d + 1) - 1 : ℕ) : ℤ)) : ℤ) : ℝ) * 2 ^ (i * m) * 3 ^ (j * m) := by
  have h1 : 1 ≤ (2 ^ i * 3 ^ j) ^ (d + 1) := Nat.one_le_pow _ _ (by positivity)
  push_cast [h1]
  rw [show m + 1 + d = m + (d + 1) by ring, pow_add, pow_mul, pow_mul, mul_pow]
  ring

/-- `b^e - 1` is prime to `p` when `p ∣ b`. -/
theorem padicValNat_pow_sub_one_eq_zero {p b e : ℕ} [Fact p.Prime] (hb : 1 ≤ b) (hpb : p ∣ b)
    (he : 1 ≤ e) :
    padicValNat p (b ^ e - 1) = 0 := by
  refine padicValNat.eq_zero_of_not_dvd fun hd => ?_
  have h1 : p ∣ b ^ e := dvd_pow hpb (by omega)
  have hp1 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpos : 1 ≤ b ^ e := Nat.one_le_pow _ _ hb
  have : p ∣ b ^ e - (b ^ e - 1) := Nat.dvd_sub h1 hd
  rw [show b ^ e - (b ^ e - 1) = 1 by omega] at this
  exact absurd (Nat.le_of_dvd one_pos this) (by omega)

open NormalNumbers.DecayAeNormal in
/-- **The mixed second moment is `O(N^{3/2})`.** -/
theorem secondMoment_id_mixed_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ h : ℤ, h ≠ 0 → ∀ N : ℕ,
      ∫ x, ‖∑ k ∈ Finset.range N, ee (h * ((2 ^ i * 3 ^ j : ℕ) : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
        N + 2 * (N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs))) := by
  obtain ⟨M, hM0, hM⟩ := NormalNumbers.ConjecturePoolCollatzFourier.exists_uniform_axes_int
  refine ⟨M, hM0, fun ν hν i j hi hj h hh N => ?_⟩
  refine (secondMoment_id_le hν _ h N).trans ?_
  set b : ℕ := 2 ^ i * 3 ^ j with hb
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ n - b ^ m))‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg]
    congr 2
    ring
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero]
    exact NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans ?_
  gcongr
  have h2b : 2 ∣ b := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have h3b : 3 ∣ b := Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have hb2 : 2 ≤ b := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    simp only [hb]; nlinarith
  calc ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m
      ≤ ∑ d ∈ Finset.range N, (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hne : b ^ (d + 1) - 1 ≠ 0 := by
          have : 2 ≤ b ^ (d + 1) := le_trans hb2 (Nat.le_self_pow (by omega) b)
          omega
        have hK : h * ((b ^ (d + 1) - 1 : ℕ) : ℤ) ≠ 0 :=
          mul_ne_zero hh (by exact_mod_cast hne)
        have hKabs : (h * ((b ^ (d + 1) - 1 : ℕ) : ℤ)).natAbs = h.natAbs * (b ^ (d + 1) - 1) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hv2 : padicValNat 2 (h * ((b ^ (d + 1) - 1 : ℕ) : ℤ)).natAbs = padicValNat 2 h.natAbs := by
          rw [hKabs, padicValNat.mul (Int.natAbs_ne_zero.mpr hh) hne,
            padicValNat_pow_sub_one_eq_zero (by omega) h2b (by omega), add_zero]
        have hv3 : padicValNat 3 (h * ((b ^ (d + 1) - 1 : ℕ) : ℤ)).natAbs = padicValNat 3 h.natAbs := by
          rw [hKabs, padicValNat.mul (Int.natAbs_ne_zero.mpr hh) hne,
            padicValNat_pow_sub_one_eq_zero (by omega) h3b (by omega), add_zero]
        obtain ⟨hC, hA⟩ := hM ν hν _ hK
        rw [hv3] at hC
        rw [hv2] at hA
        have hrow := NormalNumbers.ConjecturePoolCollatzFourier.sum_nuHat_int_mixed_pow_le hν _
          hi hj hC hA N
        simp only [hfdef]
        simp only [hb] at hrow ⊢
        simp_rw [gap_freq_mixed]
        refine hrow.trans (le_of_eq ?_)
        ring
    _ = N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open NormalNumbers.DecayAeNormal in
/-- **Normality in base `2^i 3^j` of `ν`-almost every point**, `i, j ≥ 1`, no cited input. -/
theorem ae_isNormal_mixed_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) : ∀ᵐ x ∂ν, IsNormal (2 ^ i * 3 ^ j) x := by
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨M, hM0, hSM⟩ := secondMoment_id_mixed_le
  have hb2 : 2 ≤ 2 ^ i * 3 ^ j := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  set n : ℕ → ℕ := fun t => (t + 1) ^ 4 with hn
  have hmono : StrictMono n := fun a b hab => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hratio : Tendsto (fun t => (n (t + 1) : ℝ) / n t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 + 1 / ((t : ℝ) + 1)) ^ 4) atTop (𝓝 ((1 + 0) ^ 4)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 4)
    rw [show ((1 : ℝ) + 0) ^ 4 = 1 by norm_num] at h1
    refine h1.congr fun t => ?_
    simp only [hn]
    push_cast
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν hb2 (fun x => x)
    measurable_id n hmono hratio ?_
  intro h hh
  set B : ℝ := 2 * M + 2 * padicValNat 3 h.natAbs + padicValNat 2 h.natAbs with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hp : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun t => by push_cast; ring
  refine (hp.mul_left (3 + 4 * B)).of_nonneg_of_le
    (fun t => div_nonneg (integral_nonneg fun ω => by positivity) (by positivity)) (fun t => ?_)
  have hb := hSM ν hν i j hi hj h hh (n t)
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hnj : ((n t : ℕ) : ℝ) = r ^ 4 := by simp only [hn, hr]; push_cast; ring
  have hsq : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hnj, hsq] at hb
  rw [hnj]
  rw [div_le_iff₀ (by positivity)]
  have hr4 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
  have hkey : r ^ 4 + 2 * (r ^ 4 * (1 + 2 * r ^ 2 * B)) = 3 * r ^ 4 + 4 * B * r ^ 6 := by ring
  calc ∫ x, ‖∑ k ∈ Finset.range (n t), ee (h * ((2 ^ i * 3 ^ j : ℕ) : ℝ) ^ k * x)‖ ^ 2 ∂ν
      ≤ _ := hb
    _ = 3 * r ^ 4 + 4 * B * r ^ 6 := by rw [← hB]; exact hkey
    _ ≤ 3 * r ^ 6 + 4 * B * r ^ 6 := by gcongr
    _ = (3 + 4 * B) * (1 / r ^ 2) * (r ^ 4) ^ 2 := by field_simp

/-- **Almost every Collatz mirror is normal in every base `2^i 3^j` (`i + j ≥ 1`)**, with no cited
input: the bases the lane's lattice reaches.  The case of the FROZEN
`MirrorNormal.ae_absolutelyNormal_mirrorMeasure` without `HochmanShmerkinTwoMap`, restricted to
`{2,3}`-smooth bases.  Proved (lap 11). -/
@[blueprint (title := "Collatz mirror: almost every mirror is normal in every base 2^i 3^j, with no cited input")]
theorem ae_isNormal_smooth_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, ∀ i j : ℕ, 0 < i + j → IsNormal (2 ^ i * 3 ^ j) x := by
  have h23 := ae_isNormal_two_three_pow_mirror_uncond hμ
  have hmix : ∀ᵐ x ∂μ, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → IsNormal (2 ^ i * 3 ^ j) x := by
    obtain ⟨ν, hν, rfl⟩ := hμ
    have hhMeas : Measurable hMap := by unfold hMap; fun_prop
    have hν' : ∀ᵐ x ∂ν, ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → IsNormal (2 ^ i * 3 ^ j) (hMap x) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      by_cases hij : 1 ≤ i ∧ 1 ≤ j
      · filter_upwards [ae_isNormal_mixed_uncond hν hij.1 hij.2] with x hx _ _
        have hb2 : 2 ≤ 2 ^ i * 3 ^ j := by
          have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hij.1
          have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
          nlinarith
        have := NormalNumbers.isNormal_rat_mul_add _ hb2 x (1 / 3) (1 / 3) (by norm_num) hx
        convert this using 1
        unfold hMap
        push_cast
        ring
      · exact Eventually.of_forall fun x h1 h2 => (hij ⟨h1, h2⟩).elim
    let hInv : ℝ → ℝ := fun y => 3 * y - 1
    have hInvMeas : Measurable hInv := by dsimp [hInv]; fun_prop
    have hmapInv : (ν.map hMap).map hInv = ν := by
      rw [Measure.map_map hInvMeas hhMeas]
      convert Measure.map_id
      funext x
      dsimp [hInv, Function.comp_def]
      unfold hMap
      ring
    have hn' : ∀ᵐ x ∂(ν.map hMap).map hInv,
        ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → IsNormal (2 ^ i * 3 ^ j) (hMap x) := by
      rw [hmapInv]; exact hν'
    filter_upwards [ae_of_ae_map hInvMeas.aemeasurable hn'] with x hx
    have e : hMap (hInv x) = x := by dsimp [hInv]; unfold hMap; ring
    rw [e] at hx
    exact hx
  filter_upwards [h23, hmix] with x h23x hmx i j hij
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    simpa using (h23x j (by omega)).2
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simpa using (h23x i hi).1
  exact hmx i j hi hj

end NormalNumbers.CollatzMirror
