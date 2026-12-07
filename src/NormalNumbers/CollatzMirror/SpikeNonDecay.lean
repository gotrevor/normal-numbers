/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDriftTwist

/-!
# The spike of `ν` at `1/5`: no polynomial Fourier decay, and the drift distribution

Lane G, lap 25 (review).  Let `ν` be a two-map measure (`x/2`, `(x+1)/6`, weights `½, ½`).

**The spike.**  `1/5` is the fixed point of `x ↦ (x+1)/6`, so `ν(B(1/5, r)) ≥ ½ ν(B(1/5, 6r))` and
`ν(B(1/5, 6^{-k}/5)) ≥ 2^{-k}` (`measure_ball_fifth_pow`): `ν` has local dimension
`log 2 / log 6 < 1` at `1/5`, its most concentrated point.

**The lattice pushes `ν` onto itself.**  For a nonnegative `1`-periodic test function `φ`, the
integrals `I(m, n) = ∫ φ(2^m 3^n x) dν` obey the lattice step `I(m,n) = ½ I(m-1,n) + ½ I(m-1,n-1)`
(the phase is an integer), and `I(m, 0) ≥ ½ I(m-1, 0)`; hence `I(m,n) ≥ C(m,n) 2^{-m} I(0,0)`
(`integral_lattice_ge`).  On the drift ray `(2a, a)` this says that `×12^a` maps at least the share
`C(2a,a)/4^a ≍ a^{-1/2}` of `ν` back onto `ν` (mod 1): every word with `a` ones among `2a` letters
is undone by `×12^a`.

**The inequality** (`spike_ineq`).  Test with the Fejér-type kernel `G_N(t) = |Σ_{n<N} e(nt)|²`
centred at `1/5`.  The lower bound uses the spike, the upper bound expands `G_N`:

  `C(2a,a)/4^a · N²/4 · ν(B(1/5, 1/(6N))) ≤ ∫ G_N(12^a x - 1/5) dν ≤ N + N² max_{0<|c|<N} |ν̂(c 12^a)|`.

**Headline** (`exists_large_nuHat_twelve`): for every `j` there is an integer `0 < |c| < 6^{j+4}`
with `|ν̂(c · 12^{9^j})| ≥ 1/(400 · 6^j)`.  With `ξ = c 12^{9^j}` this is
`|ν̂(ξ)| ≳ (log ξ)^{-log 6/log 9}` (`log 6/log 9 ≈ 0.8155`) along a sequence; the constant is
explicit.  So `ν̂` has **no polynomial decay** (`not_poly_decay_nuHat`, unconditional; the lane had
it only from the open node `DriftDistributionNonzero`, via `not_poly_decay_of_driftTwist_ne_zero`).

**Edge to the drift distribution** (`driftDistributionNonzero_of_sharpProfile`).  If every twisted
drift constant vanished, the binomial profile would bound every `|ν̂(c 12^a)|` by its error term.
With the error `O(x^{-1})` (`SharpProfile`, exponent above `log 6/log 9`), that contradicts the
headline at `a = 9^j`.  The lap-24 profile has error `O(x^{-3/4})`, just short of the threshold;
`SharpProfile` needs only the sharp increment bound `|p_n(k+1) - p_n(k)| = O(1/n)` for the binomial
law.  This is the lane's first mechanism for `DriftDistributionNonzero` (laps 18–24: none).
-/

namespace NormalNumbers.CollatzMirror.Spike

open MeasureTheory Finset Metric Filter
open scoped ENNReal ComplexConjugate
open NormalNumbers.CollatzMirror
open NormalNumbers.ConjecturePoolCollatzFourier

/-! ### Self-similarity for integrals, and the lattice lower bound -/

/-- The self-similarity equation for integrals of bounded continuous functions. -/
theorem integral_twoMap {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {g : ℝ → ℝ}
    (hg : Continuous g) {B : ℝ} (hB : ∀ t, |g t| ≤ B) :
    ∫ x, g x ∂ν = (1 / 2) * ∫ x, g (x / 2) ∂ν + (1 / 2) * ∫ x, g ((x + 1) / 6) ∂ν := by
  obtain ⟨hP, hEq⟩ := hν
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have he : Measurable eMap := by unfold eMap; fun_prop
  have : IsFiniteMeasure (ν.map dMap) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (ν.map eMap) := Measure.isFiniteMeasure_map _ _
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], Integrable g μ := fun μ _ =>
    (integrable_const B).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hB t)
  conv_lhs => rw [hEq]
  rw [integral_add_measure ((hint _).smul_measure (by simp)) ((hint _).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_map hd.aemeasurable hg.aestronglyMeasurable,
    integral_map he.aemeasurable hg.aestronglyMeasurable]
  simp only [dMap, eMap, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **The lattice pushes `ν` onto itself.**  For a nonnegative bounded continuous `1`-periodic
`φ`: `∫ φ(2^m 3^n x) dν ≥ C(m,n) 2^{-m} ∫ φ dν`. -/
theorem integral_lattice_ge {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ0 : ∀ t, 0 ≤ φ t) {B : ℝ} (hφB : ∀ t, φ t ≤ B)
    (hper : Function.Periodic φ 1) (m n : ℕ) :
    ((m.choose n : ℝ) / 2 ^ m) * ∫ x, φ x ∂ν ≤ ∫ x, φ ((2 : ℝ) ^ m * 3 ^ n * x) ∂ν := by
  induction m generalizing n with
  | zero =>
    rcases n with _ | n
    · simp
    · simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_div, zero_mul]
      exact integral_nonneg fun x => hφ0 _
  | succ m ih =>
    have hB : ∀ t, |φ ((2 : ℝ) ^ (m + 1) * 3 ^ n * t)| ≤ B := fun t => by
      rw [abs_of_nonneg (hφ0 _)]; exact hφB _
    rw [integral_twoMap hν (by fun_prop) hB]
    try dsimp only
    have h1 : ∀ x : ℝ, φ ((2 : ℝ) ^ (m + 1) * 3 ^ n * (x / 2)) = φ ((2 : ℝ) ^ m * 3 ^ n * x) := by
      intro x; congr 1; ring
    simp_rw [h1]
    have hI0 : 0 ≤ ∫ x, φ x ∂ν := integral_nonneg fun x => hφ0 _
    rcases n with _ | n
    · have h2 : 0 ≤ ∫ x, φ ((2 : ℝ) ^ (m + 1) * 3 ^ 0 * ((x + 1) / 6)) ∂ν :=
        integral_nonneg fun x => hφ0 _
      have := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one] at this ⊢
      have e : (1 : ℝ) / 2 ^ (m + 1) * ∫ x, φ x ∂ν = (1 / 2) * ((1 : ℝ) / 2 ^ m * ∫ x, φ x ∂ν) := by
        rw [pow_succ]; ring
      rw [e]
      linarith
    · have h2 : ∀ x : ℝ, φ ((2 : ℝ) ^ (m + 1) * 3 ^ (n + 1) * ((x + 1) / 6))
          = φ ((2 : ℝ) ^ m * 3 ^ n * x) := by
        intro x
        have := (hper.nat_mul (2 ^ m * 3 ^ n)) ((2 : ℝ) ^ m * 3 ^ n * x)
        rw [← this]; congr 1; push_cast; ring
      simp_rw [h2]
      have ha := ih (n + 1)
      have hb := ih n
      rw [Nat.choose_succ_succ', Nat.cast_add]
      have e : ((m.choose n : ℝ) + m.choose (n + 1)) / 2 ^ (m + 1) * ∫ x, φ x ∂ν
          = (1 / 2) * ((m.choose (n + 1) : ℝ) / 2 ^ m * ∫ x, φ x ∂ν)
            + (1 / 2) * ((m.choose n : ℝ) / 2 ^ m * ∫ x, φ x ∂ν) := by
        rw [pow_succ]; ring
      rw [e]
      linarith

/-! ### The spike at `1/5` -/

/-- `ν(B(1/5, r)) ≥ ½ ν(B(1/5, 6r))`: the branch `(x+1)/6` fixes `1/5`. -/
theorem measure_ball_fifth_ge {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (r : ℝ) :
    (2⁻¹ : ℝ≥0∞) * ν (closedBall (1 / 5) (6 * r)) ≤ ν (closedBall (1 / 5) r) := by
  have he : Measurable eMap := by unfold eMap; fun_prop
  have hd : Measurable dMap := by unfold dMap; fun_prop
  have hs : MeasurableSet (closedBall (1 / 5 : ℝ) r) := measurableSet_closedBall
  have hpre : eMap ⁻¹' closedBall (1 / 5) r = closedBall (1 / 5) (6 * r) := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall, Real.dist_eq, eMap]
    rw [show (x + 1) / 6 - 1 / 5 = (x - 1 / 5) / 6 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    constructor <;> intro h <;> linarith
  calc (2⁻¹ : ℝ≥0∞) * ν (closedBall (1 / 5) (6 * r))
      = (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' closedBall (1 / 5) r) := by rw [hpre]
    _ ≤ (2⁻¹ : ℝ≥0∞) * ν (dMap ⁻¹' closedBall (1 / 5) r)
        + (2⁻¹ : ℝ≥0∞) * ν (eMap ⁻¹' closedBall (1 / 5) r) := le_add_self
    _ = ν (closedBall (1 / 5) r) := by
      conv_rhs => rw [hν.2]
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply hd hs,
        Measure.map_apply he hs]
      simp only [smul_eq_mul]

/-- **The spike.**  `ν(B(1/5, 6^{-k}/5)) ≥ 2^{-k}`. -/
theorem measure_ball_fifth_pow {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (k : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ k ≤ ν (closedBall (1 / 5) ((1 / 5) / 6 ^ k)) := by
  induction k with
  | zero =>
    letI := hν.1
    have hsupp := twoMap_support hν
    have h1 : ν (Set.Icc 0 (1 / 5)) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_Icc).mp hsupp
    have hsub : Set.Icc (0 : ℝ) (1 / 5) ⊆ closedBall (1 / 5) ((1 / 5) / 6 ^ 0) := by
      intro x hx
      simp only [Set.mem_Icc] at hx
      simp only [mem_closedBall, Real.dist_eq, pow_zero, div_one]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    calc (2⁻¹ : ℝ≥0∞) ^ 0 = ν (Set.Icc 0 (1 / 5)) := by rw [pow_zero, h1]
      _ ≤ _ := measure_mono hsub
  | succ k ih =>
    have e : (1 / 5 : ℝ) / 6 ^ k = 6 * ((1 / 5) / 6 ^ (k + 1)) := by
      rw [pow_succ]; field_simp
    rw [e] at ih
    calc (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 2⁻¹ * (2⁻¹ : ℝ≥0∞) ^ k := by rw [pow_succ']
      _ ≤ 2⁻¹ * ν (closedBall (1 / 5) (6 * ((1 / 5) / 6 ^ (k + 1)))) := by gcongr
      _ ≤ ν (closedBall (1 / 5) ((1 / 5) / 6 ^ (k + 1))) := measure_ball_fifth_ge hν _

/-! ### The Dirichlet kernel -/

/-- The Dirichlet sum `S_N(t) = Σ_{n<N} e(nt)`. -/
noncomputable def dirS (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ range N, Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)

theorem continuous_dirS (N : ℕ) : Continuous (dirS N) := by
  unfold dirS; fun_prop

theorem norm_dirS_le (N : ℕ) (t : ℝ) : ‖dirS N t‖ ≤ N := by
  unfold dirS
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ n ∈ range N, ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)‖ = 1 := by
    intro n _
    rw [Complex.norm_exp]; simp
  rw [sum_congr rfl h]; simp

theorem dirS_add_one (N : ℕ) (t : ℝ) : dirS N (t + 1) = dirS N t := by
  unfold dirS
  refine sum_congr rfl fun n _ => ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) * ((t + 1 : ℝ) : ℂ)
      = 2 * Real.pi * Complex.I * (n : ℝ) * t + (n : ℕ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `Re S_N(t) ≥ N/2` for `|t| ≤ 1/(6N)`. -/
theorem re_dirS_ge (N : ℕ) {t : ℝ} (ht : |t| ≤ 1 / (6 * N)) : (N : ℝ) / 2 ≤ (dirS N t).re := by
  unfold dirS
  rw [Complex.re_sum]
  have hterm : ∀ n ∈ range N, (1 / 2 : ℝ) ≤ (Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * t)).re := by
    intro n hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.mp hn
    have hN : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) * (t : ℂ)
        = ((2 * Real.pi * n * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * n)]
    have h6 : |t| * (6 * N) ≤ 1 := by
      rwa [le_div_iff₀ (mul_pos (by norm_num) hN)] at ht
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpi := Real.pi_pos
    have : 2 * Real.pi * n * |t| * 6 ≤ 2 * Real.pi := by
      have h1 : (n : ℝ) * |t| * 6 ≤ 1 := by
        have : (n : ℝ) * |t| * 6 ≤ N * |t| * 6 := by
          have := abs_nonneg t
          nlinarith
        nlinarith
      nlinarith
    linarith
  calc (N : ℝ) / 2 = ∑ n ∈ range N, (1 / 2 : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum hterm

/-- `|S_N(t)|² ≥ N²/4` for `|t| ≤ 1/(6N)`. -/
theorem sq_norm_dirS_ge (N : ℕ) {t : ℝ} (ht : |t| ≤ 1 / (6 * N)) :
    (N : ℝ) ^ 2 / 4 ≤ ‖dirS N t‖ ^ 2 := by
  have h1 := re_dirS_ge N ht
  have h2 := Complex.re_le_norm (dirS N t)
  have h0 : (0 : ℝ) ≤ (N : ℝ) / 2 := by positivity
  nlinarith

/-- The expansion `|S_N(t)|² = Σ_{p,q<N} e((p-q)t)`. -/
theorem sq_norm_dirS_eq (N : ℕ) (t : ℝ) :
    ((‖dirS N t‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ range N, ∑ q ∈ range N,
      Complex.exp (2 * Real.pi * Complex.I * (((p : ℤ) - q : ℤ) : ℝ) * t) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', dirS, map_sum, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `‖e(c t)‖ = 1` in the form used below. -/
theorem norm_exp_two_pi_I_mul (c t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (t : ℂ) = ((2 * Real.pi * c * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### The spike inequality -/

/-- **The spike inequality.**  If `|ν̂(c 12^a)| ≤ M` for `0 < |c| < N`, then
`C(2a,a)/4^a · N²/4 · ν(B(1/5, 1/(6N))) ≤ N + N² M`. -/
theorem spike_ineq {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (a N : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ c : ℤ, c ≠ 0 → |c| < N → ‖nuHat ν ((c : ℝ) * 12 ^ a)‖ ≤ M) :
    ((2 * a).choose a : ℝ) / 4 ^ a * ((N : ℝ) ^ 2 / 4)
        * (ν (closedBall (1 / 5) (1 / (6 * N)))).toReal
      ≤ N + (N : ℝ) ^ 2 * M := by
  letI := hν.1
  set φ : ℝ → ℝ := fun t => ‖dirS N (t - 1 / 5)‖ ^ 2 with hφ
  have hφc : Continuous φ := by
    simp only [hφ]; exact ((continuous_dirS N).comp (by fun_prop)).norm.pow 2
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => by positivity
  have hφB : ∀ t, φ t ≤ (N : ℝ) ^ 2 := fun t => by
    simp only [hφ]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dirS_le N _) 2
  have hper : Function.Periodic φ 1 := fun t => by
    simp only [hφ]; rw [show t + 1 - 1 / 5 = (t - 1 / 5) + 1 by ring, dirS_add_one]
  have hint : ∀ (f : ℝ → ℝ), Continuous f → (∀ t, |f t| ≤ (N : ℝ) ^ 2) → Integrable f ν :=
    fun f hf hb => (integrable_const ((N : ℝ) ^ 2)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hb t)
  -- lower bound: the spike
  set S : Set ℝ := closedBall (1 / 5) (1 / (6 * N)) with hS
  have hSm : MeasurableSet S := measurableSet_closedBall
  have hlow : ((N : ℝ) ^ 2 / 4) * (ν S).toReal ≤ ∫ x, φ x ∂ν := by
    have hind : ∫ x, S.indicator (fun _ => (N : ℝ) ^ 2 / 4) x ∂ν = (ν S).toReal * ((N : ℝ) ^ 2 / 4) := by
      rw [integral_indicator_const _ hSm, measureReal_def, smul_eq_mul]
    rw [show ((N : ℝ) ^ 2 / 4) * (ν S).toReal = (ν S).toReal * ((N : ℝ) ^ 2 / 4) by ring, ← hind]
    refine integral_mono ((integrable_const _).indicator hSm) (hint φ hφc fun t => by
      rw [abs_of_nonneg (hφ0 t)]; exact hφB t) fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have : |x - 1 / 5| ≤ 1 / (6 * N) := by
        simpa [hS, mem_closedBall, Real.dist_eq] using hx
      exact sq_norm_dirS_ge N this
    · rw [Set.indicator_of_notMem hx]; exact hφ0 x
  -- the lattice
  have hlat := integral_lattice_ge hν hφc hφ0 hφB hper (2 * a) a
  have h12 : ∀ x : ℝ, (2 : ℝ) ^ (2 * a) * 3 ^ a * x = 12 ^ a * x := fun x => by
    rw [pow_mul, ← mul_pow]; norm_num
  simp_rw [h12] at hlat
  have hC : ((2 * a).choose a : ℝ) / 2 ^ (2 * a) = ((2 * a).choose a : ℝ) / 4 ^ a := by
    rw [pow_mul]; norm_num
  rw [hC] at hlat
  -- upper bound: expand the kernel
  have hup : ∫ x, φ ((12 : ℝ) ^ a * x) ∂ν ≤ N + (N : ℝ) ^ 2 * M := by
    have hcont : ∀ c : ℤ, Continuous fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (c : ℝ) * (((12 : ℝ) ^ a * x - 1 / 5 : ℝ) : ℂ)) := fun c => by
      fun_prop
    have hintc : ∀ c : ℤ, Integrable (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (c : ℝ) * (((12 : ℝ) ^ a * x - 1 / 5 : ℝ) : ℂ))) ν :=
      fun c => (integrable_const (1 : ℝ)).mono' (hcont c).aestronglyMeasurable
        (ae_of_all _ fun x => (norm_exp_two_pi_I_mul _ _).le)
    have hval : ∀ c : ℤ, ∫ x, Complex.exp (2 * Real.pi * Complex.I * (c : ℝ)
        * (((12 : ℝ) ^ a * x - 1 / 5 : ℝ) : ℂ)) ∂ν
        = Complex.exp (2 * Real.pi * Complex.I * (c : ℝ) * (-(1 / 5) : ℝ))
          * nuHat ν ((c : ℝ) * 12 ^ a) := fun c => by
      unfold nuHat
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    have hcomplex : ((∫ x, φ ((12 : ℝ) ^ a * x) ∂ν : ℝ) : ℂ)
        = ∑ p ∈ range N, ∑ q ∈ range N, Complex.exp (2 * Real.pi * Complex.I
            * (((p : ℤ) - q : ℤ) : ℝ) * (-(1 / 5) : ℝ)) * nuHat ν ((((p : ℤ) - q : ℤ) : ℝ) * 12 ^ a) := by
      rw [← integral_complex_ofReal]
      simp only [hφ]
      simp_rw [sq_norm_dirS_eq]
      rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hintc _]
      refine sum_congr rfl fun p _ => ?_
      rw [integral_finsetSum _ fun q _ => hintc _]
      exact sum_congr rfl fun q _ => hval _
    have hnn : 0 ≤ ∫ x, φ ((12 : ℝ) ^ a * x) ∂ν := integral_nonneg fun x => hφ0 _
    have hnorm : ∫ x, φ ((12 : ℝ) ^ a * x) ∂ν
        = ‖((∫ x, φ ((12 : ℝ) ^ a * x) ∂ν : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm, hcomplex]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ p ∈ range N, ∀ q ∈ range N,
        ‖Complex.exp (2 * Real.pi * Complex.I * (((p : ℤ) - q : ℤ) : ℝ) * (-(1 / 5) : ℝ))
          * nuHat ν ((((p : ℤ) - q : ℤ) : ℝ) * 12 ^ a)‖ ≤ (if p = q then 1 else 0) + M := by
      intro p hp q hq
      rw [norm_mul, Complex.norm_exp]
      have hre : (2 * Real.pi * Complex.I * (((p : ℤ) - q : ℤ) : ℝ) * (-(1 / 5) : ℝ) : ℂ).re = 0 := by
        simp
      rw [hre, Real.exp_zero, one_mul]
      by_cases hpq : p = q
      · rw [if_pos hpq]
        have := norm_nuHat_le_one hν ((((p : ℤ) - q : ℤ) : ℝ) * 12 ^ a)
        linarith
      · rw [if_neg hpq, zero_add]
        refine hM _ (by omega) ?_
        have hp' := mem_range.mp hp
        have hq' := mem_range.mp hq
        rw [abs_lt]; constructor <;> omega
    calc ∑ p ∈ range N, ‖∑ q ∈ range N, Complex.exp (2 * Real.pi * Complex.I
            * (((p : ℤ) - q : ℤ) : ℝ) * (-(1 / 5) : ℝ)) * nuHat ν ((((p : ℤ) - q : ℤ) : ℝ) * 12 ^ a)‖
        ≤ ∑ p ∈ range N, ∑ q ∈ range N, ((if p = q then (1 : ℝ) else 0) + M) :=
          sum_le_sum fun p hp => (norm_sum_le _ _).trans (sum_le_sum fun q hq => hterm p hp q hq)
      _ = ∑ p ∈ range N, (1 + (N : ℝ) * M) := by
          refine sum_congr rfl fun p hp => ?_
          have h1 : ∑ q ∈ range N, (if p = q then (1 : ℝ) else 0) = 1 := by
            simp [mem_range.mp hp]
          rw [sum_add_distrib, h1, sum_const, card_range, nsmul_eq_mul]
      _ = N + (N : ℝ) ^ 2 * M := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  calc ((2 * a).choose a : ℝ) / 4 ^ a * ((N : ℝ) ^ 2 / 4) * (ν S).toReal
      = ((2 * a).choose a : ℝ) / 4 ^ a * (((N : ℝ) ^ 2 / 4) * (ν S).toReal) := by ring
    _ ≤ ((2 * a).choose a : ℝ) / 4 ^ a * ∫ x, φ x ∂ν :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ ∫ x, φ ((12 : ℝ) ^ a * x) ∂ν := hlat
    _ ≤ N + (N : ℝ) ^ 2 * M := hup

/-! ### The headline -/

/-- `C(2a,a)/4^a ≥ 1/(2√a)`, in the form `(C(2a,a)/4^a)² · 4a ≥ 1`. -/
theorem centralBinom_sq_mul_ge (a : ℕ) (ha : 1 ≤ a) :
    1 ≤ (((2 * a).choose a : ℝ) / 4 ^ a) ^ 2 * (4 * a) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with h0 | hpos
    · subst h0; norm_num
    · have ih := ih hpos
      have hrec : ((2 * (a + 1)).choose (a + 1) : ℝ) * (a + 1)
          = ((2 * a).choose a : ℝ) * (2 * (2 * a + 1)) := by
        have := Nat.succ_mul_centralBinom_succ a
        rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at this
        have h' : ((a + 1 : ℕ) : ℝ) * ((2 * (a + 1)).choose (a + 1) : ℕ)
            = ((2 * (2 * a + 1) : ℕ) : ℝ) * ((2 * a).choose a : ℕ) := by exact_mod_cast this
        push_cast at h'
        linarith
      set r : ℝ := ((2 * a).choose a : ℝ) / 4 ^ a with hr
      have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
      have hnext : ((2 * (a + 1)).choose (a + 1) : ℝ) / 4 ^ (a + 1)
          = r * (2 * a + 1) / (2 * (a + 1)) := by
        have hC' : ((2 * (a + 1)).choose (a + 1) : ℝ) = ((2 * a).choose a : ℝ) * (2 * (2 * a + 1))
            / ((a : ℝ) + 1) := by
          rw [eq_div_iff ha1.ne']; exact hrec
        rw [hC', hr, pow_succ]
        field_simp
        try ring
      rw [hnext]
      push_cast
      have hr0 : 0 ≤ r ^ 2 * (4 * a) := by positivity
      rw [div_pow, mul_pow]
      rw [show (2 * ((a : ℝ) + 1)) ^ 2 = 4 * ((a : ℝ) + 1) ^ 2 by ring]
      rw [show r ^ 2 * (2 * (a : ℝ) + 1) ^ 2 / (4 * ((a : ℝ) + 1) ^ 2) * (4 * ((a : ℝ) + 1))
          = r ^ 2 * (2 * (a : ℝ) + 1) ^ 2 / ((a : ℝ) + 1) by field_simp; try ring]
      rw [le_div_iff₀ ha1]
      have hkey : 4 * (a : ℝ) * ((a : ℝ) + 1) ≤ (2 * (a : ℝ) + 1) ^ 2 := by nlinarith
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith

/-- **Headline (unconditional, explicit).**  For every `j` some integer `0 < |c| < 6^{j+4}` has
`|ν̂(c · 12^{9^j})| ≥ 1/(400 · 6^j)`.  In terms of `ξ = c 12^{9^j}`:
`|ν̂(ξ)| ≳ (log ξ)^{-log 6/log 9}` along a sequence. -/
@[blueprint (title := "Collatz mirror measure: explicit lower bound for nu-hat at c * 12^(9^j), from the spike at 1/5")]
theorem exists_large_nuHat_twelve {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (j : ℕ) :
    ∃ c : ℤ, c ≠ 0 ∧ |c| < 6 ^ (j + 4) ∧
      1 / (400 * 6 ^ j : ℝ) ≤ ‖nuHat ν ((c : ℝ) * 12 ^ (9 ^ j))‖ := by
  by_contra hcon
  push_neg at hcon
  set a : ℕ := 9 ^ j with ha
  set N : ℕ := 6 ^ (j + 4) with hN
  set M : ℝ := 1 / (400 * 6 ^ j : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  have hsp := spike_ineq hν a N hM0 fun c hc hcN =>
    (hcon c hc (by rw [hN] at hcN; exact_mod_cast hcN)).le
  -- the binomial factor
  have ha1 : 1 ≤ a := Nat.one_le_pow _ _ (by norm_num)
  have hcb := centralBinom_sq_mul_ge a ha1
  set r : ℝ := ((2 * a).choose a : ℝ) / 4 ^ a with hr
  have hr0 : 0 ≤ r := by positivity
  have h3 : ((3 : ℝ) ^ j) ^ 2 = (a : ℝ) := by rw [ha]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hrlow : 1 / (2 * 3 ^ j) ≤ r := by
    have h3pos : (0 : ℝ) < 3 ^ j := by positivity
    rw [div_le_iff₀ (by positivity)]
    by_contra hlt
    push_neg at hlt
    have : r ^ 2 * (4 * a) < 1 := by
      rw [← h3]
      have hsq : (r * (2 * 3 ^ j)) ^ 2 < 1 := by
        have h0 : 0 ≤ r * (2 * 3 ^ j) := by positivity
        nlinarith
      nlinarith
    linarith
  -- the ball
  have hball : (1 / 2 : ℝ) ^ (j + 5) ≤ (ν (closedBall (1 / 5) (1 / (6 * N)))).toReal := by
    letI := hν.1
    have h1 := measure_ball_fifth_pow hν (j + 5)
    have hsub : closedBall (1 / 5 : ℝ) ((1 / 5) / 6 ^ (j + 5)) ⊆ closedBall (1 / 5) (1 / (6 * N)) := by
      refine closedBall_subset_closedBall ?_
      rw [hN]; push_cast
      rw [show (6 : ℝ) * 6 ^ (j + 4) = 6 ^ (j + 5) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 := h1.trans (measure_mono hsub)
    have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h2
    simpa [ENNReal.toReal_pow, ENNReal.toReal_inv] using h3
  -- combine
  have hNpos : (0 : ℝ) < N := by rw [hN]; positivity
  have hNval : (N : ℝ) = 1296 * 6 ^ j := by rw [hN]; push_cast; ring
  have h6 : (6 : ℝ) ^ j = 2 ^ j * 3 ^ j := by rw [← mul_pow]; norm_num
  have hball' : 1 / (32 * 2 ^ j) ≤ (ν (closedBall (1 / 5) (1 / (6 * N)))).toReal := by
    refine le_trans (le_of_eq ?_) hball
    rw [pow_add, one_div_pow, one_div_pow]; norm_num; try ring
  set m : ℝ := (ν (closedBall (1 / 5) (1 / (6 * N)))).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hchain : 1 / (2 * 3 ^ j) * ((N : ℝ) ^ 2 / 4) * (1 / (32 * 2 ^ j)) ≤ N + (N : ℝ) ^ 2 * M := by
    refine le_trans ?_ hsp
    gcongr
  have h2p : (0 : ℝ) < 2 ^ j := by positivity
  have h3p : (0 : ℝ) < 3 ^ j := by positivity
  have hL : 1 / (2 * 3 ^ j) * ((N : ℝ) ^ 2 / 4) * (1 / (32 * 2 ^ j)) = 6561 * 6 ^ j := by
    rw [hNval, h6]; field_simp; try ring
  have hR : (N : ℝ) + (N : ℝ) ^ 2 * M = (1296 + 1296 ^ 2 / 400) * 6 ^ j := by
    rw [hNval, hM]; field_simp; try ring
  rw [hL, hR] at hchain
  have h6p : (0 : ℝ) < 6 ^ j := by positivity
  nlinarith

/-- **No polynomial Fourier decay (unconditional).**  `ν̂` is not `O(|ξ|^{-α})` for any `α > 0`:
the two-map measure, and with it the Collatz mirror measure, has Fourier dimension `0`. -/
@[blueprint (title := "Collatz mirror measure: no polynomial Fourier decay (Fourier dimension zero), unconditional")]
theorem not_poly_decay_nuHat {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ¬ ∃ α C : ℝ, 0 < α ∧ ∀ ξ : ℝ, 1 ≤ |ξ| → ‖nuHat ν ξ‖ ≤ C * |ξ| ^ (-α) := by
  rintro ⟨α, C, hα, hC⟩
  -- `9^j · 12^{-α 9^j} → 0`
  have hlim : Tendsto (fun j : ℕ => ((9 : ℝ) ^ j) ^ (1 : ℝ)
      * Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j)) atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (α * Real.log 12)
      (mul_pos hα (Real.log_pos (by norm_num)))).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hC0 : 0 ≤ C := by
    have := hC 1 (by norm_num)
    have h1 : (0 : ℝ) ≤ C * |(1 : ℝ)| ^ (-α) := (norm_nonneg _).trans this
    simpa using h1
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (400 * (C + 1)) by
    positivity))).exists
  obtain ⟨c, hc0, -, hlow⟩ := exists_large_nuHat_twelve hν j
  set A : ℝ := (12 : ℝ) ^ (9 ^ j) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hc0
  have hA0 : (0 : ℝ) < A := by rw [hA]; positivity
  have hξ : |(c : ℝ) * A| = |(c : ℝ)| * A := by rw [abs_mul, abs_of_pos hA0]
  have hξ1 : 1 ≤ |(c : ℝ) * A| := by rw [hξ]; nlinarith
  have hup := hC _ hξ1
  -- `|ξ|^{-α} ≤ A^{-α} = exp(-α log 12 · 9^j)`
  have hdec : |(c : ℝ) * A| ^ (-α) ≤ A ^ (-α) := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [hξ]; nlinarith
  have hAexp : A ^ (-α) = Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j) := by
    rw [hA, Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have h6 : (6 : ℝ) ^ j ≤ 9 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have hkey : 1 / (400 * 9 ^ j : ℝ) ≤ C * Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j) := by
    calc 1 / (400 * 9 ^ j : ℝ) ≤ 1 / (400 * 6 ^ j) := by gcongr
      _ ≤ ‖nuHat ν ((c : ℝ) * 12 ^ (9 ^ j))‖ := hlow
      _ ≤ C * |(c : ℝ) * A| ^ (-α) := hup
      _ ≤ C * A ^ (-α) := mul_le_mul_of_nonneg_left hdec hC0
      _ = _ := by rw [hAexp]
  rw [Real.rpow_one] at hj
  have h9 : (0 : ℝ) < 9 ^ j := by positivity
  have hE : 0 < Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j) := Real.exp_pos _
  -- `1/(400·9^j) ≤ C e` and `9^j e < 1/(400 (C+1))` are incompatible
  have h1 : 1 ≤ 400 * 9 ^ j * (C * Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j)) := by
    have := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ 400 * 9 ^ j)
    rwa [mul_one_div_cancel (by positivity)] at this
  have h2 : 9 ^ j * Real.exp (-(α * Real.log 12) * (9 : ℝ) ^ j) * (400 * (C + 1)) < 1 := by
    rwa [lt_div_iff₀ (by positivity)] at hj
  nlinarith [mul_pos h9 hE]

/-- The Fourier transform of the mirror measure `ν ∘ hMap⁻¹` at `3η` has the norm of `ν̂(η)`. -/
theorem norm_mirror_fourier_three_mul {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (η : ℝ) :
    ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ((3 * η : ℝ) : ℂ) * x) ∂(ν.map hMap)‖
      = ‖nuHat ν η‖ := by
  have hh : Measurable hMap := by unfold hMap; fun_prop
  rw [integral_map hh.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hfac : (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((3 * η : ℝ) : ℂ) * ((hMap y : ℝ) : ℂ)))
      = fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * (η : ℂ))
          * Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (y : ℂ)) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    unfold hMap
    push_cast
    ring
  rw [hfac, integral_const_mul, norm_mul]
  have hph : ‖Complex.exp (2 * Real.pi * Complex.I * (η : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) = ((2 * Real.pi * η : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hph, one_mul]
  rfl

/-- **No polynomial Fourier decay for the mirror measure** (the law of the Collatz mirror under
i.i.d. geometric valuations), unconditional. -/
@[blueprint (title := "Collatz mirror measure: no polynomial Fourier decay for the mirror law, unconditional")]
theorem not_poly_decay_mirror {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ¬ ∃ α C : ℝ, 0 < α ∧ ∀ ξ : ℝ, 1 ≤ |ξ| →
      ‖∫ x, Complex.exp (2 * Real.pi * Complex.I * ξ * x) ∂μ‖ ≤ C * |ξ| ^ (-α) := by
  rintro ⟨α, C, hα, hC⟩
  obtain ⟨ν, hν, rfl⟩ := hμ
  have hC0 : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hC 1 (by norm_num))
    simpa using h1
  refine not_poly_decay_nuHat hν ⟨α, C, hα, fun η hη => ?_⟩
  have h3 : 1 ≤ |3 * η| := by rw [abs_mul]; norm_num; linarith
  have hb := hC (3 * η) h3
  rw [norm_mirror_fourier_three_mul hν] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [abs_mul]; norm_num; linarith)
    (by linarith)

/-! ### The edge to the drift distribution -/

/-- **The sharp binomial profile** (open; believed).  `ν̂(c 2^x 3^y) = K_c C(x,y)/2^x + O(1/x)`,
one constant for every twist prime to `6`.  The lap-24 theorem `exists_norm_nuHat_sub_binom_le`
has error `O(x^{-3/4})`; its proof gives `O(1/x)` once the binomial increments satisfy
`|p_n(k+1) - p_n(k)| ≤ C/(n+1)` (in place of `2(n+1)^{-3/4}`), which follows from the
Vandermonde identities for `Σ (Δp)²` and `Σ (Δ²p)²` and the discrete Sobolev bound
`sup (Δp)² ≤ 2 ‖Δ²p‖₂ ‖Δp‖₂`. -/
def SharpProfile (ν : Measure ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 2 ∣ c → ¬ 3 ∣ c → ∀ x y : ℕ,
    ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y) - driftTwist ν (c : ℤ) * ((x.choose y : ℂ) / 2 ^ x)‖
      ≤ C / ((x : ℝ) + 1)

/-- The `{2,3}`-free part of a nonzero integer. -/
theorem exists_smooth_decomp (c : ℤ) (hc : c ≠ 0) :
    ∃ i j : ℕ, ∃ c' : ℕ, ¬ 2 ∣ c' ∧ ¬ 3 ∣ c' ∧ c.natAbs = 2 ^ i * 3 ^ j * c' := by
  have hn : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
  obtain ⟨i, m, hm2, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm2
  obtain ⟨j, c', hc3, hc'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 3 (by norm_num)
  refine ⟨i, j, c', fun h => hm2 (dvd_trans h (Dvd.intro_left _ hc'.symm)), hc3, ?_⟩
  rw [hm, hc', mul_assoc]

/-- **Edge: the sharp profile forces a nonzero drift constant.**  If every `K_c` vanished, the
sharp profile would give `|ν̂(c 12^a)| ≤ C/(2a+1)` for every `c ≠ 0`, against
`exists_large_nuHat_twelve` at `a = 9^j` (`1/(400 · 6^j)` beats `C/(2 · 9^j)`). -/
@[blueprint (title := "Collatz mirror: the sharp binomial profile forces some twisted drift constant to be nonzero")]
theorem driftDistributionNonzero_of_sharpProfile {ν : Measure ℝ} (hν : IsTwoMapMeasure ν)
    (hS : SharpProfile ν) : DriftDistributionNonzero ν := by
  by_contra hD
  have hK : ∀ K : ℤ, K ≠ 0 → driftTwist ν K = 0 := by
    intro K hK; by_contra h; exact hD ⟨K, hK, h⟩
  obtain ⟨C, hC0, hC⟩ := hS
  -- every nonzero frequency on the ray is small
  have hsmall : ∀ a : ℕ, ∀ c : ℤ, c ≠ 0 →
      ‖nuHat ν ((c : ℝ) * 12 ^ a)‖ ≤ C / (2 * (a : ℝ) + 1) := by
    intro a c hc
    obtain ⟨i, j, c', h2, h3, hdec⟩ := exists_smooth_decomp c hc
    have hc'0 : (c' : ℤ) ≠ 0 := by
      intro h; rw [Nat.cast_eq_zero] at h; subst h; simp at h2
    have hK' := hK _ hc'0
    have hprof := hC c' h2 h3 (2 * a + i) (a + j)
    rw [hK', zero_mul, sub_zero] at hprof
    have h12 : (12 : ℝ) ^ a = 2 ^ (2 * a) * 3 ^ a := by rw [pow_mul, ← mul_pow]; norm_num
    have hfreq : |(c : ℝ) * 12 ^ a| = (c' : ℝ) * 2 ^ (2 * a + i) * 3 ^ (a + j) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 12 ^ a), ← Int.cast_abs,
        Int.abs_eq_natAbs, hdec, h12]
      push_cast
      rw [pow_add, pow_add]; ring
    have hnorm : ‖nuHat ν ((c : ℝ) * 12 ^ a)‖ = ‖nuHat ν |(c : ℝ) * 12 ^ a|‖ := by
      rcases abs_choice ((c : ℝ) * 12 ^ a) with h | h
      · rw [h]
      · rw [h, norm_nuHat_neg]
    rw [hnorm, hfreq]
    refine hprof.trans ?_
    refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
    push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  -- pick `j` with `1.5^j > 400 C`
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (400 * C) (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨c, hc0, -, hlow⟩ := exists_large_nuHat_twelve hν j
  have hup := hsmall (9 ^ j) c hc0
  have h6 : (0 : ℝ) < 6 ^ j := by positivity
  have h96 : (9 : ℝ) ^ j = 6 ^ j * (3 / 2) ^ j := by rw [← mul_pow]; norm_num
  have hchain : 1 / (400 * 6 ^ j : ℝ) ≤ C / (2 * ((9 ^ j : ℕ) : ℝ) + 1) := hlow.trans hup
  push_cast at hchain
  rw [h96, div_le_div_iff₀ (by positivity) (by positivity)] at hchain
  have hq : (0 : ℝ) < (3 / 2) ^ j := by positivity
  nlinarith [mul_pos h6 hq, mul_lt_mul_of_pos_left hj h6]

end NormalNumbers.CollatzMirror.Spike
