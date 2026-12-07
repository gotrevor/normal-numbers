/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolBottomStrip
import NormalNumbers.ConjecturePoolRudolphFourier

/-!
# Host's averaged estimate through fiber collisions (the arithmetic half)

`ConjecturePoolRudolphFourier` reduced the lane's Rudolph input to `HostTwoAverage`.  That
statement says the Cesàro means of `μ̂(m·2ⁿ)` vanish for every `×3`-invariant `μ` with
exponentially small ternary cylinders.  This file develops a direct route to it, which needs no
pointwise (Host) theorem.

**The mechanism.**  Condition `e(ξx)` on `σ(3^K x)`.  The fiber of `x ↦ 3^K x` through `x` is
`{y₀ + j/3^K}`, and for an integer `ξ` the conditional expectation is
`e(ξ y₀) · Σ_j w_j(x) e(ξ j / 3^K)`.  That is a discrete Fourier transform of the fiber weights,
evaluated at the residue `ξ mod 3^K`.  Since `2` is a primitive root modulo `3^K`, a full period
of `n` sends `m·2ⁿ` (with `3 ∤ m`) injectively into `ℤ/3^K`.  Parseval then bounds the period
average of `|μ̂(m2ⁿ)|²`-type quantities by `(3/2) Σ_j w_j²`, the fiber collision.

**Proved here.**
* `sum_period_norm_transform_sq_le` (arithmetic half): over a full period `n < 2·3^k`, from any
  start `s`, `Σ_n ‖Σ_x f(x) e(m 2^(s+n) x / 3^(k+1))‖² ≤ 3^(k+1) Σ_x ‖f x‖²`.
* `norm_sum_period_le` (fiber half, any probability `μ`): the period sum of `μ̂(m 2^(s+n))` is at
  most `√(2·3^k·3^(k+1)) · fiberQ μ (k+1) L` plus a cell error `→ 0` as `L → ∞`.  Here
  `fiberQ μ K L = Σ_{a<3^L} √(Σ_{j<3^K} μ(cell (j 3^L + a))²)` is the finite-cell form of the
  expected fiber collision `E[√(Σ_j w_j²)]`.  No conditional expectations are needed.
* **`rudolphCylinderRigidity_of_fiberCollisionDecay`**: `FiberCollisionDecay → RudolphCylinderRigidity`,
  and the headline twin `siteWordDecay_iff_senary_normal_of_fiber`.
* Control `not_fiberCollisionDecayNoDecay`: with cylinder decay dropped the node is false (`δ₀`).

**Open node:** `FiberCollisionDecay`.  For `×3`-invariant `μ` with cylinder decay, `fiberQ μ (k+1) L`
can be made small uniformly in `L`.  It concerns one map and asserts no normality.  English proof
via information functions: `I(P_K | T^{-K}B) = Σ_{i<K} g ∘ Tⁱ` with `g = I(P | T^{-1}B) ≥ 0`.  The
sets `{Σ_i g ∘ Tⁱ ≤ M}` are invariant and carry zero entropy, which cylinder decay forbids, so the
sums diverge a.e., and `q_K = E[e^{-I_K}] → 0` by dominated convergence.  Finally
`fiberQ ≤ √q_K` by Jensen and martingale convergence in `L`.
-/

open scoped BigOperators ComplexConjugate
open Finset
open Erdos438.Fourier

namespace NormalNumbers.ConjecturePoolDigits.HostFiber

/-- `phase T t x` depends on `t` only modulo `T`. -/
theorem phase_add_mul_left (T : ℕ) (hT : T ≠ 0) (t q x : ℤ) :
    phase T (t + T * q) x = phase T t x := by
  unfold phase
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have : 2 * (Real.pi : ℂ) * Complex.I * ((t + T * q : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
      2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ) / (T : ℂ) + ((q * x : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem transform_emod (T : ℕ) (hT : T ≠ 0) (f : ℕ → ℂ) (t : ℤ) :
    transform T f t = transform T f (t % (T : ℤ)) := by
  unfold transform
  refine Finset.sum_congr rfl fun x _ => ?_
  -- v4.36 port: `congr 1` unfolds the complex product (Real arithmetic is no longer opaque here)
  refine congrArg (f x * ·) ?_
  have ht : t = t % (T : ℤ) + T * (t / T) := by
    have := Int.emod_def t T
    linarith
  conv_lhs => rw [ht]
  exact phase_add_mul_left T hT _ _ _

/-- Parseval in norm-squared form. -/
theorem sum_norm_transform_sq (T : ℕ) [NeZero T] (f : ℕ → ℂ) :
    ∑ t ∈ range T, ‖transform T f (t : ℤ)‖ ^ 2 = T * ∑ x ∈ range T, ‖f x‖ ^ 2 := by
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have h := parseval_transform T f
  apply Complex.ofReal_injective
  push_cast
  simp only [← hnorm] at h
  push_cast at h
  exact h

/-- The residue map `n ↦ m 2^(s+n) mod 3^(k+1)` is injective on a period `n < 2·3^k`. -/
theorem residue_injOn (k : ℕ) (m : ℤ) (hm : ¬ (3:ℤ) ∣ m) (s : ℕ) :
    Set.InjOn (fun n : ℕ => ((m * 2^(s+n)) % ((3^(k+1) : ℕ) : ℤ)).toNat)
      (range (2 * 3^k) : Set ℕ) := by
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  have hpos : (0 : ℤ) < ((3^(k+1) : ℕ) : ℤ) := by positivity
  have hmod : (m * 2^(s+a)) % ((3^(k+1) : ℕ) : ℤ) = (m * 2^(s+b)) % ((3^(k+1) : ℕ) : ℤ) := by
    have h1 := Int.emod_nonneg (m * 2^(s+a)) hpos.ne'
    have h2 := Int.emod_nonneg (m * 2^(s+b)) hpos.ne'
    simp only at hab
    omega
  have hdvd : ((3^(k+1) : ℕ) : ℤ) ∣ (m * 2^s) * (2^a - 2^b) := by
    have := Int.ModEq.dvd hmod.symm
    rw [show (m * 2^s) * (2^a - 2^b) = m * 2^(s+a) - m * 2^(s+b) by ring]
    exact this
  have hcop : IsCoprime ((3^(k+1) : ℕ) : ℤ) (m * 2^s) := by
    refine IsCoprime.mul_right (BottomStrip.isCoprime_three_pow hm (k+1)).symm ?_
    push_cast
    exact (show IsCoprime (3:ℤ) 2 by
      exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)).pow
  have hdvd' := hcop.dvd_of_dvd_mul_left hdvd
  have key : ∀ a b : ℕ, a ≤ b → b < 2 * 3^k → ((3^(k+1) : ℕ) : ℤ) ∣ 2^b - 2^a → a = b := by
    intro a b hab hb h
    have h2 : ((3^(k+1) : ℕ) : ℤ) ∣ 2^a * (2^(b-a) - 1) := by
      rw [show (2:ℤ)^a * (2^(b-a) - 1) = 2^b - 2^a by
        rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab]; ring]
      exact h
    have hc2 : IsCoprime ((3^(k+1) : ℕ) : ℤ) (2^a) := by
      push_cast
      exact (show IsCoprime (3:ℤ) 2 by
        exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)).pow
    have h3 := hc2.dvd_of_dvd_mul_left h2
    have hm1 : 2^(b-a) ≡ 1 [MOD 3^(k+1)] := by
      rw [Nat.modEq_iff_dvd]
      push_cast
      rw [show (1:ℤ) - 2^(b-a) = -(2^(b-a) - 1) by ring]
      exact (dvd_neg).2 (by exact_mod_cast h3)
    have hd := BottomStrip.dvd_of_two_pow_modEq_one hm1
    rcases Nat.eq_zero_or_pos (b-a) with h0 | h0
    · omega
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
  rcases le_total a b with hab' | hab'
  · exact key a b hab' hb (by
      rw [show (2:ℤ)^b - 2^a = -(2^a - 2^b) by ring]; exact (dvd_neg).2 hdvd')
  · exact (key b a hab' ha hdvd').symm

/-- **Parseval over a period of `2` modulo `3^(k+1)`.**  For `3 ∤ m` and any start `s`, the
transforms at the frequencies `m 2^(s+n)`, `n < 2·3^k`, have total square mass at most
`3^(k+1) Σ ‖f‖²`. -/
theorem sum_period_norm_transform_sq_le (k : ℕ) (m : ℤ) (hm : ¬ (3:ℤ) ∣ m) (s : ℕ)
    (f : ℕ → ℂ) :
    ∑ n ∈ range (2 * 3^k), ‖transform (3^(k+1)) f (m * 2^(s+n))‖ ^ 2 ≤
      (3^(k+1) : ℕ) * ∑ x ∈ range (3^(k+1)), ‖f x‖ ^ 2 := by
  set T := 3^(k+1) with hT
  have hT0 : T ≠ 0 := by positivity
  have : NeZero T := ⟨hT0⟩
  set g : ℕ → ℕ := fun n => ((m * 2^(s+n)) % (T : ℤ)).toNat with hg
  have hpos : (0 : ℤ) < (T : ℤ) := by positivity
  have hval : ∀ n, transform T f (m * 2^(s+n)) = transform T f ((g n : ℕ) : ℤ) := by
    intro n
    rw [transform_emod T hT0 f, hg]
    simp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
  have hsub : (range (2 * 3^k)).image g ⊆ range T := by
    intro r hr
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_range, hg]
    have := Int.emod_lt_of_pos (m * 2^(s+n)) hpos
    have := Int.emod_nonneg (m * 2^(s+n)) hpos.ne'
    omega
  calc ∑ n ∈ range (2 * 3^k), ‖transform T f (m * 2^(s+n))‖ ^ 2
      = ∑ n ∈ range (2 * 3^k), ‖transform T f ((g n : ℕ) : ℤ)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => by rw [hval]
    _ = ∑ r ∈ (range (2 * 3^k)).image g, ‖transform T f (r : ℤ)‖ ^ 2 := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact residue_injOn k m hm s ha hb hab
    _ ≤ ∑ r ∈ range T, ‖transform T f (r : ℤ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = _ := sum_norm_transform_sq T f

/-! ## The fiber half: `μ̂` through finite cylinders -/

open MeasureTheory

/-- The `[0,1)` representative of a point of the circle. -/
noncomputable def lift (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

theorem measurable_lift : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := 1) 0).measurable

theorem lift_mem (x : UnitAddCircle) : 0 ≤ lift x ∧ lift x < 1 := by
  have h := (AddCircle.equivIco 1 0 x).2
  simp only [Set.mem_Ico, zero_add] at h
  exact h

theorem coe_lift (x : UnitAddCircle) : ((lift x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIco

/-- The rank-`N` cell index: `x` lies in `[c/N, (c+1)/N)`. -/
noncomputable def cell (N : ℕ) (x : UnitAddCircle) : ℕ := ⌊(N : ℝ) * lift x⌋₊

theorem measurable_cell (N : ℕ) : Measurable (cell N) :=
  (measurable_const.mul measurable_lift).nat_floor

theorem cell_lt {N : ℕ} (hN : 0 < N) (x : UnitAddCircle) : cell N x < N := by
  unfold cell
  have hx := lift_mem x
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_lt (mul_nonneg hNR.le hx.1)]
  nlinarith

theorem norm_fourier_sub_phase_le {N : ℕ} (hN : 0 < N) (ξ : ℤ) (x : UnitAddCircle) :
    ‖fourier ξ x - phase N ξ (cell N x)‖ ≤ 2 * Real.pi * |(ξ : ℝ)| / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set t := lift x with ht
  set d := cell N x with hd
  have ht0 := (lift_mem x).1
  have hd1 : (d : ℝ) ≤ N * t := Nat.floor_le (by positivity)
  have hd2 : (N : ℝ) * t < d + 1 := Nat.lt_floor_add_one _
  have hx : fourier ξ x = Complex.exp (2 * Real.pi * Complex.I * ξ * t) := by
    conv_lhs => rw [← coe_lift x]
    rw [fourier_coe_apply]
    simp
    rfl
  set θ : ℝ := 2 * Real.pi * ξ * (t - d / N) with hθ
  have hsplit : Complex.exp (2 * Real.pi * Complex.I * ξ * t) =
      phase N ξ (d : ℤ) * Complex.exp (Complex.I * θ) := by
    unfold phase
    rw [← Complex.exp_add]
    congr 1
    rw [hθ]
    push_cast
    field_simp
    ring
  rw [hx, hsplit, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, hθ, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have h1 : 0 ≤ t - d / N := by
    rw [sub_nonneg, div_le_iff₀ hNR]; linarith
  have h2 : t - d / N ≤ 1 / N := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNR]; linarith
  rw [abs_of_nonneg h1]
  calc 2 * Real.pi * |(ξ : ℝ)| * (t - d / N) ≤ 2 * Real.pi * |(ξ : ℝ)| * (1 / N) := by
        gcongr
    _ = _ := by ring

/-- The cell-sum approximation of a Fourier coefficient. -/
theorem norm_integral_fourier_sub_le (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0 < N) (ξ : ℤ) :
    ‖∫ x, fourier ξ x ∂μ -
        ∑ c ∈ range N, (μ.real (cell N ⁻¹' {c}) : ℂ) * phase N ξ c‖ ≤
      2 * Real.pi * |(ξ : ℝ)| / N := by
  have hg : (fun x => phase N ξ (cell N x)) =
      fun x => ∑ c ∈ range N, (cell N ⁻¹' {c}).indicator (fun _ => phase N ξ c) x := by
    funext x
    rw [Finset.sum_eq_single (cell N x)]
    · simp
    · intro c _ hc
      simp [Set.indicator, Ne.symm hc]
    · intro h
      exact absurd (Finset.mem_range.2 (cell_lt hN x)) h
  have hmeas : ∀ c, MeasurableSet (cell N ⁻¹' {c}) := fun c =>
    measurable_cell N (measurableSet_singleton c)
  have hint : ∫ x, phase N ξ (cell N x) ∂μ =
      ∑ c ∈ range N, (μ.real (cell N ⁻¹' {c}) : ℂ) * phase N ξ c := by
    rw [hg, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_indicator_const _ (hmeas c), Complex.real_smul]
    · intro c _
      exact (integrable_const _).indicator (hmeas c)
  have hphase_meas : Measurable (fun x => phase N ξ (cell N x)) := by
    have : Measurable (fun c : ℕ => phase N ξ (c : ℤ)) := measurable_from_nat
    exact this.comp (measurable_cell N)
  rw [← hint, ← integral_sub]
  · have := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => fourier ξ x - phase N ξ (cell N x))
      (C := 2 * Real.pi * |(ξ : ℝ)| / N)
      (ae_of_all _ fun x => norm_fourier_sub_phase_le hN ξ x)
    simpa using this
  · exact (ContinuousMap.equivBoundedOfCompact _ _ (fourier ξ)).integrable _
  · exact Integrable.of_bound hphase_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => (norm_phase _ _ _).le)

/-- Regrouping a range of length `A·B` by residues modulo `B`. -/
theorem sum_range_mul_regroup (A B : ℕ) (F : ℕ → ℂ) :
    ∑ c ∈ range (A * B), F c = ∑ a ∈ range B, ∑ j ∈ range A, F (j * B + a) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * B = A * B + B by ring, Finset.sum_range_add, ih,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_range_succ, add_comm (A * B) a, add_comm a (A * B)]

theorem phase_mul_add (A B : ℕ) (hB : B ≠ 0) (ξ : ℤ) (j a : ℕ) :
    phase (A * B) ξ ((j * B + a : ℕ) : ℤ) = phase A ξ j * phase (A * B) ξ a := by
  rw [show ((j * B + a : ℕ) : ℤ) = (j * B : ℕ) + (a : ℤ) by push_cast; ring, phase_add_right]
  -- v4.36 port: `congr 1` unfolds the complex arithmetic; name the congruences instead
  refine congrArg (· * phase (A * B) ξ (a : ℤ)) ?_
  unfold phase
  refine congrArg Complex.exp ?_
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  push_cast
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA; simp
  · have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    field_simp

/-- The fiber collision at ranks `K` (head) and `L` (tail refinement). -/
noncomputable def fiberQ (μ : Measure UnitAddCircle) (K L : ℕ) : ℝ :=
  ∑ a ∈ range (3^L), Real.sqrt (∑ j ∈ range (3^K),
    (μ.real (cell (3^K * 3^L) ⁻¹' {j * 3^L + a})) ^ 2)

theorem sum_le_sqrt_card_mul (s : Finset ℕ) (x : ℕ → ℝ) (_hx : ∀ n ∈ s, 0 ≤ x n) :
    ∑ n ∈ s, x n ≤ Real.sqrt (s.card * ∑ n ∈ s, x n ^ 2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := x)
  have := Real.abs_le_sqrt h
  exact (le_abs_self _).trans this

/-- **The period bound.**  For every probability `μ`, `3 ∤ m`, start `s` and tail rank `L`,
`‖Σ_{n < 2·3^k} μ̂(m 2^(s+n))‖ ≤ √(2·3^k · 3^(k+1)) · fiberQ μ (k+1) L + (cell error)`. -/
theorem norm_sum_period_le (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (k L : ℕ)
    (m : ℤ) (hm : ¬ (3:ℤ) ∣ m) (s : ℕ) :
    ‖∑ n ∈ range (2 * 3^k), ∫ x, fourier (m * 2^(s+n)) x ∂μ‖ ≤
      Real.sqrt ((2 * 3^k : ℕ) * (3^(k+1) : ℕ)) * fiberQ μ (k+1) L +
        (2 * 3^k : ℕ) * (2 * Real.pi * (|(m : ℝ)| * 2^(s + 2 * 3^k)) / (3^(k+1) * 3^L : ℕ)) := by
  set K := k + 1
  set N := 3^K * 3^L with hN
  have hNpos : 0 < N := by positivity
  set P := 2 * 3^k with hP
  -- head weights for tail `a`
  set f : ℕ → ℕ → ℂ := fun a j => (μ.real (cell N ⁻¹' {j * 3^L + a}) : ℂ) with hf
  set main : ℕ → ℂ := fun n =>
    ∑ c ∈ range N, (μ.real (cell N ⁻¹' {c}) : ℂ) * phase N (m * 2^(s+n)) c with hmain
  have hmain_eq : ∀ n, main n = ∑ a ∈ range (3^L),
      phase N (m * 2^(s+n)) a * transform (3^K) (f a) (m * 2^(s+n)) := by
    intro n
    simp only [hmain, hN]
    rw [sum_range_mul_regroup]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold transform
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := phase_mul_add (3^K) (3^L) (by positivity) (m * 2^(s+n)) j a
    push_cast at this ⊢
    rw [this, hf]
    simp only
    push_cast
    ring
  have herr : ∀ n ∈ range P, ‖∫ x, fourier (m * 2^(s+n)) x ∂μ - main n‖ ≤
      2 * Real.pi * (|(m : ℝ)| * 2^(s + 2 * 3^k)) / N := by
    intro n hn
    refine (norm_integral_fourier_sub_le μ hNpos _).trans ?_
    have hnP : n < 2 * 3^k := Finset.mem_range.1 hn
    have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
    gcongr
    push_cast
    rw [abs_mul, abs_pow, abs_two]
    gcongr
    all_goals first | norm_num | omega
  -- the main sums
  have hmain_bd : ‖∑ n ∈ range P, main n‖ ≤
      Real.sqrt ((P : ℕ) * (3^K : ℕ)) * fiberQ μ K L := by
    calc ‖∑ n ∈ range P, main n‖
        ≤ ∑ n ∈ range P, ‖main n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ range P, ∑ a ∈ range (3^L), ‖transform (3^K) (f a) (m * 2^(s+n))‖ := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [hmain_eq]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [norm_mul, norm_phase, one_mul]
      _ = ∑ a ∈ range (3^L), ∑ n ∈ range P, ‖transform (3^K) (f a) (m * 2^(s+n))‖ :=
          Finset.sum_comm
      _ ≤ ∑ a ∈ range (3^L), Real.sqrt ((P : ℕ) * (3^K : ℕ)) *
            Real.sqrt (∑ j ∈ range (3^K), (μ.real (cell N ⁻¹' {j * 3^L + a})) ^ 2) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine (sum_le_sqrt_card_mul _ _ fun _ _ => norm_nonneg _).trans ?_
          rw [← Real.sqrt_mul (by positivity), Finset.card_range]
          apply Real.sqrt_le_sqrt
          have hpar := sum_period_norm_transform_sq_le k m hm s (f a)
          have hfa : ∀ j, ‖f a j‖ ^ 2 = (μ.real (cell N ⁻¹' {j * 3^L + a})) ^ 2 := by
            intro j
            simp only [hf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          simp only [hfa] at hpar
          calc (P : ℝ) * ∑ n ∈ range P, ‖transform (3^K) (f a) (m * 2^(s+n))‖ ^ 2
              ≤ (P : ℝ) * ((3^(k+1) : ℕ) * ∑ j ∈ range (3^(k+1)),
                  (μ.real (cell N ⁻¹' {j * 3^L + a})) ^ 2) := by
                gcongr
            _ = _ := by push_cast; ring
      _ = Real.sqrt ((P : ℕ) * (3^K : ℕ)) * fiberQ μ K L := by
          rw [← Finset.mul_sum]
          rfl
  -- assemble
  have hsplit : ∑ n ∈ range P, ∫ x, fourier (m * 2^(s+n)) x ∂μ =
      ∑ n ∈ range P, main n +
        ∑ n ∈ range P, (∫ x, fourier (m * 2^(s+n)) x ∂μ - main n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hmain_bd ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum herr).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Rudolph's corollary from fiber-collision decay -/

/-- **Open node (believed; English proof in the module docstring).**  For a `×3`-invariant
probability with exponentially small ternary cylinders, the fiber collision at head rank `k+1`
can be made uniformly small in the tail rank.

The English proof uses the information-function chain rule
`I(P_K | T^{-K}B) = Σ_{i<K} g ∘ Tⁱ`.  The sets `{Σ_i g ∘ Tⁱ ≤ M}` are invariant, and on them
`∫ g = 0`, i.e. zero entropy, which cylinder decay forbids.  So `q_K → 0`.  Then `fiberQ` is
bounded by `√q_K` through martingale convergence of the cell weights in `L` and Jensen.
It concerns `×3` only. -/
def FiberCollisionDecay : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    RudolphFourier.TernaryCylinderDecay μ →
    ∀ ε > 0, ∃ k : ℕ, ∀ L : ℕ, fiberQ μ (k+1) L ≤ ε

theorem fourier_nat_mul_apply (p : ℕ) (k : ℤ) (x : UnitAddCircle) :
    fourier ((p : ℤ) * k) x = fourier k (p • x) := by
  rw [fourier_apply, fourier_apply, mul_comm, mul_zsmul, natCast_zsmul]

theorem integral_fourier_nat_mul {μ : Measure UnitAddCircle} (p : ℕ)
    (hp : MeasurePreserving (fun x : UnitAddCircle => p • x) μ μ) (k : ℤ) :
    ∫ x, fourier ((p : ℤ) * k) x ∂μ = ∫ x, fourier k x ∂μ := by
  simp_rw [fourier_nat_mul_apply]
  have := integral_map (μ := μ) hp.measurable.aemeasurable
    ((fourier k).continuous.aestronglyMeasurable)
  rw [hp.map_eq] at this
  exact this.symm

/-- Under `×2`-invariance and small fiber collisions, coefficients prime to 3 vanish. -/
theorem integral_fourier_eq_zero_of_fiber {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h2 : MeasurePreserving (fun x : UnitAddCircle => 2 • x) μ μ)
    (hF : ∀ ε > 0, ∃ k : ℕ, ∀ L : ℕ, fiberQ μ (k+1) L ≤ ε)
    {m : ℤ} (hm : ¬ (3:ℤ) ∣ m) : ∫ x, fourier m x ∂μ = 0 := by
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := hF (ε / 3) (by positivity)
  set P : ℕ := 2 * 3^k with hP
  have hPpos : (0 : ℝ) < P := by positivity
  set c : ℝ := 2 * Real.pi * (|(m : ℝ)| * 2^(0 + 2 * 3^k)) with hc
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (c / (ε / 3)) (by norm_num : (1:ℝ) < 3)
  have hbd := norm_sum_period_le μ k L m hm 0
  have hconst : ∀ n, ∫ x, fourier (m * 2^(0+n)) x ∂μ = ∫ x, fourier m x ∂μ := fun n =>
    RudolphFourier.integral_fourier_two_pow_mul h2 m (0+n)
  simp only [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast] at hbd
  -- the error term
  have hN : (0 : ℝ) < ((3^(k+1) * 3^L : ℕ) : ℝ) := by positivity
  have herr : c / ((3^(k+1) * 3^L : ℕ) : ℝ) ≤ ε / 3 := by
    rw [div_le_iff₀ hN]
    have h3L : c / (ε / 3) < 3^L := hL
    rw [div_lt_iff₀ (by positivity)] at h3L
    push_cast
    have h1 : (1:ℝ) ≤ 3^(k+1) := one_le_pow₀ (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (by positivity : (0:ℝ) < 3^L * (ε/3)))
    nlinarith
  have hsq : Real.sqrt ((P : ℕ) * (3^(k+1) : ℕ)) ≤ 2 * P := by
    rw [show (2 * (P : ℝ)) = Real.sqrt ((2 * P) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    rw [hP]
    push_cast
    rw [pow_succ]
    nlinarith [sq_nonneg ((3:ℝ)^k), pow_pos (by norm_num : (0:ℝ) < 3) k]
  have hQ := hk L
  have hQ0 : 0 ≤ fiberQ μ (k+1) L :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have key : (P : ℝ) * ‖∫ x, fourier m x ∂μ‖ ≤ P * ε := by
    refine hbd.trans ?_
    calc Real.sqrt ((P : ℕ) * (3^(k+1) : ℕ)) * fiberQ μ (k+1) L +
          (P : ℝ) * (c / ((3^(k+1) * 3^L : ℕ) : ℝ))
        ≤ (2 * P) * (ε / 3) + P * (ε / 3) := by
          gcongr
      _ = P * ε := by ring
  have := le_of_mul_le_mul_left key hPpos
  linarith

/-- **Rudolph's corollary from fiber-collision decay** (no pointwise Host theorem). -/
theorem rudolphCylinderRigidity_of_fiberCollisionDecay (hF : FiberCollisionDecay) :
    RudolphCylinderRigidity := by
  intro μ hμ h2 h3 hdec
  have hF' := hF μ hμ h3 hdec
  apply RudolphFourier.eq_volume_of_integral_fourier
  suffices ∀ n : ℕ, ∀ m : ℤ, m.natAbs = n → m ≠ 0 → ∫ x, fourier m x ∂μ = 0 from
    fun m hm => this _ m rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hmn hm
    by_cases h3m : (3:ℤ) ∣ m
    · obtain ⟨m1, rfl⟩ := h3m
      have hm1 : m1 ≠ 0 := by rintro rfl; simp at hm
      have h3' : MeasurePreserving (fun x : UnitAddCircle => (3:ℕ) • x) μ μ := h3
      rw [show (3:ℤ) * m1 = ((3:ℕ):ℤ) * m1 by norm_num, integral_fourier_nat_mul 3 h3']
      refine ih m1.natAbs ?_ m1 rfl hm1
      rw [← hmn, Int.natAbs_mul]
      have := Int.natAbs_pos.2 hm1
      simp only [Int.reduceAbs]
      omega
    · exact integral_fourier_eq_zero_of_fiber h2 hF' h3m

/-- The lane's first headline with fiber-collision decay in place of Rudolph. -/
theorem siteWordDecay_iff_senary_normal_of_fiber (hF : FiberCollisionDecay) :
    SiteWordDecay ↔ IsNormal 6 (concatenation 2 6) :=
  siteWordDecay_iff_senary_normal (rudolphCylinderRigidity_of_fiberCollisionDecay hF)

/-! ## Control: the decay hypothesis carries the content -/

/-- `FiberCollisionDecay` with the cylinder-decay hypothesis dropped. -/
def FiberCollisionDecayNoDecay : Prop :=
  ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    ∀ ε > 0, ∃ k : ℕ, ∀ L : ℕ, fiberQ μ (k+1) L ≤ ε

theorem lift_zero : lift 0 = 0 := by
  have h0 : ((0:ℝ) : UnitAddCircle) = 0 := by simp
  unfold lift
  rw [← h0, AddCircle.equivIco_coe_eq (by simp : (0:ℝ) ∈ Set.Ico 0 (0+1))]

theorem cell_zero (N : ℕ) : cell N 0 = 0 := by
  unfold cell
  rw [lift_zero]
  simp

theorem one_le_fiberQ_dirac (K L : ℕ) : 1 ≤ fiberQ (Measure.dirac 0) K L := by
  have hcell : (Measure.dirac (0 : UnitAddCircle)).real (cell (3^K * 3^L) ⁻¹' {0 * 3^L + 0}) = 1 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurable_cell _ (measurableSet_singleton _))]
    simp [cell_zero]
  unfold fiberQ
  refine le_trans ?_ (Finset.single_le_sum (f := fun a => Real.sqrt (∑ j ∈ range (3^K),
    ((Measure.dirac (0 : UnitAddCircle)).real (cell (3^K * 3^L) ⁻¹' {j * 3^L + a})) ^ 2))
    (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.2 (by positivity : 0 < 3^L)))
  refine le_trans (le_of_eq Real.sqrt_one.symm) (Real.sqrt_le_sqrt ?_)
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun j => ((Measure.dirac (0 : UnitAddCircle)).real
    (cell (3^K * 3^L) ⁻¹' {j * 3^L + 0})) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_range.2 (by positivity : 0 < 3^K)))
  rw [hcell]
  norm_num

/-- **Control.**  Without cylinder decay, fiber collisions need not vanish: `δ₀` keeps
`fiberQ ≥ 1`. -/
theorem not_fiberCollisionDecayNoDecay : ¬ FiberCollisionDecayNoDecay := by
  intro h
  have hm : Measurable (fun x : UnitAddCircle => 3 • x) := (continuous_id.nsmul 3).measurable
  have hpres : MeasurePreserving (fun x : UnitAddCircle => 3 • x)
      (Measure.dirac 0) (Measure.dirac 0) := by
    refine ⟨hm, ?_⟩
    rw [Measure.map_dirac' hm]
    simp
  obtain ⟨k, hk⟩ := h (Measure.dirac 0) inferInstance hpres (1/2) (by norm_num)
  have := (one_le_fiberQ_dirac (k+1) 0).trans (hk 0)
  norm_num at this

end NormalNumbers.ConjecturePoolDigits.HostFiber
