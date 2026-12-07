/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.TwistLattice
import NormalNumbers.CollatzMirror.BinomialChernoff

/-!
# The off-ray envelope of `ν̂` on the `{2,3}` lattice

Lane G, lap 24.  The lattice law `‖ν̂(c 2^x 3^y)‖ ≤ C/√(x+1)` (laps 22–23) is sharp only on the
drift ray `x = 2y` (the `12^a` direction, where `√(πa) ν̂(12^a) → K`).  Off the ray the walk
`F(x,y) = ½F(x-1,y) + ½F(x-1,y-1)` exits on an axis far from the origin, where every-rate decay
holds, except on a Chernoff-rare event.  The result is a Gaussian-scale envelope:

**`exists_norm_nuHat_offray_le`**: for every `A` there is one `C` such that for every two-map
measure `ν`, every twist `c` prime to `6` and all `x, y`,
`‖ν̂(c 2^x 3^y)‖ · ((x - 2y)² + 1)^A ≤ C (x + y + 1)^A`.

So `ν̂` decays at every rate as soon as `|x - 2y| ≥ (x + y)^{1/2 + ε}`; in particular along every
lattice ray except the drift ray (**`exists_norm_nuHat_ray_le_pow`**: for `p ≠ 2q`,
`‖ν̂(c 2^{pt} 3^{qt})‖ ≤ C_A (t+1)^{-A}`): the base `2^p 3^q` is a fast base unless it is a power
of `12`.

Proof: the exit formula; the `2^x`-axis exit at `x'` has negative-binomial weight, the `3^y`-axis
exit at `y'` binomial weight; exits near the origin (`x' < |x-2y|/4`, resp. `y' < |x-2y|/4`) or on
the wrong axis need a deviation `≥ |x-2y|/4` of a binomial count (Hoeffding,
`BinomialChernoff.lean`), exits far out see the every-rate axis bounds.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier
open NormalNumbers.CollatzMirror.Chernoff

/-! ### Weights -/

/-- Splitting a weighted sum of values in `[0, 1]` that are `≤ ε` off a bad set. -/
theorem sum_mul_le_split {ι : Type*} (I : Finset ι) (w v : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ i ∈ I, 0 ≤ w i) (hv1 : ∀ i ∈ I, v i ≤ 1)
    (hvε : ∀ i ∈ I, ¬ p i → v i ≤ ε) :
    ∑ i ∈ I, w i * v i ≤ ε * ∑ i ∈ I, w i + ∑ i ∈ I with p i, w i := by
  calc ∑ i ∈ I, w i * v i ≤ ∑ i ∈ I, (ε * w i + if p i then w i else 0) := by
        refine sum_le_sum fun i hi => ?_
        by_cases h : p i
        · simp only [h, if_true]
          have h1 := mul_le_mul_of_nonneg_left (hv1 i hi) (hw i hi)
          have h2 := mul_nonneg hε (hw i hi)
          linarith
        · simp only [h, if_false, add_zero]
          rw [mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hvε i hi h) (hw i hi)
    _ = ε * ∑ i ∈ I, w i + ∑ i ∈ I with p i, w i := by
        rw [sum_add_distrib, ← mul_sum, Finset.sum_filter]

/-- The negative-binomial exit weights from the left: trials `x - x'` for `x' < m`. -/
theorem sum_range_negbin_eq (Y x m : ℕ) (hm : m ≤ x) :
    ∑ x' ∈ range m, (((x - x' - 1).choose Y : ℕ) : ℝ) / 2 ^ (x - x')
      = binLe Y (x - m) - binLe Y x := by
  have h := sum_Ico_choose_div_eq Y (x - m) m
  rw [Nat.sub_add_cancel hm] at h
  rw [← h]
  refine Finset.sum_nbij' (fun x' => x - 1 - x') (fun n => x - 1 - n) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_range] at ha
    rw [mem_Ico]
    omega
  · intro a ha
    rw [mem_Ico] at ha
    rw [mem_range]
    omega
  · intro a ha
    rw [mem_range] at ha
    omega
  · intro a ha
    rw [mem_Ico] at ha
    omega
  · intro a ha
    have ha' := mem_range.mp ha
    rw [show x - a - 1 = x - 1 - a by omega, show x - a = x - 1 - a + 1 by omega]

/-- Total negative-binomial exit weight. -/
theorem sum_range_negbin_total (Y x : ℕ) :
    ∑ x' ∈ range x, (((x - x' - 1).choose Y : ℕ) : ℝ) / 2 ^ (x - x') = 1 - binLe Y x := by
  rw [sum_range_negbin_eq Y x x le_rfl, Nat.sub_self, binLe_zero]

theorem sum_range_negbin_le_one (Y x : ℕ) :
    ∑ x' ∈ range x, (((x - x' - 1).choose Y : ℕ) : ℝ) / 2 ^ (x - x') ≤ 1 := by
  rw [sum_range_negbin_total]
  linarith [binLe_nonneg Y x]

/-- Reindexing the binomial exit weights `C(x, y - y')`. -/
theorem sum_choose_sub_eq_image (x y : ℕ) (S : Finset ℕ) (hS : ∀ y' ∈ S, y' ≤ y) :
    ∑ y' ∈ S, ((x.choose (y - y') : ℕ) : ℝ)
      = ∑ k ∈ S.image (fun y' => y - y'), ((x.choose k : ℕ) : ℝ) := by
  rw [Finset.sum_image]
  intro a ha b hb hab
  have h1 := hS a (by simpa using ha)
  have h2 := hS b (by simpa using hb)
  simp only at hab
  omega

theorem sum_choose_sub_div_le_one (x y : ℕ) (S : Finset ℕ) (hS : ∀ y' ∈ S, y' ≤ y) :
    ∑ y' ∈ S, ((x.choose (y - y') : ℕ) : ℝ) / 2 ^ x ≤ 1 := by
  rw [← sum_div, sum_choose_sub_eq_image x y S hS, div_le_one (by positivity)]
  have h := sum_choose_mul_le_range x (fun _ => 1) (fun _ => zero_le_one) (S.image (fun y' => y - y'))
  simp only [mul_one] at h
  refine h.trans (le_of_eq ?_)
  exact_mod_cast Nat.sum_range_choose x

theorem sum_choose_sub_div_le_exp_lower (x y : ℕ) (S : Finset ℕ) (hS : ∀ y' ∈ S, y' ≤ y)
    {s : ℝ} (hs : 0 ≤ s) (hT : ∀ y' ∈ S, ((y - y' : ℕ) : ℝ) + s ≤ x / 2) :
    ∑ y' ∈ S, ((x.choose (y - y') : ℕ) : ℝ) / 2 ^ x ≤ Real.exp (-(2 * s ^ 2 / x)) := by
  rw [← sum_div, sum_choose_sub_eq_image x y S hS, div_le_iff₀ (by positivity)]
  refine (sum_choose_le_of_le_half x hs _ fun k hk => ?_).trans (le_of_eq (mul_comm _ _))
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hk
  exact hT y' hy'

theorem sum_choose_sub_div_le_exp_upper (x y : ℕ) (S : Finset ℕ) (hS : ∀ y' ∈ S, y' ≤ y)
    {s : ℝ} (hs : 0 ≤ s) (hT : ∀ y' ∈ S, (x : ℝ) / 2 + s ≤ ((y - y' : ℕ) : ℝ)) :
    ∑ y' ∈ S, ((x.choose (y - y') : ℕ) : ℝ) / 2 ^ x ≤ Real.exp (-(2 * s ^ 2 / x)) := by
  rw [← sum_div, sum_choose_sub_eq_image x y S hS, div_le_iff₀ (by positivity)]
  refine (sum_choose_le_of_half_le x hs _ fun k hk => ?_).trans (le_of_eq (mul_comm _ _))
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hk
  exact hT y' hy'

/-- `exp(-2s²/n) ≤ exp(-2s²/x)` for `0 < n ≤ x`. -/
theorem exp_neg_div_mono {s : ℝ} {n x : ℝ} (hn : 0 < n) (hnx : n ≤ x) :
    Real.exp (-(2 * s ^ 2 / n)) ≤ Real.exp (-(2 * s ^ 2 / x)) := by
  apply Real.exp_le_exp.mpr
  have : 2 * s ^ 2 / x ≤ 2 * s ^ 2 / n := div_le_div_of_nonneg_left (by positivity) hn hnx
  linarith

/-! ### The arithmetic of the envelope -/

/-- `C'/(m+1)^{2A} + 2 e^{-W²/(8x)}`, times `(W²+1)^A`, is `O((x+y+1)^A)` when `W < 4(m+1)`. -/
theorem offray_arith (A : ℕ) {C' : ℝ} (hC' : 0 ≤ C') {x y W m : ℕ} (hx : 1 ≤ x)
    (hWm : W < 4 * (m + 1)) {F : ℝ}
    (hF : F ≤ C' / ((m : ℝ) + 1) ^ (2 * A) + 2 * Real.exp (-((W : ℝ) ^ 2 / (8 * x)))) :
    F * ((W : ℝ) ^ 2 + 1) ^ A ≤ (C' * 17 ^ A + 6 * A.factorial * 8 ^ A) * ((x : ℝ) + y + 1) ^ A := by
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hP0 : 0 ≤ ((W : ℝ) ^ 2 + 1) ^ A := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- the axis part
  have ha : C' / ((m : ℝ) + 1) ^ (2 * A) * ((W : ℝ) ^ 2 + 1) ^ A ≤ C' * 17 ^ A := by
    have hW : (W : ℝ) ^ 2 + 1 ≤ 17 * ((m : ℝ) + 1) ^ 2 := by
      have h43 : (W : ℝ) ≤ 4 * m + 3 := by exact_mod_cast (by omega : W ≤ 4 * m + 3)
      have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hm0' : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_le_mul h43 h43 hW0 (by positivity)]
    calc C' / ((m : ℝ) + 1) ^ (2 * A) * ((W : ℝ) ^ 2 + 1) ^ A
        ≤ C' / ((m : ℝ) + 1) ^ (2 * A) * (17 * ((m : ℝ) + 1) ^ 2) ^ A :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hW A) (by positivity)
      _ = C' * 17 ^ A := by
          have hne : ((m : ℝ) + 1) ^ (2 * A) ≠ 0 := by positivity
          rw [mul_pow, ← pow_mul]
          field_simp
  -- the Chernoff part
  have hb : 2 * Real.exp (-((W : ℝ) ^ 2 / (8 * x))) * ((W : ℝ) ^ 2 + 1) ^ A
      ≤ 6 * A.factorial * 8 ^ A * (x : ℝ) ^ A := by
    set z : ℝ := (W : ℝ) ^ 2 / (8 * x) with hz
    have hz0 : 0 ≤ z := by positivity
    have hWz : (W : ℝ) ^ 2 + 1 ≤ 8 * x * (z + 1) := by
      have h8 : 8 * (x : ℝ) * z = (W : ℝ) ^ 2 := by
        rw [hz]
        field_simp
      nlinarith
    have hfac : (z + 1) ^ A ≤ A.factorial * Real.exp (z + 1) := by
      have h := Real.pow_div_factorial_le_exp (x := z + 1) (by linarith) A
      have hf : (0 : ℝ) < (A.factorial : ℝ) := by exact_mod_cast A.factorial_pos
      rw [div_le_iff₀ hf] at h
      linarith
    have he : Real.exp (-z) * Real.exp (z + 1) ≤ 3 := by
      rw [← Real.exp_add, show -z + (z + 1) = 1 by ring]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le
    calc 2 * Real.exp (-z) * ((W : ℝ) ^ 2 + 1) ^ A ≤ 2 * Real.exp (-z) * (8 * x * (z + 1)) ^ A :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWz A) (by positivity)
      _ = 2 * (8 ^ A * (x : ℝ) ^ A) * (Real.exp (-z) * (z + 1) ^ A) := by rw [mul_pow, mul_pow]; ring
      _ ≤ 2 * (8 ^ A * (x : ℝ) ^ A) * (Real.exp (-z) * (A.factorial * Real.exp (z + 1))) := by
          gcongr
      _ = 2 * (8 ^ A * (x : ℝ) ^ A) * A.factorial * (Real.exp (-z) * Real.exp (z + 1)) := by ring
      _ ≤ 2 * (8 ^ A * (x : ℝ) ^ A) * A.factorial * 3 := by gcongr
      _ = 6 * A.factorial * 8 ^ A * (x : ℝ) ^ A := by ring
  have hxy : (x : ℝ) ≤ (x : ℝ) + y + 1 := by linarith [(Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
  have h1 : (1 : ℝ) ≤ ((x : ℝ) + y + 1) ^ A := one_le_pow₀ (by linarith)
  have hxA : (x : ℝ) ^ A ≤ ((x : ℝ) + y + 1) ^ A := pow_le_pow_left₀ (by positivity) hxy A
  calc F * ((W : ℝ) ^ 2 + 1) ^ A
      ≤ (C' / ((m : ℝ) + 1) ^ (2 * A) + 2 * Real.exp (-((W : ℝ) ^ 2 / (8 * x)))) *
          ((W : ℝ) ^ 2 + 1) ^ A := mul_le_mul_of_nonneg_right hF hP0
    _ = C' / ((m : ℝ) + 1) ^ (2 * A) * ((W : ℝ) ^ 2 + 1) ^ A +
          2 * Real.exp (-((W : ℝ) ^ 2 / (8 * x))) * ((W : ℝ) ^ 2 + 1) ^ A := by ring
    _ ≤ C' * 17 ^ A + 6 * A.factorial * 8 ^ A * (x : ℝ) ^ A := add_le_add ha hb
    _ ≤ C' * 17 ^ A * ((x : ℝ) + y + 1) ^ A + 6 * A.factorial * 8 ^ A * ((x : ℝ) + y + 1) ^ A :=
        add_le_add (le_mul_of_one_le_right (by positivity) h1)
          (mul_le_mul_of_nonneg_left hxA (by positivity))
    _ = (C' * 17 ^ A + 6 * A.factorial * 8 ^ A) * ((x : ℝ) + y + 1) ^ A := by ring

/-! ### The envelope -/

/-- **The off-ray envelope from axis bounds.**  If both axes through the twist `c` decay like
`(·+1)^{-2A}`, then `‖ν̂(c 2^x 3^y)‖ ((x - 2y)² + 1)^A ≤ C (x + y + 1)^A` with an explicit `C`. -/
theorem norm_nuHat_offray_le_of_axes (A : ℕ) {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (c : ℕ)
    (hax : ∀ x' : ℕ, ‖nuHat ν ((c : ℝ) * 2 ^ x' * 3 ^ 0)‖ ≤ C₂ / ((x' : ℝ) + 1) ^ (2 * A))
    (hay : ∀ y' : ℕ, ‖nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y')‖ ≤ C₃ / ((y' : ℝ) + 1) ^ (2 * A))
    (x y : ℕ) :
    ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖ * (((x : ℝ) - 2 * y) ^ 2 + 1) ^ A
      ≤ ((C₂ + C₃) * 17 ^ A + 6 * A.factorial * 8 ^ A + (C₂ + C₃) * 4 ^ A) *
          ((x : ℝ) + y + 1) ^ A := by
  set C' : ℝ := C₂ + C₃ with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hN1 : (1 : ℝ) ≤ ((x : ℝ) + y + 1) ^ A :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x), (Nat.cast_nonneg y : (0 : ℝ) ≤ y)])
  have hfinal : C' * 17 ^ A + 6 * A.factorial * 8 ^ A
      ≤ C' * 17 ^ A + 6 * A.factorial * 8 ^ A + C' * 4 ^ A := by
    have : 0 ≤ C' * 4 ^ A := by positivity
    linarith
  have hNA : 0 ≤ ((x : ℝ) + y + 1) ^ A := by positivity
  -- the axes
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · -- `x = 0`: the `3^y` axis
    have hb := hay y
    have hW : ((((0 : ℕ) : ℝ) - 2 * y) ^ 2 + 1) ≤ 4 * ((y : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_nonneg y : (0 : ℝ) ≤ y)
      push_cast
      nlinarith
    calc ‖nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y)‖ * ((((0 : ℕ) : ℝ) - 2 * y) ^ 2 + 1) ^ A
        ≤ C₃ / ((y : ℝ) + 1) ^ (2 * A) * (4 * ((y : ℝ) + 1) ^ 2) ^ A :=
          mul_le_mul hb (pow_le_pow_left₀ (by positivity) hW A) (by positivity) (by positivity)
      _ = C₃ * 4 ^ A := by
          have hne : ((y : ℝ) + 1) ^ (2 * A) ≠ 0 := by positivity
          rw [mul_pow, ← pow_mul]
          field_simp
      _ ≤ C' * 4 ^ A := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (C' * 17 ^ A + 6 * A.factorial * 8 ^ A + C' * 4 ^ A) * 1 := by
          have h0 : 0 ≤ C' * 17 ^ A + 6 * A.factorial * 8 ^ A := by positivity
          linarith
      _ ≤ (C' * 17 ^ A + 6 * A.factorial * 8 ^ A + C' * 4 ^ A) * ((((0 : ℕ) : ℝ)) + y + 1) ^ A :=
          mul_le_mul_of_nonneg_left hN1 (by positivity)
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · -- `y = 0`: the `2^x` axis
    have hb := hax x
    have hW : (((x : ℝ) - 2 * ((0 : ℕ) : ℝ)) ^ 2 + 1) ≤ ((x : ℝ) + 1) ^ 2 := by
      have := (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
      push_cast
      nlinarith
    calc ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ (0 : ℕ))‖ * (((x : ℝ) - 2 * ((0 : ℕ) : ℝ)) ^ 2 + 1) ^ A
        ≤ C₂ / ((x : ℝ) + 1) ^ (2 * A) * (((x : ℝ) + 1) ^ 2) ^ A :=
          mul_le_mul hb (pow_le_pow_left₀ (by positivity) hW A) (by positivity) (by positivity)
      _ = C₂ := by
          have hne : ((x : ℝ) + 1) ^ (2 * A) ≠ 0 := by positivity
          rw [← pow_mul]
          field_simp
      _ ≤ C' * 4 ^ A := by
          have h4 : (1 : ℝ) ≤ 4 ^ A := one_le_pow₀ (by norm_num)
          calc C₂ ≤ C' := by linarith
            _ ≤ C' * 4 ^ A := le_mul_of_one_le_right hC'0 h4
      _ ≤ (C' * 17 ^ A + 6 * A.factorial * 8 ^ A + C' * 4 ^ A) * 1 := by
          have h0 : 0 ≤ C' * 17 ^ A + 6 * A.factorial * 8 ^ A := by positivity
          linarith
      _ ≤ (C' * 17 ^ A + 6 * A.factorial * 8 ^ A + C' * 4 ^ A) * ((x : ℝ) + ((0 : ℕ) : ℝ) + 1) ^ A :=
          mul_le_mul_of_nonneg_left hN1 (by positivity)
  -- interior: the exit formula
  have hexit := nuHat_int_exit_formula hν (c : ℤ) x y hy
  simp only [Int.cast_natCast] at hexit
  -- the two weighted sums
  set w1 : ℕ → ℝ := fun x' => (((x - x' - 1).choose (y - 1) : ℕ) : ℝ) / 2 ^ (x - x') with hw1
  set v1 : ℕ → ℝ := fun x' => ‖nuHat ν ((c : ℝ) * 2 ^ x' * 3 ^ 0)‖ with hv1
  set w2 : ℕ → ℝ := fun y' => ((x.choose (y - y') : ℕ) : ℝ) / 2 ^ x with hw2
  set v2 : ℕ → ℝ := fun y' => ‖nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y')‖ with hv2
  have hF : ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖
      ≤ ∑ x' ∈ range x, w1 x' * v1 x' + ∑ y' ∈ Icc 1 y, w2 y' * v2 y' := by
    rw [hexit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x' _ => ?_))
      rw [norm_mul, norm_cast_div_two_pow_lat]
    · refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun y' _ => ?_))
      rw [norm_mul, norm_cast_div_two_pow_lat]
  have hw1n : ∀ x' ∈ range x, 0 ≤ w1 x' := fun _ _ => by positivity
  have hw2n : ∀ y' ∈ Icc 1 y, 0 ≤ w2 y' := fun _ _ => by positivity
  have hv1one : ∀ x' ∈ range x, v1 x' ≤ 1 := fun _ _ => norm_nuHat_le_one hν _
  have hv2one : ∀ y' ∈ Icc 1 y, v2 y' ≤ 1 := fun _ _ => norm_nuHat_le_one hν _
  have hIcc : ∀ y' ∈ Icc 1 y, y' ≤ y := fun y' hy' => (mem_Icc.mp hy').2
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  by_cases hcase : 2 * y ≤ x
  · -- the `2`-side: `U = x - 2y`
    set U : ℕ := x - 2 * y with hU
    set m : ℕ := U / 4 with hm
    have hmU : 4 * m ≤ U := by omega
    have hmx : m < x := by omega
    have hmr : (m : ℝ) ≤ (U : ℝ) / 4 := by
      have : (4 * m : ℕ) ≤ U := hmU
      have h' : (4 : ℝ) * m ≤ U := by exact_mod_cast this
      linarith
    have hUr : (U : ℝ) = x - 2 * y := by rw [hU, Nat.cast_sub hcase]; push_cast; ring
    have hE : ∀ s : ℝ, (U : ℝ) / 4 ≤ s →
        Real.exp (-(2 * s ^ 2 / x)) ≤ Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
      intro s hs
      apply Real.exp_le_exp.mpr
      have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
      have hs2 : ((U : ℝ) / 4) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have : (U : ℝ) ^ 2 / (8 * x) ≤ 2 * s ^ 2 / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]
        nlinarith
      linarith
    -- the `2^x` axis
    have hT1 : ∑ x' ∈ range x, w1 x' * v1 x'
        ≤ C₂ / ((m : ℝ) + 1) ^ (2 * A) + Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
      have hsplit := sum_mul_le_split (range x) w1 v1 (fun x' => x' < m)
        (by positivity : 0 ≤ C₂ / ((m : ℝ) + 1) ^ (2 * A)) hw1n hv1one (fun x' _ hx' => by
          simp only [not_lt] at hx'
          refine (hax x').trans (div_le_div_of_nonneg_left hC₂ (by positivity) ?_)
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : m ≤ x' := by omega
          have : (m : ℝ) ≤ x' := by exact_mod_cast this
          linarith)
      have hfil : (range x).filter (fun x' => x' < m) = range m := by
        ext a; simp only [mem_filter, mem_range]; omega
      rw [hfil] at hsplit
      have htot : ∑ x' ∈ range x, w1 x' ≤ 1 := sum_range_negbin_le_one (y - 1) x
      have hbad : ∑ x' ∈ range m, w1 x' ≤ Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
        have heq := sum_range_negbin_eq (y - 1) x m hmx.le
        have hB : binLe (y - 1) (x - m) ≤ Real.exp (-(2 * ((U : ℝ) / 4) ^ 2 / ((x - m : ℕ) : ℝ))) := by
          unfold binLe
          rw [← sum_div, div_le_iff₀ (by positivity)]
          refine (sum_choose_le_of_le_half (x - m) (by positivity) _ fun k hk => ?_).trans
            (le_of_eq (mul_comm _ _))
          have hk' : k ≤ y - 1 := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hkr : (k : ℝ) ≤ (y : ℝ) - 1 := by
            have : k + 1 ≤ y := by omega
            have : (k : ℝ) + 1 ≤ y := by exact_mod_cast this
            linarith
          rw [Nat.cast_sub hmx.le]
          linarith
        have hmono := exp_neg_div_mono (s := (U : ℝ) / 4)
          (n := ((x - m : ℕ) : ℝ)) (x := (x : ℝ)) (by
            have : 0 < x - m := by omega
            exact_mod_cast this) (by exact_mod_cast Nat.sub_le x m)
        calc ∑ x' ∈ range m, w1 x' = binLe (y - 1) (x - m) - binLe (y - 1) x := heq
          _ ≤ binLe (y - 1) (x - m) := by linarith [binLe_nonneg (y - 1) x]
          _ ≤ _ := hB.trans (hmono.trans (hE _ le_rfl))
      calc ∑ x' ∈ range x, w1 x' * v1 x'
          ≤ C₂ / ((m : ℝ) + 1) ^ (2 * A) * ∑ x' ∈ range x, w1 x' + ∑ x' ∈ range m, w1 x' := hsplit
        _ ≤ C₂ / ((m : ℝ) + 1) ^ (2 * A) * 1 + Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
            gcongr
        _ = _ := by rw [mul_one]
    -- the `3^y` axis: a wrong-side exit
    have hT2 : ∑ y' ∈ Icc 1 y, w2 y' * v2 y' ≤ Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
      calc ∑ y' ∈ Icc 1 y, w2 y' * v2 y' ≤ ∑ y' ∈ Icc 1 y, w2 y' :=
            sum_le_sum fun y' hy' => mul_le_of_le_one_right (hw2n y' hy') (hv2one y' hy')
        _ ≤ Real.exp (-(2 * ((U : ℝ) / 2) ^ 2 / x)) := by
            refine sum_choose_sub_div_le_exp_lower x y _ hIcc (by positivity) fun y' hy' => ?_
            have h1 := (mem_Icc.mp hy').1
            have h2 := (mem_Icc.mp hy').2
            rw [Nat.cast_sub h2]
            have : (1 : ℝ) ≤ y' := by exact_mod_cast h1
            linarith
        _ ≤ _ := hE _ (by have : (0 : ℝ) ≤ U := Nat.cast_nonneg U; linarith)
    have hW : ((x : ℝ) - 2 * y) ^ 2 = (U : ℝ) ^ 2 := by rw [hUr]
    rw [hW]
    refine (offray_arith A hC'0 (y := y) hx (by omega : U < 4 * (m + 1)) ?_).trans
      (mul_le_mul_of_nonneg_right hfinal hNA)
    calc ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖
        ≤ (C₂ / ((m : ℝ) + 1) ^ (2 * A) + Real.exp (-((U : ℝ) ^ 2 / (8 * x))))
          + Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := hF.trans (add_le_add hT1 hT2)
      _ ≤ C' / ((m : ℝ) + 1) ^ (2 * A) + 2 * Real.exp (-((U : ℝ) ^ 2 / (8 * x))) := by
          have : C₂ / ((m : ℝ) + 1) ^ (2 * A) ≤ C' / ((m : ℝ) + 1) ^ (2 * A) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
  · -- the `3`-side: `V = 2y - x`
    simp only [not_le] at hcase
    set V : ℕ := 2 * y - x with hV
    set m : ℕ := V / 4 with hm
    have hmV : 4 * m ≤ V := by omega
    have hmr : (m : ℝ) ≤ (V : ℝ) / 4 := by
      have h' : (4 : ℝ) * m ≤ V := by exact_mod_cast hmV
      linarith
    have hVr : (V : ℝ) = 2 * y - x := by rw [hV, Nat.cast_sub hcase.le]; push_cast; ring
    have hE : ∀ s : ℝ, (V : ℝ) / 4 ≤ s →
        Real.exp (-(2 * s ^ 2 / x)) ≤ Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
      intro s hs
      apply Real.exp_le_exp.mpr
      have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg V
      have hs2 : ((V : ℝ) / 4) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
      have : (V : ℝ) ^ 2 / (8 * x) ≤ 2 * s ^ 2 / x := by
        rw [div_le_div_iff₀ (by positivity) hx0]
        nlinarith
      linarith
    -- the `2^x` axis: a wrong-side exit
    have hT1 : ∑ x' ∈ range x, w1 x' * v1 x' ≤ Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
      calc ∑ x' ∈ range x, w1 x' * v1 x' ≤ ∑ x' ∈ range x, w1 x' :=
            sum_le_sum fun x' hx' => mul_le_of_le_one_right (hw1n x' hx') (hv1one x' hx')
        _ = 1 - binLe (y - 1) x := sum_range_negbin_total (y - 1) x
        _ ≤ (∑ k ∈ Ico (y - 1 + 1) (x + 1), (x.choose k : ℝ)) / 2 ^ x := one_sub_binLe_le _ _
        _ ≤ Real.exp (-(2 * ((V : ℝ) / 2) ^ 2 / x)) := by
            rw [div_le_iff₀ (by positivity)]
            refine (sum_choose_le_of_half_le x (by positivity) _ fun k hk => ?_).trans
              (le_of_eq (mul_comm _ _))
            have hk' := (mem_Ico.mp hk).1
            have : (y : ℝ) ≤ k := by exact_mod_cast (by omega : y ≤ k)
            linarith
        _ ≤ _ := hE _ (by have : (0 : ℝ) ≤ V := Nat.cast_nonneg V; linarith)
    -- the `3^y` axis
    have hT2 : ∑ y' ∈ Icc 1 y, w2 y' * v2 y'
        ≤ C₃ / ((m : ℝ) + 1) ^ (2 * A) + Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
      have hsplit := sum_mul_le_split (Icc 1 y) w2 v2 (fun y' => y' < m)
        (by positivity : 0 ≤ C₃ / ((m : ℝ) + 1) ^ (2 * A)) hw2n hv2one (fun y' _ hy' => by
          simp only [not_lt] at hy'
          refine (hay y').trans (div_le_div_of_nonneg_left hC₃ (by positivity) ?_)
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : m ≤ y' := by omega
          have : (m : ℝ) ≤ y' := by exact_mod_cast this
          linarith)
      have htot : ∑ y' ∈ Icc 1 y, w2 y' ≤ 1 := sum_choose_sub_div_le_one x y _ hIcc
      have hbad : ∑ y' ∈ Icc 1 y with y' < m, w2 y' ≤ Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
        refine (sum_choose_sub_div_le_exp_upper x y _ (fun y' hy' => hIcc y' (mem_filter.mp hy').1)
          (s := (V : ℝ) / 4) (by positivity) fun y' hy' => ?_).trans (hE _ le_rfl)
        have h1 := (mem_filter.mp hy').2
        have h2 := (mem_Icc.mp (mem_filter.mp hy').1).2
        rw [Nat.cast_sub h2]
        have : (y' : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : y' + 1 ≤ m)
        linarith
      calc ∑ y' ∈ Icc 1 y, w2 y' * v2 y'
          ≤ C₃ / ((m : ℝ) + 1) ^ (2 * A) * ∑ y' ∈ Icc 1 y, w2 y'
            + ∑ y' ∈ Icc 1 y with y' < m, w2 y' := hsplit
        _ ≤ C₃ / ((m : ℝ) + 1) ^ (2 * A) * 1 + Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
            gcongr
        _ = _ := by rw [mul_one]
    have hW : ((x : ℝ) - 2 * y) ^ 2 = (V : ℝ) ^ 2 := by rw [hVr]; ring
    rw [hW]
    refine (offray_arith A hC'0 (y := y) hx (by omega : V < 4 * (m + 1)) ?_).trans
      (mul_le_mul_of_nonneg_right hfinal hNA)
    calc ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖
        ≤ Real.exp (-((V : ℝ) ^ 2 / (8 * x)))
          + (C₃ / ((m : ℝ) + 1) ^ (2 * A) + Real.exp (-((V : ℝ) ^ 2 / (8 * x)))) :=
          hF.trans (add_le_add hT1 hT2)
      _ ≤ C' / ((m : ℝ) + 1) ^ (2 * A) + 2 * Real.exp (-((V : ℝ) ^ 2 / (8 * x))) := by
          have : C₃ / ((m : ℝ) + 1) ^ (2 * A) ≤ C' / ((m : ℝ) + 1) ^ (2 * A) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith

/-- **The off-ray envelope.**  One constant for every two-map measure and every twist prime to
`6`: `‖ν̂(c 2^x 3^y)‖ ((x - 2y)² + 1)^A ≤ C (x + y + 1)^A`. -/
@[blueprint (title := "Collatz mirror: nu-hat on the {2,3} lattice decays at every rate in the distance to the drift ray, at Gaussian scale")]
theorem exists_norm_nuHat_offray_le (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : Measure ℝ},
    IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 2 ∣ c → ¬ 3 ∣ c → ∀ x y : ℕ,
      ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y)‖ * (((x : ℝ) - 2 * y) ^ 2 + 1) ^ A
        ≤ C * ((x : ℝ) + y + 1) ^ A := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_nuHat_two_pow_le_pow (2 * A)
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_nuHat_twist_three_pow_le_pow (2 * A)
  refine ⟨(C₂ + C₃) * 17 ^ A + 6 * A.factorial * 8 ^ A + (C₂ + C₃) * 4 ^ A, by positivity,
    fun {ν} hν c hc2 hc3 x y => ?_⟩
  have hodd : Odd (c : ℤ) := by
    rcases Nat.even_or_odd c with h | h
    · exact absurd (even_iff_two_dvd.mp h) hc2
    · exact_mod_cast h
  refine norm_nuHat_offray_le_of_axes A hC₂ hC₃ hν c (fun x' => ?_) (fun y' => ?_) x y
  · have := h2 hν c hc3 x'
    simpa using this
  · have := h3 hν (c : ℤ) hodd y'
    simpa using this

/-- **Every lattice ray except the drift ray decays at every rate.**  For `p ≠ 2q`, one constant
for every two-map measure and every twist prime to `6`:
`‖ν̂(c 2^{pt} 3^{qt})‖ ≤ C (t+1)^{-A}`.  On the drift ray `p = 2q` the order is exactly
`|K|/√(π q t)` when the drift constant `K` is nonzero. -/
@[blueprint (title := "Collatz mirror: along every {2,3} lattice ray except the drift ray 12^a, nu-hat decays at every rate")]
theorem exists_norm_nuHat_ray_le_pow (A p q : ℕ) (hpq : p ≠ 2 * q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 2 ∣ c → ¬ 3 ∣ c → ∀ t : ℕ,
      ‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ ≤ C / ((t : ℝ) + 1) ^ A := by
  obtain ⟨C, hC, h⟩ := exists_norm_nuHat_offray_le A
  refine ⟨C * (2 * ((p : ℝ) + q + 1)) ^ A, by positivity, fun {ν} hν c hc2 hc3 t => ?_⟩
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hd : (1 : ℝ) ≤ ((p : ℝ) - 2 * q) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
    · have : (p : ℝ) + 1 ≤ 2 * q := by exact_mod_cast (by omega : p + 1 ≤ 2 * q)
      nlinarith
    · have : 2 * (q : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : 2 * q + 1 ≤ p)
      nlinarith
  have hlow : ((t : ℝ) + 1) ^ 2 ≤ 2 * ((((p * t : ℕ) : ℝ) - 2 * ((q * t : ℕ) : ℝ)) ^ 2 + 1) := by
    push_cast
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hid : ((p : ℝ) * t - 2 * (q * t)) ^ 2 = ((p : ℝ) - 2 * q) ^ 2 * t ^ 2 := by ring
    nlinarith [hid, mul_le_mul_of_nonneg_right hd (sq_nonneg (t : ℝ)), sq_nonneg ((t : ℝ) - 1)]
  have hup : ((p * t : ℕ) : ℝ) + ((q * t : ℕ) : ℝ) + 1 ≤ ((p : ℝ) + q + 1) * ((t : ℝ) + 1) := by
    push_cast
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have hmain := h hν c hc2 hc3 (p * t) (q * t)
  rw [le_div_iff₀ (by positivity)]
  have hpowl : ((t : ℝ) + 1) ^ (2 * A) ≤ 2 ^ A * ((((p * t : ℕ) : ℝ) - 2 * ((q * t : ℕ) : ℝ)) ^ 2 + 1) ^ A := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlow A
  have hpowu : (((p * t : ℕ) : ℝ) + ((q * t : ℕ) : ℝ) + 1) ^ A ≤ ((p : ℝ) + q + 1) ^ A * ((t : ℝ) + 1) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hup A
  have hn0 := norm_nonneg (nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t)))
  -- `‖F‖ (t+1)^{2A} ≤ 2^A ‖F‖ D^A ≤ 2^A C (x+y+1)^A ≤ 2^A C (p+q+1)^A (t+1)^A`
  have key : ‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ * ((t : ℝ) + 1) ^ A * ((t : ℝ) + 1) ^ A
      ≤ C * (2 * ((p : ℝ) + q + 1)) ^ A * ((t : ℝ) + 1) ^ A := by
    calc ‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ * ((t : ℝ) + 1) ^ A * ((t : ℝ) + 1) ^ A
        = ‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ * ((t : ℝ) + 1) ^ (2 * A) := by
          rw [mul_assoc, ← pow_add, two_mul]
      _ ≤ ‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ *
            (2 ^ A * ((((p * t : ℕ) : ℝ) - 2 * ((q * t : ℕ) : ℝ)) ^ 2 + 1) ^ A) :=
          mul_le_mul_of_nonneg_left hpowl hn0
      _ = 2 ^ A * (‖nuHat ν ((c : ℝ) * 2 ^ (p * t) * 3 ^ (q * t))‖ *
            ((((p * t : ℕ) : ℝ) - 2 * ((q * t : ℕ) : ℝ)) ^ 2 + 1) ^ A) := by ring
      _ ≤ 2 ^ A * (C * (((p * t : ℕ) : ℝ) + ((q * t : ℕ) : ℝ) + 1) ^ A) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ ≤ 2 ^ A * (C * (((p : ℝ) + q + 1) ^ A * ((t : ℝ) + 1) ^ A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpowu hC) (by positivity)
      _ = C * (2 * ((p : ℝ) + q + 1)) ^ A * ((t : ℝ) + 1) ^ A := by rw [mul_pow]; ring
  have htA : (0 : ℝ) < ((t : ℝ) + 1) ^ A := by positivity
  exact le_of_mul_le_mul_right key htA

end NormalNumbers.CollatzMirror
