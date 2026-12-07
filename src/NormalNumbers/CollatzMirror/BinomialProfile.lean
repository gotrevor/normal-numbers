/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.BinomialDiff
import NormalNumbers.CollatzMirror.TwistLattice
import NormalNumbers.CollatzMirror.FourierDriftTwist

/-!
# The binomial profile of `ν̂` on the `{2,3}` lattice

Lane G, lap 24.  The lattice values `F(x,y) = ν̂(c 2^x 3^y)` are, up to `O(x^{-3/4})`, the
drift constant times the symmetric binomial law:

**`exists_norm_nuHat_sub_binom_le`**: one `C` for every two-map measure `ν` and every twist `c`
prime to `6`, with
`‖ν̂(c 2^x 3^y) − K_c · C(x,y)/2^x‖ ≤ C (x+1)^{-3/4}` for all `x, y`,
where `K_c = driftTwist ν c = ½ Σ_x ν̂(c 2^x) + Σ_{y ≥ 1} ν̂(c 3^y)`.

The main term has order `x^{-1/2}` near the drift ray and is exponentially small away from it,
so the whole lattice is described by the single constant `K_c` and the binomial law.  On the ray
it is the drift law with a rate (**`norm_nuHat_twelve_sub_le`**:
`‖ν̂(12^a) − K · C(2a,a)/4^a‖ ≤ C (2a+1)^{-3/4}`), where only the limit was known
(`tendsto_sqrt_mul_nuHat_driftConstant`).

Proof: the exit formula writes `F(x,y)` as negative-binomial and binomial averages of the axis
values; the averaging weights differ from `½ p_x(y)`, resp. `p_x(y)`, by `(x'+1) δ` and `y' δ`
with `δ ≍ x^{-3/4}` (`BinomialDiff.lean`, from Vandermonde), and the axes decay fast enough that
`Σ (x'+1) |ν̂(c 2^{x'})|`, `Σ (y'+1) |ν̂(c 3^{y'})|` converge.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier
open NormalNumbers.CollatzMirror.BinomialDiff

/-- `Σ 1/(n+1)²`. -/
theorem summable_inv_sq_succ : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  simpa [Nat.cast_add, Nat.cast_one] using this

/-- A sequence `O((n+1)^{-3})` is summable in norm. -/
theorem summable_norm_of_cube {a : ℕ → ℂ} {C : ℝ}
    (ha : ∀ n, ‖a n‖ ≤ C / ((n : ℝ) + 1) ^ 3) : Summable (fun n => ‖a n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (ha n).trans ?_)
    (summable_inv_sq_succ.mul_left C)
  have hC : 0 ≤ C := (norm_nonneg _).trans ((ha 0).trans (by simp))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num))

/-- The tail from `m` of an `O((n+1)^{-3})` sequence is `≤ C Z/(m+1)`. -/
theorem norm_tsum_tail_le {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C / ((n : ℝ) + 1) ^ 3) (m : ℕ) :
    ‖∑' n, a (n + m)‖ ≤ C * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) / ((m : ℝ) + 1) := by
  have hs := (summable_nat_add_iff m).2 (summable_norm_of_cube ha)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  have hb : ∀ n : ℕ, ‖a (n + m)‖ ≤ C / ((m : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    refine (ha (n + m)).trans ?_
    have h1 : ((m : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 ≤ (((n + m : ℕ) : ℝ) + 1) ^ 3 := by
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [mul_nonneg hn hm, mul_nonneg (mul_nonneg hn hm) hn, mul_nonneg hn hn,
        mul_nonneg (mul_nonneg hn hn) hn, mul_nonneg (mul_nonneg hm hm) hn, mul_nonneg hm hm,
        mul_nonneg (mul_nonneg hm hm) hm]
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hC (by positivity) h1
  calc ∑' n, ‖a (n + m)‖ ≤ ∑' n : ℕ, C / ((m : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) :=
        Summable.tsum_le_tsum hb hs (summable_inv_sq_succ.mul_left _)
    _ = C * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) / ((m : ℝ) + 1) := by
        rw [tsum_mul_left]; ring

/-- Partial sums of `(n+1)|a n|` are `≤ C Z`. -/
theorem sum_succ_mul_norm_le {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C / ((n : ℝ) + 1) ^ 3) (s : Finset ℕ) :
    ∑ n ∈ s, ((n : ℝ) + 1) * ‖a n‖ ≤ C * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  calc ∑ n ∈ s, ((n : ℝ) + 1) * ‖a n‖ ≤ ∑ n ∈ s, C * (1 / ((n : ℝ) + 1) ^ 2) := by
        refine sum_le_sum fun n _ => ?_
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc ((n : ℝ) + 1) * ‖a n‖ ≤ ((n : ℝ) + 1) * (C / ((n : ℝ) + 1) ^ 3) :=
              mul_le_mul_of_nonneg_left (ha n) hn.le
          _ = C * (1 / ((n : ℝ) + 1) ^ 2) := by field_simp
    _ = C * ∑ n ∈ s, 1 / ((n : ℝ) + 1) ^ 2 := by rw [mul_sum]
    _ ≤ C * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left (summable_inv_sq_succ.sum_le_tsum _ fun _ _ => by positivity) hC

/-- `p_x(y)/(y+1) ≤ 2/(x+1)`. -/
theorem binP_div_succ_le (x y : ℕ) : binP x y / ((y : ℝ) + 1) ≤ 2 / ((x : ℝ) + 1) := by
  unfold binP
  have h := Nat.add_one_mul_choose_eq x y
  have hR : ((x : ℝ) + 1) * (x.choose y : ℝ) = ((x + 1).choose (y + 1) : ℝ) * ((y : ℝ) + 1) := by
    exact_mod_cast h
  have hle : ((x + 1).choose (y + 1) : ℝ) ≤ 2 ^ (x + 1) := by
    exact_mod_cast Nat.choose_le_two_pow (x + 1) (y + 1)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (x.choose y : ℝ) * ((x : ℝ) + 1) = ((x + 1).choose (y + 1) : ℝ) * ((y : ℝ) + 1) := by
    linarith
  rw [this]
  rw [pow_succ] at hle
  have hy : (0 : ℝ) ≤ (y : ℝ) + 1 := by positivity
  nlinarith

/-- `(x+1)^{3/4} ≤ x + 1`. -/
theorem rpow_three_quarters_le (x : ℕ) : ((x : ℝ) + 1) ^ ((3 : ℝ) / 4) ≤ (x : ℝ) + 1 := by
  have := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)] :
    (1 : ℝ) ≤ (x : ℝ) + 1) (by norm_num : (3 : ℝ) / 4 ≤ 1)
  simpa using this

/-- **The exit formula against the binomial law**, for abstract axis values `a` (the `2^x` axis)
and `b` (the `3^y` axis) decaying like `(n+1)^{-3}`. -/
theorem norm_exit_sub_binom_le (a b : ℕ → ℂ) {C₂ C₃ : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (ha : ∀ n, ‖a n‖ ≤ C₂ / ((n : ℝ) + 1) ^ 3) (hb : ∀ n, ‖b n‖ ≤ C₃ / ((n : ℝ) + 1) ^ 3)
    (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ‖(∑ x' ∈ range x, ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') * a x'
        + ∑ y' ∈ Icc 1 y, (x.choose (y - y') : ℂ) / 2 ^ x * b y')
      - ((1 / 2 : ℂ) * ∑' n, a n + ∑' n, b (n + 1)) * ((x.choose y : ℂ) / 2 ^ x)‖
      ≤ 10 * (C₂ + C₃) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) / ((x : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  set Z : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  set r : ℝ := ((x : ℝ) + 1) ^ ((3 : ℝ) / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrx : r ≤ (x : ℝ) + 1 := rpow_three_quarters_le x
  have hsa := summable_norm_of_cube ha
  have hsb := summable_norm_of_cube hb
  set B : ℝ := binP x y with hB
  have hBc : ((x.choose y : ℂ) / 2 ^ x) = (B : ℂ) := by rw [hB, binP]; push_cast; ring
  have hB0 : 0 ≤ B := binP_nonneg x y
  have hB1 : B ≤ 1 := binP_le_one x y
  -- split the tails
  set T₂ : ℂ := ∑' n, a (n + x) with hT₂
  set T₃ : ℂ := ∑' n, b (n + y + 1) with hT₃
  have hsplit2 : ∑' n, a n = ∑ n ∈ range x, a n + T₂ :=
    ((hsa.of_norm).sum_add_tsum_nat_add x).symm
  have hsb1 : Summable (fun n => b (n + 1)) := ((summable_nat_add_iff 1).2 hsb).of_norm
  have hsplit3 : ∑' n, b (n + 1) = ∑ y' ∈ Icc 1 y, b y' + T₃ := by
    rw [BinomialLocal.sum_Icc_one_eq_sum_range, ← hsb1.sum_add_tsum_nat_add y]
  set w1 : ℕ → ℂ := fun x' => ((x - x' - 1).choose (y - 1) : ℂ) / 2 ^ (x - x') with hw1
  set w2 : ℕ → ℂ := fun y' => (x.choose (y - y') : ℂ) / 2 ^ x with hw2
  have r1 : ∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x'
      = ∑ x' ∈ range x, w1 x' * a x' - (1 / 2 : ℂ) * B * ∑ x' ∈ range x, a x' := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have r2 : ∑ y' ∈ Icc 1 y, (w2 y' - B) * b y'
      = ∑ y' ∈ Icc 1 y, w2 y' * b y' - (B : ℂ) * ∑ y' ∈ Icc 1 y, b y' := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have key : (∑ x' ∈ range x, w1 x' * a x' + ∑ y' ∈ Icc 1 y, w2 y' * b y')
      - ((1 / 2 : ℂ) * ∑' n, a n + ∑' n, b (n + 1)) * (B : ℂ)
      = ∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x' + ∑ y' ∈ Icc 1 y, (w2 y' - B) * b y'
        - (1 / 2 : ℂ) * B * T₂ - B * T₃ := by
    rw [r1, r2, hsplit2, hsplit3]
    ring
  rw [hBc, key]
  -- the four pieces
  have hP1 : ‖∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x'‖ ≤ 4 * (C₂ * Z) / r := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ x' ∈ range x, ‖(w1 x' - (1 / 2 : ℂ) * B) * a x'‖
        ≤ 4 / r * (((x' : ℝ) + 1) * ‖a x'‖) := by
      intro x' hx'
      have hlt := mem_range.mp hx'
      obtain ⟨n, hn⟩ : ∃ n, x - x' - 1 = n := ⟨_, rfl⟩
      have hxn : x = n + x' + 1 := by omega
      have hw1R : w1 x' = ((binP n (y - 1) / 2 : ℝ) : ℂ) := by
        rw [hw1]
        simp only
        rw [hn, show x - x' = n + 1 by omega, binP, pow_succ]
        push_cast
        ring
      have hBR : B = binP (n + x' + 1) (y - 1 + 1) := by
        rw [hB, hxn, show y - 1 + 1 = y by omega]
      have hdiff : ‖w1 x' - (1 / 2 : ℂ) * B‖ = |binP n (y - 1) / 2 - B / 2| := by
        rw [hw1R, show (1 / 2 : ℂ) * (B : ℂ) = ((B / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, hdiff]
      have hna := norm_nonneg (a x')
      by_cases hnear : 2 * x' + 1 ≤ x
      · have hch := abs_binP_chain n (y - 1) x'
        have hδ := delta_le_of_half (m := n) (n := x) (by omega)
        have h1 : |binP n (y - 1) / 2 - B / 2| ≤ ((x' : ℝ) + 1) * (4 / r) / 2 := by
          rw [show binP n (y - 1) / 2 - B / 2 = -(binP (n + x' + 1) (y - 1 + 1) - binP n (y - 1)) / 2
            by rw [hBR]; ring, abs_div, abs_neg, abs_two]
          have hx1 : (0 : ℝ) ≤ (x' : ℝ) + 1 := by positivity
          have := mul_le_mul_of_nonneg_left hδ hx1
          linarith
        calc |binP n (y - 1) / 2 - B / 2| * ‖a x'‖
            ≤ ((x' : ℝ) + 1) * (4 / r) / 2 * ‖a x'‖ := mul_le_mul_of_nonneg_right h1 hna
          _ ≤ 4 / r * (((x' : ℝ) + 1) * ‖a x'‖) := by
              have : 0 ≤ ((x' : ℝ) + 1) * (4 / r) * ‖a x'‖ := by positivity
              nlinarith
      · simp only [not_le] at hnear
        have h1 : |binP n (y - 1) / 2 - B / 2| ≤ 1 := by
          have := binP_nonneg n (y - 1)
          have := binP_le_one n (y - 1)
          rw [abs_le]; constructor <;> linarith
        have h2 : 1 ≤ 4 / r * ((x' : ℝ) + 1) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr0, one_mul]
          have : (x : ℝ) + 1 ≤ 2 * ((x' : ℝ) + 1) := by
            have : x + 1 ≤ 2 * (x' + 1) := by omega
            exact_mod_cast this
          linarith
        calc |binP n (y - 1) / 2 - B / 2| * ‖a x'‖ ≤ 1 * ‖a x'‖ := mul_le_mul_of_nonneg_right h1 hna
          _ ≤ 4 / r * ((x' : ℝ) + 1) * ‖a x'‖ := mul_le_mul_of_nonneg_right h2 hna
          _ = 4 / r * (((x' : ℝ) + 1) * ‖a x'‖) := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    calc 4 / r * ∑ x' ∈ range x, ((x' : ℝ) + 1) * ‖a x'‖ ≤ 4 / r * (C₂ * Z) :=
          mul_le_mul_of_nonneg_left (sum_succ_mul_norm_le hC₂ ha _) (by positivity)
      _ = 4 * (C₂ * Z) / r := by ring
  have hP2 : ‖∑ y' ∈ Icc 1 y, (w2 y' - B) * b y'‖ ≤ 2 * (C₃ * Z) / r := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ y' ∈ Icc 1 y, ‖(w2 y' - B) * b y'‖ ≤ 2 / r * (((y' : ℝ) + 1) * ‖b y'‖) := by
      intro y' hy'
      have hle := (mem_Icc.mp hy').2
      have hw2R : w2 y' = ((binP x (y - y') : ℝ) : ℂ) := by
        rw [hw2]; simp only; rw [binP]; push_cast; ring
      have hdiff : ‖w2 y' - B‖ = |binP x (y - y') - B| := by
        rw [hw2R, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, hdiff]
      have hv := abs_binP_vchain x (y - y') y'
      rw [show y - y' + y' = y by omega, ← hB] at hv
      have hδ : delta x = 2 / r := by rw [delta, hr]
      have h1 : |binP x (y - y') - B| ≤ ((y' : ℝ) + 1) * (2 / r) := by
        rw [abs_sub_comm]
        refine hv.trans ?_
        rw [hδ]
        have : 0 ≤ 2 / r := by positivity
        nlinarith
      calc |binP x (y - y') - B| * ‖b y'‖ ≤ ((y' : ℝ) + 1) * (2 / r) * ‖b y'‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 2 / r * (((y' : ℝ) + 1) * ‖b y'‖) := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    calc 2 / r * ∑ y' ∈ Icc 1 y, ((y' : ℝ) + 1) * ‖b y'‖ ≤ 2 / r * (C₃ * Z) :=
          mul_le_mul_of_nonneg_left (sum_succ_mul_norm_le hC₃ hb _) (by positivity)
      _ = 2 * (C₃ * Z) / r := by ring
  have hP3 : ‖(1 / 2 : ℂ) * B * T₂‖ ≤ C₂ * Z / r := by
    have ht := norm_tsum_tail_le hC₂ ha x
    rw [← hZ, ← hT₂] at ht
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB0]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    calc 1 / 2 * B * ‖T₂‖ ≤ 1 * 1 * (C₂ * Z / ((x : ℝ) + 1)) := by
          gcongr; norm_num
      _ ≤ C₂ * Z / r := by
          rw [one_mul, one_mul]
          exact div_le_div_of_nonneg_left (by positivity) hr0 hrx
  have hP4 : ‖(B : ℂ) * T₃‖ ≤ 2 * (C₃ * Z) / r := by
    have ht : ‖T₃‖ ≤ C₃ * Z / ((y : ℝ) + 1) := by
      have := norm_tsum_tail_le hC₃ (a := fun n => b (n + 1)) (fun n => by
        refine (hb (n + 1)).trans ?_
        refine div_le_div_of_nonneg_left hC₃ (by positivity) ?_
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        push_cast; linarith) y
      rw [← hZ] at this
      have e : ∑' n, (fun n => b (n + 1)) (n + y) = T₃ := rfl
      rw [e] at this
      exact this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB0]
    have hBy := binP_div_succ_le x y
    rw [← hB] at hBy
    calc B * ‖T₃‖ ≤ B * (C₃ * Z / ((y : ℝ) + 1)) := mul_le_mul_of_nonneg_left ht hB0
      _ = C₃ * Z * (B / ((y : ℝ) + 1)) := by ring
      _ ≤ C₃ * Z * (2 / ((x : ℝ) + 1)) := mul_le_mul_of_nonneg_left hBy (by positivity)
      _ ≤ C₃ * Z * (2 / r) := by
          gcongr
      _ = 2 * (C₃ * Z) / r := by ring
  calc ‖∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x' + ∑ y' ∈ Icc 1 y, (w2 y' - B) * b y'
        - (1 / 2 : ℂ) * B * T₂ - B * T₃‖
      ≤ ‖∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x'‖ + ‖∑ y' ∈ Icc 1 y, (w2 y' - B) * b y'‖
        + ‖(1 / 2 : ℂ) * B * T₂‖ + ‖(B : ℂ) * T₃‖ := by
        have h1 := norm_sub_le (∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x'
          + ∑ y' ∈ Icc 1 y, (w2 y' - B) * b y' - (1 / 2 : ℂ) * B * T₂) ((B : ℂ) * T₃)
        have h2 := norm_sub_le (∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x'
          + ∑ y' ∈ Icc 1 y, (w2 y' - B) * b y') ((1 / 2 : ℂ) * B * T₂)
        have h3 := norm_add_le (∑ x' ∈ range x, (w1 x' - (1 / 2 : ℂ) * B) * a x')
          (∑ y' ∈ Icc 1 y, (w2 y' - B) * b y')
        linarith
    _ ≤ 4 * (C₂ * Z) / r + 2 * (C₃ * Z) / r + C₂ * Z / r + 2 * (C₃ * Z) / r := by
        gcongr
    _ ≤ 10 * (C₂ + C₃) * Z / r := by
        rw [← add_div, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hr0.le
        nlinarith [mul_nonneg hC₂ hZ0, mul_nonneg hC₃ hZ0]

/-- **The binomial profile of `ν̂` on the lattice.**  One constant for every two-map measure and
every twist prime to `6`: `‖ν̂(c 2^x 3^y) − K_c C(x,y)/2^x‖ ≤ C (x+1)^{-3/4}`. -/
@[blueprint (title := "Collatz mirror: on the {2,3} lattice, nu-hat is the drift constant times the binomial law, up to O(x^(-3/4))")]
theorem exists_norm_nuHat_sub_binom_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : Measure ℝ},
    IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 2 ∣ c → ¬ 3 ∣ c → ∀ x y : ℕ,
      ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ y) - driftTwist ν (c : ℤ) * ((x.choose y : ℂ) / 2 ^ x)‖
        ≤ C / ((x : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_nuHat_two_pow_le_pow 3
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_nuHat_twist_three_pow_le_pow 3
  set Z : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨10 * (C₂ + C₃) * Z + (C₂ + C₃) * Z + C₂ + 1, by positivity,
    fun {ν} hν c hc2 hc3 x y => ?_⟩
  have hodd : Odd (c : ℤ) := by
    rcases Nat.even_or_odd c with h | h
    · exact absurd (even_iff_two_dvd.mp h) hc2
    · exact_mod_cast h
  set a : ℕ → ℂ := fun n => nuHat ν ((c : ℝ) * 2 ^ n) with hadef
  set b : ℕ → ℂ := fun n => nuHat ν ((c : ℝ) * 3 ^ n) with hbdef
  have ha : ∀ n, ‖a n‖ ≤ C₂ / ((n : ℝ) + 1) ^ 3 := fun n => h2 hν c hc3 n
  have hb : ∀ n, ‖b n‖ ≤ C₃ / ((n : ℝ) + 1) ^ 3 := fun n => by
    have := h3 hν (c : ℤ) hodd n
    simpa [hbdef] using this
  have hK : driftTwist ν (c : ℤ) = (1 / 2 : ℂ) * ∑' n, a n + ∑' n, b (n + 1) := by
    simp only [driftTwist, Int.cast_natCast, hadef, hbdef]
  -- `‖K‖ ≤ (C₂ + C₃) Z`
  have hKle : ‖driftTwist ν (c : ℤ)‖ ≤ (C₂ + C₃) * Z := by
    rw [hK]
    have hsa := summable_norm_of_cube ha
    have hta : ‖∑' n, a n‖ ≤ C₂ * Z := by
      have := norm_tsum_tail_le hC₂ ha 0
      simp only [add_zero, Nat.cast_zero, zero_add, div_one] at this
      rw [← hZ] at this
      exact this
    have htb : ‖∑' n, b (n + 1)‖ ≤ C₃ * Z := by
      have := norm_tsum_tail_le hC₃ hb 1
      rw [← hZ] at this
      refine this.trans ?_
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      nlinarith [mul_nonneg hC₃ hZ0]
    calc ‖(1 / 2 : ℂ) * ∑' n, a n + ∑' n, b (n + 1)‖
        ≤ ‖(1 / 2 : ℂ)‖ * ‖∑' n, a n‖ + ‖∑' n, b (n + 1)‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 1 * (C₂ * Z) + C₃ * Z := by
          gcongr
          norm_num
      _ = (C₂ + C₃) * Z := by ring
  set r : ℝ := ((x : ℝ) + 1) ^ ((3 : ℝ) / 4) with hr
  have hr0 : 0 < r := by positivity
  have hrx : r ≤ (x : ℝ) + 1 := rpow_three_quarters_le x
  have hr1 : 1 ≤ r := Real.one_le_rpow (by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)])
    (by norm_num)
  have hCbig : (C₂ + C₃) * Z + 1 ≤ 10 * (C₂ + C₃) * Z + (C₂ + C₃) * Z + C₂ + 1 := by
    nlinarith [mul_nonneg (add_nonneg hC₂ hC₃) hZ0]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · -- `x = 0`
    have hn := norm_nuHat_le_one hν ((c : ℝ) * 2 ^ 0 * 3 ^ y)
    have hcb : ‖(((0 : ℕ).choose y : ℂ) / 2 ^ 0)‖ ≤ 1 := by
      rw [pow_zero, div_one, Complex.norm_natCast]
      exact_mod_cast Nat.choose_le_two_pow 0 y |>.trans (by simp)
    have hr' : r = 1 := by rw [hr]; simp
    rw [hr', div_one]
    calc ‖nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y) - driftTwist ν (c : ℤ) * (((0 : ℕ).choose y : ℂ) / 2 ^ 0)‖
        ≤ 1 + (C₂ + C₃) * Z * 1 := by
          refine (norm_sub_le _ _).trans (add_le_add hn ?_)
          rw [norm_mul]
          exact mul_le_mul hKle hcb (norm_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · -- `y = 0`: the `2^x` axis
    have hn : ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ 0)‖ ≤ C₂ / r := by
      have := ha x
      simp only [hadef] at this
      rw [pow_zero, mul_one]
      refine this.trans (div_le_div_of_nonneg_left hC₂ hr0 ?_)
      have hx1 : (1 : ℝ) ≤ (x : ℝ) + 1 := by linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
      calc r ≤ (x : ℝ) + 1 := hrx
        _ = ((x : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((x : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have hcb : ‖((x.choose 0 : ℂ) / 2 ^ x)‖ ≤ 1 / r := by
      rw [Nat.choose_zero_right, Nat.cast_one, norm_div, norm_one, norm_pow]
      simp only [Complex.norm_ofNat]
      refine div_le_div_of_nonneg_left (by norm_num) hr0 (hrx.trans ?_)
      have := Nat.lt_two_pow_self (n := x)
      have h' : ((x : ℕ) : ℝ) + 1 ≤ ((2 ^ x : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      exact h'
    calc ‖nuHat ν ((c : ℝ) * 2 ^ x * 3 ^ 0) - driftTwist ν (c : ℤ) * ((x.choose 0 : ℂ) / 2 ^ x)‖
        ≤ C₂ / r + (C₂ + C₃) * Z * (1 / r) := by
          refine (norm_sub_le _ _).trans (add_le_add hn ?_)
          rw [norm_mul]
          exact mul_le_mul hKle hcb (norm_nonneg _) (by positivity)
      _ = (C₂ + (C₂ + C₃) * Z) / r := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hr0.le
          nlinarith [mul_nonneg (add_nonneg hC₂ hC₃) hZ0]
  -- the interior
  have hexit := nuHat_int_exit_formula hν (c : ℤ) x y hy
  simp only [Int.cast_natCast] at hexit
  rw [hexit, hK]
  have e1 : ∀ x' : ℕ, nuHat ν ((c : ℝ) * 2 ^ x' * 3 ^ 0) = a x' := fun x' => by
    simp [hadef]
  have e2 : ∀ y' : ℕ, nuHat ν ((c : ℝ) * 2 ^ 0 * 3 ^ y') = b y' := fun y' => by
    simp [hbdef]
  simp_rw [e1, e2]
  refine (norm_exit_sub_binom_le a b hC₂ hC₃ ha hb x y hx hy).trans ?_
  rw [← hZ, ← hr]
  refine div_le_div_of_nonneg_right ?_ hr0.le
  nlinarith [mul_nonneg (add_nonneg hC₂ hC₃) hZ0]

/-- **The drift law with a rate**: `‖ν̂(12^a) − K · C(2a,a)/4^a‖ ≤ C (2a+1)^{-3/4}`. -/
@[blueprint (title := "Collatz mirror: the drift law with a rate, nu-hat(12^a) = K C(2a,a)/4^a + O(a^(-3/4))")]
theorem norm_nuHat_twelve_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν →
    ∀ a : ℕ, ‖nuHat ν ((2 : ℝ) ^ (2 * a) * 3 ^ a)
        - driftConstant ν * (((2 * a).choose a : ℂ) / 2 ^ (2 * a))‖
      ≤ C / (((2 * a : ℕ) : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  obtain ⟨C, hC, h⟩ := exists_norm_nuHat_sub_binom_le
  refine ⟨C, hC, fun {ν} hν a => ?_⟩
  have := h hν 1 (by norm_num) (by norm_num) (2 * a) a
  simpa [driftTwist_one] using this

end NormalNumbers.CollatzMirror
