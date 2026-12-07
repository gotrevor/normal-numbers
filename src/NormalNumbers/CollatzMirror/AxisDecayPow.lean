/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseRate
import NormalNumbers.CollatzMirror.FourierTwist

/-!
# Super-logarithmic decay of `ν̂` along the twisted `2^x` axis

Lane G, review lap 22.

`summable_nuHat_twist_two_pow` (lap 9) gives `Σ_x ‖ν̂(c·2^x)‖ < ∞` for every `3 ∤ c`; it says
nothing about an individual `x`.  Here: **`‖ν̂(c·2^x)‖ ≤ C_A (x+1)^{-A}` for every `A`, with one
constant for every two-map measure `ν` and every twist `3 ∤ c`**
(`exists_norm_nuHat_two_pow_le_pow`).  In `ξ = c 2^x` this is decay faster than every power of
`log ξ` on the axis, against the exact rate `(log ξ)^{-1/2}` on the ray `12^a` whenever the drift
constant is nonzero (`exists_lower_bound_nuHat_twelve_pow`).

Route.
* `norm_pathC_le_pow`: a single coefficient `pathC c x 0 k` is at most the whole level mass
  `Σ_{x' ≤ x} ‖pathC c x' 0 k‖`, which the pairing majorant bounds by `2 sup_m pairW c (k/2) m`
  (`sum_norm_pathC_le_of_pairW_le`), and `pairW ≤ cosW ≤ C_A/(k/2)^A`
  (`exists_uniform_cosW_pow`, lap 17).  So `‖pathC c x 0 k‖ ≤ C_A (k+1)^{-A}`.
* `sum_small_choose_le`: the levels `8k ≤ x` carry binomial mass `≤ 2^{x/8}(3/4)^x`
  (exponential moment at `1/2`), exponentially small.
* `exists_sum_norm_pathC_le_pow`: split the levels at `8k ≤ x`; the deep levels have `k + 1 > x/8`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- **One coefficient, every rate.**  `‖pathC c x 0 k‖ ≤ C_A/(k+1)^A`, uniformly in the twist
`3 ∤ c` and the height `x`. -/
theorem norm_pathC_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ x k : ℕ,
    ‖pathC c x 0 k‖ ≤ C / ((k : ℝ) + 1) ^ A := by
  obtain ⟨C, hC, hW⟩ := exists_uniform_cosW_pow A
  refine ⟨2 * 4 ^ A * C, by positivity, fun c hc x k => ?_⟩
  set s := k / 2 with hs
  have hs2 : 2 * s ≤ k := by omega
  have hB : ∀ m, pairW c s m ≤ C / ((max s 1 : ℕ) : ℝ) ^ A := fun m =>
    (pairW_le_cosW c s m).trans (hW c hc s m)
  have hlev := sum_norm_pathC_le_of_pairW_le hs2 hB (x + 1)
  have hone : ‖pathC c x 0 k‖ ≤ ∑ x' ∈ range (x + 1), ‖pathC c x' 0 k‖ :=
    single_le_sum (f := fun x' => ‖pathC c x' 0 k‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr (by omega))
  refine hone.trans (hlev.trans ?_)
  have hM : (1 : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right s 1
  have hk : (k : ℝ) + 1 ≤ 4 * ((max s 1 : ℕ) : ℝ) := by
    have : k + 1 ≤ 4 * max s 1 := by
      rcases le_total s 1 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((max s 1 : ℕ) : ℝ) ^ A := by positivity
  have hkpos : (0 : ℝ) < ((k : ℝ) + 1) ^ A := by positivity
  rw [show 2 * (C / ((max s 1 : ℕ) : ℝ) ^ A) = 2 * C / ((max s 1 : ℕ) : ℝ) ^ A by ring,
    div_le_div_iff₀ hpos hkpos]
  have hpow : ((k : ℝ) + 1) ^ A ≤ 4 ^ A * ((max s 1 : ℕ) : ℝ) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hk A
  calc 2 * C * ((k : ℝ) + 1) ^ A ≤ 2 * C * (4 ^ A * ((max s 1 : ℕ) : ℝ) ^ A) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * 4 ^ A * C * ((max s 1 : ℕ) : ℝ) ^ A := by ring

/-- **The shallow levels are exponentially rare.**  The binomial mass of the levels `8k ≤ x` is at
most `2^{⌊x/8⌋}(3/4)^x` (exponential moment at `1/2`). -/
theorem sum_small_choose_le (x : ℕ) :
    ∑ k ∈ (range (x + 1)).filter (fun k => 8 * k ≤ x), (1 / 2 : ℝ) ^ x * (x.choose k : ℝ)
      ≤ 2 ^ (x / 8) * (3 / 4 : ℝ) ^ x := by
  calc ∑ k ∈ (range (x + 1)).filter (fun k => 8 * k ≤ x), (1 / 2 : ℝ) ^ x * (x.choose k : ℝ)
      ≤ ∑ k ∈ (range (x + 1)).filter (fun k => 8 * k ≤ x),
          (1 / 2 : ℝ) ^ x * (x.choose k : ℝ) * ((1 / 2 : ℝ) ^ k * 2 ^ (x / 8)) := by
        refine sum_le_sum fun k hk => ?_
        have hk8 : k ≤ x / 8 := by
          have := (mem_filter.mp hk).2
          omega
        have h1 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ k * 2 ^ (x / 8) := by
          rw [show x / 8 = k + (x / 8 - k) by omega, pow_add, ← mul_assoc, ← mul_pow]
          norm_num
          exact one_le_pow₀ (by norm_num)
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ x * (x.choose k : ℝ) := by positivity
        nlinarith
    _ ≤ ∑ k ∈ range (x + 1),
          (1 / 2 : ℝ) ^ x * (x.choose k : ℝ) * ((1 / 2 : ℝ) ^ k * 2 ^ (x / 8)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / 2 : ℝ) ^ x * 2 ^ (x / 8) * ∑ k ∈ range (x + 1), (1 / 2 : ℝ) ^ k * 1 ^ (x - k) *
          (x.choose k : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [one_pow]
        ring
    _ = 2 ^ (x / 8) * (3 / 4 : ℝ) ^ x := by
        rw [← add_pow, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, mul_comm ((1 / 2 : ℝ) ^ x),
          mul_assoc, ← mul_pow]
        norm_num

/-- `(x+1)^A · 2^{⌊x/8⌋}(3/4)^x` is bounded. -/
theorem exists_pow_mul_small_le (A : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℕ,
    ((x : ℝ) + 1) ^ A * (2 ^ (x / 8) * (3 / 4 : ℝ) ^ x) ≤ D := by
  obtain ⟨D, hD⟩ := exists_pow_mul_geom_le A (r := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨8 ^ A * D, ?_, fun x => ?_⟩
  · have := hD 0
    have hD0 : 0 ≤ D := le_trans (by positivity) this
    positivity
  set q := x / 8 with hq
  have hx8 : (x : ℝ) + 1 ≤ 8 * ((q : ℝ) + 1) := by
    have : x + 1 ≤ 8 * (q + 1) := by omega
    exact_mod_cast this
  have hgeom : (2 : ℝ) ^ q * (3 / 4 : ℝ) ^ x ≤ (1 / 4 : ℝ) ^ q := by
    have h1 : (3 / 4 : ℝ) ^ x ≤ (3 / 4 : ℝ) ^ (8 * q) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc (2 : ℝ) ^ q * (3 / 4 : ℝ) ^ x ≤ 2 ^ q * (3 / 4 : ℝ) ^ (8 * q) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * (3 / 4 : ℝ) ^ 8) ^ q := by rw [mul_pow, pow_mul]
      _ ≤ (1 / 4 : ℝ) ^ q := pow_le_pow_left₀ (by norm_num) (by norm_num) q
  have hpow : ((x : ℝ) + 1) ^ A ≤ 8 ^ A * ((q : ℝ) + 1) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hx8 A
  calc ((x : ℝ) + 1) ^ A * (2 ^ q * (3 / 4 : ℝ) ^ x)
      ≤ (8 ^ A * ((q : ℝ) + 1) ^ A) * (1 / 4 : ℝ) ^ q :=
        mul_le_mul hpow hgeom (by positivity) (by positivity)
    _ = 8 ^ A * (((q : ℝ) + 1) ^ A * (1 / 4 : ℝ) ^ q) := by ring
    _ ≤ 8 ^ A * D := mul_le_mul_of_nonneg_left (hD q) (by positivity)

/-- **The whole coefficient mass at height `x`, every rate.**
`Σ_k ‖pathC c x 0 k‖ ≤ C_A/(x+1)^A`, uniformly in `3 ∤ c`. -/
theorem exists_sum_norm_pathC_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ x : ℕ,
    ∑ k ∈ range (x + 1), ‖pathC c x 0 k‖ ≤ C / ((x : ℝ) + 1) ^ A := by
  obtain ⟨C1, hC1, h1⟩ := norm_pathC_le_pow (A + 1)
  obtain ⟨D, hD0, hD⟩ := exists_pow_mul_small_le A
  refine ⟨D + 8 ^ (A + 1) * C1, by positivity, fun c hc x => ?_⟩
  have hxpos : (0 : ℝ) < ((x : ℝ) + 1) ^ A := by positivity
  rw [← sum_filter_add_sum_filter_not (range (x + 1)) (fun k => 8 * k ≤ x)]
  have hsmall : ∑ k ∈ (range (x + 1)).filter (fun k => 8 * k ≤ x), ‖pathC c x 0 k‖
      ≤ D / ((x : ℝ) + 1) ^ A := by
    refine (sum_le_sum fun k _ => ?_).trans ((sum_small_choose_le x).trans ?_)
    · have := norm_pathC_le c x 0 k (Nat.zero_le k)
      simpa using this
    · rw [le_div_iff₀ hxpos, mul_comm]
      exact hD x
  have hdeep : ∑ k ∈ (range (x + 1)).filter (fun k => ¬ 8 * k ≤ x), ‖pathC c x 0 k‖
      ≤ 8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ A := by
    have hterm : ∀ k ∈ (range (x + 1)).filter (fun k => ¬ 8 * k ≤ x),
        ‖pathC c x 0 k‖ ≤ 8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ (A + 1) := by
      intro k hk
      have hk8 : ¬ 8 * k ≤ x := (mem_filter.mp hk).2
      refine (h1 c hc x k).trans ?_
      have hxk : (x : ℝ) + 1 ≤ 8 * ((k : ℝ) + 1) := by
        have : x + 1 ≤ 8 * (k + 1) := by omega
        exact_mod_cast this
      have hkp : (0 : ℝ) < ((k : ℝ) + 1) ^ (A + 1) := by positivity
      have hxp : (0 : ℝ) < ((x : ℝ) + 1) ^ (A + 1) := by positivity
      rw [div_le_div_iff₀ hkp hxp]
      have : ((x : ℝ) + 1) ^ (A + 1) ≤ 8 ^ (A + 1) * ((k : ℝ) + 1) ^ (A + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hxk _
      nlinarith
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : (((range (x + 1)).filter (fun k => ¬ 8 * k ≤ x)).card : ℝ) ≤ (x : ℝ) + 1 := by
      have := card_filter_le (range (x + 1)) (fun k => ¬ 8 * k ≤ x)
      rw [card_range] at this
      exact_mod_cast this
    have hnn : (0 : ℝ) ≤ 8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ (A + 1) := by positivity
    calc (((range (x + 1)).filter (fun k => ¬ 8 * k ≤ x)).card : ℝ) *
          (8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ (A + 1))
        ≤ ((x : ℝ) + 1) * (8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ (A + 1)) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = 8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ A := by
          have hx0 : (x : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
  calc _ ≤ D / ((x : ℝ) + 1) ^ A + 8 ^ (A + 1) * C1 / ((x : ℝ) + 1) ^ A := add_le_add hsmall hdeep
    _ = (D + 8 ^ (A + 1) * C1) / ((x : ℝ) + 1) ^ A := by ring

/-- **Super-logarithmic decay on the twisted `2^x` axis.**  For every `A` one constant `C_A` with
`‖ν̂(c·2^x)‖ ≤ C_A/(x+1)^A` for every two-map measure `ν`, every twist `3 ∤ c` and every `x`:
`ν̂` decays faster than every power of `log ξ` along `ξ = c 2^x`. -/
@[blueprint (title := "Collatz mirror: along every twisted axis c·2^x (3 ∤ c), the two-map transform decays faster than every power of x, uniformly")]
theorem exists_norm_nuHat_two_pow_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : Measure ℝ}, IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 3 ∣ c → ∀ x : ℕ,
      ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ C / ((x : ℝ) + 1) ^ A := by
  obtain ⟨C, hC, h⟩ := exists_sum_norm_pathC_le_pow A
  exact ⟨C, hC, fun hν c hc x => (norm_nuHat_twist_le hν c x).trans (h c hc x)⟩

end NormalNumbers.CollatzMirror
