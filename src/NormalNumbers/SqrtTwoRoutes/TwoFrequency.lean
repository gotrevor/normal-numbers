/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# A two-frequency signature of `11`-avoidance

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Two-frequency signature").

Write `u_j = fract (2^j x)`.  A binary tail free of `11` keeps `u_j ∈ [0, 2/3]` (`arc_of_avoid`;
the maximal tail is `.1010…`).  On that arc, with `c = cos (2π(u − 1/3)) ≥ −1/2`,

  `f u − (1 − 3 J u + 3 J (fract (2u))) = 2 (c − 1)² (2c + 1) ≥ 0`   (`pointwise`),

where `f u = cos (6πu) + 3√3 sin (2πu)` and `J u = cos (2π(u − 2/3))`.  Summing, the `J` terms
telescope (`segment_bound`).  Every `11`-free segment of length `L` therefore has `Σ f ≥ L − 6`.
Dropping `1 − cos ≥ 0` gives `Σ sin (2πu_j) ≥ −2/√3` (`sine_segment_bound`).  The threshold is
sharp: `f 0 = 1`, and `f (1/3) + f (2/3) = 2` (`f_zero`, `f_cycle`).  Equality in `pointwise`
holds only at `u ∈ {0, 1/3, 2/3}`.

**Criterion** (`not_avoids11_of_mean`): if the Cesàro mean of `f (u_j)` has `liminf < 1`, then
`x` has `11` infinitely often.  For `√2 − 1` the numerical mean is `≈ 0` at `N = 2·10⁵`
(`experiments/two_frequency_avoidance.py`), but no bound on this lacunary sum is known.
`SqrtTwoTwoFrequencyMean` is the open node.  **Weight**: this is a sufficient criterion strictly
weaker than normality, and its only proof route is a one-sided bound on the Weyl sums
`Σ e(k 2^j √2)` for `k = 1, 3`.  It is no progress on `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoFrequency

open NormalNumbers MultiImageRigidity TriplePin Real

/-- The telescoping weight `J u = cos (2π(u − 2/3))`. -/
noncomputable def J (u : ℝ) : ℝ := cos (2 * π * (u - 2 / 3))

/-- The two-frequency observable `f u = cos (6πu) + 3√3 sin (2πu)`. -/
noncomputable def f (u : ℝ) : ℝ := cos (6 * π * u) + 3 * √3 * sin (2 * π * u)

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; norm_num

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

/-- On the arc `[0, 2/3]`, `cos (2π(u − 1/3)) ≥ −1/2`. -/
theorem cos_arc_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2 / 3) : -1 / 2 ≤ cos (2 * π * (u - 1 / 3)) := by
  rw [← cos_abs, ← cos_two_pi_div_three]
  have hπ := pi_pos
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

/-- `J` only sees the fractional part. -/
theorem J_fract (w : ℝ) : J (Int.fract w) = J w := by
  unfold J
  rw [Int.fract, show 2 * π * (w - ⌊w⌋ - 2 / 3) = 2 * π * (w - 2 / 3) - (⌊w⌋ : ℤ) * (2 * π) by ring,
    cos_sub_int_mul_two_pi]

theorem J_abs_le (u : ℝ) : |J u| ≤ 1 := abs_cos_le_one _

/-- **Pointwise inequality** on the arc, with the exact defect `2 (c − 1)² (2c + 1)`. -/
theorem pointwise_defect (u : ℝ) :
    f u - (1 - 3 * J u + 3 * J (Int.fract (2 * u))) =
      2 * (cos (2 * π * (u - 1 / 3)) - 1) ^ 2 * (2 * cos (2 * π * (u - 1 / 3)) + 1) := by
  set t := 2 * π * (u - 1 / 3) with ht
  rw [J_fract]
  unfold f J
  have e1 : 6 * π * u = 3 * t + 2 * π := by rw [ht]; ring
  have e2 : 2 * π * u = t + 2 * π / 3 := by rw [ht]; ring
  have e3 : 2 * π * (u - 2 / 3) = t - 2 * π / 3 := by rw [ht]; ring
  have e4 : 2 * π * (2 * u - 2 / 3) = 2 * t := by rw [ht]; ring
  rw [e1, e2, e3, e4, cos_add_two_pi, cos_three_mul, cos_two_mul, sin_add, cos_sub,
    cos_two_pi_div_three, sin_two_pi_div_three]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  linear_combination (3 / 2 * cos t) * h3

theorem pointwise {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 2 / 3) :
    1 - 3 * J u + 3 * J (Int.fract (2 * u)) ≤ f u := by
  have hd := pointwise_defect u
  have hc := cos_arc_ge h0 h1
  have : 0 ≤ 2 * (cos (2 * π * (u - 1 / 3)) - 1) ^ 2 * (2 * cos (2 * π * (u - 1 / 3)) + 1) := by
    have := sq_nonneg (cos (2 * π * (u - 1 / 3)) - 1)
    have : 0 ≤ 2 * cos (2 * π * (u - 1 / 3)) + 1 := by linarith
    positivity
  linarith

/-- Sharpness at the fixed point `0`. -/
theorem f_zero : f 0 = 1 := by simp [f]

/-- Sharpness on the `1/3, 2/3` cycle: the mean of `f` there is exactly `1`. -/
theorem f_cycle : f (1 / 3) + f (2 / 3) = 2 := by
  unfold f
  have a : 6 * π * (1 / 3) = 0 + 2 * π := by ring
  have b : 6 * π * (2 / 3) = (0 + 2 * π) + 2 * π := by ring
  have c : 2 * π * (2 / 3) = π / 3 + π := by ring
  have d : 2 * π * (1 / 3) = π - π / 3 := by ring
  rw [a, b, c, d, cos_add_two_pi, cos_add_two_pi, cos_add_two_pi, sin_pi_sub, sin_add_pi, cos_zero]
  ring

/-- **Telescoped segment bound**: if `u_{j+1} = fract (2 u_j)` and the segment `[M, M + L)` stays
in the arc, then `L − 3 J(u_M) + 3 J(u_{M+L}) ≤ Σ f (u_j)`. -/
theorem segment_bound_exact (u : ℕ → ℝ) (hu : ∀ j, u (j + 1) = Int.fract (2 * u j)) (M : ℕ) :
    ∀ L : ℕ, (∀ j, M ≤ j → j < M + L → 0 ≤ u j ∧ u j ≤ 2 / 3) →
      (L : ℝ) - 3 * J (u M) + 3 * J (u (M + L)) ≤ ∑ j ∈ Finset.range L, f (u (M + j)) := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro harc
    have h1 := ih (fun j hj hj' => harc j hj (by omega))
    obtain ⟨a, b⟩ := harc (M + L) (by omega) (by omega)
    have h2 := pointwise a b
    rw [← hu, show M + L + 1 = M + (L + 1) by ring] at h2
    rw [Finset.sum_range_succ]
    push_cast
    linarith

/-- **Segment bound**: `Σ f (u_j) ≥ L − 6` on every arc segment. -/
theorem segment_bound (u : ℕ → ℝ) (hu : ∀ j, u (j + 1) = Int.fract (2 * u j)) (M L : ℕ)
    (harc : ∀ j, M ≤ j → j < M + L → 0 ≤ u j ∧ u j ≤ 2 / 3) :
    (L : ℝ) - 6 ≤ ∑ j ∈ Finset.range L, f (u (M + j)) := by
  have h := segment_bound_exact u hu M L harc
  have a := abs_le.mp (J_abs_le (u M))
  have b := abs_le.mp (J_abs_le (u (M + L)))
  linarith [a.1, a.2, b.1, b.2]

/-- **Sine form**: every arc segment has `Σ sin (2π u_j) ≥ −2/√3`, i.e. `3√3 Σ sin ≥ −6`. -/
theorem sine_segment_bound (u : ℕ → ℝ) (hu : ∀ j, u (j + 1) = Int.fract (2 * u j)) (M L : ℕ)
    (harc : ∀ j, M ≤ j → j < M + L → 0 ≤ u j ∧ u j ≤ 2 / 3) :
    -6 ≤ 3 * √3 * ∑ j ∈ Finset.range L, sin (2 * π * u (M + j)) := by
  have h := segment_bound u hu M L harc
  have hc : ∑ j ∈ Finset.range L, cos (6 * π * u (M + j)) ≤ L := by
    calc _ ≤ ∑ _j ∈ Finset.range L, (1 : ℝ) := Finset.sum_le_sum fun j _ => cos_le_one _
      _ = L := by simp
  unfold f at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  linarith

/-- **Teeth**: off the arc the pointwise inequality fails (at `u = 3/4`, `c = −√3/2 < −1/2`). -/
theorem pointwise_fails_three_quarters :
    f (3 / 4) < 1 - 3 * J (3 / 4) + 3 * J (Int.fract (2 * (3 / 4))) := by
  have hd := pointwise_defect (3 / 4)
  have hc : cos (2 * π * (3 / 4 - 1 / 3)) = -(√3 / 2) := by
    rw [show 2 * π * (3 / 4 - 1 / 3) = π - π / 6 by ring, cos_pi_sub, cos_pi_div_six]
  rw [hc] at hd
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : 1 < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : 2 * (-(√3 / 2) - 1) ^ 2 * (2 * -(√3 / 2) + 1) < 0 := by
    have a : 0 < (-(√3 / 2) - 1) ^ 2 := by nlinarith
    have b : 2 * -(√3 / 2) + 1 < 0 := by linarith
    nlinarith
  linarith

/-! ## The digit link: an `11`-free tail keeps the doubling orbit in `[0, 2/3]` -/

/-- The doubling orbit `u_j = fract (2^j x)`. -/
noncomputable def orb (x : ℝ) (j : ℕ) : ℝ := Int.fract (2 ^ j * x)

theorem orb_succ (x : ℝ) (j : ℕ) : orb x (j + 1) = Int.fract (2 * orb x j) := by
  unfold orb
  rw [show 2 ^ (j + 1) * x = 2 * Int.fract (2 ^ j * x) + ((2 * ⌊2 ^ j * x⌋ : ℤ) : ℝ) by
    rw [Int.fract]; push_cast; ring, Int.fract_add_intCast]

/-- Digit `0` of `w` is `⌊2 · fract w⌋`. -/
theorem dg_zero_floor (w : ℝ) : (dg w 0 : ℤ) = ⌊2 * Int.fract w⌋ := by
  rw [dg_eq]
  unfold NormalNumbers.Adder.rdigit
  rw [pow_one, pow_zero, mul_one,
    show w * 2 = 2 * Int.fract w + ((2 * ⌊w⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
    Int.floor_add_intCast]
  ring

/-- Digit `j` of `x` is `⌊2 u_j⌋`. -/
theorem dg_orb (x : ℝ) (j : ℕ) : (dg x j : ℤ) = ⌊2 * orb x j⌋ := by
  unfold orb
  rw [← dg_zero_floor, FamilyFloor.dg_two_pow_mul, zero_add]

/-- One `10` step past `2/3` multiplies the excess over `2/3` by `4`. -/
theorem excess_step (x : ℝ) (M i : ℕ) (hM : ∀ n, M ≤ n → ¬ (dg x n = 1 ∧ dg x (n + 1) = 1))
    (hi : M ≤ i) (hv : 2 / 3 < orb x i) :
    orb x (i + 2) - 2 / 3 = 4 * (orb x i - 2 / 3) := by
  set w := orb x i with hw
  have hw1 : w < 1 := Int.fract_lt_one _
  have f1 : ⌊2 * w⌋ = 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have d1 : dg x i = 1 := by have := dg_orb x i; rw [← hw, f1] at this; exact_mod_cast this
  have d2 : dg x (i + 1) = 0 := by
    have := dg_le x (i + 1)
    have := hM i hi
    omega
  have v1 : orb x (i + 1) = 2 * w - 1 := by
    rw [orb_succ, ← hw, Int.fract, f1]; push_cast; ring
  have f2 : ⌊2 * orb x (i + 1)⌋ = 0 := by
    have := dg_orb x (i + 1); rw [d2] at this; exact_mod_cast this.symm
  have v2 : orb x (i + 2) = 4 * w - 2 := by
    rw [orb_succ, Int.fract, f2, v1]; push_cast; ring
  rw [v2]; ring

/-- **The arc**: an `11`-free tail from `M` keeps `u_j ≤ 2/3` for all `j ≥ M`. -/
theorem arc_of_avoid (x : ℝ) (M : ℕ) (hM : ∀ n, M ≤ n → ¬ (dg x n = 1 ∧ dg x (n + 1) = 1)) :
    ∀ j, M ≤ j → orb x j ≤ 2 / 3 := by
  intro j hj
  by_contra hv
  push Not at hv
  set ε := orb x j - 2 / 3 with hε
  have hε0 : 0 < ε := by linarith
  have key : ∀ k : ℕ, 2 / 3 < orb x (j + 2 * k) ∧ 4 ^ k * ε ≤ orb x (j + 2 * k) - 2 / 3 := by
    intro k
    induction k with
    | zero => simp [hε]; linarith
    | succ k ih =>
      have e := excess_step x M (j + 2 * k) hM (by omega) ih.1
      rw [show j + 2 * (k + 1) = j + 2 * k + 2 by ring, e, pow_succ]
      constructor <;> nlinarith [ih.2, pow_pos (show (0:ℝ) < 4 by norm_num) k]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (show (1 : ℝ) < 4 by norm_num)
  have h1 := (key k).2
  have h2 : orb x (j + 2 * k) < 1 := Int.fract_lt_one _
  have : 1 < 4 ^ k * ε := by rwa [div_lt_iff₀ hε0] at hk
  linarith

/-- An eventually `11`-free `x` has a tail on which every segment satisfies `Σ f ≥ L − 6`. -/
theorem avoids11_segment {x : ℝ} (h : Avoids11 x) :
    ∃ M, ∀ N L : ℕ, M ≤ N → (L : ℝ) - 6 ≤ ∑ j ∈ Finset.range L, f (orb x (N + j)) := by
  obtain ⟨M, hM⟩ := h
  have hM' : ∀ n, M ≤ n → ¬ (dg x n = 1 ∧ dg x (n + 1) = 1) := fun n hn =>
    (TriplePin.occursAt_pair_iff x 1 1 n).not.mp (hM n hn)
  refine ⟨M, fun N L hN => segment_bound (orb x) (orb_succ x) N L fun j hj _ =>
    ⟨Int.fract_nonneg _, arc_of_avoid x M hM' j (by omega)⟩⟩

theorem f_ge (u : ℝ) : -7 ≤ f u := by
  unfold f
  have := neg_one_le_cos (6 * π * u)
  have := neg_one_le_sin (2 * π * u)
  have := sin_le_one (2 * π * u)
  have h3 : √3 ≤ 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h0 := Real.sqrt_nonneg 3
  nlinarith

/-- **Criterion**: if the Cesàro mean of `f (u_j)` dips below `1 − δ` infinitely often, then `x`
has `11` infinitely often. -/
theorem not_avoids11_of_mean (x : ℝ)
    (h : ∃ δ > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∑ j ∈ Finset.range N, f (orb x j) ≤ (1 - δ) * N) :
    ¬ Avoids11 x := by
  intro hav
  obtain ⟨δ, hδ, hN⟩ := h
  obtain ⟨M, hM⟩ := avoids11_segment hav
  obtain ⟨N, hN0, hsum⟩ := hN (M + ⌈(8 * M + 7) / δ⌉₊)
  obtain ⟨K, rfl⟩ : ∃ K, N = M + K := ⟨N - M, by omega⟩
  rw [Finset.sum_range_add] at hsum
  have tail := hM M K le_rfl
  have head : -(7 * M : ℝ) ≤ ∑ j ∈ Finset.range M, f (orb x j) := by
    calc -(7 * M : ℝ) = ∑ _j ∈ Finset.range M, (-7 : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => f_ge _
  have hK : (8 * M + 7) / δ ≤ (K : ℝ) := by
    have := Nat.le_ceil ((8 * M + 7) / δ)
    have : ⌈(8 * M + 7) / δ⌉₊ ≤ K := by omega
    calc _ ≤ (⌈(8 * M + 7) / δ⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ K := by exact_mod_cast this
  rw [div_le_iff₀ hδ] at hK
  push_cast at hsum
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  nlinarith

/-- **Open node**: the two-frequency Cesàro mean along `√2 − 1` dips below `1` (numerically it is
`≈ 0`).  Its only known proof route is a one-sided bound on lacunary Weyl sums at `√2`. -/
def SqrtTwoTwoFrequencyMean : Prop :=
  ∃ δ > 0, ∀ N₀ : ℕ, ∃ N ≥ N₀, ∑ j ∈ Finset.range N, f (orb (√2 - 1) j) ≤ (1 - δ) * N

theorem sqrtTwo_eleven_of_mean (h : SqrtTwoTwoFrequencyMean) : ¬ Avoids11 (√2 - 1) :=
  not_avoids11_of_mean _ h

end NormalNumbers.SqrtTwoRoutes.TwoFrequency
