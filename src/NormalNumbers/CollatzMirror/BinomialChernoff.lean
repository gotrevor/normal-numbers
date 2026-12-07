/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# Chernoff bounds for the symmetric binomial; the negative-binomial telescope

Lane G, lap 24.  Measure-free tools for the off-ray envelope of `ν̂(2^x 3^y)`
(`OffRayEnvelope.lean`).

* `sum_choose_mul_exp`: `Σ_k C(n,k) e^{t(n/2 - k)} = 2^n cosh(t/2)^n`.
* `sum_choose_le_of_le_half`, `sum_choose_le_of_half_le`: Hoeffding for `Bin(n, ½)`, over any
  finite set of `k` at distance `≥ s` below (resp. above) `n/2`: `Σ C(n,k) ≤ 2^n e^{-2s²/n}`.
* `sum_Ico_choose_div_eq`: the negative-binomial telescope
  `Σ_{a ≤ n < b} C(n,Y)/2^{n+1} = B_Y(a) - B_Y(b)` with `B_Y(M) = P(Bin(M, ½) ≤ Y)`: the
  probability that the `(Y+1)`-st success comes at a trial in `(a, b]`.
-/

namespace NormalNumbers.CollatzMirror.Chernoff

open Finset Real

/-- The moment generating function of the centred symmetric binomial. -/
theorem sum_choose_mul_exp (n : ℕ) (t : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * exp (t * ((n : ℝ) / 2 - k)) =
      2 ^ n * cosh (t / 2) ^ n := by
  have h1 : exp (t / 2) * exp (-t) = exp (-(t / 2)) := by
    rw [← exp_add]; congr 1; ring
  have hc : 2 * cosh (t / 2) = exp (t / 2) * (exp (-t) + 1) := by
    rw [cosh_eq, mul_add, h1]; ring
  rw [← mul_pow, hc, mul_pow, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : exp (t * ((n : ℝ) / 2 - k)) = exp (t / 2) ^ n * exp (-t) ^ k := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  rw [he, one_pow, mul_one]
  ring

/-- A sum of `C(n,k) g(k)`, `g ≥ 0`, over any finite set is at most the full sum. -/
theorem sum_choose_mul_le_range (n : ℕ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (T : Finset ℕ) :
    ∑ k ∈ T, (n.choose k : ℝ) * g k ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * g k := by
  have hf : ∑ k ∈ T with k < n + 1, (n.choose k : ℝ) * g k = ∑ k ∈ T, (n.choose k : ℝ) * g k := by
    refine Finset.sum_filter_of_ne fun k _ hk => ?_
    by_contra h
    exact hk (by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul])
  rw [← hf]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
    (fun k _ _ => mul_nonneg (by positivity) (hg k))
  rw [mem_filter] at hk
  exact mem_range.2 hk.2

/-- The exponent arithmetic of the Chernoff bound, `λ = 4s/n`. -/
theorem chernoff_arith (n : ℕ) (s : ℝ) :
    exp (-(4 * s / n * s)) * (2 ^ n * exp ((4 * s / n / 2) ^ 2 / 2) ^ n)
      = 2 ^ n * exp (-(2 * s ^ 2 / n)) := by
  rw [← exp_nat_mul, mul_left_comm, ← exp_add]
  congr 2
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- **Hoeffding, lower tail.**  `Σ_{k ∈ T} C(n,k) ≤ 2^n e^{-2s²/n}` when every `k ∈ T` has
`k + s ≤ n/2`. -/
theorem sum_choose_le_of_le_half (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (T : Finset ℕ)
    (hT : ∀ k ∈ T, (k : ℝ) + s ≤ n / 2) :
    ∑ k ∈ T, (n.choose k : ℝ) ≤ 2 ^ n * exp (-(2 * s ^ 2 / n)) := by
  set l : ℝ := 4 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  calc ∑ k ∈ T, (n.choose k : ℝ)
      ≤ ∑ k ∈ T, exp (-(l * s)) * ((n.choose k : ℝ) * exp (l * ((n : ℝ) / 2 - k))) := by
        refine sum_le_sum fun k hk => ?_
        have h1 : 1 ≤ exp (-(l * s)) * exp (l * ((n : ℝ) / 2 - k)) := by
          rw [← exp_add]
          apply one_le_exp
          have := hT k hk
          nlinarith
        calc (n.choose k : ℝ) = (n.choose k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n.choose k : ℝ) * (exp (-(l * s)) * exp (l * ((n : ℝ) / 2 - k))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
    _ = exp (-(l * s)) * ∑ k ∈ T, (n.choose k : ℝ) * exp (l * ((n : ℝ) / 2 - k)) := by
        rw [mul_sum]
    _ ≤ exp (-(l * s)) * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * exp (l * ((n : ℝ) / 2 - k)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_le_range n _ (fun _ => (exp_pos _).le) T)
          (exp_pos _).le
    _ = exp (-(l * s)) * (2 ^ n * cosh (l / 2) ^ n) := by rw [sum_choose_mul_exp]
    _ ≤ exp (-(l * s)) * (2 ^ n * exp ((l / 2) ^ 2 / 2) ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (exp_pos _).le
        exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) n
    _ = 2 ^ n * exp (-(2 * s ^ 2 / n)) := chernoff_arith n s

/-- **Hoeffding, upper tail.**  `Σ_{k ∈ T} C(n,k) ≤ 2^n e^{-2s²/n}` when every `k ∈ T` has
`n/2 + s ≤ k`. -/
theorem sum_choose_le_of_half_le (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (T : Finset ℕ)
    (hT : ∀ k ∈ T, (n : ℝ) / 2 + s ≤ k) :
    ∑ k ∈ T, (n.choose k : ℝ) ≤ 2 ^ n * exp (-(2 * s ^ 2 / n)) := by
  set l : ℝ := 4 * s / n with hl
  have hl0 : 0 ≤ l := by positivity
  calc ∑ k ∈ T, (n.choose k : ℝ)
      ≤ ∑ k ∈ T, exp (-(l * s)) * ((n.choose k : ℝ) * exp (-l * ((n : ℝ) / 2 - k))) := by
        refine sum_le_sum fun k hk => ?_
        have h1 : 1 ≤ exp (-(l * s)) * exp (-l * ((n : ℝ) / 2 - k)) := by
          rw [← exp_add]
          apply one_le_exp
          have := hT k hk
          nlinarith
        calc (n.choose k : ℝ) = (n.choose k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n.choose k : ℝ) * (exp (-(l * s)) * exp (-l * ((n : ℝ) / 2 - k))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
    _ = exp (-(l * s)) * ∑ k ∈ T, (n.choose k : ℝ) * exp (-l * ((n : ℝ) / 2 - k)) := by
        rw [mul_sum]
    _ ≤ exp (-(l * s)) * ∑ k ∈ range (n + 1), (n.choose k : ℝ) * exp (-l * ((n : ℝ) / 2 - k)) :=
        mul_le_mul_of_nonneg_left (sum_choose_mul_le_range n _ (fun _ => (exp_pos _).le) T)
          (exp_pos _).le
    _ = exp (-(l * s)) * (2 ^ n * cosh (l / 2) ^ n) := by
        rw [sum_choose_mul_exp, neg_div, cosh_neg]
    _ ≤ exp (-(l * s)) * (2 ^ n * exp ((l / 2) ^ 2 / 2) ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (exp_pos _).le
        exact pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) n
    _ = 2 ^ n * exp (-(2 * s ^ 2 / n)) := chernoff_arith n s

/-! ### The negative-binomial telescope -/

/-- `P(Bin(M, ½) ≤ Y)`. -/
noncomputable def binLe (Y M : ℕ) : ℝ := ∑ k ∈ range (Y + 1), (M.choose k : ℝ) / 2 ^ M

theorem binLe_nonneg (Y M : ℕ) : 0 ≤ binLe Y M :=
  sum_nonneg fun _ _ => by positivity

theorem binLe_zero (Y : ℕ) : binLe Y 0 = 1 := by
  simp [binLe, Finset.sum_range_succ']

/-- Pascal, summed: `Σ_{k ≤ j} C(b+1,k) + C(b,j) = 2 Σ_{k ≤ j} C(b,k)`. -/
theorem sum_range_choose_succ (b j : ℕ) :
    ∑ k ∈ range (j + 1), (b + 1).choose k + b.choose j = 2 * ∑ k ∈ range (j + 1), b.choose k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : ∑ k ∈ range (j + 1 + 1), (b + 1).choose k
        = ∑ k ∈ range (j + 1), (b + 1).choose k + (b + 1).choose (j + 1) := Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ range (j + 1 + 1), b.choose k
        = ∑ k ∈ range (j + 1), b.choose k + b.choose (j + 1) := Finset.sum_range_succ _ _
    have h3 : (b + 1).choose (j + 1) = b.choose j + b.choose (j + 1) := Nat.choose_succ_succ b j
    omega

theorem binLe_succ (Y b : ℕ) : binLe Y (b + 1) = binLe Y b - (b.choose Y : ℝ) / 2 ^ (b + 1) := by
  unfold binLe
  rw [← sum_div, ← sum_div]
  have hR : ∑ k ∈ range (Y + 1), (((b + 1).choose k : ℕ) : ℝ)
      = 2 * ∑ k ∈ range (Y + 1), ((b.choose k : ℕ) : ℝ) - (b.choose Y : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) (sum_range_choose_succ b Y)
    push_cast at this
    linarith
  rw [hR, pow_succ]
  field_simp

/-- **The negative-binomial telescope.** -/
theorem sum_Ico_choose_div_eq (Y a : ℕ) : ∀ d : ℕ,
    ∑ n ∈ Ico a (a + d), (n.choose Y : ℝ) / 2 ^ (n + 1) = binLe Y a - binLe Y (a + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih, binLe_succ]
    ring

/-- The total negative-binomial mass up to trial `M` is at most `1`. -/
theorem sum_range_choose_div_le_one (Y M : ℕ) :
    ∑ n ∈ range M, (n.choose Y : ℝ) / 2 ^ (n + 1) ≤ 1 := by
  have h := sum_Ico_choose_div_eq Y 0 M
  rw [zero_add, ← range_eq_Ico, binLe_zero] at h
  rw [h]
  linarith [binLe_nonneg Y M]

/-- The complement: `1 - P(Bin(M) ≤ Y) ≤ Σ_{Y < k ≤ M} C(M,k)/2^M`. -/
theorem one_sub_binLe_le (Y M : ℕ) :
    1 - binLe Y M ≤ (∑ k ∈ Ico (Y + 1) (M + 1), (M.choose k : ℝ)) / 2 ^ M := by
  have htot : ∑ k ∈ range (M + 1), (M.choose k : ℝ) = 2 ^ M := by
    exact_mod_cast Nat.sum_range_choose M
  have hsub : ∑ k ∈ range (M + 1), (M.choose k : ℝ)
      ≤ ∑ k ∈ range (Y + 1) ∪ Ico (Y + 1) (M + 1), (M.choose k : ℝ) := by
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
    rw [mem_union, mem_range, mem_Ico]
    rw [mem_range] at hk
    omega
  have hdisj : Disjoint (range (Y + 1)) (Ico (Y + 1) (M + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    rw [mem_range] at hk
    rw [mem_Ico] at hk'
    omega
  rw [sum_union hdisj] at hsub
  have hB : binLe Y M = (∑ k ∈ range (Y + 1), (M.choose k : ℝ)) / 2 ^ M := by
    rw [binLe, sum_div]
  rw [hB, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity), one_mul]
  linarith

end NormalNumbers.CollatzMirror.Chernoff
