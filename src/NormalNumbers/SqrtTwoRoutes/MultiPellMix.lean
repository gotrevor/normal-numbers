/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPell

/-!
# Joint modular mixing for the multi-Pell family

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

* `px_rec`, `py_rec`: both Pell sequences satisfy `s (j+2) = 2 s (j+1) + s j`, hence so does every
  integer combination `z j = h px j + g py j`.
* `run_bound` (the hyperbolic argument): for an integer sequence obeying the recurrence on a run,
  with a nonzero starting pair, the eigen-coordinates `u = b - (1 - √2) a` and
  `v = b - (1 + √2) a` of the pair `(a, b)` are multiplied by `ρ = 1 + √2` and `1 - √2` per step,
  and `u v = b² - 2ab - a²` is a nonzero integer (`norm_ne_zero`, irrationality of `√2`).  So if
  every term of a run of `t + 2` terms is at most `B` in absolute value, `ρ^t ≤ ((1 + ρ) B)²`:
  bad runs have length `O(log B)`.
* `mod_run_bound`: modulo `M`, call `j` bad if `z j` is within `M/8` of a multiple of `M`.  On a
  run of bad indices the centered representatives obey the INTEGER recurrence (their defect is a
  multiple of `M` of size `< M/2`), and they are not both zero at the start when
  `(z i, z (i+1)) ≢ (0, 0)`, so a bad run of `t + 2` indices has `ρ^t ≤ ((2 + √2) M/8)²`.

**POSITIVE (kernel), elementary.**
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellMix

open Finset MultiPell

theorem px_rec (j : ℕ) : px (j + 2) = 2 * px (j + 1) + px j := by
  simp only [px_succ, py_succ]; ring

theorem py_rec (j : ℕ) : py (j + 2) = 2 * py (j + 1) + py j := by
  simp only [px_succ, py_succ]; ring

/-- Every integer combination of the Pell sequences obeys the recurrence. -/
theorem comb_rec (h g : ℤ) (j : ℕ) :
    h * px (j + 2) + g * py (j + 2) =
      2 * (h * px (j + 1) + g * py (j + 1)) + (h * px j + g * py j) := by
  rw [px_rec, py_rec]; push_cast; ring

/-- The norm `b² - 2ab - a²` of a nonzero integer pair is nonzero. -/
theorem norm_ne_zero (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : b ^ 2 - 2 * a * b - a ^ 2 ≠ 0 := by
  intro h0
  rcases eq_or_ne a 0 with ha | ha
  · subst ha
    have : b = 0 := by nlinarith
    rcases h with h | h <;> simp_all
  · have hsq : ((b - a : ℤ) : ℝ) ^ 2 = 2 * (a : ℝ) ^ 2 := by
      have : ((b ^ 2 - 2 * a * b - a ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
      push_cast at this ⊢; nlinarith
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hq : (((b - a : ℤ) : ℝ) / a) ^ 2 = 2 := by rw [div_pow, hsq]; field_simp
    have hirr := irrational_sqrt_two
    have habs : |((b - a : ℤ) : ℝ) / a| = √2 := by
      rw [← Real.sqrt_sq_eq_abs, hq]
    apply hirr
    refine ⟨|((b - a : ℤ) : ℚ) / a|, ?_⟩
    rw [← habs]; push_cast; rfl

/-- **Bad runs are short.**  An integer sequence obeying `r (j+2) = 2 r (j+1) + r j` on
`[i, i + t + 1]` with a nonzero starting pair and all terms bounded by `B` has
`(1 + √2)^t ≤ ((2 + √2) B)²`. -/
theorem run_bound (r : ℕ → ℤ) (i t : ℕ)
    (hrec : ∀ j, i ≤ j → j + 2 ≤ i + t + 1 → r (j + 2) = 2 * r (j + 1) + r j)
    (hnz : r i ≠ 0 ∨ r (i + 1) ≠ 0) (B : ℝ)
    (hB : ∀ j, i ≤ j → j ≤ i + t + 1 → |(r j : ℝ)| ≤ B) :
    (1 + √2) ^ t ≤ ((2 + √2) * B) ^ 2 := by
  set ρ : ℝ := 1 + √2 with hρ
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  set u : ℕ → ℝ := fun j => (r (j + 1) : ℝ) - (1 - √2) * r j with hu
  set v : ℕ → ℝ := fun j => (r (j + 1) : ℝ) - (1 + √2) * r j with hv
  have hstep : ∀ s, s ≤ t → u (i + s) = ρ ^ s * u i := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have ih' := ih (by omega)
      have hr := hrec (i + s) (by omega) (by omega)
      have hrR : (r (i + s + 2) : ℝ) = 2 * r (i + s + 1) + r (i + s) := by exact_mod_cast hr
      have : u (i + (s + 1)) = ρ * u (i + s) := by
        simp only [hu, show i + (s + 1) = i + s + 1 by ring]
        rw [hrR]
        linear_combination (-(r (i + s) : ℝ)) * h2
      rw [this, ih', pow_succ]; ring
  have hN : u i * v i = ((r (i + 1) ^ 2 - 2 * r i * r (i + 1) - r i ^ 2 : ℤ) : ℝ) := by
    simp only [hu, hv]; push_cast
    linear_combination (-(r i : ℝ) ^ 2) * h2
  have hNz := norm_ne_zero (r i) (r (i + 1)) hnz
  have hN1 : 1 ≤ |u i * v i| := by
    rw [hN]
    have : (1 : ℤ) ≤ |r (i + 1) ^ 2 - 2 * r i * r (i + 1) - r i ^ 2| := Int.one_le_abs hNz
    exact_mod_cast this
  have hB0 := hB i le_rfl (by omega)
  have hB1 := hB (i + 1) (by omega) (by omega)
  have hBt := hB (i + t) (by omega) (by omega)
  have hBt1 := hB (i + t + 1) (by omega) (by omega)
  have hvi : |v i| ≤ (2 + √2) * B := by
    simp only [hv]
    calc |(r (i + 1) : ℝ) - (1 + √2) * r i| ≤ |(r (i + 1) : ℝ)| + (1 + √2) * |(r i : ℝ)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + √2)]
      _ ≤ B + (1 + √2) * B := by gcongr
      _ = (2 + √2) * B := by ring
  have hut : |u (i + t)| ≤ (2 + √2) * B := by
    simp only [hu]
    calc |(r (i + t + 1) : ℝ) - (1 - √2) * r (i + t)| ≤
          |(r (i + t + 1) : ℝ)| + (√2 - 1) * |(r (i + t) : ℝ)| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, show |1 - √2| = √2 - 1 by rw [abs_of_neg (by linarith)]; ring]
      _ ≤ B + (√2 - 1) * B := by gcongr
      _ ≤ (2 + √2) * B := by nlinarith [abs_nonneg (r i : ℝ), hB0]
  have hρ0 : 0 < ρ ^ t := by positivity
  -- ρ^t |u i| |v i| = |u (i+t)| |v i| ≤ ((2+√2)B)², and |u i| |v i| ≥ 1
  have key : ρ ^ t * |u i * v i| ≤ ((2 + √2) * B) ^ 2 := by
    have e : ρ ^ t * |u i * v i| = |u (i + t)| * |v i| := by
      rw [hstep t le_rfl, abs_mul, abs_mul, abs_of_pos hρ0]; ring
    rw [e, sq]
    exact mul_le_mul hut hvi (abs_nonneg _) (by linarith [abs_nonneg (u (i + t))])
  calc ρ ^ t = ρ ^ t * 1 := (mul_one _).symm
    _ ≤ ρ ^ t * |u i * v i| := mul_le_mul_of_nonneg_left hN1 hρ0.le
    _ ≤ _ := key

/-- `j` is bad modulo `M` when `z` is within `M/8` of a multiple of `M`. -/
def Bad (M : ℕ) (z : ℤ) : Prop := ∃ c : ℤ, (M : ℤ) ∣ z - c ∧ 8 * |c| < M

/-- **Bad runs modulo `M` are short.** -/
theorem mod_run_bound (M : ℕ) (z : ℕ → ℤ) (hrec : ∀ j, z (j + 2) = 2 * z (j + 1) + z j)
    (i t : ℕ) (hnz : ¬ ((M : ℤ) ∣ z i ∧ (M : ℤ) ∣ z (i + 1)))
    (hbad : ∀ j, i ≤ j → j ≤ i + t + 1 → Bad M (z j)) :
    (1 + √2) ^ t ≤ ((2 + √2) * (M / 8 : ℝ)) ^ 2 := by
  choose! c hc using hbad
  refine run_bound c i t ?_ ?_ (M / 8) ?_
  · intro j hj hj2
    obtain ⟨d0, h0⟩ := hc j hj (by omega)
    obtain ⟨d1, h1⟩ := hc (j + 1) (by omega) (by omega)
    obtain ⟨d2, h2⟩ := hc (j + 2) (by omega) (by omega)
    have hdvd : (M : ℤ) ∣ c (j + 2) - 2 * c (j + 1) - c j := by
      have e : c (j + 2) - 2 * c (j + 1) - c j =
          -(z (j + 2) - c (j + 2)) + 2 * (z (j + 1) - c (j + 1)) + (z j - c j) := by
        rw [hrec j]; ring
      rw [e]
      exact dvd_add (dvd_add (dvd_neg.2 d2) (dvd_mul_of_dvd_right d1 _)) d0
    have hsmall : |c (j + 2) - 2 * c (j + 1) - c j| < M := by
      have := abs_sub (c (j + 2) - 2 * c (j + 1)) (c j)
      have := abs_sub (c (j + 2)) (2 * c (j + 1))
      rw [abs_mul] at this
      simp only [abs_two] at this
      omega
    have := Int.eq_zero_of_abs_lt_dvd hdvd hsmall
    linarith
  · by_contra hzero
    push Not at hzero
    apply hnz
    obtain ⟨d0, -⟩ := hc i le_rfl (by omega)
    obtain ⟨d1, -⟩ := hc (i + 1) (by omega) (by omega)
    rw [hzero.1, sub_zero] at d0
    rw [hzero.2, sub_zero] at d1
    exact ⟨d0, d1⟩
  · intro j hj hj2
    obtain ⟨-, h⟩ := hc j hj hj2
    have : (8 : ℝ) * |(c j : ℝ)| < M := by exact_mod_cast h
    rw [le_div_iff₀ (by norm_num)]
    linarith

end NormalNumbers.SqrtTwoRoutes.MultiPellMix
