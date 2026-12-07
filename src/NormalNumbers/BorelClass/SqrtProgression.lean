/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.QuadHeight

/-!
# No arithmetic progression of `D` forces `11` in `√D` inside a uniform window

Lane E, candidate 1; see `../../../MAZE.md`.

**Candidate.**  "`x = √D` with `D` in an arithmetic progression, where the square-root digit
recursion forces adjacent ones periodically."  The uniform reading is `ProgressionWindow M r W`:
every non-square `D ≡ r (mod M)` has an `11` starting before digit `W` of `fract √D`.

**Refuted** (`not_progressionWindow`), for every modulus, residue and window.  With `T = 2^(W+2)`,
`m = M T` and `D = m² + (r mod M) + M`, one has `m < √D < m + 1/T`, so the first `W + 1` digits of
`fract √D` are zero.  A congruence condition on `D` fixes the low bits of `D`; the leading
fractional digits of `√D` are `(D - m²) / 2m`, which the size of `m` controls.

**Scope.**  Only the uniform window is refuted.  That each single `√D` in a progression has `11`
at arbitrarily late positions is the single-number statement and stays open.  The finite probe
`experiments/ruler_zero/probe.py` (item 4) sees no residue class of `D mod 16` with a short
longest `11`-free stretch: every class sits at the heuristic `log N / log (2/φ)`.
-/

namespace NormalNumbers.BorelClass.SqrtProgression

open NormalNumbers NormalNumbers.SqrtTwoRoutes

/-- **Candidate (refuted).**  Every non-square `D ≡ r (mod M)` has an `11` starting before digit
`W` of `fract √D`. -/
def ProgressionWindow (M r W : ℕ) : Prop :=
  ∀ D : ℕ, D % M = r % M → ¬ IsSquare D →
    ∃ n < W, OccursAt 2 (Int.fract (Real.sqrt D)) [1, 1] n

/-- In every progression some non-square `D` has `⌊2^(n+2) fract √D⌋ = 0` for all `n < n₀`. -/
theorem sqrt_progression_floor (M r n₀ : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, D % M = r % M ∧ ¬ IsSquare D ∧
      ∀ n < n₀, ⌊(2 : ℝ) ^ (n + 2) * Int.fract (Real.sqrt D)⌋ = 0 := by
  have hTn : ∀ n < n₀, 2 * 2 ^ (n + 2) ≤ 2 ^ (n₀ + 2) := by
    intro n hn
    calc 2 * 2 ^ (n + 2) = 2 ^ (n + 3) := by ring
      _ ≤ 2 ^ (n₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hT1 : 1 ≤ 2 ^ (n₀ + 2) := Nat.one_le_two_pow
  generalize 2 ^ (n₀ + 2) = T at hTn hT1
  have hrM : r % M < M := Nat.mod_lt r hM
  set m := M * T with hm
  set j := r % M + M with hj
  have hj1 : 1 ≤ j := by omega
  have hjM : j < 2 * M := by omega
  have hMm : M ≤ m := Nat.le_mul_of_pos_right M hT1
  refine ⟨m ^ 2 + j, ?_, ?_, ?_⟩
  · have : m ^ 2 + j = M * (T * m + 1) + r % M := by rw [hm, hj]; ring
    rw [this, Nat.mul_add_mod, Nat.mod_mod]
  · rintro ⟨s, hs⟩
    have h1 : m < s := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul h h
      nlinarith
    have h2 : s < m + 1 := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul h h
      nlinarith
    omega
  · intro n hn
    have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have hT0 : (0 : ℝ) < T := by linarith
    have hTne : (T : ℝ) ≠ 0 := hT0.ne'
    have hmR : (m : ℝ) = M * T := by rw [hm]; push_cast; ring
    have hjR0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hjR : (j : ℝ) < 2 * M := by exact_mod_cast hjM
    have hm0 : (0 : ℝ) < m := by
      have : (0 : ℝ) < M := by exact_mod_cast hM
      rw [hmR]; positivity
    have hD : ((m ^ 2 + j : ℕ) : ℝ) = (m : ℝ) ^ 2 + j := by push_cast; ring
    rw [hD]
    have hu0 : (0 : ℝ) ≤ 1 / T := by positivity
    have hlo : (m : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + j) := by
      rw [Real.lt_sqrt hm0.le]; linarith
    have hhi : Real.sqrt ((m : ℝ) ^ 2 + j) < m + 1 / T := by
      rw [Real.sqrt_lt' (by linarith)]
      have h1T : (T : ℝ) * (1 / T) = 1 := mul_one_div_cancel hTne
      have e : ((m : ℝ) + 1 / T) ^ 2 = m ^ 2 + 2 * M + (1 / T) ^ 2 := by
        rw [hmR]; linear_combination (2 * (M : ℝ)) * h1T
      rw [e]
      have : (0 : ℝ) ≤ (1 / T) ^ 2 := by positivity
      linarith
    generalize Real.sqrt ((m : ℝ) ^ 2 + j) = R at hlo hhi ⊢
    have hT1' : (1 : ℝ) / T ≤ 1 := by rw [div_le_one hT0]; exact hTR
    have hfl : ⌊R⌋ = (m : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hf : Int.fract R = R - m := by rw [Int.fract, hfl]; simp
    have hpow : (2 : ℝ) * 2 ^ (n + 2) ≤ T := by exact_mod_cast hTn n hn
    have hp : (0 : ℝ) < 2 ^ (n + 2) := by positivity
    have h0 : 0 < (2 : ℝ) ^ (n + 2) * (R - m) := mul_pos hp (sub_pos.mpr hlo)
    have h1 : (2 : ℝ) ^ (n + 2) * (R - m) < 2 ^ (n + 2) * (1 / T) :=
      mul_lt_mul_of_pos_left (by linarith) hp
    have h2 : (2 : ℝ) ^ (n + 2) * (1 / T) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ hT0]; linarith
    rw [hf, Int.floor_eq_iff]
    constructor
    · push_cast; linarith
    · push_cast; linarith

/-- In every progression some non-square `D` has no `11` starting before digit `n₀` of
`fract √D`. -/
theorem sqrt_progression_free (M r n₀ : ℕ) (hM : 0 < M) :
    ∃ D : ℕ, D % M = r % M ∧ ¬ IsSquare D ∧
      ∀ n < n₀, ¬ OccursAt 2 (Int.fract (Real.sqrt D)) [1, 1] n := by
  obtain ⟨D, h1, h2, h3⟩ := sqrt_progression_floor M r n₀ hM
  refine ⟨D, h1, h2, fun n hn ho => ?_⟩
  rw [QuadHeight.occurs_iff_floor, h3 n hn] at ho
  norm_num at ho

/-- **Refutation.**  No progression of `D` has a uniform first-hit window for `11` in `√D`. -/
theorem not_progressionWindow (M r W : ℕ) (hM : 0 < M) : ¬ ProgressionWindow M r W := by
  intro h
  obtain ⟨D, h1, h2, h3⟩ := sqrt_progression_free M r W hM
  obtain ⟨n, hn, ho⟩ := h D h1 h2
  exact h3 n hn ho

end NormalNumbers.BorelClass.SqrtProgression
