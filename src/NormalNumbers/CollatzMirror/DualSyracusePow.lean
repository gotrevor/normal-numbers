/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuse
import NormalNumbers.CollatzMirror.FourierDualWalkPow

/-!
# The dual Syracuse characteristic function at Tao's full strength

Lane G, lap 17.

`φ_n(c) = E e(c·dualOrbit a n / 3^{n+1})` under i.i.d. geometric valuations (`dualChar`).
Lap 15 proved `‖φ_n(c)‖ ≤ C/(n+1)^2` for every `3 ∤ c` (`exists_norm_dualChar_le`).  Tao's
Proposition 1.17 for his own Syracuse variable gives `O_A(n^{-A})` for every `A`.  Here: the same
for the dual variable (`exists_norm_dualChar_le_pow`), from the dual Proposition 7.8 induction run
with exponent `A` (`FourierDualWalkPow.cosF_decay_pow`).

Open beyond it: exponential decay (`DualCharExpDecay`), a bound Tao's argument does not give for
his own variable either (his p. 12: an improvement "perhaps all the way to `x^{-c}`" in (1.20)).
-/

namespace NormalNumbers.CollatzMirror

open NormalNumbers.ConjecturePoolCollatzFourier

/-- **FROZEN (lap 17).  Tao's Proposition 1.17 for the dual Syracuse variable, every rate.**
For every `A` one constant `C_A` serves every unit twist `c` and every depth `n`.
Route: `exists_uniform_cosW_pow` and the lap-15 pairing `norm_dualChar_odd_le_cosW`; odd and even
depths both have `n + 1 ≤ 3(t + 1)`. -/
@[blueprint (title := "Dual Syracuse residue: its characteristic function at unit frequencies decays faster than every power of n")]
theorem exists_norm_dualChar_le_pow (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ n : ℕ,
    ‖dualChar n c‖ ≤ C / ((n : ℝ) + 1) ^ A := by
  obtain ⟨C, hC, hW⟩ := exists_uniform_cosW_pow A
  refine ⟨max (3 ^ A * C) 1, le_trans zero_le_one (le_max_right _ _), fun c hc n => ?_⟩
  have hodd : ∀ t m, ‖dualChar (2 * t + 1) (c * 2 ^ m)‖ ≤ C / ((t : ℝ) + 1) ^ A := by
    intro t m
    refine (norm_dualChar_odd_le_cosW c t m).trans ?_
    have h := hW c hc (t + 1) m
    rw [show max (t + 1) 1 = t + 1 from max_eq_left (by omega)] at h
    simpa using h
  have hcmp : ∀ k t : ℕ, ((k : ℝ) + 1) ≤ 3 * ((t : ℝ) + 1) →
      C / ((t : ℝ) + 1) ^ A ≤ max (3 ^ A * C) 1 / ((k : ℝ) + 1) ^ A := by
    intro k t h
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (pow_pos ht A) (pow_pos hk A)]
    have h1 : ((k : ℝ) + 1) ^ A ≤ 3 ^ A * ((t : ℝ) + 1) ^ A := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hk.le h A
    calc C * ((k : ℝ) + 1) ^ A ≤ C * (3 ^ A * ((t : ℝ) + 1) ^ A) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = 3 ^ A * C * ((t : ℝ) + 1) ^ A := by ring
      _ ≤ max (3 ^ A * C) 1 * ((t : ℝ) + 1) ^ A :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le A)
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases t with _ | t
    · simp only [mul_zero, Nat.cast_zero, zero_add, one_pow, div_one]
      exact (norm_dualChar_le_one 0 c).trans (le_max_right _ _)
    · rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, dualChar_succ, norm_mul, norm_ex, one_mul]
      refine (norm_tsum_half_pow_mul_le (fun a => hodd t (a + 1))).trans ?_
      exact hcmp _ t (by push_cast; linarith)
  · have h := hodd t 0
    simp only [pow_zero, mul_one] at h
    exact h.trans (hcmp _ t (by push_cast; linarith))

/-- **Open conjecture (lap 17): the dual Syracuse characteristic function decays exponentially**
at unit frequencies, uniformly.

Evidence (`experiments/collatz_mirror/dual_char_moment_probe.py`, exact recursion, `n ≤ 9`; control:
the recursion matches brute force over words to `2e-14` in `dual_char_probe.py`):
`sup_{3∤c} |φ_n(c)|` = `0.577, 0.356, 0.254, 0.154, 0.107, 0.069, 0.055, 0.036, 0.025` (`n = 1..9`),
ratio about `0.7` per step; the fourth moment over units `V_n = Σ_{3∤c mod 3^{n+1}} |φ_n(c)|^4`
falls by a factor `→ 3/8` per step (`V_n ≥ sup^4`, so `V_{n+1} ≤ ρ V_n` with `ρ < 1` would prove
it), while the second moment `Σ_{3∤c} |φ_n(c)|^2` stays near `1.22`.
Difficulty check.  Proved: `exists_norm_dualChar_le_pow` (every polynomial rate).  Mechanism for
the exponential rate: none proved.  Two attempts recorded (lap 17, paper): (i) the roots-of-unity
filter over the top ternary digit gives `U_{n+1} ≤ (1/3 + (2/3)3^{-p}) U_n` for the unit average
`U_n` of `|φ_n|^{2p}`; that factor is never below the `1/3` that the growth of the number of units
absorbs, so it yields only "exponential decay off `e^{ηn}` frequencies"; (ii) a digit-budget
heuristic: a black run of the cosine walk needs ternary depth, the start `u/3^{2t-1}` supplies at
most `2t` digits, so black time `≲ 0.62 t` on all but exponentially unlikely paths; the gap is a
rigorous large-deviation form for a FIXED start (adversarial `u` can make single deep returns
`O(1)`-likely at `≈ √t` chosen steps).  Tao's variable has the same open question.
Would give: an effective `LevelTailBound` only if the constants are
near the truth (`maze-rows-pending.md`, row "K ≠ 0 by certified numerics"), which this does not
promise. -/
def DualCharExpDecay : Prop :=
  ∃ C ρ : ℝ, ρ < 1 ∧ ∀ c : ℕ, ¬ 3 ∣ c → ∀ n : ℕ, ‖dualChar n c‖ ≤ C * ρ ^ n

end NormalNumbers.CollatzMirror
