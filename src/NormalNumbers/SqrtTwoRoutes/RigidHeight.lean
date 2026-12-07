/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidPairWindow
import NormalNumbers.SqrtTwoRoutes.ElevenHeightLower

/-!
# The height-uniform window for the rigid ratio `11`: slope `4`, height coefficient `3`

Read `RigidPairWindow.lean` and `HeightTrio.lean`.  The matching lower family is
`ElevenHeightLower`.

`RigidPairWindow.window_segments` holds for EVERY real `x`: no `11` in `x` and `11x` at starts in
`[a, b)` splits the digits of `x` into at most two periodic blocks of period `≤ 3`.  The only
`√2`-specific input of `sqrtTwo_eleven_window` is the separation `Sep √2 (1/4) 1`.  An irrational
root of an integer quadratic of height `H` has `Sep x (1/(4H)) 1` (`HeightTrio.quad_sep`), and
`FewCycleWindow.bound` with two blocks at `e = 1` costs `3L` for `2^L ≥ 4H`.

* `Hit11 x i`: `11` starts at `i` in `x` or in `11x`.
* `window_of_sep`: `Sep x C 1` with `1 ≤ 2^L C` gives a `Hit11` in every `[N, 4N + 3L + 33)`.
* `quad_sep1`: an irrational root of `a X² + b X + c`, coefficients `≤ H`, has `Sep x (1/(4H)) 1`.
* **`eleven_height_window`**: such `x` has a `Hit11` in every `[N, 4N + 3 log₂ H + 42)`.
* **`eleven_uniform`**: `HeightMenu.Uniform Hit11 4 3 54` (height measured on `3x`, the menu
  convention, at the cost of `9H`).
* **`eleven_coefficient`**: with `ElevenHeightLower.obstruction`, the least height
  coefficient of a `{1, 11}` window is exactly `3`: one exists at `β = 3` and none below.

**Weight.**  The height coefficient of the `{1, 11}` window is at most `3`, the same as the ratio
`3` pair (`PairHeightNorm.pair_uniform_three`), at slope `4`.  With the lower family
(`ElevenHeightLower`: no hit before `3I − 4` at height `2^(I+7)`, start `N = 0`) the coefficient
is exactly `3` (`eleven_coefficient`).  The rigid ratio `11` is not cheaper in height than the ratio `3`.  The slope `4` is
not known to be optimal.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidHeight

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin RigidRatio RigidCert FewCycleWindow
open DictionaryWindow PeriodicBlocks TwoFrequencyDivergence RecurrentComplexity RigidPairWindow

/-- `11` starts at `i` in `x` or in `11x`. -/
def Hit11 (x : ℝ) (i : ℕ) : Prop :=
  OccursAt 2 x [1,1] i ∨ OccursAt 2 (11 * x) [1,1] i

/-- **A `{1, 11}` window from a separation constant.** -/
theorem window_of_sep {x C : ℝ} {L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2:ℝ)^L * C)
    (sep : Sep x C 1) (N : ℕ) : ∃ i, N ≤ i ∧ i < 4*N + 3*L + 33 ∧ Hit11 x i := by
  by_contra! hn
  have legal : ∀ j, N ≤ j → j < 4*N + 3*L + 33 → LegalM 11 x j := by
    intro j h1 h2
    have hj := hn j h1 h2
    unfold Hit11 at hj
    push Not at hj
    have g1 : ¬(dg x j = 1 ∧ dg x (j+1) = 1) := fun H =>
      hj.1 ((occursAt_pair_iff _ _ _ _).2 H)
    have g2 : ¬(dg (11*x) j = 1 ∧ dg (11*x) (j+1) = 1) := fun H =>
      hj.2 ((occursAt_pair_iff _ _ _ _).2 H)
    refine ⟨bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g1, ?_⟩
    simpa using bits_mul_eq_zero (dg_le _ _) (dg_le _ _) g2
  have hb := bound hC hL sep (window_segments x N (4*N + 3*L + 33) legal)
  simp only [overhead] at hb
  norm_num at hb
  omega

/-- **Separation of a quadratic irrational of height `H`.** -/
theorem quad_sep1 {x : ℝ} {a b c : ℤ} {H : ℝ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) :
    Sep x (1 / (4 * H)) 1 := by
  intro q hq p
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := HeightTrio.quad_sep hx ha0 root hH1 ha hb hc p hq
  have e : (q : ℝ) * x - p = q * (x - p / q) := by field_simp
  rw [e, abs_mul, abs_of_pos hq', pow_one]
  calc 1 / (4 * H) / (q : ℝ) = (q : ℝ) * (1 / (4 * H * (q : ℝ) ^ 2)) := by
        field_simp
    _ ≤ (q : ℝ) * |x - p / q| := by gcongr

/-- `2^L ≥ 4H'` for `H' ≤ 2^k H`, `L = log₂ H + k + 3`. -/
theorem log_cover {H : ℕ} (k : ℕ) {H' : ℝ} (hH' : H' ≤ 2 ^ k * H) (hpos : 0 < H') :
    1 ≤ (2:ℝ) ^ (Nat.log 2 H + k + 3) * (1 / (4 * H')) := by
  have hlog : (H : ℝ) < 2 ^ (Nat.log 2 H + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) H
  have e : (2:ℝ) ^ (Nat.log 2 H + k + 3) = 2 ^ (Nat.log 2 H + 1) * 2 ^ k * 4 := by
    rw [show Nat.log 2 H + k + 3 = (Nat.log 2 H + 1) + k + 2 by ring, pow_add, pow_add]
    norm_num
  rw [e, mul_one_div, le_div_iff₀ (by positivity)]
  have : (2:ℝ) ^ k * H ≤ 2 ^ k * 2 ^ (Nat.log 2 H + 1) := by gcongr
  nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) k]

/-- **The `{1, 11}` height window**: `[N, 4N + 3 log₂ H + 42)`. -/
theorem eleven_height_window {x : ℝ} {a b c : ℤ} {H : ℕ} (hx : Irrational x) (ha0 : a ≠ 0)
    (root : (a : ℝ) * x ^ 2 + b * x + c = 0) (hH1 : 1 ≤ H)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hc : |(c : ℝ)| ≤ H) (N : ℕ) :
    ∃ i, N ≤ i ∧ i < 4*N + 3 * Nat.log 2 H + 42 ∧ Hit11 x i := by
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have sep := quad_sep1 hx ha0 root hH ha hb hc
  have hL := log_cover (H := H) 0 (H' := H) (by simp) (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep (by positivity) hL sep N
  exact ⟨i, h1, by omega, h3⟩

/-- **Uniform form** (height of `3x`, as in `HeightMenu.Uniform`). -/
theorem eleven_uniform : HeightMenu.Uniform Hit11 4 3 54 := by
  intro x a b c H hy ha0 root hH1 ha hb hc N
  have hx : Irrational x := by
    have := hy.mul_cases
    rcases this with h | h
    · exact absurd h (by simp)
    · exact h
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have root' : ((9 * a : ℤ) : ℝ) * x ^ 2 + ((3 * b : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linear_combination root
  have h9 : (9 : ℝ) * H ≤ 2 ^ 4 * H := by nlinarith
  have sep := quad_sep1 (H := 9 * H) hx (by simpa using ha0) root' (by linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith)
    (by push_cast; rw [abs_mul]; norm_num; linarith) (by linarith)
  have hL := log_cover (H := H) 4 (H' := 9 * H) h9 (by linarith)
  obtain ⟨i, h1, h2, h3⟩ := window_of_sep (by positivity) hL sep N
  refine ⟨i, h1, ?_, h3⟩
  have : (i : ℝ) < ((4 * N + 3 * (Nat.log 2 H + 4 + 3) + 33 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this
  linarith


/-- **The `{1, 11}` height coefficient is exactly `3`.** -/
theorem eleven_coefficient :
    HeightMenu.Uniform Hit11 4 3 54 ∧ ∀ α β γ : ℝ, HeightMenu.Uniform Hit11 α β γ → 3 ≤ β := by
  refine ⟨eleven_uniform, fun α β γ h => ?_⟩
  by_contra! hb
  exact ElevenHeightLower.obstruction hb h

end NormalNumbers.SqrtTwoRoutes.RigidHeight
