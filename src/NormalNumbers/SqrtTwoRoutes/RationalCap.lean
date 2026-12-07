/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The walk value is rational, so heights above the square root of its denominator are capped

Read `ContactDistance.lean` (`factor`).  Mechanism of 2026-11-26.

At a fixed scale the five-stage walk value is an exact rational: `h2_lll.path_real` is a finite
bit word over `2^n` plus a purely periodic tail `W / (2^L − 1)` over `2^n`, so its denominator
divides `2^n (2^L − 1)`.  A Liouville count then bounds every irreducible integer quadratic, of
any height, and not only polynomial families:

* `form_ne_zero`: a form with nonsquare discriminant does not vanish at a rational point.
* **`cap`**: if `y = p / q`, `α` is a real root of `a Y² + b Y + c` with nonsquare discriminant,
  `|a|, |b| ≤ H` and `|y|, |α| ≤ B`, then `1 ≤ q² (2B + 1) H |y − α|`.
* **`exponent_five`**: so once `q ≤ H²` the distance is at least `1 / ((2B + 1) H⁵)`: height
  exponent at most `5` above `H = √q`, unconditionally.
* `walk_cap`: the same with `q = 2^n (2^L − 1)`, the walk value's denominator.
* `teeth`: the discriminant hypothesis is needed (`Y² − Y` vanishes at `1/1`, discriminant `1`).
* **`family_cap`**, `family_five`: in `ℚ[w]`, a family of degree `≤ h` with nonsquare
  discriminant is nonzero at `y` of degree `≤ s` with contact `≤ h + 2 s`, so `≤ 5 h` once
  `s ≤ 2 h`; `family_ne_zero` is the polynomial `form_ne_zero`.

**Weight.**  With `n ≈ s₃ I / 4` (the top support exponent, in `X = 2^(I/4)` units), the cap is
`H ≈ 2^(s₃ I / 8)`, i.e. normalized degree `h ≥ s₃ / 2` in `X`.  So the all-height exponent claim
for the walk value reduces to heights `H < 2^(s₃ I / 8) √(2^L − 1)`; for polynomial families that
is the finite range `h < s₃ / 2` (`h ≤ 13` for the `{2, 4, 8}` shapes).  This is about the walk
value `y` only: it says nothing about other reals in the cylinder, and
nothing below the cap.
-/

namespace NormalNumbers.SqrtTwoRoutes.RationalCap

/-- An integer quadratic form with nonsquare discriminant does not vanish at a rational point. -/
theorem form_ne_zero {a b c p q : ℤ} (hq : q ≠ 0) (hd : ¬ IsSquare (b ^ 2 - 4 * a * c)) :
    a * p ^ 2 + b * p * q + c * q ^ 2 ≠ 0 := by
  intro h
  apply hd
  have hsq : (2 * a * p + b * q) ^ 2 = (b ^ 2 - 4 * a * c) * q ^ 2 := by
    linear_combination 4 * a * h
  have hdvd : q ^ 2 ∣ (2 * a * p + b * q) ^ 2 := ⟨b ^ 2 - 4 * a * c, by rw [hsq]; ring⟩
  obtain ⟨k, hk⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd
  refine ⟨k, ?_⟩
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  apply mul_right_cancel₀ hq2
  rw [← hsq, hk]
  ring

/-- Liouville at a rational point: `1 ≤ q² (2B + 1) H |y − α|`. -/
theorem cap {a b c p q : ℤ} {y α B H : ℝ} (hq : 0 < q) (hy : y * q = p)
    (hd : ¬ IsSquare (b ^ 2 - 4 * a * c)) (hα : a * α ^ 2 + b * α + c = 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hyB : |y| ≤ B) (hαB : |α| ≤ B) :
    1 ≤ (q : ℝ) ^ 2 * ((2 * B + 1) * H) * |y - α| := by
  have hne := form_ne_zero (p := p) hq.ne' hd
  have h1 : (1 : ℝ) ≤ |((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have key : ((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ) =
      (q : ℝ) ^ 2 * ((y - α) * (a * (y + α) + b)) := by
    push_cast
    rw [← hy]
    linear_combination ((q : ℝ) ^ 2) * hα
  have hH : 0 ≤ H := (abs_nonneg _).trans ha
  have hyα : |y + α| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
  have hlin : |(a : ℝ) * (y + α) + b| ≤ (2 * B + 1) * H := by
    calc |(a : ℝ) * (y + α) + b| ≤ |(a : ℝ)| * |y + α| + |(b : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ H * (2 * B) + H := by
          gcongr
      _ = (2 * B + 1) * H := by ring
  rw [key, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)] at h1
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := sq_nonneg _
  calc (1 : ℝ) ≤ (q : ℝ) ^ 2 * (|y - α| * |(a : ℝ) * (y + α) + b|) := h1
    _ ≤ (q : ℝ) ^ 2 * (|y - α| * ((2 * B + 1) * H)) := by gcongr
    _ = (q : ℝ) ^ 2 * ((2 * B + 1) * H) * |y - α| := by ring

/-- Above `H = √q` the height exponent at the rational point is at most `5`. -/
theorem exponent_five {a b c p q : ℤ} {y α B H : ℝ} (hq : 0 < q) (hy : y * q = p)
    (hd : ¬ IsSquare (b ^ 2 - 4 * a * c)) (hα : a * α ^ 2 + b * α + c = 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hyB : |y| ≤ B) (hαB : |α| ≤ B)
    (hH : 1 ≤ H) (hqH : (q : ℝ) ≤ H ^ 2) :
    1 / ((2 * B + 1) * H ^ 5) ≤ |y - α| := by
  have hc := cap hq hy hd hα ha hb hyB hαB
  have hB : 0 ≤ B := (abs_nonneg _).trans hyB
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hq4 : (q : ℝ) ^ 2 ≤ H ^ 4 := by
    calc (q : ℝ) ^ 2 ≤ (H ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hqH 2
      _ = H ^ 4 := by ring
  have hK : 0 ≤ (2 * B + 1) * H * |y - α| := by positivity
  have hpos : 0 < (2 * B + 1) * H ^ 5 := by positivity
  rw [div_le_iff₀ hpos]
  calc (1 : ℝ) ≤ (q : ℝ) ^ 2 * ((2 * B + 1) * H) * |y - α| := hc
    _ = (q : ℝ) ^ 2 * ((2 * B + 1) * H * |y - α|) := by ring
    _ ≤ H ^ 4 * ((2 * B + 1) * H * |y - α|) := by gcongr
    _ = |y - α| * ((2 * B + 1) * H ^ 5) := by ring

/-- The walk-value form: denominator `2^n (2^L − 1)`. -/
theorem walk_cap {a b c N : ℤ} {n L : ℕ} {y α B H : ℝ} (hL : 1 ≤ L)
    (hy : y * ((2 : ℤ) ^ n * (2 ^ L - 1) : ℤ) = N)
    (hd : ¬ IsSquare (b ^ 2 - 4 * a * c)) (hα : a * α ^ 2 + b * α + c = 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hyB : |y| ≤ B) (hαB : |α| ≤ B)
    (hH : 1 ≤ H) (hqH : (2 : ℝ) ^ n * (2 ^ L - 1) ≤ H ^ 2) :
    1 / ((2 * B + 1) * H ^ 5) ≤ |y - α| := by
  have hL' : (1 : ℤ) < 2 ^ L := one_lt_pow₀ (by norm_num) (by omega)
  have hq : (0 : ℤ) < 2 ^ n * (2 ^ L - 1) := mul_pos (pow_pos (by norm_num) n) (by omega)
  exact exponent_five hq hy hd hα ha hb hyB hαB hH (by push_cast; exact hqH)

/-- The discriminant hypothesis is needed: `Y² − Y` vanishes at `1/1`, discriminant `1`. -/
theorem teeth : (1 : ℤ) * 1 ^ 2 + (-1) * 1 * 1 + 0 * 1 ^ 2 = 0 ∧
    IsSquare ((-1 : ℤ) ^ 2 - 4 * 1 * 0) :=
  ⟨by norm_num, ⟨1, by norm_num⟩⟩

/-! ### The family version

For a fixed family the walk value is `y ∈ ℚ[w]` of degree `s` (`s = s₃`, the top support
exponent).  A form `A Y² + B Y + C` with `A, B, C` of degree `≤ h` and nonsquare discriminant
does not vanish at `y` (`family_ne_zero`), so its contact order is at most `h + 2 s`
(`family_cap`).  The root then agrees with `y` to order at most the contact, so the family
exponent is at most `1 + 2 s / h`, hence at most `5` once `s ≤ 2 h` (`family_five`). -/

open Polynomial in
/-- A family with nonsquare discriminant does not vanish at a polynomial point. -/
theorem family_ne_zero {A B C y : ℚ[X]} (hd : ¬ IsSquare (B ^ 2 - 4 * A * C)) :
    A * y ^ 2 + B * y + C ≠ 0 := by
  intro h
  exact hd ⟨2 * A * y + B, by linear_combination (-4 * A) * h⟩

open Polynomial in
/-- Contact order of a family with nonsquare discriminant at `y`: finite (the value is nonzero;
Mathlib's `natTrailingDegree 0 = 0`, so this conjunct carries the content) and at most `h + 2 s`. -/
theorem family_cap {A B C y : ℚ[X]} {h s : ℕ} (hd : ¬ IsSquare (B ^ 2 - 4 * A * C))
    (hA : A.natDegree ≤ h) (hB : B.natDegree ≤ h) (hC : C.natDegree ≤ h)
    (hy : y.natDegree ≤ s) : A * y ^ 2 + B * y + C ≠ 0 ∧
      (A * y ^ 2 + B * y + C).natTrailingDegree ≤ h + 2 * s := by
  refine ⟨family_ne_zero hd, (natTrailingDegree_le_natDegree _).trans ?_⟩
  have h2 : (y ^ 2).natDegree ≤ 2 * s :=
    natDegree_pow_le.trans (by omega)
  have hAy : (A * y ^ 2).natDegree ≤ h + 2 * s := natDegree_mul_le.trans (by omega)
  have hBy : (B * y).natDegree ≤ h + 2 * s := natDegree_mul_le.trans (by omega)
  exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hAy hBy) (by omega)

open Polynomial in
/-- So the family exponent is at most `5` once `s ≤ 2 h`: contact at most `5 h`. -/
theorem family_five {A B C y : ℚ[X]} {h s : ℕ} (hd : ¬ IsSquare (B ^ 2 - 4 * A * C))
    (hA : A.natDegree ≤ h) (hB : B.natDegree ≤ h) (hC : C.natDegree ≤ h)
    (hy : y.natDegree ≤ s) (hs : s ≤ 2 * h) : A * y ^ 2 + B * y + C ≠ 0 ∧
      (A * y ^ 2 + B * y + C).natTrailingDegree ≤ 5 * h :=
  ⟨family_ne_zero hd, (family_cap hd hA hB hC hy).2.trans (by omega)⟩

open Polynomial in
/-- The discriminant hypothesis is needed in the family version too: `Y² − w Y` at `y = w`. -/
theorem family_teeth : (1 : ℚ[X]) * X ^ 2 + (-X) * X + 0 = 0 ∧
    IsSquare ((-X : ℚ[X]) ^ 2 - 4 * 1 * 0) :=
  ⟨by ring, ⟨X, by ring⟩⟩

end NormalNumbers.SqrtTwoRoutes.RationalCap
