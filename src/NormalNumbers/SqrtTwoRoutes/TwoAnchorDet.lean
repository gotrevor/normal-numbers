/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RationalCap
import NormalNumbers.SqrtTwoRoutes.ContactDistance

/-!
# Two anchors and an integer determinant bound every quadratic form at the walk value

Read `AnchorShield.lean` and `RationalCap.lean`.  Numerics (2026-11-27): `experiments/menu_upper/plane_cert.py`.

`F = aY² + bY + c`, `G₁`, `G₂` are integer quadratics; `F(y)` is the value at a real `y`.

* `det_identity`: the integer determinant of the coefficient rows equals
  `F(y) m₀ − G₁(y) m₁ + G₂(y) m₂`, where the `m` are the `2 × 2` minors of the `(a, b)` columns
  (replace the constant column by the values).
* **`independent`**: if the determinant is nonzero, `|a|, |b| ≤ H`, `|aᵢ|, |bᵢ| ≤ Hᵢ` and
  `2H (|G₁(y)| H₂ + |G₂(y)| H₁) ≤ 1/2`, then `1 ≤ 4 H₁ H₂ |F(y)|`.  No resultant, no conjugate.
* `plane_of_det_zero`: if `F = u G₁ + v G₂ + t G₃` with the three rows a basis of determinant
  `±1`, a zero determinant forces `t = 0`, so `F(y) = u G₁(y) + v G₂(y)`.
* `cramer`: in the plane, `v · (a₁b₂ − a₂b₁) = a₁ b − a b₁`, so `|v|` is bounded by the height
  of `F` over a minor of the anchors (any pair of columns, by symmetry).
* `value_le`: at a root `α`, `|F(y)| ≤ (2B + 1) H |y − α|` when `|y|, |α| ≤ B`.
* `lip`, **`independent_near`**: the bound survives on `|y' − y| ≤ δ` with anchor
  values inflated by `(2B + 1) Hᵢ δ`, which is the cylinder version.
* `near_rational` (head): near a rational `y₀ = p/q`, a nonsquare-discriminant form has
  `|F(y)| ≥ 1/q² − (2B + 1) H |y − y₀|` (`RationalCap.form_ne_zero`).

**Weight.**  At weight `2^E` the LLL basis gives `G₁, G₂` at heights `H₁ ≤ H₂` with `|Gᵢ(y)|` about
`Hᵢ⁻²` (Dirichlet).  `independent` covers about `[(H₁H₂)^(1/4), H₁]` for every form off the anchor
plane, and the plane reduces to the continued fraction of `G₂(y)/G₁(y)`, an exact rational since
`y` is.  The union over `E` is a finite, exact certificate at one `I`; it is not uniform in `I`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoAnchorDet

/-- The `3 × 3` determinant of coefficient rows. -/
def det3 (a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) : ℤ :=
  a * (b₁ * c₂ - b₂ * c₁) - b * (a₁ * c₂ - a₂ * c₁) + c * (a₁ * b₂ - a₂ * b₁)

theorem det_identity (a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (y : ℝ) :
    (det3 a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) =
      (a * y ^ 2 + b * y + c) * (a₁ * b₂ - a₂ * b₁) -
        (a₁ * y ^ 2 + b₁ * y + c₁) * (a * b₂ - a₂ * b) +
        (a₂ * y ^ 2 + b₂ * y + c₂) * (a * b₁ - a₁ * b) := by
  unfold det3; push_cast; ring

theorem minor_le {x₁ y₁ x₂ y₂ : ℝ} {K₁ K₂ : ℝ} (h₁ : |x₁| ≤ K₁) (h₁' : |y₁| ≤ K₁)
    (h₂ : |x₂| ≤ K₂) (h₂' : |y₂| ≤ K₂) : |x₁ * y₂ - x₂ * y₁| ≤ 2 * K₁ * K₂ := by
  have hK₁ : 0 ≤ K₁ := (abs_nonneg _).trans h₁
  have hK₂ : 0 ≤ K₂ := (abs_nonneg _).trans h₂
  calc |x₁ * y₂ - x₂ * y₁| ≤ |x₁| * |y₂| + |x₂| * |y₁| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ K₁ * K₂ + K₂ * K₁ := by gcongr
    _ = 2 * K₁ * K₂ := by ring

/-- Off the anchor plane: `1 ≤ 4 H₁ H₂ |F(y)|`. -/
theorem independent {a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {y H H₁ H₂ : ℝ}
    (hdet : det3 a b c a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (ha₁ : |(a₁ : ℝ)| ≤ H₁) (hb₁ : |(b₁ : ℝ)| ≤ H₁)
    (ha₂ : |(a₂ : ℝ)| ≤ H₂) (hb₂ : |(b₂ : ℝ)| ≤ H₂)
    (small : 2 * H * (|(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| * H₂ +
      |(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| * H₁) ≤ 1 / 2) :
    1 ≤ 4 * H₁ * H₂ * |(a : ℝ) * y ^ 2 + b * y + c| := by
  have h1 : (1 : ℝ) ≤ |(det3 a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdet
  rw [det_identity] at h1
  set F := (a : ℝ) * y ^ 2 + b * y + c
  set G₁ := (a₁ : ℝ) * y ^ 2 + b₁ * y + c₁
  set G₂ := (a₂ : ℝ) * y ^ 2 + b₂ * y + c₂
  have m₀ := minor_le ha₁ hb₁ ha₂ hb₂
  have m₁ := minor_le ha hb ha₂ hb₂
  have m₂ := minor_le ha hb ha₁ hb₁
  have tri : |F * (a₁ * b₂ - a₂ * b₁) - G₁ * (a * b₂ - a₂ * b) + G₂ * (a * b₁ - a₁ * b)| ≤
      |F| * (2 * H₁ * H₂) + |G₁| * (2 * H * H₂) + |G₂| * (2 * H * H₁) := by
    calc _ ≤ |F * (a₁ * b₂ - a₂ * b₁) - G₁ * (a * b₂ - a₂ * b)| +
          |G₂ * (a * b₁ - a₁ * b)| := abs_add_le _ _
      _ ≤ |F * (a₁ * b₂ - a₂ * b₁)| + |G₁ * (a * b₂ - a₂ * b)| + |G₂ * (a * b₁ - a₁ * b)| := by
          gcongr; exact abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_mul]
          gcongr
  nlinarith [abs_nonneg F, abs_nonneg G₁, abs_nonneg G₂]

/-- On a unimodular basis, a zero determinant against the first two rows kills the third
coordinate. -/
theorem plane_of_det_zero {u v t a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (hunit : det3 a₃ b₃ c₃ a₁ b₁ c₁ a₂ b₂ c₂ = 1 ∨ det3 a₃ b₃ c₃ a₁ b₁ c₁ a₂ b₂ c₂ = -1)
    (h0 : det3 (u * a₁ + v * a₂ + t * a₃) (u * b₁ + v * b₂ + t * b₃) (u * c₁ + v * c₂ + t * c₃)
      a₁ b₁ c₁ a₂ b₂ c₂ = 0) : t = 0 := by
  have : det3 (u * a₁ + v * a₂ + t * a₃) (u * b₁ + v * b₂ + t * b₃) (u * c₁ + v * c₂ + t * c₃)
      a₁ b₁ c₁ a₂ b₂ c₂ = t * det3 a₃ b₃ c₃ a₁ b₁ c₁ a₂ b₂ c₂ := by unfold det3; ring
  rw [this] at h0
  rcases hunit with h | h <;> rw [h] at h0 <;> linarith

/-- Cramer in the plane: `v · (x₁ y₂ − x₂ y₁) = x₁ Y − X y₁` for `X = u x₁ + v x₂`,
`Y = u y₁ + v y₂`. -/
theorem cramer (u v x₁ y₁ x₂ y₂ : ℤ) :
    v * (x₁ * y₂ - x₂ * y₁) = x₁ * (u * y₁ + v * y₂) - (u * x₁ + v * x₂) * y₁ := by ring

/-- At a root, the value is at most `(2B + 1) H |y − α|`. -/
theorem value_le {a b c : ℤ} {y α B H : ℝ} (hα : (a : ℝ) * α ^ 2 + b * α + c = 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (hyB : |y| ≤ B) (hαB : |α| ≤ B) :
    |(a : ℝ) * y ^ 2 + b * y + c| ≤ (2 * B + 1) * H * |y - α| := by
  have hfac : (a : ℝ) * y ^ 2 + b * y + c = (y - α) * (a * (y + α) + b) := by
    linear_combination hα
  have hH : 0 ≤ H := (abs_nonneg _).trans ha
  have hlin : |(a : ℝ) * (y + α) + b| ≤ (2 * B + 1) * H := by
    have hyα : |y + α| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    calc |(a : ℝ) * (y + α) + b| ≤ |(a : ℝ)| * |y + α| + |(b : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ H * (2 * B) + H := by gcongr
      _ = (2 * B + 1) * H := by ring
  rw [hfac, abs_mul, mul_comm]
  gcongr

/-- Head: near a rational `y₀ = p/q`, a nonsquare-discriminant form has
`|F(y)| ≥ 1/q² − (2B + 1) H |y − y₀|`. -/
theorem near_rational {a b c p q : ℤ} {y y₀ B H : ℝ} (hq : 0 < q) (hy₀ : y₀ * q = p)
    (hd : ¬ IsSquare (b ^ 2 - 4 * a * c)) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hyB : |y| ≤ B) (hy₀B : |y₀| ≤ B) :
    1 / (q : ℝ) ^ 2 - (2 * B + 1) * H * |y - y₀| ≤ |(a : ℝ) * y ^ 2 + b * y + c| := by
  have hne := RationalCap.form_ne_zero (p := p) hq.ne' hd
  have h1 : (1 : ℝ) ≤ |((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have key : ((a * p ^ 2 + b * p * q + c * q ^ 2 : ℤ) : ℝ) =
      (q : ℝ) ^ 2 * ((a : ℝ) * y₀ ^ 2 + b * y₀ + c) := by
    push_cast; rw [← hy₀]; ring
  rw [key, abs_mul, abs_of_pos hq2] at h1
  have hF0 : 1 / (q : ℝ) ^ 2 ≤ |(a : ℝ) * y₀ ^ 2 + b * y₀ + c| := by
    rw [div_le_iff₀ hq2]; linarith
  have hdiff : (a : ℝ) * y ^ 2 + b * y + c - (a * y₀ ^ 2 + b * y₀ + c) =
      (y - y₀) * (a * (y + y₀) + b) := by ring
  have hH : 0 ≤ H := (abs_nonneg _).trans ha
  have hlin : |(a : ℝ) * (y + y₀) + b| ≤ (2 * B + 1) * H := by
    have hyy : |y + y₀| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    calc |(a : ℝ) * (y + y₀) + b| ≤ |(a : ℝ)| * |y + y₀| + |(b : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ H * (2 * B) + H := by gcongr
      _ = (2 * B + 1) * H := by ring
  have hd2 : |(a : ℝ) * y ^ 2 + b * y + c - (a * y₀ ^ 2 + b * y₀ + c)| ≤
      (2 * B + 1) * H * |y - y₀| := by
    rw [hdiff, abs_mul, mul_comm]; gcongr
  have := abs_sub_abs_le_abs_sub ((a : ℝ) * y₀ ^ 2 + b * y₀ + c) ((a : ℝ) * y ^ 2 + b * y + c)
  rw [abs_sub_comm] at this
  linarith

/-- Lipschitz step: `|F(y') − F(y)| ≤ (2B + 1) H |y' − y|` for `|y|, |y'| ≤ B`. -/
theorem lip {a b c : ℤ} {y y' B H : ℝ} (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hyB : |y| ≤ B) (hy'B : |y'| ≤ B) :
    |((a : ℝ) * y' ^ 2 + b * y' + c) - (a * y ^ 2 + b * y + c)| ≤ (2 * B + 1) * H * |y' - y| := by
  have hdiff : (a : ℝ) * y' ^ 2 + b * y' + c - (a * y ^ 2 + b * y + c) =
      (y' - y) * (a * (y' + y) + b) := by ring
  have hH : 0 ≤ H := (abs_nonneg _).trans ha
  have hlin : |(a : ℝ) * (y' + y) + b| ≤ (2 * B + 1) * H := by
    have hyy : |y' + y| ≤ 2 * B := (abs_add_le _ _).trans (by linarith)
    calc |(a : ℝ) * (y' + y) + b| ≤ |(a : ℝ)| * |y' + y| + |(b : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ H * (2 * B) + H := by gcongr
      _ = (2 * B + 1) * H := by ring
  rw [hdiff, abs_mul, mul_comm]; gcongr

/-- Cylinder version of `independent`: the anchor smallness at `y`, inflated by the Lipschitz
constant times `δ`, certifies every `y'` with `|y' − y| ≤ δ`. -/
theorem independent_near {a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {y y' δ B H H₁ H₂ : ℝ}
    (hdet : det3 a b c a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (ha₁ : |(a₁ : ℝ)| ≤ H₁) (hb₁ : |(b₁ : ℝ)| ≤ H₁)
    (ha₂ : |(a₂ : ℝ)| ≤ H₂) (hb₂ : |(b₂ : ℝ)| ≤ H₂) (hyB : |y| ≤ B) (hy'B : |y'| ≤ B)
    (hδ : |y' - y| ≤ δ) (hH : 0 ≤ H)
    (small : 2 * H * ((|(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| + (2 * B + 1) * H₁ * δ) * H₂ +
      (|(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| + (2 * B + 1) * H₂ * δ) * H₁) ≤ 1 / 2) :
    1 ≤ 4 * H₁ * H₂ * |(a : ℝ) * y' ^ 2 + b * y' + c| := by
  have hH₁ : 0 ≤ H₁ := (abs_nonneg _).trans ha₁
  have hH₂ : 0 ≤ H₂ := (abs_nonneg _).trans ha₂
  have hB : 0 ≤ 2 * B + 1 := by linarith [(abs_nonneg y).trans hyB]
  have e₁ : |(a₁ : ℝ) * y' ^ 2 + b₁ * y' + c₁| ≤
      |(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| + (2 * B + 1) * H₁ * δ := by
    have := lip (c := c₁) ha₁ hb₁ hyB hy'B
    have h2 : (2 * B + 1) * H₁ * |y' - y| ≤ (2 * B + 1) * H₁ * δ := by gcongr
    have := abs_sub_abs_le_abs_sub ((a₁ : ℝ) * y' ^ 2 + b₁ * y' + c₁) (a₁ * y ^ 2 + b₁ * y + c₁)
    linarith
  have e₂ : |(a₂ : ℝ) * y' ^ 2 + b₂ * y' + c₂| ≤
      |(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| + (2 * B + 1) * H₂ * δ := by
    have := lip (c := c₂) ha₂ hb₂ hyB hy'B
    have h2 : (2 * B + 1) * H₂ * |y' - y| ≤ (2 * B + 1) * H₂ * δ := by gcongr
    have := abs_sub_abs_le_abs_sub ((a₂ : ℝ) * y' ^ 2 + b₂ * y' + c₂) (a₂ * y ^ 2 + b₂ * y + c₂)
    linarith
  refine independent hdet ha hb ha₁ hb₁ ha₂ hb₂ (le_trans ?_ small)
  gcongr

/-- Balanced window: anchors of height `≤ M` with values `≤ ε` give exponent `≤ e`
for every form off their plane once `8 H M ε ≤ 1` and `4 (2B + 1) M² H ≤ H^e`.  With `M = 2^u`,
`ε = 2^(−2u)` the window `[(4(2B + 1)M²)^(1/(e−1)), 1/(8Mε)]` is nonempty iff `e > 3` (up to
constants): the Dirichlet-balanced lattice certifies every threshold above `3`. -/
theorem balanced_exponent {a b c a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {y α B H M ε e : ℝ}
    (hdet : det3 a b c a₁ b₁ c₁ a₂ b₂ c₂ ≠ 0)
    (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) (ha₁ : |(a₁ : ℝ)| ≤ M) (hb₁ : |(b₁ : ℝ)| ≤ M)
    (ha₂ : |(a₂ : ℝ)| ≤ M) (hb₂ : |(b₂ : ℝ)| ≤ M)
    (hG₁ : |(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| ≤ ε) (hG₂ : |(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| ≤ ε)
    (hα : (a : ℝ) * α ^ 2 + b * α + c = 0) (hyB : |y| ≤ B) (hαB : |α| ≤ B)
    (hH : 1 ≤ H) (hsize : 8 * H * M * ε ≤ 1) (hwin : 4 * (2 * B + 1) * M ^ 2 * H ≤ H ^ e) :
    1 / H ^ e ≤ |y - α| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans ha₁
  have hH0 : 0 ≤ H := by linarith
  have small : 2 * H * (|(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| * M +
      |(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| * M) ≤ 1 / 2 := by
    have : 2 * H * (|(a₁ : ℝ) * y ^ 2 + b₁ * y + c₁| * M +
        |(a₂ : ℝ) * y ^ 2 + b₂ * y + c₂| * M) ≤ 2 * H * (ε * M + ε * M) := by gcongr
    linarith
  have hind := independent hdet ha hb ha₁ hb₁ ha₂ hb₂ small
  have hval := value_le hα ha hb hyB hαB
  have hHe : 0 < H ^ e := Real.rpow_pos_of_pos (by linarith) e
  rw [div_le_iff₀ hHe]
  have hB : 0 ≤ 2 * B + 1 := by linarith [(abs_nonneg y).trans hyB]
  calc (1 : ℝ) ≤ 4 * M * M * |(a : ℝ) * y ^ 2 + b * y + c| := hind
    _ ≤ 4 * M * M * ((2 * B + 1) * H * |y - α|) := by gcongr
    _ = (4 * (2 * B + 1) * M ^ 2 * H) * |y - α| := by ring
    _ ≤ H ^ e * |y - α| := by gcongr
    _ = |y - α| * H ^ e := by ring

/-- Slopes decide uniformity: if at a fixed scaled weight the anchor heights
are `≤ 2^(m I + m₀)`, their values `≤ 2^(−g I + g₀)`, and the cell is `H = 2^(x I)`, the two
`balanced_exponent` conditions are `2^(s₁ I + c₁) ≤ 1` and `2^(s₂ I + c₂) ≥ 1` with
`s₁ = x + m − g`, `s₂ = (e − 1) x − 2 m`.  Negative `s₁` and positive `s₂` make both hold for all
large `I`, whatever the constants: the family slopes alone decide the uniform certificate. -/
theorem slopes_decide {s₁ s₂ c₁ c₂ : ℝ} (h₁ : s₁ < 0) (h₂ : 0 < s₂) :
    ∃ I₀ : ℝ, ∀ I ≥ I₀, (2 : ℝ) ^ (s₁ * I + c₁) ≤ 1 ∧ 1 ≤ (2 : ℝ) ^ (s₂ * I + c₂) := by
  refine ⟨max (c₁ / (-s₁)) (-c₂ / s₂), fun I hI => ⟨?_, ?_⟩⟩
  · apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : c₁ / (-s₁) ≤ I := (le_max_left _ _).trans hI
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  · apply Real.one_le_rpow (by norm_num)
    have : -c₂ / s₂ ≤ I := (le_max_right _ _).trans hI
    rw [div_le_iff₀ h₂] at this
    nlinarith

open Polynomial in
/-- Genealogy: a family value with contact `M` (here `X^M ∣ P` in `ℚ[w]`) is
`≤ C w^M` on `[0, 1]`, i.e. value slope `−M/4` per `I` at `w = 2^(−I/4)`. -/
theorem trailing_value (P R : ℚ[X]) (M : ℕ) (hP : P = X ^ M * R) :
    ∃ C, ∀ w ∈ Set.Icc (0 : ℝ) 1, |aeval w P| ≤ C * w ^ M := by
  obtain ⟨C, hC⟩ := ContactDistance.bounded R
  refine ⟨C, fun w hw => ?_⟩
  have hw0 : 0 ≤ w := hw.1
  rw [hP, map_mul, map_pow, aeval_X, abs_mul, abs_pow, abs_of_nonneg hw0, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC w hw) (pow_nonneg hw0 M)

end NormalNumbers.SqrtTwoRoutes.TwoAnchorDet
