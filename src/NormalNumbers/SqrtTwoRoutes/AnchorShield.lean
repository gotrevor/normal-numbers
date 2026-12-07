/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ResultantIsolation

/-!
# Anchor shield: the exponent-five family root keeps every other quadratic away from the walk

Read `ResultantIsolation.lean` (`isolation`) and `RationalCap.lean`.  Numerics:
`experiments/menu_upper/anchor_shield.py`.

The degree-one family `G = αZ² + βZ + γ` (exponent five in `X = 2^(I/4)`) has a root `b₀` very
close to the walk value `y`.  Any other irrational quadratic root `z` is then pushed off `b₀` by
the resultant, hence off `y`:

* **`shield`**: if `P(z) = 0` with `P = aZ² + bZ + c`, `a ≠ 0`, `|a|, |b| ≤ H`, `z` irrational,
  `|z|, |b₀| ≤ 1`, `G(b₀) = 0` and `G(z) ≠ 0`, then `1 ≤ K₁ H² K₂ |z − b₀|` with
  `K₁ = 4|α| + 2|β| + |γ|`, `K₂ = 2|α| + |β|`.
* **`shield_walk`**: so `|z − y| ≥ 1/(K₁ K₂ H²) − |y − b₀|`.
* **`shield_five`**: and the height exponent of `z` at `y` is at most `5` whenever
  `H⁻⁵ + |y − b₀| ≤ 1/(K₁ K₂ H²)`.
* `teeth`: the hypothesis `G(z) ≠ 0` is needed (`z = b₀` itself gives `0`).

**Weight.**  With `log₂ K₁K₂ ≈ 2 log₂ H_G` and `−log₂|y − b₀| = r`, the exponent-five condition
holds for `log₂ H` in about `[(2/3) log₂ K₁K₂, (r − log₂ K₁K₂)/2]`.  On the five-stage path,
`H_G ≈ 2^(I + 77)` and `r ≈ 5 log₂ H_G` asymptotically, so the band tends to `[(2/3) I, (3/2) I]`
(at `I = 208` on `(8,8,8)`: `[0.918 I, 1.249 I]`, since `r` is only `3.82 log₂ H_G` there).  This
is an integer-level statement for every form in the band, not only polynomial families.  Together
with `RationalCap` (`H ≥ √q`) it leaves the band `2^(3I/2) ≲ H < √q` OPEN.
-/

namespace NormalNumbers.SqrtTwoRoutes.AnchorShield
open ResultantIsolation

/-- The resultant pushes any other quadratic root `z` off the anchor root `b₀`. -/
theorem shield {al be ga a b c : ℤ} {z b₀ H : ℝ} (an : a ≠ 0) (irr : Irrational z)
    (hz : |z| ≤ 1) (hb₀ : |b₀| ≤ 1) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (root : (a : ℝ) * z ^ 2 + b * z + c = 0) (rootG : (al : ℝ) * b₀ ^ 2 + be * b₀ + ga = 0)
    (off : (al : ℝ) * z ^ 2 + be * z + ga ≠ 0) :
    1 ≤ (4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
      ((2 * |(al : ℝ)| + |(be : ℝ)|) * |z - b₀|) := by
  have hfac : (al : ℝ) * z ^ 2 + be * z + ga = (z - b₀) * (al * (z + b₀) + be) := by
    linear_combination rootG
  have hlin : |(al : ℝ) * (z + b₀) + be| ≤ 2 * |(al : ℝ)| + |(be : ℝ)| := by
    have hzb : |z + b₀| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    calc |(al : ℝ) * (z + b₀) + be| ≤ |(al : ℝ)| * |z + b₀| + |(be : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(al : ℝ)| * 2 + |(be : ℝ)| := by gcongr
      _ = 2 * |(al : ℝ)| + |(be : ℝ)| := by ring
  have hG : |(al : ℝ) * z ^ 2 + be * z + ga| ≤ (2 * |(al : ℝ)| + |(be : ℝ)|) * |z - b₀| := by
    rw [hfac, abs_mul, mul_comm]; gcongr
  by_contra hlt
  rw [not_le] at hlt
  have hK : 0 ≤ (4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 := by positivity
  apply off
  refine isolation an irr hz ha hb root ?_
  calc |(al : ℝ) * z ^ 2 + be * z + ga| * ((4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2)
      ≤ (2 * |(al : ℝ)| + |(be : ℝ)|) * |z - b₀| *
          ((4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2) := by gcongr
    _ = (4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
          ((2 * |(al : ℝ)| + |(be : ℝ)|) * |z - b₀|) := by ring
    _ < 1 := hlt

/-- So `|z − y| ≥ 1/(K₁ K₂ H²) − |y − b₀|`. -/
theorem shield_walk {al be ga a b c : ℤ} {z b₀ y H : ℝ} (an : a ≠ 0) (irr : Irrational z)
    (hz : |z| ≤ 1) (hb₀ : |b₀| ≤ 1) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (root : (a : ℝ) * z ^ 2 + b * z + c = 0) (rootG : (al : ℝ) * b₀ ^ 2 + be * b₀ + ga = 0)
    (off : (al : ℝ) * z ^ 2 + be * z + ga ≠ 0) :
    1 / ((4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
      (2 * |(al : ℝ)| + |(be : ℝ)|)) - |y - b₀| ≤ |z - y| := by
  have hs := shield an irr hz hb₀ ha hb root rootG off
  set K := (4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
    (2 * |(al : ℝ)| + |(be : ℝ)|) with hKdef
  have hKz : 1 ≤ K * |z - b₀| := by rw [hKdef]; linarith [hs, show
    (4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
      ((2 * |(al : ℝ)| + |(be : ℝ)|) * |z - b₀|) = K * |z - b₀| by rw [hKdef]; ring]
  have hK : 0 < K := by
    by_contra h0
    rw [not_lt] at h0
    have : K * |z - b₀| ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (abs_nonneg _)
    linarith
  have h1 : 1 / K ≤ |z - b₀| := by rw [div_le_iff₀ hK]; linarith
  have htri : |z - b₀| ≤ |z - y| + |y - b₀| := by
    calc |z - b₀| = |(z - y) + (y - b₀)| := by ring_nf
      _ ≤ |z - y| + |y - b₀| := abs_add_le _ _
  linarith

/-- The height exponent of `z` at `y` is at most `5` where `H⁻⁵ + |y − b₀| ≤ 1/(K₁ K₂ H²)`. -/
theorem shield_five {al be ga a b c : ℤ} {z b₀ y H : ℝ} (an : a ≠ 0) (irr : Irrational z)
    (hz : |z| ≤ 1) (hb₀ : |b₀| ≤ 1) (ha : |(a : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H)
    (root : (a : ℝ) * z ^ 2 + b * z + c = 0) (rootG : (al : ℝ) * b₀ ^ 2 + be * b₀ + ga = 0)
    (off : (al : ℝ) * z ^ 2 + be * z + ga ≠ 0)
    (band : 1 / H ^ 5 + |y - b₀| ≤ 1 / ((4 * |(al : ℝ)| + 2 * |(be : ℝ)| + |(ga : ℝ)|) * H ^ 2 *
      (2 * |(al : ℝ)| + |(be : ℝ)|))) :
    1 / H ^ 5 ≤ |z - y| := by
  have := shield_walk (y := y) an irr hz hb₀ ha hb root rootG off
  linarith

/-- The hypothesis `G(z) ≠ 0` is needed: at `z = b₀` the shield product is `0`. -/
theorem teeth (al be ga : ℝ) (H b₀ : ℝ) :
    ¬ 1 ≤ (4 * |al| + 2 * |be| + |ga|) * H ^ 2 * ((2 * |al| + |be|) * |b₀ - b₀|) := by
  simp

end NormalNumbers.SqrtTwoRoutes.AnchorShield
