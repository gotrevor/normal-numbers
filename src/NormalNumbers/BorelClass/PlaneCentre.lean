/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CubicCell

/-!
# Plane centres: the shared-cell count reduces to collinear crowding

Lane E, laps 24–25; see `CubicCell.lean` (the node
`SharedCellCount`: for `H ≤ 2^h`, the roots of height `≤ H` that share their free cell of depth
`3h + 6` number at most `C fib (3h + 8)`; it gives the ruler's mark `3 log₂ φ ≈ 2.083`).

A root `x` that shares its cell with a root `y` lies in the plane of `ℤ³` spanned by the two
polynomials.  Its primitive normal `(p₁, p₂, q)` is the **centre** of `x`:

* `resultant_bound_sharp`, `q_large`: the resultant `D` of the pair has
  `1 ≤ |D| ≤ 9 H⁴ δ² + 9 H² δ |n₃|`, so the leading coefficient of the normal exceeds `7H`.
* `centre_close`: `x` is within `3 H² δ / |n₃|` of `p₂ / q`.
* `plane_centre_value`: every polynomial `(a, b, c)` of the plane takes the value `a D / n₃²` at
  `p₂ / q`; so `(p₁/q, p₂/q)` is a rational point within `|D'| / q²` of the parabola `u = v²`.
* `shared_has_centre`: the three facts as one statement (`IsCentre`).
* `centres_collinear` (the decisive lemma): three such points with `q ∈ [Q, 2Q]`,
  `|D'| ≤ 2Δ` and `p₂/q` within `w` of each other, `8 Q³ w³ + 48 Q Δ w < 1`, are collinear.
  `centres_cross_small`: two of them have a cross product of size `≤ 8 Q² w + 16 Δ`; the cross
  product is a polynomial of both planes.
* `planePolys_ncard_le`: a plane with primitive normal `(p₁, p₂, q)` holds at most
  `2 + 12 H² / q` primitive polynomials with `|a|, |b| ≤ H`.
* `boxKey`: block `j = ⌊log₂ q⌋` and sub-box `⌊2^(2j + 4 − h) p₂/q⌋` of a centre at height `2^h`.
  `crowdedRoots h`: the shared roots with a centre whose sub-box holds two further distinct
  centres of shared roots.  `boxKey_collinear`: those three centres are collinear;
  `crowded_common_poly`: the three planes share a nonzero polynomial of height `≤ 5 · 2^h`.
* **`uncrowded_ncard_le`** (the main term): the shared roots that are not crowded number at most
  `1600 fib (3h + 8)`.  Block `j` has at most `5 fib (2j + 6 − h)` sub-boxes near the free set
  (`centre_box`), a sub-box at most two centres, a centre at most `4 + 24 · 4^h / 2^j` roots
  (`centreRoots_ncard_le`), and `∑ 2^i fib (m − 2i) ≤ 10 fib m` (`fib_geom_sum`).
* Node **`CollinearCrowding`** (open): `#crowdedRoots h ≤ C fib (3h + 8)`.
  `sharedCellCount_of_collinearCrowding`, `collinearCrowding_of_sharedCellCount`: the node is
  equivalent to `CubicCell.SharedCellCount`.

**What changed against the lap-24 plan.**  No blocks in `|D'|`: the sub-box width is the one of
the largest `|D'|` of the block, `2^h / (16 · 4^j)`; the sum over the blocks is the same
geometric sum, and all the centres of a sub-box then lie on a line whose polynomial has height
`O(2^h)`.  The crowding is defined on centres of shared roots, not on all lattice points near
the parabola.

**Weight.**  Calibration only (no carry; cannot pass the sibling exponent `3/2`).  The reduction
replaces "fine-scale roots of quadratic congruences" (`CubicCell` module docstring, superseded)
by a structured exceptional set: pencils of at least three planes through one polynomial.
-/

namespace NormalNumbers.BorelClass.PlaneCentre

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.CubicCell

/-! ## (1) The resultant with its leading coefficient; the centre of a shared pair -/

/-- **The sharp resultant bound.**  As `CubicCell.jacobian_disc_bound`, keeping the factor
`|n₃| = |a₁ b₂ − a₂ b₁|`: `|n₂² − n₁ n₃| ≤ 9 H⁴ δ² + 9 H² δ |n₃|`. -/
theorem resultant_bound_sharp {H : ℕ} {δ : ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : |a₁| ≤ (H : ℤ)) (hb₁ : |b₁| ≤ (H : ℤ)) (ha₂ : |a₂| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ))
    {x₁ x₂ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1)
    (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a₂ : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0)
    (hd : |x₂ - x₁| ≤ δ) :
    |((((c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) : ℤ)) : ℝ)| ≤
      9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * |(((a₁ * b₂ - a₂ * b₁ : ℤ)) : ℝ)| := by
  have hu := value_bound ha₂ hb₂ h₁0 h₁1 h₂0 h₂1 hr₂ hd
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂ := ⟨_, rfl⟩
  rw [← hu'] at hu
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have A₁ : |(a₁ : ℝ)| ≤ H := by exact_mod_cast ha₁
  have hid : ((((c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) : ℤ)) : ℝ) =
      (a₁ : ℝ) ^ 2 * u ^ 2 - ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u := by
    rw [hu']
    push_cast
    linear_combination
      ((a₂ : ℝ) ^ 2 * ((a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁) -
        2 * a₁ * a₂ * ((a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂) +
        ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₂ : ℝ) * (2 * x₁) + b₂)) * hr₁
  have hn3 : (((a₁ * b₂ - a₂ * b₁ : ℤ)) : ℝ) = (a₁ : ℝ) * b₂ - a₂ * b₁ := by push_cast; ring
  rw [hid, hn3]
  have hd1 : |(a₁ : ℝ) * (2 * x₁) + b₁| ≤ 3 * H := lin_bound ha₁ hb₁ (by linarith) (by linarith)
  have hδ0 : 0 ≤ δ * (3 * (H : ℝ)) := (abs_nonneg _).trans hu
  calc |(a₁ : ℝ) ^ 2 * u ^ 2 - ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u|
      ≤ |(a₁ : ℝ) ^ 2 * u ^ 2| + |((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u| :=
        abs_sub _ _
    _ = |(a₁ : ℝ)| ^ 2 * |u| ^ 2 +
        |(a₁ : ℝ) * b₂ - a₂ * b₁| * |(a₁ : ℝ) * (2 * x₁) + b₁| * |u| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ (H : ℝ) ^ 2 * (δ * (3 * H)) ^ 2 +
        |(a₁ : ℝ) * b₂ - a₂ * b₁| * (3 * H) * (δ * (3 * H)) := by
        gcongr
    _ = 9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * |(a₁ : ℝ) * b₂ - a₂ * b₁| := by ring

/-- **The centre is close to the root.**  With `n = f₁ × f₂` and `f₁(x₁) = 0`,
`n₃ x₁ − n₂ = a₁ f₂(x₁)`, so `|n₃ x₁ − n₂| ≤ 3 H² δ`: the root lies within `3 H² δ / |n₃|` of the
centre `n₂ / n₃` (the vertex of the Jacobian `n₃ X² − 2 n₂ X + n₁`). -/
theorem centre_close {H : ℕ} {δ : ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : |a₁| ≤ (H : ℤ)) (ha₂ : |a₂| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ))
    {x₁ x₂ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1)
    (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a₂ : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0)
    (hd : |x₂ - x₁| ≤ δ) :
    |(((a₁ * b₂ - a₂ * b₁ : ℤ)) : ℝ) * x₁ - (((c₁ * a₂ - c₂ * a₁ : ℤ)) : ℝ)| ≤
      3 * (H : ℝ) ^ 2 * δ := by
  have hu := value_bound ha₂ hb₂ h₁0 h₁1 h₂0 h₂1 hr₂ hd
  have A₁ : |(a₁ : ℝ)| ≤ H := by exact_mod_cast ha₁
  have hδ0 : 0 ≤ δ * (3 * (H : ℝ)) := (abs_nonneg _).trans hu
  have e : (((a₁ * b₂ - a₂ * b₁ : ℤ)) : ℝ) * x₁ - (((c₁ * a₂ - c₂ * a₁ : ℤ)) : ℝ) =
      (a₁ : ℝ) * ((a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂) := by
    push_cast
    linear_combination (-(a₂ : ℝ)) * hr₁
  rw [e, abs_mul]
  calc |(a₁ : ℝ)| * |(a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂| ≤ H * (δ * (3 * H)) := by gcongr
    _ = 3 * (H : ℝ) ^ 2 * δ := by ring

/-- **The leading coefficient of a small nonzero resultant is large.**  If
`1 ≤ |D| ≤ 9 H⁴ δ² + 9 H² δ q` with `64 H³ δ ≤ 1`, then `q > 7H`. -/
theorem q_large {H : ℕ} (hH : 1 ≤ H) {δ D q : ℝ} (hδ0 : 0 ≤ δ) (hδ : 64 * (H : ℝ) ^ 3 * δ ≤ 1)
    (hD : 1 ≤ |D|) (hb : |D| ≤ 9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * q) :
    7 * (H : ℝ) < q := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) ≤ H := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (H : ℝ) ^ 3 * δ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 64 := by rw [ht]; linarith
  have h46 : (H : ℝ) ^ 4 ≤ (H : ℝ) ^ 6 := pow_le_pow_right₀ hH1 (by norm_num)
  have hA : (H : ℝ) ^ 4 * δ ^ 2 ≤ t ^ 2 := by
    calc (H : ℝ) ^ 4 * δ ^ 2 ≤ (H : ℝ) ^ 6 * δ ^ 2 := by gcongr
      _ = t ^ 2 := by rw [ht]; ring
  have ht2 : t ^ 2 ≤ (1 / 64) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
  by_contra hq
  rw [not_lt] at hq
  have hB : 9 * (H : ℝ) ^ 2 * δ * q ≤ 63 * t := by
    calc 9 * (H : ℝ) ^ 2 * δ * q ≤ 9 * (H : ℝ) ^ 2 * δ * (7 * H) := by gcongr
      _ = 63 * t := by rw [ht]; ring
  norm_num at ht2
  linarith

/-! ## (2) Every polynomial of the plane has a small value at the centre -/

/-- **The value at the centre.**  If `(a, b, c)` is orthogonal to `n` and `n₃ ≠ 0`, then at the
centre `ξ = n₂ / n₃` the polynomial takes the value `a (n₂² − n₁ n₃) / n₃²`. -/
theorem plane_centre_value {a b c n₁ n₂ n₃ : ℤ} (hn₃ : n₃ ≠ 0)
    (h : a * n₁ + b * n₂ + c * n₃ = 0) :
    (a : ℝ) * ((n₂ : ℝ) / n₃) ^ 2 + b * ((n₂ : ℝ) / n₃) + c =
      a * ((n₂ : ℝ) ^ 2 - n₁ * n₃) / (n₃ : ℝ) ^ 2 := by
  have h3 : (n₃ : ℝ) ≠ 0 := by exact_mod_cast hn₃
  have hR : (a : ℝ) * n₁ + b * n₂ + c * n₃ = 0 := by exact_mod_cast h
  field_simp
  linear_combination (n₃ : ℝ) * hR

/-! ## (3) Centres in one sub-box are collinear -/

/-- **Collinearity (the decisive lemma).**  Three integer points `(Nᵢ, Mᵢ, qᵢ)` with
`Q ≤ qᵢ ≤ 2Q`, `|qᵢ Nᵢ − Mᵢ²| ≤ 2Δ` (so the centre `(Nᵢ/qᵢ, Mᵢ/qᵢ)` is within `2Δ/Q²` of the
parabola `u = v²`) and `Mᵢ/qᵢ` pairwise within `w`, where `8 Q³ w³ + 48 Q Δ w < 1`, have
determinant `0`. -/
@[blueprint (title := "Three plane centres near the parabola in one sub-box are collinear")]
theorem centres_collinear {Q Δ w : ℝ} (hQ : 0 < Q) (hΔ : 0 ≤ Δ) (hw : 0 ≤ w)
    (hsmall : 8 * Q ^ 3 * w ^ 3 + 48 * Q * Δ * w < 1)
    {N₁ M₁ q₁ N₂ M₂ q₂ N₃ M₃ q₃ : ℤ}
    (hq₁ : Q ≤ q₁) (hq₁' : (q₁ : ℝ) ≤ 2 * Q) (hq₂ : Q ≤ q₂) (hq₂' : (q₂ : ℝ) ≤ 2 * Q)
    (hq₃ : Q ≤ q₃) (hq₃' : (q₃ : ℝ) ≤ 2 * Q)
    (hD₁ : |(q₁ : ℝ) * N₁ - (M₁ : ℝ) ^ 2| ≤ 2 * Δ) (hD₂ : |(q₂ : ℝ) * N₂ - (M₂ : ℝ) ^ 2| ≤ 2 * Δ)
    (hD₃ : |(q₃ : ℝ) * N₃ - (M₃ : ℝ) ^ 2| ≤ 2 * Δ)
    (h₁₂ : |(M₁ : ℝ) / q₁ - M₂ / q₂| ≤ w) (h₁₃ : |(M₁ : ℝ) / q₁ - M₃ / q₃| ≤ w)
    (h₂₃ : |(M₂ : ℝ) / q₂ - M₃ / q₃| ≤ w) :
    Matrix.det !![N₁, M₁, q₁; N₂, M₂, q₂; N₃, M₃, q₃] = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = N₁ * (M₂ * q₃ - M₃ * q₂) - M₁ * (N₂ * q₃ - N₃ * q₂) +
      q₁ * (N₂ * M₃ - N₃ * M₂) := ⟨_, rfl⟩
  have hdet : Matrix.det !![N₁, M₁, q₁; N₂, M₂, q₂; N₃, M₃, q₃] = D := by
    rw [Matrix.det_fin_three, hD]
    simp
    ring
  rw [hdet]
  have p₁ : (0 : ℝ) < q₁ := lt_of_lt_of_le hQ hq₁
  have p₂ : (0 : ℝ) < q₂ := lt_of_lt_of_le hQ hq₂
  have p₃ : (0 : ℝ) < q₃ := lt_of_lt_of_le hQ hq₃
  obtain ⟨v₁, hv₁⟩ : ∃ v : ℝ, v = (M₁ : ℝ) / q₁ := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v : ℝ, v = (M₂ : ℝ) / q₂ := ⟨_, rfl⟩
  obtain ⟨v₃, hv₃⟩ : ∃ v : ℝ, v = (M₃ : ℝ) / q₃ := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = ((q₁ : ℝ) * N₁ - (M₁ : ℝ) ^ 2) / (q₁ : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = ((q₂ : ℝ) * N₂ - (M₂ : ℝ) ^ 2) / (q₂ : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e₃, he₃⟩ : ∃ e : ℝ, e = ((q₃ : ℝ) * N₃ - (M₃ : ℝ) ^ 2) / (q₃ : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hv₁, ← hv₂] at h₁₂
  rw [← hv₁, ← hv₃] at h₁₃
  rw [← hv₂, ← hv₃] at h₂₃
  have hM₁ : (M₁ : ℝ) = q₁ * v₁ := by rw [hv₁]; field_simp
  have hM₂ : (M₂ : ℝ) = q₂ * v₂ := by rw [hv₂]; field_simp
  have hM₃ : (M₃ : ℝ) = q₃ * v₃ := by rw [hv₃]; field_simp
  have hN₁ : (N₁ : ℝ) = q₁ * (v₁ ^ 2 + e₁) := by rw [hv₁, he₁]; field_simp; ring
  have hN₂ : (N₂ : ℝ) = q₂ * (v₂ ^ 2 + e₂) := by rw [hv₂, he₂]; field_simp; ring
  have hN₃ : (N₃ : ℝ) = q₃ * (v₃ ^ 2 + e₃) := by rw [hv₃, he₃]; field_simp; ring
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hebound : ∀ (q : ℝ) (X : ℝ), Q ≤ q → |X| ≤ 2 * Δ → |X / q ^ 2| ≤ 2 * Δ / Q ^ 2 := by
    intro q X hq hX
    have hq0 : 0 < q := lt_of_lt_of_le hQ hq
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < q ^ 2)]
    have : Q ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hQ.le hq 2
    exact div_le_div₀ (by linarith [abs_nonneg X]) hX hQ2 this
  have E₁ : |e₁| ≤ 2 * Δ / Q ^ 2 := by rw [he₁]; exact hebound _ _ hq₁ hD₁
  have E₂ : |e₂| ≤ 2 * Δ / Q ^ 2 := by rw [he₂]; exact hebound _ _ hq₂ hD₂
  have E₃ : |e₃| ≤ 2 * Δ / Q ^ 2 := by rw [he₃]; exact hebound _ _ hq₃ hD₃
  have hε : 0 ≤ 2 * Δ / Q ^ 2 := by positivity
  have hDR : (D : ℝ) = q₁ * q₂ * q₃ * ((v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃) + e₁ * (v₂ - v₃) -
      e₂ * (v₁ - v₃) + e₃ * (v₁ - v₂)) := by
    rw [hD]
    push_cast
    rw [hN₁, hN₂, hN₃, hM₁, hM₂, hM₃]
    ring
  have hB : |(v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃) + e₁ * (v₂ - v₃) - e₂ * (v₁ - v₃) +
      e₃ * (v₁ - v₂)| ≤ w * w * w + 3 * (2 * Δ / Q ^ 2 * w) := by
    have t1 : |(v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃)| ≤ w * w * w := by
      rw [abs_mul, abs_mul]; gcongr
    have t2 : |e₁ * (v₂ - v₃)| ≤ 2 * Δ / Q ^ 2 * w := by rw [abs_mul]; gcongr
    have t3 : |e₂ * (v₁ - v₃)| ≤ 2 * Δ / Q ^ 2 * w := by rw [abs_mul]; gcongr
    have t4 : |e₃ * (v₁ - v₂)| ≤ 2 * Δ / Q ^ 2 * w := by rw [abs_mul]; gcongr
    have s1 := abs_add_le ((v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃) + e₁ * (v₂ - v₃) - e₂ * (v₁ - v₃))
      (e₃ * (v₁ - v₂))
    have s2 := abs_sub ((v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃) + e₁ * (v₂ - v₃)) (e₂ * (v₁ - v₃))
    have s3 := abs_add_le ((v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃)) (e₁ * (v₂ - v₃))
    linarith
  have hprod : (q₁ : ℝ) * q₂ * q₃ ≤ 2 * Q * (2 * Q) * (2 * Q) := by gcongr
  have hprod0 : (0 : ℝ) ≤ (q₁ : ℝ) * q₂ * q₃ := by positivity
  have hbound : |(D : ℝ)| < 1 := by
    rw [hDR, abs_mul, abs_of_nonneg hprod0]
    calc (q₁ : ℝ) * q₂ * q₃ * |(v₂ - v₃) * (v₁ - v₂) * (v₁ - v₃) + e₁ * (v₂ - v₃) -
          e₂ * (v₁ - v₃) + e₃ * (v₁ - v₂)|
        ≤ 2 * Q * (2 * Q) * (2 * Q) * (w * w * w + 3 * (2 * Δ / Q ^ 2 * w)) := by
          gcongr
      _ = 8 * Q ^ 3 * w ^ 3 + 48 * Q * Δ * w := by field_simp; ring
      _ < 1 := hsmall
  have : |D| < 1 := by exact_mod_cast hbound
  exact Int.abs_lt_one_iff.mp this

/-- **Two centres in one sub-box share a short vector.**  For two integer points
`(Nᵢ, Mᵢ, qᵢ)` with `Q ≤ qᵢ ≤ 2Q`, `|qᵢ Nᵢ − Mᵢ²| ≤ 2Δ`, `0 ≤ Mᵢ/qᵢ ≤ 1` and
`|M₁/q₁ − M₂/q₂| ≤ w`, every entry of the cross product is at most `8 Q² w + 16 Δ` in absolute
value.  The cross product is orthogonal to both points, so it is a polynomial of both planes:
the line through the two centres. -/
theorem centres_cross_small {Q Δ w : ℝ} (hQ : 0 < Q) (hΔ : 0 ≤ Δ) (hw : 0 ≤ w)
    {N₁ M₁ q₁ N₂ M₂ q₂ : ℤ}
    (hq₁ : Q ≤ q₁) (hq₁' : (q₁ : ℝ) ≤ 2 * Q) (hq₂ : Q ≤ q₂) (hq₂' : (q₂ : ℝ) ≤ 2 * Q)
    (hD₁ : |(q₁ : ℝ) * N₁ - (M₁ : ℝ) ^ 2| ≤ 2 * Δ) (hD₂ : |(q₂ : ℝ) * N₂ - (M₂ : ℝ) ^ 2| ≤ 2 * Δ)
    (hv₁0 : 0 ≤ (M₁ : ℝ) / q₁) (hv₁1 : (M₁ : ℝ) / q₁ ≤ 1)
    (hv₂0 : 0 ≤ (M₂ : ℝ) / q₂) (hv₂1 : (M₂ : ℝ) / q₂ ≤ 1)
    (h₁₂ : |(M₁ : ℝ) / q₁ - M₂ / q₂| ≤ w) :
    |((M₁ * q₂ - q₁ * M₂ : ℤ) : ℝ)| ≤ 8 * Q ^ 2 * w + 16 * Δ ∧
    |((q₁ * N₂ - N₁ * q₂ : ℤ) : ℝ)| ≤ 8 * Q ^ 2 * w + 16 * Δ ∧
    |((N₁ * M₂ - M₁ * N₂ : ℤ) : ℝ)| ≤ 8 * Q ^ 2 * w + 16 * Δ := by
  have p₁ : (0 : ℝ) < q₁ := lt_of_lt_of_le hQ hq₁
  have p₂ : (0 : ℝ) < q₂ := lt_of_lt_of_le hQ hq₂
  obtain ⟨v₁, hv₁⟩ : ∃ v : ℝ, v = (M₁ : ℝ) / q₁ := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ v : ℝ, v = (M₂ : ℝ) / q₂ := ⟨_, rfl⟩
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = ((q₁ : ℝ) * N₁ - (M₁ : ℝ) ^ 2) / (q₁ : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = ((q₂ : ℝ) * N₂ - (M₂ : ℝ) ^ 2) / (q₂ : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hv₁] at hv₁0 hv₁1 h₁₂
  rw [← hv₂] at hv₂0 hv₂1 h₁₂
  have hM₁ : (M₁ : ℝ) = q₁ * v₁ := by rw [hv₁]; field_simp
  have hM₂ : (M₂ : ℝ) = q₂ * v₂ := by rw [hv₂]; field_simp
  have hN₁ : (N₁ : ℝ) = q₁ * (v₁ ^ 2 + e₁) := by rw [hv₁, he₁]; field_simp; ring
  have hN₂ : (N₂ : ℝ) = q₂ * (v₂ ^ 2 + e₂) := by rw [hv₂, he₂]; field_simp; ring
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hebound : ∀ (q : ℝ) (X : ℝ), Q ≤ q → |X| ≤ 2 * Δ → |X / q ^ 2| ≤ 2 * Δ / Q ^ 2 := by
    intro q X hq hX
    have hq0 : 0 < q := lt_of_lt_of_le hQ hq
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < q ^ 2)]
    have : Q ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ hQ.le hq 2
    exact div_le_div₀ (by linarith [abs_nonneg X]) hX hQ2 this
  have E₁ : |e₁| ≤ 2 * Δ / Q ^ 2 := by rw [he₁]; exact hebound _ _ hq₁ hD₁
  have E₂ : |e₂| ≤ 2 * Δ / Q ^ 2 := by rw [he₂]; exact hebound _ _ hq₂ hD₂
  have hε : 0 ≤ 2 * Δ / Q ^ 2 := by positivity
  have hprod : (q₁ : ℝ) * q₂ ≤ 2 * Q * (2 * Q) := by gcongr
  have hprod0 : (0 : ℝ) ≤ (q₁ : ℝ) * q₂ := by positivity
  have key : ∀ B : ℝ, |B| ≤ 2 * w + 2 * (2 * Δ / Q ^ 2) →
      |(q₁ : ℝ) * q₂ * B| ≤ 8 * Q ^ 2 * w + 16 * Δ := by
    intro B hB
    rw [abs_mul, abs_of_nonneg hprod0]
    calc (q₁ : ℝ) * q₂ * |B| ≤ 2 * Q * (2 * Q) * (2 * w + 2 * (2 * Δ / Q ^ 2)) := by gcongr
      _ = 8 * Q ^ 2 * w + 16 * Δ := by field_simp; ring
  have a₁ : |v₁| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have a₂ : |v₂| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h₂₁ : |v₂ - v₁| ≤ w := by rw [abs_sub_comm]; exact h₁₂
  refine ⟨?_, ?_, ?_⟩
  · have e : ((M₁ * q₂ - q₁ * M₂ : ℤ) : ℝ) = (q₁ : ℝ) * q₂ * (v₁ - v₂) := by
      push_cast; rw [hM₁, hM₂]; ring
    rw [e]
    exact key _ (by linarith)
  · have e : ((q₁ * N₂ - N₁ * q₂ : ℤ) : ℝ) =
        (q₁ : ℝ) * q₂ * ((v₂ - v₁) * (v₂ + v₁) + e₂ - e₁) := by
      push_cast; rw [hN₁, hN₂]; ring
    rw [e]
    refine key _ ?_
    have t1 : |(v₂ - v₁) * (v₂ + v₁)| ≤ w * 2 := by
      rw [abs_mul]
      have : |v₂ + v₁| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      gcongr
    have s1 := abs_sub ((v₂ - v₁) * (v₂ + v₁) + e₂) e₁
    have s2 := abs_add_le ((v₂ - v₁) * (v₂ + v₁)) e₂
    linarith
  · have e : ((N₁ * M₂ - M₁ * N₂ : ℤ) : ℝ) =
        (q₁ : ℝ) * q₂ * (v₁ * v₂ * (v₁ - v₂) + e₁ * v₂ - e₂ * v₁) := by
      push_cast; rw [hN₁, hN₂, hM₁, hM₂]; ring
    rw [e]
    refine key _ ?_
    have t1 : |v₁ * v₂ * (v₁ - v₂)| ≤ 1 * 1 * w := by
      rw [abs_mul, abs_mul]; gcongr
    have t2 : |e₁ * v₂| ≤ 2 * Δ / Q ^ 2 * 1 := by rw [abs_mul]; gcongr
    have t3 : |e₂ * v₁| ≤ 2 * Δ / Q ^ 2 * 1 := by rw [abs_mul]; gcongr
    have s1 := abs_sub (v₁ * v₂ * (v₁ - v₂) + e₁ * v₂) (e₂ * v₁)
    have s2 := abs_add_le (v₁ * v₂ * (v₁ - v₂)) (e₁ * v₂)
    linarith

/-! ## (4) The primitive polynomials of one plane -/

/-- Integer polynomials `(a, b, c)` with `|a|, |b| ≤ H`, orthogonal to `(p₁, p₂, q)`, primitive. -/
def planePolys (H : ℕ) (p₁ p₂ : ℤ) (q : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | |t.1| ≤ (H : ℤ) ∧ |t.2.1| ≤ (H : ℤ) ∧ t.1 * p₁ + t.2.1 * p₂ + t.2.2 * (q : ℤ) = 0 ∧
    Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1}

private lemma mem_planePolys' {H : ℕ} {p₁ p₂ : ℤ} {q : ℕ} {a b c : ℤ} :
    (a, b, c) ∈ planePolys H p₁ p₂ q ↔
      |a| ≤ (H : ℤ) ∧ |b| ≤ (H : ℤ) ∧ a * p₁ + b * p₂ + c * (q : ℤ) = 0 ∧
        Int.gcd a (Int.gcd b c) = 1 :=
  Iff.rfl

theorem planePolys_finite (H : ℕ) (p₁ p₂ : ℤ) {q : ℕ} (hq : 0 < q) :
    (planePolys H p₁ p₂ q).Finite := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  refine Set.Finite.of_injOn (f := fun t : ℤ × ℤ × ℤ => (t.1, t.2.1))
    (t := ((Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
    ?_ ?_ (Finset.finite_toSet _)
  · rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, hb, -, -⟩ := mem_planePolys'.mp ht
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp ha, abs_le.mp hb⟩
  · rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht' hEq
    obtain ⟨-, -, h, -⟩ := mem_planePolys'.mp ht
    obtain ⟨-, -, h', -⟩ := mem_planePolys'.mp ht'
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    have hc : c = c' := by
      have h0 : (c - c') * (q : ℤ) = 0 := by linear_combination h - h'
      rcases mul_eq_zero.mp h0 with h1 | h1
      · linarith
      · exact absurd h1 hq'
    rw [hc]

/-- Bezout for three integers. -/
private lemma bezout3 {x y z : ℤ} (h : Int.gcd x (Int.gcd y z) = 1) :
    ∃ α β γ : ℤ, α * x + β * y + γ * z = 1 := by
  have h1 := Int.gcd_eq_gcd_ab x (Int.gcd y z : ℤ)
  have h2 := Int.gcd_eq_gcd_ab y z
  rw [h] at h1
  refine ⟨Int.gcdA x (Int.gcd y z : ℤ), Int.gcdB x (Int.gcd y z : ℤ) * Int.gcdA y z,
    Int.gcdB x (Int.gcd y z : ℤ) * Int.gcdB y z, ?_⟩
  push_cast at h1
  linear_combination -h1 - (Int.gcdB x (Int.gcd y z : ℤ)) * h2

/-- The cross term `a₀ b − b₀ a` of two vectors of the plane is a multiple of `q`. -/
private lemma q_dvd_d {a0 b0 c0 a b c p1 p2 q : ℤ}
    (hw : a0 * p1 + b0 * p2 + c0 * q = 0) (hu : a * p1 + b * p2 + c * q = 0)
    (hp : Int.gcd p1 (Int.gcd p2 q) = 1) : q ∣ a0 * b - b0 * a := by
  obtain ⟨α, β, γ, hb⟩ := bezout3 hp
  refine ⟨α * (c * b0 - c0 * b) + β * (c0 * a - c * a0) + γ * (a0 * b - b0 * a), ?_⟩
  linear_combination (-(a0 * b - b0 * a)) * hb - α * (b0 * hu - b * hw) - β * (a * hw - a0 * hu)

/-- A vector of the plane with vanishing cross term against a primitive `w` is a multiple of `w`. -/
private lemma parallel {a0 b0 c0 a b c p1 p2 q : ℤ} (hq : q ≠ 0)
    (hw : a0 * p1 + b0 * p2 + c0 * q = 0) (hu : a * p1 + b * p2 + c * q = 0)
    (hd : a0 * b - b0 * a = 0) (hprim : Int.gcd a0 (Int.gcd b0 c0) = 1) :
    ∃ k : ℤ, a = k * a0 ∧ b = k * b0 ∧ c = k * c0 := by
  have e1 : (c * b0 - c0 * b) * q = 0 := by linear_combination b0 * hu - b * hw + p1 * hd
  have e2 : (c0 * a - c * a0) * q = 0 := by linear_combination a * hw - a0 * hu + p2 * hd
  have f1 : c * b0 - c0 * b = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact h
    · exact absurd h hq
  have f2 : c0 * a - c * a0 = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hq
  obtain ⟨α, β, γ, hb⟩ := bezout3 hprim
  refine ⟨α * a + β * b + γ * c, ?_, ?_, ?_⟩
  · linear_combination (-a) * hb - β * hd + γ * f2
  · linear_combination (-b) * hb + α * hd - γ * f1
  · linear_combination (-c) * hb - α * f2 + β * f1

/-- Two coordinates differing by `k w`, `|w| = m`, in the same block of length `m`: `k = 0`. -/
private lemma idx_inj {m H x x' k w : ℤ} (hm : 0 < m) (hw : |w| = m) (hx : x - x' = k * w)
    (hidx : (x + H) / m = (x' + H) / m) : k = 0 := by
  by_contra hk
  have h1 : 1 ≤ |k| := Int.one_le_abs hk
  have h2 : |x - x'| < m := by
    have e1 := Int.emod_add_mul_ediv (x + H) m
    have e2 := Int.emod_add_mul_ediv (x' + H) m
    have r1 := Int.emod_nonneg (x + H) hm.ne'
    have r2 := Int.emod_lt_of_pos (x + H) hm
    have r1' := Int.emod_nonneg (x' + H) hm.ne'
    have r2' := Int.emod_lt_of_pos (x' + H) hm
    rw [hidx] at e1
    rw [abs_lt]
    constructor <;> linarith
  rw [hx, abs_mul, hw] at h2
  have h3 : 1 * m ≤ |k| * m := mul_le_mul_of_nonneg_right h1 hm.le
  linarith

/-- A plane of `ℤ³` with primitive normal `(p₁, p₂, q)`, `q > 0`, holds at most `2 + 12 H² / q`
primitive vectors with `|a|, |b| ≤ H`. -/
@[blueprint (title := "A plane with primitive normal (p1, p2, q) holds at most 2 + 12 H^2 / q primitive polynomials of height H")]
theorem planePolys_ncard_le (H : ℕ) (p₁ p₂ : ℤ) {q : ℕ} (hq : 0 < q)
    (hp : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) :
    (planePolys H p₁ p₂ q).ncard * q ≤ 2 * q + 12 * H ^ 2 := by
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
  have hfin := planePolys_finite H p₁ p₂ hq
  rcases Set.eq_empty_or_nonempty (planePolys H p₁ p₂ q) with hE | ⟨⟨a0, b0, c0⟩, hw⟩
  · rw [hE]; simp
  obtain ⟨ha0, hb0, hwp, hwg⟩ := mem_planePolys'.mp hw
  -- `(a0, b0) ≠ (0, 0)`
  have hne : ¬ (a0 = 0 ∧ b0 = 0) := by
    rintro ⟨h1, h2⟩
    have hc : c0 = 0 := by
      have h0 : c0 * (q : ℤ) = 0 := by rw [h1, h2] at hwp; linear_combination hwp
      rcases mul_eq_zero.mp h0 with h | h
      · exact h
      · exact absurd h hq'
    rw [h1, h2, hc] at hwg
    simp at hwg
  -- `M = max |a0| |b0|`
  obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = max |a0| |b0| :=
    ⟨(max |a0| |b0|).toNat, Int.toNat_of_nonneg (le_max_of_le_left (abs_nonneg _))⟩
  have hMa : |a0| ≤ (M : ℤ) := by rw [hM]; exact le_max_left _ _
  have hMb : |b0| ≤ (M : ℤ) := by rw [hM]; exact le_max_right _ _
  have hM1 : (1 : ℤ) ≤ M := by
    by_contra h
    have hM0 : (M : ℤ) ≤ 0 := by omega
    exact hne ⟨abs_nonpos_iff.mp (hMa.trans hM0), abs_nonpos_iff.mp (hMb.trans hM0)⟩
  have hMpos : (0 : ℤ) < M := by omega
  have hM0' : (0 : ℤ) ≤ M := by omega
  have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
  have hMH : M ≤ H := by
    have h : (M : ℤ) ≤ H := by rw [hM]; exact max_le ha0 hb0
    exact_mod_cast h
  -- the coordinate carrying `M`
  obtain ⟨π, hπw, hπH, hπk⟩ : ∃ π : ℤ × ℤ × ℤ → ℤ, |π (a0, b0, c0)| = (M : ℤ) ∧
      (∀ t ∈ planePolys H p₁ p₂ q, |π t| ≤ (H : ℤ)) ∧
      (∀ t t' : ℤ × ℤ × ℤ, ∀ k : ℤ, t.1 - t'.1 = k * a0 → t.2.1 - t'.2.1 = k * b0 →
        π t - π t' = k * π (a0, b0, c0)) := by
    rcases le_total |b0| |a0| with h | h
    · refine ⟨fun t => t.1, ?_, ?_, ?_⟩
      · show |a0| = (M : ℤ)
        rw [hM, max_eq_left h]
      · rintro ⟨a, b, c⟩ ht
        exact (mem_planePolys'.mp ht).1
      · intro t t' k h1 _
        exact h1
    · refine ⟨fun t => t.2.1, ?_, ?_, ?_⟩
      · show |b0| = (M : ℤ)
        rw [hM, max_eq_right h]
      · rintro ⟨a, b, c⟩ ht
        exact (mem_planePolys'.mp ht).2.1
      · intro t t' k _ h2
        exact h2
  -- the two quotients, kept opaque
  obtain ⟨Tn, hTn⟩ : ∃ Tn : ℕ, Tn = 2 * M * H / q := ⟨_, rfl⟩
  obtain ⟨Ln, hLn⟩ : ∃ Ln : ℕ, Ln = 2 * H / M := ⟨_, rfl⟩
  have hTq : Tn * q ≤ 2 * M * H := by rw [hTn]; exact Nat.div_mul_le_self _ _
  have hML : M * Ln ≤ 2 * H := by rw [hLn]; exact Nat.mul_div_le _ _
  have hLc : (Ln : ℤ) = (2 * (H : ℤ)) / (M : ℤ) := by
    rw [hLn, Int.natCast_ediv]
    norm_num
  -- part A: vanishing cross term
  have hA : ({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 = 0} :
      Set (ℤ × ℤ × ℤ)).ncard ≤ 2 := by
    have hsub : ({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 = 0} :
        Set (ℤ × ℤ × ℤ)) ⊆ {(a0, b0, c0), (-a0, -b0, -c0)} := by
      rintro ⟨a, b, c⟩ ⟨ht, hd⟩
      obtain ⟨-, -, htp, htg⟩ := mem_planePolys'.mp ht
      have hd' : a0 * b - b0 * a = 0 := hd
      obtain ⟨k, hk1, hk2, hk3⟩ := parallel hq' hwp htp hd' hwg
      obtain ⟨k', hk1', hk2', hk3'⟩ :=
        parallel hq' htp hwp (by linear_combination -hd' : a * b0 - b * a0 = 0) htg
      have hkk : k * k' = 1 := by
        by_cases h0 : a0 = 0
        · have hb0' : b0 ≠ 0 := fun h => hne ⟨h0, h⟩
          have h1 : (k * k' - 1) * b0 = 0 := by linear_combination -hk2' - k' * hk2
          rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact absurd h hb0'
        · have h1 : (k * k' - 1) * a0 = 0 := by linear_combination -hk1' - k' * hk1
          rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact absurd h h0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hkk with h | h
      · left
        rw [h] at hk1 hk2 hk3
        exact ⟨by linarith, by linarith, by linarith⟩
      · right
        rw [h] at hk1 hk2 hk3
        exact ⟨by linarith, by linarith, by linarith⟩
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le _ _).trans ?_
    rw [Set.ncard_singleton]
  -- part B: nonvanishing cross term
  have hB : ({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 ≠ 0} :
      Set (ℤ × ℤ × ℤ)).ncard ≤
      (((Finset.Icc (-(Tn : ℤ)) Tn).erase 0) ×ˢ Finset.Icc (0 : ℤ) (Ln : ℤ)).card := by
    have key := Set.ncard_le_ncard_of_injOn
      (s := ({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 ≠ 0} : Set (ℤ × ℤ × ℤ)))
      (t := ((((Finset.Icc (-(Tn : ℤ)) Tn).erase 0) ×ˢ Finset.Icc (0 : ℤ) (Ln : ℤ) :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))
      (fun t : ℤ × ℤ × ℤ => ((a0 * t.2.1 - b0 * t.1) / (q : ℤ), (π t + (H : ℤ)) / (M : ℤ)))
      ?_ ?_ (Finset.finite_toSet _)
    · rwa [Set.ncard_coe_finset] at key
    · -- maps to
      rintro ⟨a, b, c⟩ ⟨ht, hd⟩
      obtain ⟨ha, hb, htp, htg⟩ := mem_planePolys'.mp ht
      have hd' : a0 * b - b0 * a ≠ 0 := hd
      obtain ⟨τ, hτ⟩ := q_dvd_d hwp htp hp
      have hτ0 : τ ≠ 0 := by
        intro h
        apply hd'
        rw [hτ, h, mul_zero]
      have hdiv : (a0 * b - b0 * a) / (q : ℤ) = τ := by
        rw [hτ]; exact Int.mul_ediv_cancel_left τ hq'
      have habs : |a0 * b - b0 * a| ≤ 2 * (M : ℤ) * H := by
        have h1 : |a0 * b| ≤ (M : ℤ) * H := by
          rw [abs_mul]; exact mul_le_mul hMa hb (abs_nonneg _) hM0'
        have h2 : |b0 * a| ≤ (M : ℤ) * H := by
          rw [abs_mul]; exact mul_le_mul hMb ha (abs_nonneg _) hM0'
        have h1' := abs_le.mp h1
        have h2' := abs_le.mp h2
        rw [abs_le]
        constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have hτT : τ.natAbs ≤ Tn := by
        rw [hTn, Nat.le_div_iff_mul_le hq]
        have h1 : |τ| * (q : ℤ) ≤ 2 * (M : ℤ) * H := by
          rw [hτ, abs_mul, abs_of_pos hqpos] at habs
          linarith
        have h2 : ((τ.natAbs : ℕ) : ℤ) * (q : ℤ) ≤ 2 * (M : ℤ) * H := by
          rw [Int.natCast_natAbs]; exact h1
        exact_mod_cast h2
      have hπ := abs_le.mp (hπH (a, b, c) ht)
      have hi0 : 0 ≤ (π (a, b, c) + (H : ℤ)) / (M : ℤ) :=
        Int.ediv_nonneg (by linarith [hπ.1]) hM0'
      have hi1 : (π (a, b, c) + (H : ℤ)) / (M : ℤ) ≤ (Ln : ℤ) := by
        rw [hLc]
        exact Int.ediv_le_ediv hMpos (by linarith [hπ.2])
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_Icc]
      rw [hdiv]
      exact ⟨⟨hτ0, by omega, by omega⟩, hi0, hi1⟩
    · -- injective
      rintro ⟨a, b, c⟩ ⟨ht, hd⟩ ⟨a', b', c'⟩ ⟨ht', hd'⟩ hEq
      obtain ⟨-, -, htp, -⟩ := mem_planePolys'.mp ht
      obtain ⟨-, -, htp', -⟩ := mem_planePolys'.mp ht'
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨hE1, hE2⟩ := hEq
      have hdd : a0 * b - b0 * a = a0 * b' - b0 * a' := by
        obtain ⟨τ, hτ⟩ := q_dvd_d hwp htp hp
        obtain ⟨τ', hτ'⟩ := q_dvd_d hwp htp' hp
        rw [hτ, hτ', Int.mul_ediv_cancel_left _ hq', Int.mul_ediv_cancel_left _ hq'] at hE1
        rw [hτ, hτ', hE1]
      obtain ⟨k, hk1, hk2, hk3⟩ := parallel (a := a - a') (b := b - b') (c := c - c') hq' hwp
        (by linear_combination htp - htp') (by linear_combination hdd) hwg
      have hk0 : k = 0 :=
        idx_inj hMpos hπw (hπk (a, b, c) (a', b', c') k hk1 hk2) hE2
      rw [hk0] at hk1 hk2 hk3
      have h1 : a = a' := by linarith
      have h2 : b = b' := by linarith
      have h3 : c = c' := by linarith
      rw [h1, h2, h3]
  have hF : (((Finset.Icc (-(Tn : ℤ)) Tn).erase 0) ×ˢ Finset.Icc (0 : ℤ) (Ln : ℤ)).card =
      2 * Tn * (Ln + 1) := by
    have hmem : (0 : ℤ) ∈ Finset.Icc (-(Tn : ℤ)) Tn := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_product, Finset.card_erase_of_mem hmem, Int.card_Icc, Int.card_Icc]
    have e1 : ((Tn : ℤ) + 1 - -(Tn : ℤ)).toNat - 1 = 2 * Tn := by omega
    have e2 : ((Ln : ℤ) + 1 - 0).toNat = Ln + 1 := by omega
    rw [e1, e2]
  -- assemble
  have hsplit : planePolys H p₁ p₂ q ⊆
      ({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 = 0} : Set (ℤ × ℤ × ℤ)) ∪
        {t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 ≠ 0} := by
    intro t ht
    by_cases h : a0 * t.2.1 - b0 * t.1 = 0
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  have hfinAB : (({t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 = 0} :
      Set (ℤ × ℤ × ℤ)) ∪ {t | t ∈ planePolys H p₁ p₂ q ∧ a0 * t.2.1 - b0 * t.1 ≠ 0}).Finite := by
    refine Set.Finite.union (hfin.subset ?_) (hfin.subset ?_)
    · rintro t ⟨ht, -⟩
      exact ht
    · rintro t ⟨ht, -⟩
      exact ht
  have hcard : (planePolys H p₁ p₂ q).ncard ≤ 2 + 2 * Tn * (Ln + 1) :=
    (Set.ncard_le_ncard hsplit hfinAB).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add hA (hB.trans hF.le)))
  calc (planePolys H p₁ p₂ q).ncard * q ≤ (2 + 2 * Tn * (Ln + 1)) * q :=
        Nat.mul_le_mul_right _ hcard
    _ = 2 * q + 2 * (Tn * q) * (Ln + 1) := by ring
    _ ≤ 2 * q + 2 * (2 * M * H) * (Ln + 1) := by gcongr
    _ = 2 * q + 4 * H * (M * Ln) + 4 * M * H := by ring
    _ ≤ 2 * q + 4 * H * (2 * H) + 4 * H * H := by gcongr
    _ = 2 * q + 12 * H ^ 2 := by ring

/-! ## (5) Centres of shared roots; the main term; the node -/

/-- `(p₁, p₂, q)` is a **plane centre** of `x` at height `H`: a primitive integer vector with
`7H < q ≤ 2H²`, nonzero `D' = p₂² − p₁ q` with `64 H |D'| ≤ 9 q` (the point `(p₁/q, p₂/q)` is
within `9 / (64 H q)` of the parabola `u = v²`, and not on it), `|x − p₂/q| ≤ 3 / (64 H q)`, and
`x` is a root of a primitive polynomial of height `≤ H` orthogonal to `(p₁, p₂, q)`. -/
structure IsCentre (H : ℕ) (x : ℝ) (p₁ p₂ : ℤ) (q : ℕ) : Prop where
  prim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1
  q_large : 7 * H < q
  q_le : q ≤ 2 * H ^ 2
  disc_ne : p₂ ^ 2 - p₁ * (q : ℤ) ≠ 0
  disc_le : 64 * (H : ℤ) * |p₂ ^ 2 - p₁ * (q : ℤ)| ≤ 9 * (q : ℤ)
  close : |x - (p₂ : ℝ) / q| ≤ 3 / (64 * (H : ℝ) * q)
  poly : ∃ t ∈ planePolys H p₁ p₂ q, t.1 ≠ 0 ∧ (t.1 : ℝ) * x ^ 2 + t.2.1 * x + t.2.2 = 0

/-- Division of a nonzero integer vector by its content. -/
theorem exists_primitive (n₁ n₂ n₃ : ℤ) (h : Int.gcd n₁ (Int.gcd n₂ n₃) ≠ 0) :
    ∃ (k : ℕ) (p₁ p₂ p₃ : ℤ), 0 < k ∧ n₁ = k * p₁ ∧ n₂ = k * p₂ ∧ n₃ = k * p₃ ∧
      Int.gcd p₁ (Int.gcd p₂ p₃) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd n₁ (Int.gcd n₂ n₃) := ⟨_, rfl⟩
  rw [← hg] at h
  have d₁ : (g : ℤ) ∣ n₁ := by rw [hg]; exact Int.gcd_dvd_left _ _
  have d₂₃ : (g : ℤ) ∣ (Int.gcd n₂ n₃ : ℤ) := by rw [hg]; exact Int.gcd_dvd_right _ _
  have d₂ : (g : ℤ) ∣ n₂ := d₂₃.trans (Int.gcd_dvd_left _ _)
  have d₃ : (g : ℤ) ∣ n₃ := d₂₃.trans (Int.gcd_dvd_right _ _)
  obtain ⟨p₁, e₁⟩ := d₁
  obtain ⟨p₂, e₂⟩ := d₂
  obtain ⟨p₃, e₃⟩ := d₃
  refine ⟨g, p₁, p₂, p₃, Nat.pos_of_ne_zero h, e₁, e₂, e₃, ?_⟩
  have key : Int.gcd ((g : ℤ) * p₁) (Int.gcd ((g : ℤ) * p₂) ((g : ℤ) * p₃)) =
      g * Int.gcd p₁ (Int.gcd p₂ p₃) := by
    rw [Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast]
  have hgg : g * 1 = g * Int.gcd p₁ (Int.gcd p₂ p₃) := by
    rw [← key, ← e₁, ← e₂, ← e₃, ← hg, mul_one]
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h) hgg).symm

/-- **Every shared root has a plane centre.**  For `64 H³ ≤ 2^n`, a root that shares its cell of
depth `n` lies in a plane (spanned by its polynomial and its partner's) whose primitive normal
is a centre: the leading coefficient exceeds `7H` (`q_large` with the sharp resultant bound),
the resultant of the plane is a nonzero integer of size at most `9 q / (64 H)`, and the root is
within `3 / (64 H q)` of the centre (`centre_close`). -/
@[blueprint (title := "A root sharing its cell of depth 3 log2 H + 6 has a plane centre with q > 7H near the parabola")]
theorem shared_has_centre {H n : ℕ} (hn : 64 * H ^ 3 ≤ 2 ^ n) {x : ℝ}
    (hx : x ∈ sharedRoots H n) : ∃ p₁ p₂ q, IsCentre H x p₁ p₂ q := by
  obtain ⟨hxc, y, hyc, hyx, hcell⟩ := hx
  obtain ⟨hirr, hx0, hx1, -, a₁, b₁, c₁, ha₁0, ha₁, hb₁, hc₁, hr₁⟩ := hxc
  obtain ⟨-, hy0, hy1, -, a₂, b₂, c₂, ha₂0, ha₂, hb₂, -, hr₂⟩ := hyc
  have hH1 : 1 ≤ H := by
    by_contra h0
    have h00 : H = 0 := by omega
    rw [h00] at ha₁
    exact ha₁0 (abs_nonpos_iff.mp (by exact_mod_cast ha₁))
  have hHR1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHR0 : (0 : ℝ) < H := by linarith
  have hHn : H < 2 ^ n := by
    have h3 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    omega
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hd : |y - x| ≤ 1 / 2 ^ n := abs_sub_le_of_same_cell hx0.le hy0.le hcell.symm
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / 2 ^ n := ⟨_, rfl⟩
  rw [← hδdef] at hd
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hδ : 64 * (H : ℝ) ^ 3 * δ ≤ 1 := by
    rw [hδdef, mul_one_div, div_le_one hp]
    exact_mod_cast hn
  -- the resultant is not zero (as in `CubicCell.shared_pair`)
  have hDne : (c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) ≠ 0 := by
    refine jacobian_disc_ne_zero ha₁0 hirr hr₁ ?_
    rintro ⟨-, h2, h3⟩
    have e2 : (a₂ : ℝ) * c₁ = a₁ * c₂ := by
      have : c₁ * a₂ = c₂ * a₁ := sub_eq_zero.mp h2
      have : ((c₁ * a₂ : ℤ) : ℝ) = ((c₂ * a₁ : ℤ) : ℝ) := by rw [this]
      push_cast at this; linarith
    have e3 : (a₂ : ℝ) * b₁ = a₁ * b₂ := by
      have : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp h3
      have : ((a₁ * b₂ : ℤ) : ℝ) = ((a₂ * b₁ : ℤ) : ℝ) := by rw [this]
      push_cast at this; linarith
    have ha₂R : (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha₂0
    have hfy : (a₁ : ℝ) * y ^ 2 + b₁ * y + c₁ = 0 := by
      have : (a₂ : ℝ) * ((a₁ : ℝ) * y ^ 2 + b₁ * y + c₁) = 0 := by
        linear_combination (a₁ : ℝ) * hr₂ + y * e3 + e2
      exact (mul_eq_zero.mp this).resolve_left ha₂R
    have hsum : (a₁ : ℝ) * (x + y) + b₁ = 0 := by
      have hfac : (x - y) * ((a₁ : ℝ) * (x + y) + b₁) = 0 := by linear_combination hr₁ - hfy
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hyx))
    have hΔ : (((b₁ ^ 2 - 4 * a₁ * c₁ : ℤ)) : ℝ) = (a₁ : ℝ) ^ 2 * (x - y) ^ 2 := by
      push_cast
      linear_combination (-(2 * (a₁ : ℝ) * (y - x) - ((a₁ : ℝ) * (x + y) + b₁))) * hsum -
        4 * (a₁ : ℝ) * hr₁
    have hpos : (0 : ℝ) < (((b₁ ^ 2 - 4 * a₁ * c₁ : ℤ)) : ℝ) := by
      rw [hΔ]
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
      positivity
    have hlt : (((b₁ ^ 2 - 4 * a₁ * c₁ : ℤ)) : ℝ) < 1 := by
      rw [hΔ]
      have hA : |(a₁ : ℝ)| ≤ H := by exact_mod_cast ha₁
      have hq : (H : ℝ) * δ < 1 := by
        rw [hδdef, mul_one_div, div_lt_one hp]; exact_mod_cast hHn
      have hd' : |x - y| ≤ δ := by rw [abs_sub_comm]; exact hd
      have hm : |(a₁ : ℝ)| * |x - y| ≤ (H : ℝ) * δ :=
        mul_le_mul hA hd' (abs_nonneg _) (Nat.cast_nonneg H)
      have h0 : 0 ≤ |(a₁ : ℝ)| * |x - y| := by positivity
      calc (a₁ : ℝ) ^ 2 * (x - y) ^ 2 = (|(a₁ : ℝ)| * |x - y|) ^ 2 := by
            rw [mul_pow, sq_abs, sq_abs]
        _ < 1 := pow_lt_one₀ h0 (lt_of_le_of_lt hm hq) two_ne_zero
    have hposZ : 0 < b₁ ^ 2 - 4 * a₁ * c₁ := by exact_mod_cast hpos
    have h1 : (1 : ℝ) ≤ (((b₁ ^ 2 - 4 * a₁ * c₁ : ℤ)) : ℝ) := by exact_mod_cast hposZ
    linarith
  have hsharp := resultant_bound_sharp ha₁ hb₁ ha₂ hb₂ hx0.le hx1.le hy0.le hy1.le hr₁ hr₂ hd
  have hclose := centre_close (b₁ := b₁) ha₁ ha₂ hb₂ hx0.le hx1.le hy0.le hy1.le hr₁ hr₂ hd
  have horth : a₁ * (b₁ * c₂ - b₂ * c₁) + b₁ * (c₁ * a₂ - c₂ * a₁) +
      c₁ * (a₁ * b₂ - a₂ * b₁) = 0 := by ring
  have hn3le : |a₁ * b₂ - a₂ * b₁| ≤ 2 * (H : ℤ) ^ 2 := by
    have hH0 : (0 : ℤ) ≤ H := Int.natCast_nonneg H
    calc |a₁ * b₂ - a₂ * b₁| ≤ |a₁ * b₂| + |a₂ * b₁| := abs_sub _ _
      _ = |a₁| * |b₂| + |a₂| * |b₁| := by rw [abs_mul, abs_mul]
      _ ≤ (H : ℤ) * H + (H : ℤ) * H :=
          add_le_add (mul_le_mul ha₁ hb₂ (abs_nonneg _) hH0)
            (mul_le_mul ha₂ hb₁ (abs_nonneg _) hH0)
      _ = 2 * (H : ℤ) ^ 2 := by ring
  obtain ⟨n₁, hn₁⟩ : ∃ m : ℤ, m = b₁ * c₂ - b₂ * c₁ := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ m : ℤ, m = c₁ * a₂ - c₂ * a₁ := ⟨_, rfl⟩
  obtain ⟨n₃, hn₃⟩ : ∃ m : ℤ, m = a₁ * b₂ - a₂ * b₁ := ⟨_, rfl⟩
  rw [← hn₁, ← hn₂, ← hn₃] at hDne hsharp horth
  rw [← hn₃] at hn3le
  rw [← hn₂, ← hn₃] at hclose
  -- `n₃ ≠ 0`
  have hn₃0 : n₃ ≠ 0 := by
    intro h0
    rw [h0] at hDne hsharp
    have h1 : (1 : ℝ) ≤ |((n₂ ^ 2 - n₁ * 0 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |n₂ ^ 2 - n₁ * 0| := Int.one_le_abs hDne
      exact_mod_cast this
    have := q_large hH1 hδ0 hδ h1 (q := 0) (by simpa using hsharp)
    linarith
  have hgcd : Int.gcd n₁ (Int.gcd n₂ n₃) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    have h2 : Int.gcd n₂ n₃ = 0 := by exact_mod_cast h0.2
    rw [Int.gcd_eq_zero_iff] at h2
    exact hn₃0 h2.2
  obtain ⟨k, P₁, P₂, P₃, hk0, e₁, e₂, e₃, hprim⟩ := exists_primitive n₁ n₂ n₃ hgcd
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  have hP₃0 : P₃ ≠ 0 := by rintro rfl; exact hn₃0 (by rw [e₃, mul_zero])
  -- the sign
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * P₃ := by
    rcases lt_or_gt_of_ne hP₃0 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = σ * P₃ := ⟨(σ * P₃).toNat, Int.toNat_of_nonneg hσpos.le⟩
  have hqpos : 0 < q := by
    have : (0 : ℤ) < (q : ℤ) := by rw [hq]; exact hσpos
    exact_mod_cast this
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqabs : (q : ℤ) = |P₃| := by
    rw [hq]; rcases hσ with rfl | rfl
    · rw [one_mul] at hσpos ⊢; exact (abs_of_pos hσpos).symm
    · rw [neg_one_mul] at hσpos ⊢; exact (abs_of_neg (by linarith)).symm
  have hσR : ((σ : ℤ) : ℝ) * σ = 1 := by exact_mod_cast hσ2
  -- the discriminant of the primitive normal
  obtain ⟨D', hD'⟩ : ∃ D' : ℤ, D' = (σ * P₂) ^ 2 - (σ * P₁) * (q : ℤ) := ⟨_, rfl⟩
  have hD'eq : D' = P₂ ^ 2 - P₁ * P₃ := by
    rw [hD', hq]; linear_combination (P₂ ^ 2 - P₁ * P₃) * hσ2
  have hDk : n₂ ^ 2 - n₁ * n₃ = (k : ℤ) ^ 2 * D' := by rw [hD'eq, e₁, e₂, e₃]; ring
  have hD'ne : D' ≠ 0 := by
    rintro h0; rw [h0, mul_zero] at hDk; exact hDne hDk
  have hD'1 : (1 : ℝ) ≤ |(D' : ℝ)| := by
    have : (1 : ℤ) ≤ |D'| := Int.one_le_abs hD'ne
    exact_mod_cast this
  have hn₃abs : |((n₃ : ℤ) : ℝ)| = k * q := by
    have : |n₃| = (k : ℤ) * q := by
      rw [e₃, abs_mul, hqabs, abs_of_nonneg (Int.natCast_nonneg k)]
    exact_mod_cast this
  have hbound : |(D' : ℝ)| ≤ 9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * q := by
    have h1 : |((n₂ ^ 2 - n₁ * n₃ : ℤ) : ℝ)| = (k : ℝ) ^ 2 * |(D' : ℝ)| := by
      rw [hDk]; push_cast; rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
    rw [h1, hn₃abs] at hsharp
    have hA : 0 ≤ 9 * (H : ℝ) ^ 4 * δ ^ 2 := by positivity
    have hB : 0 ≤ 9 * (H : ℝ) ^ 2 * δ * q := by positivity
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) hkR
    have hk21 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkR
    have h2 : (k : ℝ) ^ 2 * |(D' : ℝ)| ≤
        (k : ℝ) ^ 2 * (9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * q) := by
      calc (k : ℝ) ^ 2 * |(D' : ℝ)|
          ≤ 9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * (k * q) := hsharp
        _ = 1 * (9 * (H : ℝ) ^ 4 * δ ^ 2) + k * (9 * (H : ℝ) ^ 2 * δ * q) := by ring
        _ ≤ (k : ℝ) ^ 2 * (9 * (H : ℝ) ^ 4 * δ ^ 2) + (k : ℝ) ^ 2 * (9 * (H : ℝ) ^ 2 * δ * q) :=
            add_le_add (mul_le_mul_of_nonneg_right hk21 hA) (mul_le_mul_of_nonneg_right hk2 hB)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqlarge : 7 * (H : ℝ) < q := q_large hH1 hδ0 hδ hD'1 hbound
  have hH3 : (H : ℝ) ^ 2 * δ ≤ 1 / (64 * H) := by
    rw [le_div_iff₀ (by positivity)]
    calc (H : ℝ) ^ 2 * δ * (64 * H) = 64 * (H : ℝ) ^ 3 * δ := by ring
      _ ≤ 1 := hδ
  -- the polynomial of `x`, made primitive
  have hgcdf : Int.gcd a₁ (Int.gcd b₁ c₁) ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    exact ha₁0 h0.1
  obtain ⟨g, α, β, γ, hg0, f₁, f₂, f₃, hfprim⟩ := exists_primitive a₁ b₁ c₁ hgcdf
  have hgZ : (1 : ℤ) ≤ g := by exact_mod_cast hg0
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hα0 : α ≠ 0 := by rintro rfl; exact ha₁0 (by rw [f₁, mul_zero])
  have habs : ∀ {u v : ℤ}, u = (g : ℤ) * v → |u| ≤ (H : ℤ) → |v| ≤ (H : ℤ) := by
    intro u v huv hu
    have : |v| ≤ |u| := by
      rw [huv, abs_mul, abs_of_nonneg (Int.natCast_nonneg g)]
      exact le_mul_of_one_le_left (abs_nonneg v) hgZ
    exact this.trans hu
  refine ⟨σ * P₁, σ * P₂, q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- primitive
    rw [hq]
    rcases hσ with rfl | rfl
    · simpa using hprim
    · simpa [Int.gcd_neg, Int.neg_gcd] using hprim
  · exact_mod_cast hqlarge
  · have : (q : ℤ) ≤ 2 * (H : ℤ) ^ 2 := by
      have h1 : |n₃| = (k : ℤ) * q := by
        rw [e₃, abs_mul, hqabs, abs_of_nonneg (Int.natCast_nonneg k)]
      have h2 : (q : ℤ) ≤ (k : ℤ) * q := by
        have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk0
        exact le_mul_of_one_le_left (Int.natCast_nonneg q) hk1
      linarith
    exact_mod_cast this
  · rw [← hD']; exact hD'ne
  · rw [← hD']
    have h1 : (64 * (H : ℝ)) * |(D' : ℝ)| < 9 * q + 1 := by
      have hA : 64 * (H : ℝ) * (9 * (H : ℝ) ^ 4 * δ ^ 2) ≤ 9 / 64 := by
        have e : 64 * (H : ℝ) * (9 * (H : ℝ) ^ 4 * δ ^ 2) =
            9 * (64 * (H : ℝ) ^ 3 * δ) * ((H : ℝ) ^ 2 * δ) := by ring
        rw [e]
        have h2 : (H : ℝ) ^ 2 * δ ≤ 1 / 64 := by
          refine hH3.trans ?_
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h3 : 0 ≤ (H : ℝ) ^ 2 * δ := by positivity
        have h5 := mul_le_mul hδ h2 h3 (by norm_num : (0 : ℝ) ≤ 1)
        linarith
      have hB : 64 * (H : ℝ) * (9 * (H : ℝ) ^ 2 * δ * q) ≤ 9 * q := by
        have e : 64 * (H : ℝ) * (9 * (H : ℝ) ^ 2 * δ * q) =
            (64 * (H : ℝ) ^ 3 * δ) * (9 * q) := by ring
        rw [e]
        have : (0 : ℝ) ≤ 9 * q := by positivity
        exact mul_le_of_le_one_left this hδ
      have hC : 64 * (H : ℝ) * |(D' : ℝ)| ≤
          64 * (H : ℝ) * (9 * (H : ℝ) ^ 4 * δ ^ 2 + 9 * (H : ℝ) ^ 2 * δ * q) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      linarith
    have h2 : 64 * (H : ℤ) * |D'| < 9 * (q : ℤ) + 1 := by exact_mod_cast h1
    linarith
  · -- close
    have e : (q : ℝ) * x - ((σ * P₂ : ℤ) : ℝ) = σ * ((P₃ : ℝ) * x - P₂) := by
      have : ((q : ℤ) : ℝ) = ((σ * P₃ : ℤ) : ℝ) := by rw [hq]
      push_cast at this ⊢
      rw [this]; ring
    have e' : ((n₃ : ℤ) : ℝ) * x - ((n₂ : ℤ) : ℝ) = k * ((P₃ : ℝ) * x - P₂) := by
      rw [e₂, e₃]; push_cast; ring
    have hσabs : |((σ : ℤ) : ℝ)| = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    have h1 : |(q : ℝ) * x - ((σ * P₂ : ℤ) : ℝ)| ≤ 3 * (H : ℝ) ^ 2 * δ := by
      rw [e, abs_mul, hσabs, one_mul]
      rw [e', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))] at hclose
      have h0 := abs_nonneg ((P₃ : ℝ) * x - P₂)
      exact (le_mul_of_one_le_left h0 hkR).trans hclose
    have e2 : x - ((σ * P₂ : ℤ) : ℝ) / q = ((q : ℝ) * x - ((σ * P₂ : ℤ) : ℝ)) / q := by
      field_simp
    rw [e2, abs_div, abs_of_pos hqR, div_le_div_iff₀ hqR (by positivity)]
    have h3 : 3 * (H : ℝ) ^ 2 * δ * (64 * H) ≤ 3 := by
      have : 3 * (H : ℝ) ^ 2 * δ * (64 * H) = 3 * (64 * (H : ℝ) ^ 3 * δ) := by ring
      rw [this]; linarith
    calc |(q : ℝ) * x - ((σ * P₂ : ℤ) : ℝ)| * (64 * (H : ℝ) * q)
        ≤ 3 * (H : ℝ) ^ 2 * δ * (64 * (H : ℝ) * q) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (3 * (H : ℝ) ^ 2 * δ * (64 * H)) * q := by ring
      _ ≤ 3 * q := mul_le_mul_of_nonneg_right h3 hqR.le
  · -- the primitive polynomial
    refine ⟨(α, β, γ), ⟨habs f₁ ha₁, habs f₂ hb₁, ?_, hfprim⟩, hα0, ?_⟩
    · show α * (σ * P₁) + β * (σ * P₂) + γ * (q : ℤ) = 0
      rw [hq]
      have h1 : (g : ℤ) * k * (α * P₁ + β * P₂ + γ * P₃) = 0 := by
        rw [f₁, f₂, f₃, e₁, e₂, e₃] at horth
        linear_combination horth
      have hgk : (g : ℤ) * k ≠ 0 := by
        have : (0 : ℤ) < (g : ℤ) * k := by positivity
        exact this.ne'
      have h2 := (mul_eq_zero.mp h1).resolve_left hgk
      linear_combination σ * h2
    · show (α : ℝ) * x ^ 2 + β * x + γ = 0
      have h1 : (g : ℝ) * ((α : ℝ) * x ^ 2 + β * x + γ) = 0 := by
        have := hr₁
        rw [f₁, f₂, f₃] at this
        push_cast at this
        linear_combination this
      exact (mul_eq_zero.mp h1).resolve_left hgR.ne'

/-- The block `j = ⌊log₂ q⌋` of a centre and its sub-box `⌊2^(2j + 4 − h) p₂/q⌋`: sub-boxes of
width `2^h / (16 · 4^j)` on the axis of the centres. -/
noncomputable def boxKey (h : ℕ) (p₂ : ℤ) (q : ℕ) : ℕ × ℤ :=
  (Nat.log 2 q, ⌊(2 : ℝ) ^ (2 * Nat.log 2 q + 4 - h) * ((p₂ : ℝ) / q)⌋)

/-- The **crowded** shared roots at height `2^h`, depth `3h + 6`: those with a centre whose
sub-box (of its block) holds two further distinct centres of shared roots. -/
def crowdedRoots (h : ℕ) : Set ℝ :=
  {x | x ∈ sharedRoots (2 ^ h) (3 * h + 6) ∧ ∃ p₁ p₂ q, IsCentre (2 ^ h) x p₁ p₂ q ∧
    ∃ x' ∈ sharedRoots (2 ^ h) (3 * h + 6), ∃ p₁' p₂' q', IsCentre (2 ^ h) x' p₁' p₂' q' ∧
    ∃ x'' ∈ sharedRoots (2 ^ h) (3 * h + 6), ∃ p₁'' p₂'' q'', IsCentre (2 ^ h) x'' p₁'' p₂'' q'' ∧
      (p₁, p₂, q) ≠ (p₁', p₂', q') ∧ (p₁, p₂, q) ≠ (p₁'', p₂'', q'') ∧
      (p₁', p₂', q') ≠ (p₁'', p₂'', q'') ∧
      boxKey h p₂' q' = boxKey h p₂ q ∧ boxKey h p₂'' q'' = boxKey h p₂ q}

/-- The block of a centre at height `2^h` lies in `[h + 2, 2h + 1]`. -/
theorem centre_block {h : ℕ} {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre (2 ^ h) x p₁ p₂ q) :
    h + 2 ≤ Nat.log 2 q ∧ Nat.log 2 q ≤ 2 * h + 1 := by
  have hl := hc.q_large
  have hu := hc.q_le
  have hq0 : q ≠ 0 := by omega
  have h1 := Nat.pow_log_le_self 2 hq0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  constructor
  · have h3 : 2 ^ (h + 2) < 2 ^ (Nat.log 2 q + 1) := by
      have e : 2 ^ (h + 2) = 4 * 2 ^ h := by ring
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  · have h3 : 2 ^ Nat.log 2 q ≤ 2 ^ (2 * h + 1) := by
      have e : 2 ^ (2 * h + 1) = 2 * (2 ^ h) ^ 2 := by ring
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3

/-- **The sub-box of a centre is near the free set.**  For a root `x` with a free cell of depth
`3h + 6` and a centre in block `j`, the sub-box index of the centre is within `2` of the free
number `⌊2^(2j + 4 − h) x⌋`. -/
theorem centre_box {h : ℕ} {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ} (hx : x ∈ cellRoots (2 ^ h) (3 * h + 6))
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) :
    ∃ i₀ ∈ F (2 * Nat.log 2 q + 4 - h), ∃ s ∈ Finset.Icc (-2 : ℤ) 2,
      (boxKey h p₂ q).2 = (i₀ : ℤ) + s := by
  obtain ⟨hj1, hj2⟩ := centre_block hc
  have hq0 : q ≠ 0 := by have := hc.q_large; omega
  have hqj := Nat.pow_log_le_self 2 hq0
  have hcl := hc.close
  simp only [boxKey]
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 q := ⟨_, rfl⟩
  rw [← hj] at hj1 hj2 hqj ⊢
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 4 - h := ⟨_, rfl⟩
  rw [← hk]
  have hkn : k ≤ 3 * h + 6 := by omega
  obtain ⟨-, hx0, hx1, hfree, -⟩ := hx
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hB0 : 0 ≤ (2 : ℝ) ^ k * x := by positivity
  have hi₀ : ⌊(2 : ℝ) ^ k * x⌋₊ ∈ F k := by
    rw [mem_F]
    constructor
    · rw [Nat.floor_lt hB0]
      push_cast
      nlinarith
    · have e : (2 : ℝ) ^ k * x = (2 : ℝ) ^ (3 * h + 6) * x / ((2 ^ (3 * h + 6 - k) : ℕ) : ℝ) := by
        push_cast
        rw [eq_div_iff (by positivity)]
        have : (2 : ℝ) ^ (3 * h + 6) = 2 ^ k * 2 ^ (3 * h + 6 - k) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e, Nat.floor_div_natCast]
      exact (mem_F.mp hfree).2.div _
  have hqR : (2 : ℝ) ^ j ≤ q := by exact_mod_cast hqj
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqR
  have hk5 : (2 : ℝ) ^ k ≤ 32 * 2 ^ h * 2 ^ j := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdist : |(2 : ℝ) ^ k * ((p₂ : ℝ) / q) - 2 ^ k * x| ≤ 3 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hpk, abs_sub_comm]
    push_cast at hcl
    have h2h : (0 : ℝ) < 2 ^ h := by positivity
    calc (2 : ℝ) ^ k * |x - (p₂ : ℝ) / q| ≤ 2 ^ k * (3 / (64 * 2 ^ h * q)) := by gcongr
      _ ≤ 3 / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hA1 := Int.floor_le ((2 : ℝ) ^ k * ((p₂ : ℝ) / q))
  have hA2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * ((p₂ : ℝ) / q))
  have hB1 := Nat.floor_le hB0
  have hB2 := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
  rw [abs_le] at hdist
  obtain ⟨i, hi⟩ : ∃ i : ℤ, i = ⌊(2 : ℝ) ^ k * ((p₂ : ℝ) / q)⌋ := ⟨_, rfl⟩
  obtain ⟨i₀, hi₀'⟩ : ∃ i₀ : ℕ, i₀ = ⌊(2 : ℝ) ^ k * x⌋₊ := ⟨_, rfl⟩
  rw [← hi] at hA1 hA2 ⊢
  rw [← hi₀'] at hB1 hB2 hi₀
  refine ⟨i₀, hi₀, i - i₀, ?_, by ring⟩
  rw [Finset.mem_Icc]
  constructor
  · by_contra hcon
    have h3 : i + 3 ≤ (i₀ : ℤ) := by omega
    have h4 : (i : ℝ) + 3 ≤ (i₀ : ℝ) := by exact_mod_cast h3
    linarith
  · by_contra hcon
    have h3 : (i₀ : ℤ) + 3 ≤ i := by omega
    have h4 : (i₀ : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast h3
    linarith

/-- **Three centres in one sub-box are collinear** (`centres_collinear` at the scale of
`boxKey`): the three planes of a crowded sub-box share a polynomial. -/
theorem boxKey_collinear {h : ℕ} {x x' x'' : ℝ} {p₁ p₂ p₁' p₂' p₁'' p₂'' : ℤ} {q q' q'' : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hc' : IsCentre (2 ^ h) x' p₁' p₂' q')
    (hc'' : IsCentre (2 ^ h) x'' p₁'' p₂'' q'')
    (hk' : boxKey h p₂' q' = boxKey h p₂ q) (hk'' : boxKey h p₂'' q'' = boxKey h p₂ q) :
    Matrix.det !![p₁, p₂, (q : ℤ); p₁', p₂', (q' : ℤ); p₁'', p₂'', (q'' : ℤ)] = 0 := by
  obtain ⟨hj1, hj2⟩ := centre_block hc
  have hb' : Nat.log 2 q' = Nat.log 2 q := congrArg Prod.fst hk'
  have hb'' : Nat.log 2 q'' = Nat.log 2 q := congrArg Prod.fst hk''
  have hf' : ⌊(2 : ℝ) ^ (2 * Nat.log 2 q' + 4 - h) * ((p₂' : ℝ) / q')⌋ =
      ⌊(2 : ℝ) ^ (2 * Nat.log 2 q + 4 - h) * ((p₂ : ℝ) / q)⌋ := congrArg Prod.snd hk'
  have hf'' : ⌊(2 : ℝ) ^ (2 * Nat.log 2 q'' + 4 - h) * ((p₂'' : ℝ) / q'')⌋ =
      ⌊(2 : ℝ) ^ (2 * Nat.log 2 q + 4 - h) * ((p₂ : ℝ) / q)⌋ := congrArg Prod.snd hk''
  rw [hb'] at hf'
  rw [hb''] at hf''
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 q := ⟨_, rfl⟩
  rw [← hj] at hj1 hj2 hb' hb'' hf' hf''
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 4 - h := ⟨_, rfl⟩
  rw [← hk] at hf' hf''
  have ha : (0 : ℝ) < 2 ^ j := by positivity
  have hb : (0 : ℝ) < 2 ^ h := by positivity
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hkab : (2 : ℝ) ^ k * 2 ^ h = 16 * (2 ^ j) ^ 2 := by
    rw [← pow_add, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1; omega
  have hab : 4 * (2 : ℝ) ^ h ≤ 2 ^ j := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have gen : ∀ {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ}, IsCentre (2 ^ h) x p₁ p₂ q → Nat.log 2 q = j →
      (2 : ℝ) ^ j ≤ ((q : ℤ) : ℝ) ∧ ((q : ℤ) : ℝ) ≤ 2 * 2 ^ j ∧
      |((q : ℤ) : ℝ) * p₁ - (p₂ : ℝ) ^ 2| ≤ 2 * (9 * 2 ^ j / (64 * 2 ^ h)) := by
    intro x p₁ p₂ q hc hlog
    have hq0 : q ≠ 0 := by have := hc.q_large; omega
    have h1 := Nat.pow_log_le_self 2 hq0
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
    rw [hlog] at h1 h2
    have h1R : (2 : ℝ) ^ j ≤ q := by exact_mod_cast h1
    have h2R : (q : ℝ) ≤ 2 * 2 ^ j := by
      have : (q : ℝ) < 2 ^ (j + 1) := by exact_mod_cast h2
      rw [pow_succ] at this; linarith
    refine ⟨by push_cast; exact h1R, by push_cast; exact h2R, ?_⟩
    have hd := hc.disc_le
    have hdR : 64 * (2 : ℝ) ^ h * |(p₂ : ℝ) ^ 2 - p₁ * q| ≤ 9 * q := by exact_mod_cast hd
    have e : ((q : ℤ) : ℝ) * p₁ - (p₂ : ℝ) ^ 2 = -((p₂ : ℝ) ^ 2 - p₁ * q) := by push_cast; ring
    rw [e, abs_neg]
    have e2 : 2 * (9 * (2 : ℝ) ^ j / (64 * 2 ^ h)) = (18 * 2 ^ j) / (64 * 2 ^ h) := by ring
    rw [e2, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨g1, g2, g3⟩ := gen hc hj.symm
  obtain ⟨g1', g2', g3'⟩ := gen hc' hb'
  obtain ⟨g1'', g2'', g3''⟩ := gen hc'' hb''
  have close : ∀ {A B : ℝ}, ⌊(2 : ℝ) ^ k * A⌋ = ⌊(2 : ℝ) ^ k * B⌋ → |A - B| ≤ 1 / 2 ^ k := by
    intro A B hAB
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hAB
    rw [← mul_sub, abs_mul, abs_of_pos hK] at h1
    rw [le_div_iff₀ hK]
    linarith
  have c12 : |((p₂ : ℤ) : ℝ) / ((q : ℤ) : ℝ) - ((p₂' : ℤ) : ℝ) / ((q' : ℤ) : ℝ)| ≤ 1 / 2 ^ k := by
    push_cast; exact close hf'.symm
  have c13 : |((p₂ : ℤ) : ℝ) / ((q : ℤ) : ℝ) - ((p₂'' : ℤ) : ℝ) / ((q'' : ℤ) : ℝ)| ≤ 1 / 2 ^ k := by
    push_cast; exact close hf''.symm
  have c23 : |((p₂' : ℤ) : ℝ) / ((q' : ℤ) : ℝ) - ((p₂'' : ℤ) : ℝ) / ((q'' : ℤ) : ℝ)| ≤
      1 / 2 ^ k := by
    push_cast; exact close (hf'.trans hf''.symm)
  have hw : (1 : ℝ) / 2 ^ k = 2 ^ h / (16 * (2 ^ j) ^ 2) := by
    rw [div_eq_div_iff hK.ne' (by positivity)]
    linarith
  have hsmall : 8 * ((2 : ℝ) ^ j) ^ 3 * (1 / 2 ^ k) ^ 3 +
      48 * 2 ^ j * (9 * 2 ^ j / (64 * 2 ^ h)) * (1 / 2 ^ k) < 1 := by
    rw [hw]
    obtain ⟨a, haa⟩ : ∃ a : ℝ, a = 2 ^ j := ⟨_, rfl⟩
    obtain ⟨b, hbb⟩ : ∃ b : ℝ, b = 2 ^ h := ⟨_, rfl⟩
    rw [← haa] at ha hab ⊢
    rw [← hbb] at hb hab ⊢
    have e1 : 8 * a ^ 3 * (b / (16 * a ^ 2)) ^ 3 = (b / a) ^ 3 / 512 := by field_simp; ring
    have e2 : 48 * a * (9 * a / (64 * b)) * (b / (16 * a ^ 2)) = 27 / 64 := by field_simp; ring
    have hr : b / a ≤ 1 / 4 := by rw [div_le_iff₀ ha]; linarith
    have hr0 : 0 ≤ b / a := by positivity
    have hr3 : (b / a) ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ hr0 hr 3
    rw [e1, e2]
    norm_num at hr3 ⊢
    linarith
  exact centres_collinear ha (by positivity) (by positivity) hsmall g1 g2 g1' g2' g1'' g2''
    g3 g3' g3'' c12 c13 c23

/-- The scale of a centre in block `j`: `2^j ≤ q ≤ 2 · 2^j` and `|q p₁ − p₂²| ≤ 18 · 2^j / (64 · 2^h)`. -/
theorem centre_scale {h j : ℕ} {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre (2 ^ h) x p₁ p₂ q)
    (hlog : Nat.log 2 q = j) :
    (2 : ℝ) ^ j ≤ ((q : ℤ) : ℝ) ∧ ((q : ℤ) : ℝ) ≤ 2 * 2 ^ j ∧
      |((q : ℤ) : ℝ) * p₁ - (p₂ : ℝ) ^ 2| ≤ 2 * (9 * 2 ^ j / (64 * 2 ^ h)) := by
  have hq0 : q ≠ 0 := by have := hc.q_large; omega
  have h1 := Nat.pow_log_le_self 2 hq0
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
  rw [hlog] at h1 h2
  have h1R : (2 : ℝ) ^ j ≤ q := by exact_mod_cast h1
  have h2R : (q : ℝ) ≤ 2 * 2 ^ j := by
    have : (q : ℝ) < 2 ^ (j + 1) := by exact_mod_cast h2
    rw [pow_succ] at this; linarith
  refine ⟨by push_cast; exact h1R, by push_cast; exact h2R, ?_⟩
  have hd := hc.disc_le
  have hdR : 64 * (2 : ℝ) ^ h * |(p₂ : ℝ) ^ 2 - p₁ * q| ≤ 9 * q := by exact_mod_cast hd
  have e : ((q : ℤ) : ℝ) * p₁ - (p₂ : ℝ) ^ 2 = -((p₂ : ℝ) ^ 2 - p₁ * q) := by push_cast; ring
  rw [e, abs_neg]
  have e2 : 2 * (9 * (2 : ℝ) ^ j / (64 * 2 ^ h)) = (18 * 2 ^ j) / (64 * 2 ^ h) := by ring
  rw [e2, le_div_iff₀ (by positivity)]
  linarith

/-- The centre of a root in `(0, 1)` has `0 ≤ p₂ ≤ q`. -/
theorem centre_unit {H : ℕ} {x : ℝ} {p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre H x p₁ p₂ q)
    (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ p₂ ∧ p₂ ≤ (q : ℤ) := by
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hH : 1 ≤ H := by
    obtain ⟨t, ht, ht0, -⟩ := hc.poly
    by_contra h0
    have h00 : H = 0 := by omega
    have h1 := ht.1
    rw [h00] at h1
    exact ht0 (abs_nonpos_iff.mp (by exact_mod_cast h1))
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hcl := hc.close
  have h1 : |(q : ℝ) * x - p₂| < 1 := by
    have e : (q : ℝ) * x - p₂ = q * (x - (p₂ : ℝ) / q) := by field_simp
    rw [e, abs_mul, abs_of_pos hqR]
    calc (q : ℝ) * |x - (p₂ : ℝ) / q| ≤ q * (3 / (64 * H * q)) := by gcongr
      _ = 3 / (64 * H) := by field_simp
      _ < 1 := by rw [div_lt_one (by positivity)]; linarith
  rw [abs_lt] at h1
  have hqx0 : 0 < (q : ℝ) * x := mul_pos hqR hx0
  have hqx1 : (q : ℝ) * x < q := by
    have := mul_lt_mul_of_pos_left hx1 hqR
    linarith
  constructor
  · by_contra hcon
    have h2 : p₂ ≤ -1 := by omega
    have h3 : (p₂ : ℝ) ≤ -1 := by exact_mod_cast h2
    linarith
  · by_contra hcon
    have h2 : (q : ℤ) + 1 ≤ p₂ := by omega
    have h3 : (q : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast h2
    linarith

/-- **A crowded sub-box is a pencil through one polynomial.**  Two distinct centres with one
`boxKey` have a nonzero cross product `(A, B, C)` with entries at most `5 · 2^h` in absolute
value; it is orthogonal to both, so it is a polynomial of both planes, and a third centre of
the sub-box is orthogonal to it too (`boxKey_collinear`).  So the planes of a crowded sub-box
all contain one polynomial of height `≤ 5 · 2^h`. -/
theorem crowded_common_poly {h : ℕ} {x x' x'' : ℝ} {p₁ p₂ p₁' p₂' p₁'' p₂'' : ℤ} {q q' q'' : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hc' : IsCentre (2 ^ h) x' p₁' p₂' q')
    (hc'' : IsCentre (2 ^ h) x'' p₁'' p₂'' q'')
    (hx0 : 0 < x) (hx1 : x < 1) (hx'0 : 0 < x') (hx'1 : x' < 1)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q'))
    (hk' : boxKey h p₂' q' = boxKey h p₂ q) (hk'' : boxKey h p₂'' q'' = boxKey h p₂ q) :
    ∃ A B C : ℤ, ¬ (A = 0 ∧ B = 0 ∧ C = 0) ∧ |A| ≤ 5 * 2 ^ h ∧ |B| ≤ 5 * 2 ^ h ∧
      |C| ≤ 5 * 2 ^ h ∧ A * p₁ + B * p₂ + C * (q : ℤ) = 0 ∧
      A * p₁' + B * p₂' + C * (q' : ℤ) = 0 ∧ A * p₁'' + B * p₂'' + C * (q'' : ℤ) = 0 := by
  have hdet := boxKey_collinear hc hc' hc'' hk' hk''
  have hdet' : p₁ * (p₂' * (q'' : ℤ) - p₂'' * (q' : ℤ)) - p₂ * (p₁' * (q'' : ℤ) - p₁'' * (q' : ℤ)) +
      (q : ℤ) * (p₁' * p₂'' - p₁'' * p₂') = 0 := by
    rw [← hdet, Matrix.det_fin_three]
    simp
    ring
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hq'0 : 0 < q' := by have := hc'.q_large; omega
  have hqR : (0 : ℝ) < ((q : ℤ) : ℝ) := by exact_mod_cast hq0
  have hq'R : (0 : ℝ) < ((q' : ℤ) : ℝ) := by exact_mod_cast hq'0
  have hsz : |p₂ * (q' : ℤ) - (q : ℤ) * p₂'| ≤ 5 * 2 ^ h ∧
      |(q : ℤ) * p₁' - p₁ * (q' : ℤ)| ≤ 5 * 2 ^ h ∧ |p₁ * p₂' - p₂ * p₁'| ≤ 5 * 2 ^ h := by
    obtain ⟨hj1, hj2⟩ := centre_block hc
    have hb' : Nat.log 2 q' = Nat.log 2 q := congrArg Prod.fst hk'
    have hf' : ⌊(2 : ℝ) ^ (2 * Nat.log 2 q' + 4 - h) * ((p₂' : ℝ) / q')⌋ =
        ⌊(2 : ℝ) ^ (2 * Nat.log 2 q + 4 - h) * ((p₂ : ℝ) / q)⌋ := congrArg Prod.snd hk'
    rw [hb'] at hf'
    obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 q := ⟨_, rfl⟩
    rw [← hj] at hj1 hj2 hb' hf'
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 4 - h := ⟨_, rfl⟩
    rw [← hk] at hf'
    have ha : (0 : ℝ) < 2 ^ j := by positivity
    have hb : (0 : ℝ) < 2 ^ h := by positivity
    have hK : (0 : ℝ) < 2 ^ k := by positivity
    have hkab : (2 : ℝ) ^ k * 2 ^ h = 16 * (2 ^ j) ^ 2 := by
      rw [← pow_add, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
      congr 1; omega
    have hab2 : (2 : ℝ) ^ j ≤ 2 * (2 ^ h) ^ 2 := by
      rw [← pow_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨g1, g2, g3⟩ := centre_scale hc hj.symm
    obtain ⟨g1', g2', g3'⟩ := centre_scale hc' hb'
    obtain ⟨u0, u1⟩ := centre_unit hc hx0 hx1
    obtain ⟨u0', u1'⟩ := centre_unit hc' hx'0 hx'1
    have v0 : 0 ≤ ((p₂ : ℤ) : ℝ) / ((q : ℤ) : ℝ) :=
      div_nonneg (by exact_mod_cast u0) hqR.le
    have v1 : ((p₂ : ℤ) : ℝ) / ((q : ℤ) : ℝ) ≤ 1 := by
      rw [div_le_one hqR]; exact_mod_cast u1
    have v0' : 0 ≤ ((p₂' : ℤ) : ℝ) / ((q' : ℤ) : ℝ) :=
      div_nonneg (by exact_mod_cast u0') hq'R.le
    have v1' : ((p₂' : ℤ) : ℝ) / ((q' : ℤ) : ℝ) ≤ 1 := by
      rw [div_le_one hq'R]; exact_mod_cast u1'
    have c12 : |((p₂ : ℤ) : ℝ) / ((q : ℤ) : ℝ) - ((p₂' : ℤ) : ℝ) / ((q' : ℤ) : ℝ)| ≤
        1 / 2 ^ k := by
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hf'.symm
      rw [← mul_sub, abs_mul, abs_of_pos hK] at h1
      push_cast
      rw [le_div_iff₀ hK]
      linarith
    have hw : (1 : ℝ) / 2 ^ k = 2 ^ h / (16 * (2 ^ j) ^ 2) := by
      rw [div_eq_div_iff hK.ne' (by positivity)]
      linarith
    have hsize : 8 * ((2 : ℝ) ^ j) ^ 2 * (1 / 2 ^ k) + 16 * (9 * 2 ^ j / (64 * 2 ^ h)) ≤
        5 * 2 ^ h := by
      rw [hw]
      obtain ⟨a, haa⟩ : ∃ a : ℝ, a = 2 ^ j := ⟨_, rfl⟩
      obtain ⟨b, hbb⟩ : ∃ b : ℝ, b = 2 ^ h := ⟨_, rfl⟩
      rw [← haa] at ha hab2 ⊢
      rw [← hbb] at hb hab2 ⊢
      have e1 : 8 * a ^ 2 * (b / (16 * a ^ 2)) = b / 2 := by field_simp; ring
      have e2 : 16 * (9 * a / (64 * b)) = 9 / 4 * (a / b) := by field_simp; ring
      have hr : a / b ≤ 2 * b := by rw [div_le_iff₀ hb]; nlinarith
      rw [e1, e2]
      linarith
    obtain ⟨s1, s2, s3⟩ := centres_cross_small ha (by positivity : (0 : ℝ) ≤ 9 * 2 ^ j / (64 * 2 ^ h))
      (by positivity : (0 : ℝ) ≤ 1 / 2 ^ k) g1 g2 g1' g2' g3 g3' v0 v1 v0' v1' c12
    refine ⟨?_, ?_, ?_⟩
    · have := s1.trans hsize
      exact_mod_cast this
    · have := s2.trans hsize
      exact_mod_cast this
    · have := s3.trans hsize
      exact_mod_cast this
  refine ⟨p₂ * q' - q * p₂', q * p₁' - p₁ * q', p₁ * p₂' - p₂ * p₁', ?_, hsz.1, hsz.2.1,
    hsz.2.2, by ring, by ring, by linear_combination hdet'⟩
  -- not zero: two parallel primitive vectors with positive last entry are equal
  rintro ⟨hA, hB, hC⟩
  apply hne
  obtain ⟨α, β, γ, hbz⟩ := bezout3 hc.prim
  obtain ⟨α', β', γ', hbz'⟩ := bezout3 hc'.prim
  have d1 : (q : ℤ) ∣ (q' : ℤ) := ⟨α * p₁' + β * p₂' + γ * q', by
    linear_combination (-(q' : ℤ)) * hbz - α * hB + β * hA⟩
  have d2 : (q' : ℤ) ∣ (q : ℤ) := ⟨α' * p₁ + β' * p₂ + γ' * q, by
    linear_combination (-(q : ℤ)) * hbz' + α' * hB - β' * hA⟩
  have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d1)
    (Int.natCast_dvd_natCast.mp d2)
  subst hqq
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have e1 : p₁ = p₁' := by
    have : (q : ℤ) * (p₁' - p₁) = 0 := by linear_combination hB
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  have e2 : p₂ = p₂' := by
    have : (q : ℤ) * (p₂ - p₂') = 0 := by linear_combination hA
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  rw [e1, e2]

/-! ### Counting -/

theorem centreRoots_finite (H : ℕ) (p₁ p₂ : ℤ) {q : ℕ} (hq : 0 < q) :
    {x : ℝ | IsCentre H x p₁ p₂ q}.Finite := by
  classical
  have hfin := planePolys_finite H p₁ p₂ hq
  refine ((hfin.biUnion fun t _ => (Set.finite_singleton
    (QuadTail.rootM t.1 t.2.1 t.2.2)).insert (QuadTail.rootP t.1 t.2.1 t.2.2))).subset ?_
  intro x hx
  obtain ⟨t, ht, ht0, hroot⟩ := hx.poly
  simp only [Set.mem_iUnion]
  refine ⟨t, ht, ?_⟩
  rcases QuadTail.root_cases t.1 t.2.1 t.2.2 ht0 x hroot with h | h
  · rw [h]; exact Set.mem_insert _ _
  · rw [h]; exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))

/-- **A centre carries at most `4 + 24 H² / q` roots**: two per primitive polynomial of its
plane (`planePolys_ncard_le`). -/
theorem centreRoots_ncard_le (H : ℕ) (p₁ p₂ : ℤ) {q : ℕ} (hq : 0 < q)
    (hp : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) :
    {x : ℝ | IsCentre H x p₁ p₂ q}.ncard * q ≤ 4 * q + 24 * H ^ 2 := by
  classical
  have hfin := planePolys_finite H p₁ p₂ hq
  have hcount := planePolys_ncard_le H p₁ p₂ hq hp
  obtain ⟨W, hW⟩ : ∃ W : Finset ℝ, W = hfin.toFinset.biUnion
      (fun t => ({QuadTail.rootP t.1 t.2.1 t.2.2, QuadTail.rootM t.1 t.2.1 t.2.2} : Finset ℝ)) :=
    ⟨_, rfl⟩
  have hsub : {x : ℝ | IsCentre H x p₁ p₂ q} ⊆ (W : Set ℝ) := by
    intro x hx
    obtain ⟨t, ht, ht0, hroot⟩ := hx.poly
    rw [Finset.mem_coe, hW, Finset.mem_biUnion]
    refine ⟨t, hfin.mem_toFinset.mpr ht, ?_⟩
    rcases QuadTail.root_cases t.1 t.2.1 t.2.2 ht0 x hroot with h | h
    · rw [h]; simp
    · rw [h]; simp
  have hWcard : W.card ≤ 2 * (planePolys H p₁ p₂ q).ncard := by
    rw [hW, Set.ncard_eq_toFinset_card _ hfin]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ t ∈ hfin.toFinset,
          ({QuadTail.rootP t.1 t.2.1 t.2.2, QuadTail.rootM t.1 t.2.1 t.2.2} : Finset ℝ).card
        ≤ ∑ _t ∈ hfin.toFinset, 2 := Finset.sum_le_sum fun t _ => Finset.card_le_two
      _ = 2 * hfin.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h1 : {x : ℝ | IsCentre H x p₁ p₂ q}.ncard ≤ W.card := by
    rw [← Set.ncard_coe_finset W]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet W)
  calc {x : ℝ | IsCentre H x p₁ p₂ q}.ncard * q ≤ 2 * (planePolys H p₁ p₂ q).ncard * q :=
        Nat.mul_le_mul_right _ (h1.trans hWcard)
    _ = 2 * ((planePolys H p₁ p₂ q).ncard * q) := by ring
    _ ≤ 2 * (2 * q + 12 * H ^ 2) := Nat.mul_le_mul_left _ hcount
    _ = 4 * q + 24 * H ^ 2 := by ring

theorem five_fib_le (m : ℕ) : 5 * Nat.fib m ≤ Nat.fib (m + 4) := by
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have e3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have e4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have h : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  omega

/-- The geometric sum of the blocks: `∑_{i < I} 2^i fib (m − 2i) ≤ 10 fib m` for `2I ≤ m`
(two steps down cost a factor `4` against `fib (m − 4) ≤ fib m / 5`). -/
theorem fib_geom_sum : ∀ I m : ℕ, 2 * I ≤ m →
    ∑ i ∈ Finset.range I, 2 ^ i * Nat.fib (m - 2 * i) ≤ 10 * Nat.fib m
  | 0, m, _ => by simp
  | 1, m, _ => by simp; omega
  | (I + 2), m, hm => by
    have ih := fib_geom_sum I (m - 4) (by omega)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hterm : ∀ i ∈ Finset.range I, 2 ^ (i + 1 + 1) * Nat.fib (m - 2 * (i + 1 + 1)) =
        4 * (2 ^ i * Nat.fib (m - 4 - 2 * i)) := by
      intro i _
      rw [show m - 2 * (i + 1 + 1) = m - 4 - 2 * i by omega]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h5 := five_fib_le (m - 4)
    rw [show m - 4 + 4 = m by omega] at h5
    have h2 : 2 * Nat.fib (m - 2) ≤ Nat.fib m := by
      have e : Nat.fib (m - 2 + 2) = Nat.fib (m - 2) + Nat.fib (m - 2 + 1) := Nat.fib_add_two
      rw [show m - 2 + 2 = m by omega] at e
      have h : Nat.fib (m - 2) ≤ Nat.fib (m - 2 + 1) := Nat.fib_le_fib_succ
      omega
    have e0 : 2 ^ (0 + 1) * Nat.fib (m - 2 * (0 + 1)) = 2 * Nat.fib (m - 2) := by norm_num
    have e1 : 2 ^ 0 * Nat.fib (m - 2 * 0) = Nat.fib m := by norm_num
    rw [e0, e1]
    omega

theorem cellRoot_mono {H H' n : ℕ} (hH : H ≤ H') {x : ℝ} (hx : CellRoot H n x) :
    CellRoot H' n x := by
  obtain ⟨h1, h2, h3, h4, a, b, c, ha0, ha, hb, hc, hr⟩ := hx
  have hZ : (H : ℤ) ≤ H' := by exact_mod_cast hH
  exact ⟨h1, h2, h3, h4, a, b, c, ha0, ha.trans hZ, hb.trans hZ, hc.trans hZ, hr⟩

theorem sharedRoots_mono {H H' n : ℕ} (hH : H ≤ H') : sharedRoots H n ⊆ sharedRoots H' n := by
  rintro x ⟨hx, y, hy, hyx, hc⟩
  exact ⟨cellRoot_mono hH hx, y, cellRoot_mono hH hy, hyx, hc⟩

/-- **The main term.**  The shared roots that are not crowded number at most
`1600 fib (3h + 8)`: a sub-box holds at most two centres, a centre at most
`4 + 24 · 4^h / q` roots, and block `j` has at most `5 fib (2j + 6 − h)` sub-boxes near the
free set; the sum over the blocks is geometric. -/
@[blueprint (title := "The shared roots outside crowded sub-boxes number at most 1600 fib(3h+8)")]
theorem uncrowded_ncard_le (h : ℕ) :
    (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedRoots h).ncard ≤ 1600 * Nat.fib (3 * h + 8) := by
  classical
  have hn64 : 64 * (2 ^ h) ^ 3 ≤ 2 ^ (3 * h + 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hXfin : (sharedRoots (2 ^ h) (3 * h + 6)).Finite :=
    (cellRoots_finite _ _).subset (sharedRoots_subset _ _)
  have hUfin : (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedRoots h).Finite :=
    hXfin.subset Set.sdiff_subset
  have hcen : ∀ x ∈ sharedRoots (2 ^ h) (3 * h + 6),
      ∃ P : ℤ × ℤ × ℕ, IsCentre (2 ^ h) x P.1 P.2.1 P.2.2 := by
    intro x hx
    obtain ⟨p₁, p₂, q, hc⟩ := shared_has_centre hn64 hx
    exact ⟨(p₁, p₂, q), hc⟩
  choose! cen hcen using hcen
  obtain ⟨U, hU⟩ : ∃ U : Finset ℝ, U = hUfin.toFinset := ⟨_, rfl⟩
  have hUmem : ∀ x, x ∈ U → x ∈ sharedRoots (2 ^ h) (3 * h + 6) ∧ x ∉ crowdedRoots h := by
    intro x hx
    rw [hU, Set.Finite.mem_toFinset] at hx
    exact hx
  rw [Set.ncard_eq_toFinset_card _ hUfin, ← hU]
  obtain ⟨blk, hblk⟩ : ∃ blk : ℝ → ℕ, ∀ x, blk x = Nat.log 2 (cen x).2.2 := ⟨_, fun _ => rfl⟩
  obtain ⟨box, hbox⟩ : ∃ box : ℝ → ℤ, ∀ x, box x = (boxKey h (cen x).2.1 (cen x).2.2).2 :=
    ⟨_, fun _ => rfl⟩
  -- step A: split by block
  have hmaps : (U : Set ℝ).MapsTo blk (Finset.Icc (h + 2) (2 * h + 1)) := by
    intro x hx
    have hc := hcen x (hUmem x hx).1
    have := centre_block hc
    rw [Finset.mem_coe, Finset.mem_Icc, hblk]
    exact this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  -- step B: one block
  have hB : ∀ j ∈ Finset.Icc (h + 2) (2 * h + 1),
      (U.filter fun x => blk x = j).card ≤
        160 * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨Uj, hUj⟩ : ∃ Uj : Finset ℝ, Uj = U.filter fun x => blk x = j := ⟨_, rfl⟩
    rw [← hUj]
    have hUjmem : ∀ x ∈ Uj, x ∈ U ∧ blk x = j := by
      intro x hx; rw [hUj, Finset.mem_filter] at hx; exact hx
    obtain ⟨k, hk⟩ : ∃ k, k = 2 * j + 4 - h := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = 4 + 24 * (2 ^ h) ^ 2 / 2 ^ j := ⟨_, rfl⟩
    -- the sub-boxes of the block
    have himg : (Uj.image box).card ≤ 5 * Nat.fib (k + 2) := by
      have hsub : Uj.image box ⊆ (F k ×ˢ Finset.Icc (-2 : ℤ) 2).image
          (fun p : ℕ × ℤ => (p.1 : ℤ) + p.2) := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨x, hx, rfl⟩ := hi
        obtain ⟨hxU, hxj⟩ := hUjmem x hx
        have hxX := (hUmem x hxU).1
        have hc := hcen x hxX
        obtain ⟨i₀, hi₀, s, hs, hkey⟩ := centre_box hxX.1 hc
        rw [hblk] at hxj
        rw [hxj, ← hk] at hi₀
        rw [Finset.mem_image]
        exact ⟨(i₀, s), Finset.mem_product.mpr ⟨hi₀, hs⟩, by rw [hbox, hkey]⟩
      calc (Uj.image box).card
          ≤ ((F k ×ˢ Finset.Icc (-2 : ℤ) 2).image (fun p : ℕ × ℤ => (p.1 : ℤ) + p.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (F k ×ˢ Finset.Icc (-2 : ℤ) 2).card := Finset.card_image_le
        _ = (F k).card * 5 := by rw [Finset.card_product]; rfl
        _ = 5 * Nat.fib (k + 2) := by rw [TopFloor.card_F_eq, mul_comm]
    -- one sub-box
    have hfib : ∀ i ∈ Uj.image box, (Uj.filter fun x => box x = i).card ≤ 2 * R := by
      intro i _
      obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, V = Uj.filter fun x => box x = i := ⟨_, rfl⟩
      rw [← hV]
      have hVmem : ∀ x ∈ V, x ∈ Uj ∧ box x = i := by
        intro x hx; rw [hV, Finset.mem_filter] at hx; exact hx
      -- at most two centres
      have hcent : (V.image cen).card ≤ 2 := by
        by_contra hcon
        rw [not_le, Finset.two_lt_card] at hcon
        obtain ⟨Pa, hPa, Pb, hPb, Pc, hPc, hab, hac, hbc⟩ := hcon
        rw [Finset.mem_image] at hPa hPb hPc
        obtain ⟨xa, hxa, rfl⟩ := hPa
        obtain ⟨xb, hxb, rfl⟩ := hPb
        obtain ⟨xc, hxc, rfl⟩ := hPc
        obtain ⟨hxaj, hxai⟩ := hVmem xa hxa
        obtain ⟨hxbj, hxbi⟩ := hVmem xb hxb
        obtain ⟨hxcj, hxci⟩ := hVmem xc hxc
        obtain ⟨hxaU, hja⟩ := hUjmem xa hxaj
        obtain ⟨hxbU, hjb⟩ := hUjmem xb hxbj
        obtain ⟨hxcU, hjc⟩ := hUjmem xc hxcj
        obtain ⟨hXa, hna⟩ := hUmem xa hxaU
        obtain ⟨hXb, -⟩ := hUmem xb hxbU
        obtain ⟨hXc, -⟩ := hUmem xc hxcU
        have key : ∀ x y : ℝ, blk x = j → blk y = j → box x = i → box y = i →
            boxKey h (cen x).2.1 (cen x).2.2 = boxKey h (cen y).2.1 (cen y).2.2 := by
          intro x y hx1 hy1 hx2 hy2
          refine Prod.ext ?_ ?_
          · show Nat.log 2 (cen x).2.2 = Nat.log 2 (cen y).2.2
            rw [← hblk, ← hblk, hx1, hy1]
          · rw [← hbox, ← hbox, hx2, hy2]
        exact hna ⟨hXa, (cen xa).1, (cen xa).2.1, (cen xa).2.2, hcen xa hXa,
          xb, hXb, (cen xb).1, (cen xb).2.1, (cen xb).2.2, hcen xb hXb,
          xc, hXc, (cen xc).1, (cen xc).2.1, (cen xc).2.2, hcen xc hXc,
          hab, hac, hbc, key xb xa hjb hja hxbi hxai, key xc xa hjc hja hxci hxai⟩
      -- each centre carries at most `R` roots
      have hroots : ∀ P ∈ V.image cen, (V.filter fun x => cen x = P).card ≤ R := by
        intro P hP
        rw [Finset.mem_image] at hP
        obtain ⟨x₀, hx₀, rfl⟩ := hP
        obtain ⟨hx₀j, -⟩ := hVmem x₀ hx₀
        obtain ⟨hx₀U, hj₀⟩ := hUjmem x₀ hx₀j
        have hc₀ := hcen x₀ (hUmem x₀ hx₀U).1
        obtain ⟨p₁, p₂, q, hP⟩ : ∃ p₁ p₂ q, cen x₀ = (p₁, p₂, q) := ⟨_, _, _, rfl⟩
        rw [hblk, hP] at hj₀
        rw [hP] at hc₀ ⊢
        replace hc₀ : IsCentre (2 ^ h) x₀ p₁ p₂ q := hc₀
        replace hj₀ : Nat.log 2 q = j := hj₀
        have hq0 : 0 < q := by have := hc₀.q_large; omega
        have hqj : 2 ^ j ≤ q := by rw [← hj₀]; exact Nat.pow_log_le_self 2 hq0.ne'
        have hfinZ := centreRoots_finite (2 ^ h) p₁ p₂ hq0
        have hZ := centreRoots_ncard_le (2 ^ h) p₁ p₂ hq0 hc₀.prim
        have hsub : ((V.filter fun x => cen x = (p₁, p₂, q) : Finset ℝ) : Set ℝ) ⊆
            {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q} := by
          intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          obtain ⟨hxV, hxP⟩ := hx
          have hc := hcen x (hUmem x (hUjmem x (hVmem x hxV).1).1).1
          rw [hxP] at hc
          exact hc
        have h1 : (V.filter fun x => cen x = (p₁, p₂, q)).card ≤
            {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := by
          rw [← Set.ncard_coe_finset]
          exact Set.ncard_le_ncard hsub hfinZ
        refine h1.trans ?_
        obtain ⟨Z, hZdef⟩ : ∃ Z, Z = {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := ⟨_, rfl⟩
        rw [← hZdef] at hZ ⊢
        obtain ⟨Y, hY⟩ : ∃ Y, Y = 24 * (2 ^ h) ^ 2 := ⟨_, rfl⟩
        rw [← hY] at hZ
        have hZ4 : Z ≤ 4 + Y / q := by
          by_contra hcon
          have h5 : 5 + Y / q ≤ Z := by omega
          have hm := Nat.div_add_mod Y q
          have hlt := Nat.mod_lt Y hq0
          have h6 : (5 + Y / q) * q ≤ Z * q := Nat.mul_le_mul_right q h5
          nlinarith
        have hdiv : Y / q ≤ Y / 2 ^ j := Nat.div_le_div_left hqj (by positivity)
        rw [hR, ← hY]
        omega
      calc V.card ≤ R * (V.image cen).card := Finset.card_le_mul_card_image V R hroots
        _ ≤ R * 2 := Nat.mul_le_mul_left R hcent
        _ = 2 * R := by ring
    have hUjcard : Uj.card ≤ 2 * R * (5 * Nat.fib (k + 2)) :=
      (Finset.card_le_mul_card_image Uj (2 * R) hfib).trans (Nat.mul_le_mul_left _ himg)
    -- arithmetic of the block
    obtain ⟨i, hi⟩ : ∃ i, i = 2 * h + 1 - j := ⟨_, rfl⟩
    rw [← hi]
    have hij : i + j = 2 * h + 1 := by omega
    have hRle : R ≤ 16 * 2 ^ i := by
      have e : 24 * (2 ^ h) ^ 2 = 12 * 2 ^ i * 2 ^ j := by
        have : (2 ^ h) ^ 2 * 2 = 2 ^ i * 2 ^ j := by
          rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
        nlinarith
      rw [hR, e, Nat.mul_div_cancel _ (by positivity)]
      have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
      omega
    have hkk : k + 2 = 3 * h + 8 - 2 * i := by omega
    rw [hkk] at hUjcard
    calc Uj.card ≤ 2 * R * (5 * Nat.fib (3 * h + 8 - 2 * i)) := hUjcard
      _ ≤ 2 * (16 * 2 ^ i) * (5 * Nat.fib (3 * h + 8 - 2 * i)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRle)
      _ = 160 * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := by ring
  -- step C: the sum over the blocks
  have hC1 : ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1),
      160 * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) ≤
      ∑ i ∈ Finset.range h, 160 * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := by
    have hinj : Set.InjOn (fun j => 2 * h + 1 - j) (Finset.Icc (h + 2) (2 * h + 1) : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only at hab
      omega
    rw [← Finset.sum_image (f := fun i => 160 * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i))) hinj]
    refine Finset.sum_le_sum_of_subset ?_
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  calc ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1), (U.filter fun x => blk x = j).card
      ≤ ∑ j ∈ Finset.Icc (h + 2) (2 * h + 1),
          160 * (2 ^ (2 * h + 1 - j) * Nat.fib (3 * h + 8 - 2 * (2 * h + 1 - j))) :=
        Finset.sum_le_sum hB
    _ ≤ ∑ i ∈ Finset.range h, 160 * (2 ^ i * Nat.fib (3 * h + 8 - 2 * i)) := hC1
    _ = 160 * ∑ i ∈ Finset.range h, 2 ^ i * Nat.fib (3 * h + 8 - 2 * i) := by
        rw [Finset.mul_sum]
    _ ≤ 160 * (10 * Nat.fib (3 * h + 8)) :=
        Nat.mul_le_mul_left _ (fib_geom_sum h (3 * h + 8) (by omega))
    _ = 1600 * Nat.fib (3 * h + 8) := by ring

/-- **Open node: collinear crowding.**  Not proved, not cited.  The crowded shared roots at
height `2^h` number at most `C fib (3h + 8)`.

Evidence (`experiments/ruler_zero/probe26_crowd.js`, exact `IsCentre` / `boxKey` /
`crowdedRoots`, control = sub-boxes `2^s` times wider): `crowdedRoots h = ∅` for `h ≤ 9` (control
`s = 6`: 21 and 212 crowded roots at `h = 8, 9`); 18 crowded roots at `h = 10`, on the tangent
line `(7x − 4)²`.  Believed true.  Split: `TangentCrowd.collinearCrowding_of_split`; the tangent
part is a theorem (`TangentCount.tangentCrowding`), and the weakest residual is
`CrowdedK.CrowdedKCount`. -/
def CollinearCrowding : Prop :=
  ∃ C : ℕ, ∀ h : ℕ, (crowdedRoots h).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **The shared-cell count reduces to collinear crowding** (main term proved). -/
@[blueprint (title := "The shared-cell count reduces to collinear crowding")]
theorem sharedCellCount_of_collinearCrowding (hC : CollinearCrowding) : SharedCellCount := by
  obtain ⟨C, hC⟩ := hC
  refine ⟨C + 1600, fun H h hH => ?_⟩
  have hfin : (sharedRoots (2 ^ h) (3 * h + 6)).Finite :=
    (cellRoots_finite _ _).subset (sharedRoots_subset _ _)
  have h1 := Set.ncard_le_ncard (sharedRoots_mono (n := 3 * h + 6) hH) hfin
  have h2 := Set.ncard_le_ncard_sdiff_add_ncard (sharedRoots (2 ^ h) (3 * h + 6)) (crowdedRoots h)
    (hfin.subset fun x hx => hx.1)
  have h3 := uncrowded_ncard_le h
  have h4 := hC h
  calc (sharedRoots H (3 * h + 6)).ncard ≤ (sharedRoots (2 ^ h) (3 * h + 6)).ncard := h1
    _ ≤ (sharedRoots (2 ^ h) (3 * h + 6) \ crowdedRoots h).ncard + (crowdedRoots h).ncard := h2
    _ ≤ 1600 * Nat.fib (3 * h + 8) + C * Nat.fib (3 * h + 8) := Nat.add_le_add h3 h4
    _ = (C + 1600) * Nat.fib (3 * h + 8) := by ring

/-- The node is not stronger than `SharedCellCount`: the two are equivalent. -/
theorem collinearCrowding_of_sharedCellCount (hS : SharedCellCount) : CollinearCrowding := by
  obtain ⟨C, hC⟩ := hS
  refine ⟨C, fun h => ?_⟩
  have hfin : (sharedRoots (2 ^ h) (3 * h + 6)).Finite :=
    (cellRoots_finite _ _).subset (sharedRoots_subset _ _)
  have hsub : crowdedRoots h ⊆ sharedRoots (2 ^ h) (3 * h + 6) := fun x hx => hx.1
  exact (Set.ncard_le_ncard hsub hfin).trans (hC (2 ^ h) h le_rfl)

end NormalNumbers.BorelClass.PlaneCentre
