/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.Rank3K

/-!
# The ruler's endpoint by quantitative nondivergence (lane E, deep reflection lap 38)

Lane E, lap 38.

Every free-cell count of the exceptions stops at `3λ ≈ 2.083`, `λ = log₂ φ`
(`CubicCell`, `Rank3K`).  This file sets up a route to that endpoint which needs neither a
rank-three count (`Rank3K.Rank3KCount`) nor a count of plane normals near `K` (region R, the
lap-23 crux).

**The spacing depth.**  Take `16 H³ ≤ 2^n ≤ 32 H³`.  No cell has rank three
(`768 H³ 2^-n ≤ 48 < Vexc`), so a cell holding at least `Vexc h E ≈ 1600 E^λ` exceptions is a
plane cell with a normal of *fold* `E` (`LatticeK.big_exc_normal`; `FoldNormal` below), and
`excCells ⊆ foldCells` (`excCells_subset_foldCells`, proved).  The layer cake of
`LatticeK.exceptions_le_K` then needs, at each dyadic level `E`, a bound for `#foldCells H n E`.

* `E ≥ E₁ = H^((3 − 3λ)/(3 − λ)) ≈ H^0.40`: the union count `LatticeK.excCells_card_le`
  (`≲ T H³ E⁻³`) suffices: `Σ T H³ E^(λ−3) ≲ T H^(3λ)`.
* `E < E₁`: the node **`FoldTail`**: off the tangent cells, `#foldCells ≲ F E^(−λ)`.  Summed
  against `Vexc ≈ E^λ` this is `F log H`, and every exponent above `3λ` follows
  (`foldTail_mark`, the reduction).

**Why `FoldTail` should hold: quantitative nondivergence.**  Write
`ψD x ν = max (H|p₁ − q x²|) (H|p₂ − q x|) (|q|/H²)` for a dual vector `ν = (p₁, p₂, q)` and
`ψP x g = max (|a|/H) (|b|/H) (H² |a x² + b x + c|)` for a primal vector `g = (a, b, c)`: they are
the sup norms of `ν`, `g` in the unimodular lattices dual to the body
`{|a|, |b| ≤ H, |g(x)| ≤ H⁻²}` (`pair_identity`, `cross_identity`).  A fold-`E` normal at a cell is
a dual vector with `ψD ≲ 1/E` there.  Kleinbock–Margulis (Annals 1998, Thm 5.2; for Federer
measures Kleinbock–Lindenstrauss–Weiss 2004) bound the measure of `{x : some ν has ψD x ν < ε}`
by `C (ε/ρ)^α`, where `α` is the good-ness exponent of the functions `ψ_Δ`.  For the golden-mean
measure (Ahlfors `λ`-regular):
* dual vectors carry the linear coordinate `H|p₂ − q x|`: exponent `λ`;
* a primal vector with discriminant `d ≥ 1` is monotone with `|g'| ∈ [√d/2, 3√d/2]` on each
  component of `{H²|g| ≤ ρ}` (its marked set lies far inside the root gap `√d/|a|`;
  `primal_sublevel`): exponent `λ`;
* only the tangent vectors `(r x − p)²` (`d = 0`, `r² ≤ ρ H`) have exponent `λ/2`, and only on
  `|x − p/r| ≤ √ρ/(H r)`: these are the `tanCells`, `≲ (h+1) F H^(−λ/2)` of them by the spacing
  count of fractions (`tanCells_card_le`).
The KM induction applies good-ness only to subgroups marked at the points being bounded, so off
the tangent cells the exponent is `λ`.  Status of `FoldTail`: open (the KM
adaptation is the step at risk; the analytic core, `primal_sublevel`, is elementary).

**Not the lap-23 crux.**  Region R asks for the *number* of normals near `K` (an
equidistribution statement below the mean spacing, expected size `E⁻³`).  Exceptions need only
the weak tail `E^(−λ)`, because `K` already cuts a plane cell of fold `E` to `≲ E^λ`
exceptions (`LatticeK`).  For `CubicCell.CubicCellCount` (roots near `K`, no saving inside a
cell) the weak tail is not enough, and region R stays walled for that node.

**Weight.**  Calibration only (no carry; the flip is `ExceptionExponent 1 3`).  But `3λ` is the
ruler's endpoint: below it a root alone in its free cell is the single-number problem.
-/

namespace NormalNumbers.BorelClass.FoldTail

open NormalNumbers NormalNumbers.SqrtTwoRoutes NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.LatticeMark NormalNumbers.BorelClass.ExceptionCountTwo
open NormalNumbers.BorelClass.LatticeAssembly NormalNumbers.BorelClass.LatticeCap
open NormalNumbers.BorelClass.LatticeK
open Real

/-! ## The dual Veronese lattices: `ψD`, `ψP`, and the two identities -/

/-- The sup norm of the dual vector `ν = (p₁, p₂, q)` at `x` (scale `H`, depth `H⁻³`). -/
noncomputable def ψD (H : ℝ) (x : ℝ) (ν : ℤ × ℤ × ℤ) : ℝ :=
  max (H * |(ν.1 : ℝ) - ν.2.2 * x ^ 2|) (max (H * |(ν.2.1 : ℝ) - ν.2.2 * x|) (|(ν.2.2 : ℝ)| / H ^ 2))

/-- The sup norm of the primal vector `g = (a, b, c)` (the polynomial `a x² + b x + c`) at `x`. -/
noncomputable def ψP (H : ℝ) (x : ℝ) (g : ℤ × ℤ × ℤ) : ℝ :=
  max (|(g.1 : ℝ)| / H) (max (|(g.2.1 : ℝ)| / H) (H ^ 2 * |(g.1 : ℝ) * x ^ 2 + g.2.1 * x + g.2.2|))

/-- The cross product of two dual vectors, read as a primal vector (orthogonal to both). -/
def cross (ν ν' : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (ν.2.1 * ν'.2.2 - ν.2.2 * ν'.2.1, ν.2.2 * ν'.1 - ν.1 * ν'.2.2, ν.1 * ν'.2.1 - ν.2.1 * ν'.1)

/-- **Pairing identity.**  In the lattice coordinates the pairing `a p₁ + b p₂ + c q` is the dot
product of `(H(p₁ − q x²), H(p₂ − q x), q/H²)` and `(a/H, b/H, H² g(x))`. -/
theorem pair_identity {H : ℝ} (hH : H ≠ 0) (x : ℝ) (ν g : ℤ × ℤ × ℤ) :
    ((g.1 * ν.1 + g.2.1 * ν.2.1 + g.2.2 * ν.2.2 : ℤ) : ℝ) =
      H * ((ν.1 : ℝ) - ν.2.2 * x ^ 2) * ((g.1 : ℝ) / H) +
        H * ((ν.2.1 : ℝ) - ν.2.2 * x) * ((g.2.1 : ℝ) / H) +
        (ν.2.2 : ℝ) / H ^ 2 * (H ^ 2 * ((g.1 : ℝ) * x ^ 2 + g.2.1 * x + g.2.2)) := by
  push_cast
  field_simp
  ring

/-- **Cross identity.**  The coordinates of `cross ν ν'` are the cross product of the lattice
coordinates of `ν` and `ν'`; in particular the value coordinate is `H² · (cross ν ν')(x)`. -/
theorem cross_identity {H : ℝ} (hH : H ≠ 0) (x : ℝ) (ν ν' : ℤ × ℤ × ℤ) :
    ((cross ν ν').1 : ℝ) / H =
        H * ((ν.2.1 : ℝ) - ν.2.2 * x) * ((ν'.2.2 : ℝ) / H ^ 2) -
          (ν.2.2 : ℝ) / H ^ 2 * (H * ((ν'.2.1 : ℝ) - ν'.2.2 * x)) ∧
      ((cross ν ν').2.1 : ℝ) / H =
        (ν.2.2 : ℝ) / H ^ 2 * (H * ((ν'.1 : ℝ) - ν'.2.2 * x ^ 2)) -
          H * ((ν.1 : ℝ) - ν.2.2 * x ^ 2) * ((ν'.2.2 : ℝ) / H ^ 2) ∧
      H ^ 2 * (((cross ν ν').1 : ℝ) * x ^ 2 + (cross ν ν').2.1 * x + (cross ν ν').2.2) =
        H * ((ν.1 : ℝ) - ν.2.2 * x ^ 2) * (H * ((ν'.2.1 : ℝ) - ν'.2.2 * x)) -
          H * ((ν.2.1 : ℝ) - ν.2.2 * x) * (H * ((ν'.1 : ℝ) - ν'.2.2 * x ^ 2)) := by
  simp only [cross]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem abs_sub_mul_le {u v u' v' M M' : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (hu' : |u'| ≤ M')
    (hv' : |v'| ≤ M') : |u * v' - v * u'| ≤ 2 * (M * M') := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hu
  calc |u * v' - v * u'| ≤ |u * v'| + |v * u'| := abs_sub _ _
    _ = |u| * |v'| + |v| * |u'| := by rw [abs_mul, abs_mul]
    _ ≤ M * M' + M * M' := by
        gcongr
    _ = 2 * (M * M') := by ring

/-- **Two marked planes give a marked line** (`ψP (ν × ν') ≤ 2 ψD ν ψD ν'`): the flag step of
the KM induction. -/
theorem cross_marked {H : ℝ} (hH : 0 < H) (x : ℝ) (ν ν' : ℤ × ℤ × ℤ) :
    ψP H x (cross ν ν') ≤ 2 * (ψD H x ν * ψD H x ν') := by
  obtain ⟨h1, h2, h3⟩ := cross_identity hH.ne' x ν ν'
  set A₁ := H * ((ν.1 : ℝ) - ν.2.2 * x ^ 2)
  set A₂ := H * ((ν.2.1 : ℝ) - ν.2.2 * x)
  set A₃ := (ν.2.2 : ℝ) / H ^ 2
  set B₁ := H * ((ν'.1 : ℝ) - ν'.2.2 * x ^ 2)
  set B₂ := H * ((ν'.2.1 : ℝ) - ν'.2.2 * x)
  set B₃ := (ν'.2.2 : ℝ) / H ^ 2
  have hA : ψD H x ν = max |A₁| (max |A₂| |A₃|) := by
    simp only [ψD, A₁, A₂, A₃, abs_mul, abs_div, abs_of_pos hH, abs_of_pos (pow_pos hH 2)]
  have hB : ψD H x ν' = max |B₁| (max |B₂| |B₃|) := by
    simp only [ψD, B₁, B₂, B₃, abs_mul, abs_div, abs_of_pos hH, abs_of_pos (pow_pos hH 2)]
  have a1 : |A₁| ≤ ψD H x ν := by rw [hA]; exact le_max_left _ _
  have a2 : |A₂| ≤ ψD H x ν := by rw [hA]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have a3 : |A₃| ≤ ψD H x ν := by rw [hA]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have b1 : |B₁| ≤ ψD H x ν' := by rw [hB]; exact le_max_left _ _
  have b2 : |B₂| ≤ ψD H x ν' := by rw [hB]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have b3 : |B₃| ≤ ψD H x ν' := by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have e1 : |((cross ν ν').1 : ℝ)| / H = |A₂ * B₃ - A₃ * B₂| := by
    rw [← h1, abs_div, abs_of_pos hH]
  have e2 : |((cross ν ν').2.1 : ℝ)| / H = |A₃ * B₁ - A₁ * B₃| := by
    rw [← h2, abs_div, abs_of_pos hH]
  have e3 : H ^ 2 * |((cross ν ν').1 : ℝ) * x ^ 2 + (cross ν ν').2.1 * x + (cross ν ν').2.2| =
      |A₁ * B₂ - A₂ * B₁| := by
    rw [← h3, abs_mul, abs_of_pos (pow_pos hH 2)]
  simp only [ψP]
  rw [e1, e2, e3]
  refine max_le (abs_sub_mul_le a2 a3 b2 b3) (max_le ?_ (abs_sub_mul_le a1 a2 b1 b2))
  exact abs_sub_mul_le a3 a1 b3 b1

/-- **A marked plane and a marked line are orthogonal** (`|ν · g| ≤ 3 ψD ν ψP g`): once
`3 ψD ψP < 1` the integer `ν · g` vanishes. -/
theorem pair_le {H : ℝ} (hH : 0 < H) (x : ℝ) (ν g : ℤ × ℤ × ℤ) :
    |((g.1 * ν.1 + g.2.1 * ν.2.1 + g.2.2 * ν.2.2 : ℤ) : ℝ)| ≤ 3 * (ψD H x ν * ψP H x g) := by
  rw [pair_identity hH.ne' x ν g]
  set A₁ := H * ((ν.1 : ℝ) - ν.2.2 * x ^ 2)
  set A₂ := H * ((ν.2.1 : ℝ) - ν.2.2 * x)
  set A₃ := (ν.2.2 : ℝ) / H ^ 2
  set B₁ := (g.1 : ℝ) / H
  set B₂ := (g.2.1 : ℝ) / H
  set B₃ := H ^ 2 * ((g.1 : ℝ) * x ^ 2 + g.2.1 * x + g.2.2)
  have hA : ψD H x ν = max |A₁| (max |A₂| |A₃|) := by
    simp only [ψD, A₁, A₂, A₃, abs_mul, abs_div, abs_of_pos hH, abs_of_pos (pow_pos hH 2)]
  have hB : ψP H x g = max |B₁| (max |B₂| |B₃|) := by
    simp only [ψP, B₁, B₂, B₃, abs_mul, abs_div, abs_of_pos hH, abs_of_pos (pow_pos hH 2)]
  have a1 : |A₁| ≤ ψD H x ν := by rw [hA]; exact le_max_left _ _
  have a2 : |A₂| ≤ ψD H x ν := by rw [hA]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have a3 : |A₃| ≤ ψD H x ν := by rw [hA]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have b1 : |B₁| ≤ ψP H x g := by rw [hB]; exact le_max_left _ _
  have b2 : |B₂| ≤ ψP H x g := by rw [hB]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have b3 : |B₃| ≤ ψP H x g := by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hD0 : 0 ≤ ψD H x ν := le_trans (abs_nonneg _) a1
  calc |A₁ * B₁ + A₂ * B₂ + A₃ * B₃| ≤ |A₁ * B₁| + |A₂ * B₂| + |A₃ * B₃| := abs_add_three _ _ _
    _ = |A₁| * |B₁| + |A₂| * |B₂| + |A₃| * |B₃| := by
        rw [abs_mul A₁ B₁, abs_mul A₂ B₂, abs_mul A₃ B₃]
    _ ≤ ψD H x ν * ψP H x g + ψD H x ν * ψP H x g + ψD H x ν * ψP H x g :=
        add_le_add (add_le_add (mul_le_mul a1 b1 (abs_nonneg _) hD0)
          (mul_le_mul a2 b2 (abs_nonneg _) hD0)) (mul_le_mul a3 b3 (abs_nonneg _) hD0)
    _ = 3 * (ψD H x ν * ψP H x g) := by ring

/-! ## The analytic core of good-ness: a non-tangent quadratic is linear on its marked set -/

/-- **Non-tangent sublevel sets are short** (the `λ` against `λ/2` decision, analytic part).  Let
`g = a x² + b x + c` have roots `y₁ ≠ y₂` (so `g = a (x − y₁)(x − y₂)`) with `|a| (y₁ − y₂)²`
at least `1` (an integer discriminant `d ≥ 1`), and let `J ⊆ [y₁ − s, y₁ + s]`,
`s = |y₁ − y₂|/4`.  On `J` the derivative is between `|a||y₁ − y₂|/2` and `3|a||y₁ − y₂|/2`, so
`{x ∈ J : |g x| < η}` lies in an interval of length `4 η / (|a| |y₁ − y₂|)` around `y₁`.  For the
tangent `g = a (x − y₀)²` the same set has length `2 √(η/|a|)`: that is the exponent `λ/2`. -/
theorem primal_sublevel {a y₁ y₂ η x : ℝ} (ha : a ≠ 0) (hy : y₁ ≠ y₂)
    (hx : |x - y₁| ≤ |y₁ - y₂| / 4) (hg : |a * (x - y₁) * (x - y₂)| < η) :
    |x - y₁| ≤ 4 * η / (3 * (|a| * |y₁ - y₂|)) := by
  have hd : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have ha' : 0 < |a| := abs_pos.mpr ha
  have h2 : 3 * |y₁ - y₂| / 4 ≤ |x - y₂| := by
    have : |y₁ - y₂| ≤ |x - y₂| + |x - y₁| := by
      calc |y₁ - y₂| = |(x - y₂) - (x - y₁)| := by ring_nf
        _ ≤ |x - y₂| + |x - y₁| := abs_sub _ _
    linarith
  rw [abs_mul, abs_mul] at hg
  rw [le_div_iff₀ (by positivity)]
  have : |a| * |x - y₁| * (3 * |y₁ - y₂| / 4) ≤ |a| * |x - y₁| * |x - y₂| :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-! ## Cells of fold `E` and tangent cells -/

/-- A **normal of fold `E`** at the cell `k` of depth `n`: the conclusion of
`LatticeK.big_exc_normal` (a plane `(p₁, p₂, q)`, `D = p₂² − p₁ q ≠ 0`, `E q ≤ H²`,
`E |D| 2^n ≤ 64 H² q`, `2^n p₂/q` within `1/2 + 8H²/(qE)` cells of the cell's centre).  At the
spacing depth this says `ψD x ν ≲ 1/E` at the points of the cell. -/
def FoldNormal (H n k : ℕ) (E : ℝ) : Prop :=
  ∃ (q : ℕ) (p₂ D : ℤ), 0 < q ∧ E * q ≤ (H : ℝ) ^ 2 ∧ |p₂| ≤ 2 * (q : ℤ) ∧ D ≠ 0 ∧
    E * |(D : ℝ)| * 2 ^ n ≤ 64 * (H : ℝ) ^ 2 * q ∧ (q : ℤ) ∣ p₂ ^ 2 - D ∧
    |(q : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p₂| ≤ q / 2 + 8 * (H : ℝ) ^ 2 / E

open Classical in
/-- The free cells of depth `n` with a normal of fold `E`. -/
noncomputable def foldCells (H n : ℕ) (E : ℝ) : Finset ℕ :=
  (F n).filter fun k => FoldNormal H n k E

/-- The cell `k` of depth `n` lies within `16/(H r) + 2^-n` of a fraction `p/r` with
`r² ≤ 16 H`: the only places where a tangent vector `(r x − p)²` can be marked. -/
def NearTangent (H n k : ℕ) : Prop :=
  ∃ (r : ℕ) (p : ℤ), 0 < r ∧ r ^ 2 ≤ 16 * H ∧
    (H : ℝ) * |(r : ℝ) * ((k : ℝ) + 1 / 2) - 2 ^ n * p| ≤ 16 * 2 ^ n + H * r

open Classical in
/-- The free cells of depth `n` near a tangent point. -/
noncomputable def tanCells (H n : ℕ) : Finset ℕ :=
  (F n).filter fun k => NearTangent H n k

/-- **Cells with many exceptions have a fold normal** (at any depth with `16 H² ≤ 2^n`). -/
theorem excCells_subset_foldCells {H n h : ℕ} (hn : 16 * H ^ 2 ≤ 2 ^ n) (hH : H ≤ 2 ^ h)
    {E : ℝ} (hE : 64 ≤ E) (h3 : 768 * (H : ℝ) ^ 3 / 2 ^ n < Vexc h E) :
    excCells H n h E ⊆ foldCells H n E := by
  classical
  intro k hk
  unfold excCells at hk
  rw [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hk, hs⟩ := hk
  have hV : 0 < Vexc h E := by
    unfold Vexc; have : 0 ≤ E ^ lg := by positivity
    positivity
  have hne : (excPolys H n k).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast lt_of_lt_of_le hV hs
  obtain ⟨f, hf⟩ := hne
  obtain ⟨x, hx, hxk, -⟩ := (Finset.mem_filter.mp hf).2
  have hkF : k ∈ F n := hxk ▸ cell_mem_F hx n
  unfold foldCells
  rw [Finset.mem_filter]
  exact ⟨hkF, big_exc_normal hn hk hH hE h3 hs⟩

/-! ## The node and the reduction -/

set_option linter.dupNamespace false in
/-- **Quantitative nondivergence for the golden-mean set at the spacing depth (open node).**
There are `C`, `k₀` such that for `1 ≤ H ≤ 2^h`, `16 H³ ≤ 2^n ≤ 32 H³` and `E ≥ 64`, the free
cells of depth `n` with a normal of fold `E` that are not near a tangent point number at most
`C (h+1)^k₀ fib (n+2) / E^λ`, `λ = log₂ φ`.

Status: **proved** (lap 39): `FoldQND.foldTail` (constant `32 φ · 32768`, `k₀ = 0`), by a
two-level stopping-time argument on free cells of a fine depth `N` (`FoldQND.qnd_count`); axioms
at the trust base (`experiments/ruler_zero/axioms_audit_lap39.lean`).  Mechanism: Kleinbock–Margulis quantitative
nondivergence (Annals 1998, Thm 5.2; Kleinbock–Lindenstrauss–Weiss 2004 for Federer measures)
for the golden-mean measure along `x ↦ ψD x ·`, with the good-ness exponent `λ` of the linear
coordinate (dual vectors) and of non-tangent primal vectors on their marked sets
(`primal_sublevel`); `cross_marked` and `pair_le` are its flag steps (two marked planes give a
marked line; a marked plane and a marked line are orthogonal).  The tangent vectors `(r x − p)²`
are only `λ/2`-good, and only near `p/r`, `r² ≤ ρ H`: the `tanCells` are excluded.  The step at
risk is the adaptation of the KM induction to the exclusion (good-ness should be applied only to
subgroups marked at the points being bounded).  Expected truth: `≈ F E⁻³` (Lebesgue heuristic:
fold-`E` normals with `q ≈ Q` number `≈ Q²/(EH)`, each window `≈ 1/(E H Q)`), so the node asks
for a much weaker tail than equidistribution.  No probe: at `H < 1024` the conditions of
`FoldNormal` (`q ≥ E H/4`, `E ≤ 2 √H`) admit no fold `E ≥ 64` at this depth.

Implies: every exponent above `3λ` (`foldTail_mark`). -/
def FoldTail : Prop :=
  ∃ (C : ℝ) (k₀ : ℕ), ∀ H n h : ℕ, 1 ≤ H → H ≤ 2 ^ h → 16 * H ^ 3 ≤ 2 ^ n →
    2 ^ n ≤ 32 * H ^ 3 → ∀ E : ℝ, 64 ≤ E →
      ((foldCells H n E \ tanCells H n).card : ℝ) ≤
        C * ((h : ℝ) + 1) ^ k₀ * Nat.fib (n + 2) / E ^ lg

/-- **The tangent cells are few** (spacing count of fractions).  Fractions `p/r`, `r ≈ R`, are
`R⁻²`-separated, so `≲ R^(2λ)` of them lie near `K`, each with `≲ (2^n/(H R))^λ` free cells in its
window; summed over dyadic `R ≤ 4 √H` this is `≲ H^(5λ/2) ≈ F H^(−λ/2)`.

Status: open leaf (lap 38); tools `NearZeroCount.card_free_le_of_diam`. -/
theorem tanCells_card_le : ∃ C : ℝ, ∀ H n h : ℕ, 1 ≤ H → H ≤ 2 ^ h → 16 * H ^ 3 ≤ 2 ^ n →
    2 ^ n ≤ 32 * H ^ 3 →
      ((tanCells H n).card : ℝ) ≤ C * ((h : ℝ) + 1) * Nat.fib (n + 2) / (H : ℝ) ^ (lg / 2) := by
  sorry

/-- **The reduction: `FoldTail` gives every exponent above `3λ`.**  Depth `16 H³ ≤ 2^n ≤ 32 H³`;
layer cake of `exceptions_le_K` at the levels `E₀ 2^j`; levels below
`E₁ = H^((3 − 3λ)/(3 − λ))` by `excCells_subset_foldCells`, `FoldTail` and `tanCells_card_le`
(`E₁^λ = H^0.277 < H^(λ/2)`), levels above by `excCells_card_le` (`T H³ E^(λ−3)`), the divisor
bound `T ≤ C H^δ`.

Status: open leaf (lap 38) (plumbing from proved pieces). -/
theorem foldTail_mark (hF : FoldTail) {p q : ℕ} (hq : 0 < q) (hpq : 3 * (q : ℝ) * lg < p) :
    ExceptionExponent p q := by
  sorry

end NormalNumbers.BorelClass.FoldTail
