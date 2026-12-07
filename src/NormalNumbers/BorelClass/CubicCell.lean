/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.ExceptionCountTwo
import NormalNumbers.BorelClass.TopFloor

/-!
# The ruler's next mark: cells of depth `3 log₂ H` (node, implication, structure)

Lane E, laps 22–23; see `ExceptionCount.lean` (first mark
`2.7`) and `ExceptionCountTwo.lean` (second mark `2.4`, really `1 + 2 log₂ φ ≈ 2.389`).

A free-cell count bounds the exceptions of height `≤ H` by the irrational roots of height `≤ H`
whose dyadic cell of some depth `n` is `11`-free.  With about `H³` roots, cells of depth
`3 log₂ H` are occupied `O(1)` times on average, and the count there is `fib (3 log₂ H) ≈
H^(3 log₂ φ)`, exponent `≈ 2.083`.  Deeper cells cannot help a cell count (occupied cells are
bounded only by all free cells), so `3 log₂ φ` is where free-cell counting stops.

* `cellRoots H n`, `cellRoots_finite`, `exceptions_subset_cellRoots`.
* **`CubicCellCount`** (open node): `#cellRoots H (3h + 6) ≤ C fib (3h + 8)` for `H ≤ 2^h`.
* `equidistributionMark_of_cubicCellCount`: the node gives `ExceptionCount.EquidistributionMark`
  (exponent `2.1`).
* `coplanar_of_same_cell`: three polynomials of height `≤ H` with roots in one cell of depth `n`,
  `12 H³ < 2^n`, have linearly dependent coefficient vectors (`det_eq_zero_of_close`).
* `cellRoots_ncard_le`: `#cellRoots H n ≤ fib (n + 2) + #sharedRoots H n` (a root alone in its cell
  is charged to the cell); so `CubicCellCount` follows from the open node **`SharedCellCount`**
  about roots that share their cell (`cubicCellCount_of_sharedCellCount`), and each shared cell
  carries a pair with a small nonzero resultant (`shared_pair`).
* `jacobian_disc_bound`, `jacobian_disc_ne_zero`: for two polynomials `f₁, f₂` with roots `δ`
  apart, the cross product `n = f₁ × f₂` satisfies `|n₂² − n₁ n₃| ≤ 9 H⁴ δ² + 18 H⁴ δ`, and
  `n₂² − n₁ n₃ ≠ 0` when `f₁` has an irrational root and `f₂` is not proportional to `f₁`.
  (`n₂² − n₁ n₃` is the resultant of `f₁, f₂`, and `n₃ x² − 2 n₂ x + n₁ = f₁' f₂ − f₁ f₂'` is
  their Jacobian; it has a small value and a small derivative at the root.)

**What the structure says about the crux.**  At depth `n = 3h + 6` a cell holding one root is
charged to the cell, so single-root cells cost at most `fib (n + 2)` (`cellRoots_ncard_le`).  A cell holding two roots
has its polynomials in one plane of `ℤ³` (coplanarity), and the plane's normal `n` is an integer
point with `|n| ≤ 2H²` on a quadric `n₂² − n₁ n₃ = D`, `D ≠ 0`, `|D| ≲ H` (Jacobian lemmas), whose
centre `n₂ / n₃` lies within `O(1 / (H n₃))` of the cell.  The centres are roots `ν / m` of
`ν² ≡ D (mod m)`.  Distinct fractions with `m ≤ H` are farther apart than the window, so those
normals are counted by separation, as in lap 22; for `H < m ≤ 2H²` a window holds up to `m / H`
fractions, and bounding the free ones needs the distribution of roots of quadratic congruences
at scale `1 / (H m)` over the golden-mean Cantor set (a Hooley / Duke–Friedlander–Iwaniec type
question at a much finer scale than those theorems).  No elementary mechanism is known.

*Superseded in part (laps 24–29).*  Most of that count needs no congruence input:
`PlaneCentre.uncrowded_ncard_le` bounds the roots whose sub-box holds at most two centres by a
lattice argument (three centres in a sub-box are collinear), `TangentCount.tangentCrowding`
counts the crowding on tangent lines at rational points, and `CrowdedK.uncrowdedK_ncard_le`
allows any fixed number `K` of centres per sub-box.  The residual is the node
`CrowdedK.CrowdedKCount`; review lap 29 locates its hard part (paper) in lines with leading
coefficient in `[H^0.7, H/4K]`, where the congruence count above returns, restricted to a
sub-family.

**Weight.**  Calibration only.  `CubicCellCount` reads digits, consumes no carry and runs in
characteristic 2, so it cannot pass the sibling exponent `3/2` (`CharTwoCount`); the target is
`1/3` (`ExceptionCount.allQuadHit_iff_exceptionExponent`).
-/

namespace NormalNumbers.BorelClass.CubicCell

open NormalNumbers
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.ExceptionCount
open NormalNumbers.BorelClass.ExceptionCountTwo

/-! ## Roots with a free cell -/

/-- An irrational root in `(0, 1)` of a quadratic of height `≤ H` whose dyadic cell of depth `n`
is `11`-free (the first `n` binary digits have no `11`). -/
def CellRoot (H n : ℕ) (x : ℝ) : Prop :=
  Irrational x ∧ 0 < x ∧ x < 1 ∧ ⌊(2 : ℝ) ^ n * x⌋₊ ∈ F n ∧
    ∃ a b c : ℤ, a ≠ 0 ∧ |a| ≤ H ∧ |b| ≤ H ∧ |c| ≤ H ∧ a * x ^ 2 + b * x + c = 0

/-- The roots of height `≤ H` with a free cell of depth `n`. -/
def cellRoots (H n : ℕ) : Set ℝ := {x | CellRoot H n x}

theorem cellRoots_finite (H n : ℕ) : (cellRoots H n).Finite := by
  let B : Set (ℤ × ℤ × ℤ) := ↑(QuadTail.box H)
  have hB : B.Finite := Finset.finite_toSet _
  refine (hB.biUnion fun t _ => (Set.finite_singleton
    (QuadTail.rootM t.1 t.2.1 t.2.2)).insert (QuadTail.rootP t.1 t.2.1 t.2.2)).subset ?_
  intro x hx
  obtain ⟨_, _, _, _, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx
  have ht : (a, b, c) ∈ B := by
    simp only [B, QuadTail.box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    rw [abs_le] at ha hb hc
    exact ⟨ha, hb, hc⟩
  simp only [Set.mem_iUnion]
  refine ⟨(a, b, c), ⟨ht, ?_⟩⟩
  rcases QuadTail.root_cases a b c ha0 x hroot with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))

/-- Every exception has a free cell at every depth. -/
theorem exceptions_subset_cellRoots (H n : ℕ) : exceptions H ⊆ cellRoots H n := by
  intro x hx
  have hx' : IsException H x := hx
  obtain ⟨hirr, hx0, hx1, -, habc⟩ := hx'
  exact ⟨hirr, hx0, hx1, cell_mem_F hx n, habc⟩

/-! ## The node and what it gives -/

/-- **Open node: the free-cell count at depth `3 log₂ H`.**  Not proved, not cited.

For `H ≤ 2^h`, the irrational roots of height `≤ H` whose first `3h + 6` binary digits have no
`11` number at most `C fib (3h + 8)` (that is `O(H^(3 log₂ φ))`, exponent `≈ 2.083`).

Evidence: `experiments/ruler_zero/probe23_cube.py` (exact integer square roots, primitive
triples, `|a|, |b|, |c| ≤ H = 2^h`, `a > 0`): roots with a free cell over `fib (3h + 8)` are
`0.0080, 0.0100, 0.0118, 0.0129, 0.0140, 0.0149` at `h = 2..7`, with increments shrinking; the
control with random cells of the same number gives `0.0155` at `h = 7` (`7971` against `7649`),
so the free cells are not favoured.  (`probe22_cube.py` counted the multiples `k (a, b, c)` as
well; that inflated its counts and made single cells look crowded.)  Not tested beyond `h = 7`.

Conjectural, through `cubicCellCount_of_sharedCellCount`: the root alone in its cell costs
at most the free cells, and the shared roots are `16` of `7649` at `h = 7`.  An elementary proof
is not in sight: the shared cells reduce to the fine-scale distribution of
roots of `ν² ≡ D (mod m)`, `m ≤ 2H²`, `|D| ≲ H` (module docstring; `shared_pair`,
`coplanar_of_same_cell`).  If `AllQuadHit` holds this node is still open: it counts cells, not
exceptions.

What it implies: `equidistributionMark_of_cubicCellCount`.  What it cannot imply: anything below
`3/2`, since the same count runs in characteristic 2 (`CharTwoCount`). -/
def CubicCellCount : Prop :=
  ∃ C : ℕ, ∀ H h : ℕ, H ≤ 2 ^ h → (cellRoots H (3 * h + 6)).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **The node gives the equidistribution mark `2.1`.** -/
@[blueprint (title := "The cubic free-cell count gives the ruler's mark 2.1")]
theorem equidistributionMark_of_cubicCellCount (hC : CubicCellCount) : EquidistributionMark := by
  obtain ⟨C, hC⟩ := hC
  show ExceptionExponent 21 10
  refine ⟨C ^ 10 * 1024 * 2 ^ 63, fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · rw [exceptions_zero]; simp
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = Nat.log 2 H + 1 := ⟨_, rfl⟩
  have h1 : H ≤ 2 ^ h := by rw [hh]; exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have h2 : 2 ^ h ≤ 2 * H := by
    have := Nat.pow_log_le_self 2 (show H ≠ 0 by omega)
    rw [hh, pow_succ]; omega
  have hA : (exceptions H).ncard ≤ C * Nat.fib (3 * h + 8) :=
    (Set.ncard_le_ncard (exceptions_subset_cellRoots H _) (cellRoots_finite H _)).trans
      (hC H h h1)
  have hF := fib_pow_ten_le (3 * h + 6)
  have h128 : 128 ^ (3 * h + 6) ≤ 2 ^ 42 * (2 * H) ^ 21 := by
    have e : (128 : ℕ) ^ (3 * h + 6) = 2 ^ 42 * (2 ^ h) ^ 21 := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 21)
  calc (exceptions H).ncard ^ 10
      ≤ (C * Nat.fib (3 * h + 8)) ^ 10 := Nat.pow_le_pow_left hA 10
    _ = C ^ 10 * Nat.fib (3 * h + 6 + 2) ^ 10 := by ring
    _ ≤ C ^ 10 * (1024 * 128 ^ (3 * h + 6)) := Nat.mul_le_mul_left _ hF
    _ ≤ C ^ 10 * (1024 * (2 ^ 42 * (2 * H) ^ 21)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h128)
    _ = C ^ 10 * 1024 * 2 ^ 63 * H ^ 21 := by ring

/-! ## Structure of a cell at depth `3 log₂ H`: coplanarity -/

/-- `|a s + b| ≤ 3H` for `|a|, |b| ≤ H` and `0 ≤ s ≤ 2`. -/
theorem lin_bound {H : ℕ} {a b : ℤ} (ha : |a| ≤ (H : ℤ)) (hb : |b| ≤ (H : ℤ)) {s : ℝ}
    (hs0 : 0 ≤ s) (hs2 : s ≤ 2) : |(a : ℝ) * s + b| ≤ 3 * H := by
  have haR : |(a : ℝ)| ≤ H := by exact_mod_cast ha
  have hbR : |(b : ℝ)| ≤ H := by exact_mod_cast hb
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  calc |(a : ℝ) * s + b| ≤ |(a : ℝ) * s| + |(b : ℝ)| := abs_add_le _ _
    _ = |(a : ℝ)| * s + |(b : ℝ)| := by rw [abs_mul, abs_of_nonneg hs0]
    _ ≤ H * 2 + H := by gcongr
    _ = 3 * H := by ring

/-- The value at `x₁` of a polynomial with a root `x₂` near `x₁`. -/
theorem value_bound {H : ℕ} {δ : ℝ} {a b c : ℤ} (ha : |a| ≤ (H : ℤ)) (hb : |b| ≤ (H : ℤ))
    {x₁ x₂ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1)
    (hr : (a : ℝ) * x₂ ^ 2 + b * x₂ + c = 0) (hd : |x₂ - x₁| ≤ δ) :
    |(a : ℝ) * x₁ ^ 2 + b * x₁ + c| ≤ δ * (3 * H) := by
  have e : (a : ℝ) * x₁ ^ 2 + b * x₁ + c = (x₁ - x₂) * ((a : ℝ) * (x₁ + x₂) + b) := by
    linear_combination hr
  rw [e, abs_mul, abs_sub_comm]
  exact mul_le_mul hd (lin_bound ha hb (by linarith) (by linarith)) (abs_nonneg _)
    ((abs_nonneg _).trans hd)

/-- **Coplanarity, real form.**  Three polynomials of height `≤ H` (only `a`, `b` are bounded)
with roots in `[0, 1]` within `δ` of the first root, `12 H³ δ < 1`: their coefficient vectors are
linearly dependent. -/
theorem det_eq_zero_of_close {H : ℕ} {δ : ℝ} (hδ : 12 * (H : ℝ) ^ 3 * δ < 1)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : |a₁| ≤ (H : ℤ)) (hb₁ : |b₁| ≤ (H : ℤ)) (ha₂ : |a₂| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ))
    (ha₃ : |a₃| ≤ (H : ℤ)) (hb₃ : |b₃| ≤ (H : ℤ))
    {x₁ x₂ x₃ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1)
    (h₃0 : 0 ≤ x₃) (h₃1 : x₃ ≤ 1)
    (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a₂ : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0)
    (hr₃ : (a₃ : ℝ) * x₃ ^ 2 + b₃ * x₃ + c₃ = 0)
    (hd₂ : |x₂ - x₁| ≤ δ) (hd₃ : |x₃ - x₁| ≤ δ) :
    Matrix.det !![a₁, b₁, c₁; a₂, b₂, c₂; a₃, b₃, c₃] = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℤ, D = a₁ * (b₂ * c₃ - b₃ * c₂) - b₁ * (a₂ * c₃ - a₃ * c₂) +
      c₁ * (a₂ * b₃ - a₃ * b₂) := ⟨_, rfl⟩
  have hdet : Matrix.det !![a₁, b₁, c₁; a₂, b₂, c₂; a₃, b₃, c₃] = D := by
    rw [Matrix.det_fin_three, hD]
    simp
    ring
  rw [hdet]
  have hu := value_bound ha₂ hb₂ h₁0 h₁1 h₂0 h₂1 hr₂ hd₂
  have hv := value_bound ha₃ hb₃ h₁0 h₁1 h₃0 h₃1 hr₃ hd₃
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂ := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v : ℝ, v = (a₃ : ℝ) * x₁ ^ 2 + b₃ * x₁ + c₃ := ⟨_, rfl⟩
  rw [← hu'] at hu
  rw [← hv'] at hv
  have hDR : (D : ℝ) = a₁ * (b₂ * v - b₃ * u) - b₁ * (a₂ * v - a₃ * u) := by
    rw [hD, hu', hv']
    push_cast
    linear_combination ((a₂ : ℝ) * b₃ - a₃ * b₂) * hr₁
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have A₁ : |(a₁ : ℝ)| ≤ H := by exact_mod_cast ha₁
  have B₁ : |(b₁ : ℝ)| ≤ H := by exact_mod_cast hb₁
  have A₂ : |(a₂ : ℝ)| ≤ H := by exact_mod_cast ha₂
  have B₂ : |(b₂ : ℝ)| ≤ H := by exact_mod_cast hb₂
  have A₃ : |(a₃ : ℝ)| ≤ H := by exact_mod_cast ha₃
  have B₃ : |(b₃ : ℝ)| ≤ H := by exact_mod_cast hb₃
  have hpair : ∀ p q : ℝ, |p| ≤ H → |q| ≤ H → |p * v - q * u| ≤ 2 * (H * (δ * (3 * H))) := by
    intro p q hp hq
    calc |p * v - q * u| ≤ |p * v| + |q * u| := abs_sub _ _
      _ = |p| * |v| + |q| * |u| := by rw [abs_mul, abs_mul]
      _ ≤ H * (δ * (3 * H)) + H * (δ * (3 * H)) := by gcongr
      _ = 2 * (H * (δ * (3 * H))) := by ring
  have hbound : |(D : ℝ)| < 1 := by
    rw [hDR]
    calc |(a₁ : ℝ) * (b₂ * v - b₃ * u) - b₁ * (a₂ * v - a₃ * u)|
        ≤ |(a₁ : ℝ) * (b₂ * v - b₃ * u)| + |(b₁ : ℝ) * (a₂ * v - a₃ * u)| := abs_sub _ _
      _ = |(a₁ : ℝ)| * |(b₂ : ℝ) * v - b₃ * u| + |(b₁ : ℝ)| * |(a₂ : ℝ) * v - a₃ * u| := by
          rw [abs_mul, abs_mul]
      _ ≤ H * (2 * (H * (δ * (3 * H)))) + H * (2 * (H * (δ * (3 * H)))) := by
          gcongr
          · exact hpair _ _ B₂ B₃
          · exact hpair _ _ A₂ A₃
      _ = 12 * (H : ℝ) ^ 3 * δ := by ring
      _ < 1 := hδ
  have : |D| < 1 := by exact_mod_cast hbound
  exact Int.abs_lt_one_iff.mp this

/-- Two points of `(0, 1)` in one dyadic cell of depth `n` are less than `2^-n` apart. -/
theorem abs_sub_le_of_same_cell {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) {n : ℕ}
    (hc : ⌊(2 : ℝ) ^ n * x⌋₊ = ⌊(2 : ℝ) ^ n * y⌋₊) : |y - x| ≤ 1 / 2 ^ n := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * x by positivity)
  have h2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have h3 := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ n * y by positivity)
  have h4 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * y)
  rw [hc] at h1 h2
  rw [le_div_iff₀ hp]
  have e : |y - x| * 2 ^ n = |2 ^ n * y - 2 ^ n * x| := by
    rw [← mul_sub, abs_mul, abs_of_pos hp, mul_comm]
  rw [e, abs_le]
  constructor <;> linarith

/-- **Coplanarity of a cell.**  Three polynomials of height `≤ H` with roots in `[0, 1)` in one
dyadic cell of depth `n`, `12 H³ < 2^n`, have linearly dependent coefficient vectors: the
polynomials with a root in one cell of depth `3 log₂ H + 4` span at most a plane of `ℤ³`. -/
@[blueprint (title := "Polynomials of height H with roots in one cell of depth 3 log2 H + 4 are coplanar")]
theorem coplanar_of_same_cell {H n : ℕ} (hn : 12 * H ^ 3 < 2 ^ n)
    {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℤ}
    (ha₁ : |a₁| ≤ (H : ℤ)) (hb₁ : |b₁| ≤ (H : ℤ)) (ha₂ : |a₂| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ))
    (ha₃ : |a₃| ≤ (H : ℤ)) (hb₃ : |b₃| ≤ (H : ℤ))
    {x₁ x₂ x₃ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ < 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ < 1)
    (h₃0 : 0 ≤ x₃) (h₃1 : x₃ < 1)
    (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a₂ : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0)
    (hr₃ : (a₃ : ℝ) * x₃ ^ 2 + b₃ * x₃ + c₃ = 0)
    (hc₂ : ⌊(2 : ℝ) ^ n * x₁⌋₊ = ⌊(2 : ℝ) ^ n * x₂⌋₊)
    (hc₃ : ⌊(2 : ℝ) ^ n * x₁⌋₊ = ⌊(2 : ℝ) ^ n * x₃⌋₊) :
    Matrix.det !![a₁, b₁, c₁; a₂, b₂, c₂; a₃, b₃, c₃] = 0 := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hδ : 12 * (H : ℝ) ^ 3 * (1 / 2 ^ n) < 1 := by
    rw [mul_one_div, div_lt_one hp]
    exact_mod_cast hn
  exact det_eq_zero_of_close hδ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ h₁0 h₁1.le h₂0 h₂1.le h₃0 h₃1.le
    hr₁ hr₂ hr₃ (abs_sub_le_of_same_cell h₁0 h₂0 hc₂) (abs_sub_le_of_same_cell h₁0 h₃0 hc₃)

/-! ## Two roots in one cell: the Jacobian and the resultant -/

/-- **The resultant of two close roots is small.**  For `f₁ = (a₁, b₁, c₁)`, `f₂ = (a₂, b₂, c₂)`
of height `≤ H` (only `a`, `b` are bounded) with roots `x₁, x₂ ∈ [0, 1]`, `|x₂ − x₁| ≤ δ`, the
cross product `n = (b₁c₂ − b₂c₁, c₁a₂ − c₂a₁, a₁b₂ − a₂b₁)` has `|n₂² − n₁ n₃| ≤ 9 H⁴ δ² + 18 H⁴ δ`.
(`n₂² − n₁ n₃` is the resultant; the Jacobian `n₃ x² − 2 n₂ x + n₁ = f₁' f₂ − f₁ f₂'` has value
`f₁'(x₁) f₂(x₁)` and derivative `2 a₁ f₂(x₁)` at `x₁`, and four times the resultant is
`J'² − 4 n₃ J`.) -/
theorem jacobian_disc_bound {H : ℕ} {δ : ℝ} {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ}
    (ha₁ : |a₁| ≤ (H : ℤ)) (hb₁ : |b₁| ≤ (H : ℤ)) (ha₂ : |a₂| ≤ (H : ℤ)) (hb₂ : |b₂| ≤ (H : ℤ))
    {x₁ x₂ : ℝ} (h₁0 : 0 ≤ x₁) (h₁1 : x₁ ≤ 1) (h₂0 : 0 ≤ x₂) (h₂1 : x₂ ≤ 1)
    (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0) (hr₂ : (a₂ : ℝ) * x₂ ^ 2 + b₂ * x₂ + c₂ = 0)
    (hd : |x₂ - x₁| ≤ δ) :
    |((((c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) : ℤ)) : ℝ)| ≤
      9 * (H : ℝ) ^ 4 * δ ^ 2 + 18 * (H : ℝ) ^ 4 * δ := by
  have hu := value_bound ha₂ hb₂ h₁0 h₁1 h₂0 h₂1 hr₂ hd
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, u = (a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂ := ⟨_, rfl⟩
  rw [← hu'] at hu
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have A₁ : |(a₁ : ℝ)| ≤ H := by exact_mod_cast ha₁
  have B₁ : |(b₁ : ℝ)| ≤ H := by exact_mod_cast hb₁
  have A₂ : |(a₂ : ℝ)| ≤ H := by exact_mod_cast ha₂
  have B₂ : |(b₂ : ℝ)| ≤ H := by exact_mod_cast hb₂
  -- the identity: resultant = a₁² u² − n₃ f₁'(x₁) u on f₁(x₁) = 0
  have hid : ((((c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) : ℤ)) : ℝ) =
      (a₁ : ℝ) ^ 2 * u ^ 2 - ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u := by
    rw [hu']
    push_cast
    linear_combination
      ((a₂ : ℝ) ^ 2 * ((a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁) -
        2 * a₁ * a₂ * ((a₂ : ℝ) * x₁ ^ 2 + b₂ * x₁ + c₂) +
        ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₂ : ℝ) * (2 * x₁) + b₂)) * hr₁
  rw [hid]
  have hn3 : |(a₁ : ℝ) * b₂ - a₂ * b₁| ≤ 2 * H ^ 2 := by
    calc |(a₁ : ℝ) * b₂ - a₂ * b₁| ≤ |(a₁ : ℝ) * b₂| + |(a₂ : ℝ) * b₁| := abs_sub _ _
      _ = |(a₁ : ℝ)| * |(b₂ : ℝ)| + |(a₂ : ℝ)| * |(b₁ : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by gcongr
      _ = 2 * H ^ 2 := by ring
  have hd1 : |(a₁ : ℝ) * (2 * x₁) + b₁| ≤ 3 * H := lin_bound ha₁ hb₁ (by linarith) (by linarith)
  calc |(a₁ : ℝ) ^ 2 * u ^ 2 - ((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u|
      ≤ |(a₁ : ℝ) ^ 2 * u ^ 2| + |((a₁ : ℝ) * b₂ - a₂ * b₁) * ((a₁ : ℝ) * (2 * x₁) + b₁) * u| :=
        abs_sub _ _
    _ = |(a₁ : ℝ)| ^ 2 * |u| ^ 2 +
        |(a₁ : ℝ) * b₂ - a₂ * b₁| * |(a₁ : ℝ) * (2 * x₁) + b₁| * |u| := by
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]
    _ ≤ (H : ℝ) ^ 2 * (δ * (3 * H)) ^ 2 + 2 * H ^ 2 * (3 * H) * (δ * (3 * H)) := by
        gcongr
    _ = 9 * (H : ℝ) ^ 4 * δ ^ 2 + 18 * (H : ℝ) ^ 4 * δ := by ring

/-- **The resultant is not zero.**  If `f₁` has leading coefficient `a₁ ≠ 0` and an irrational
root, and `f₂` is not proportional to `f₁` (the cross product `n` is not zero), then
`n₂² − n₁ n₃ ≠ 0`: otherwise `n` is proportional to `(r², r, 1)` with `r = n₂ / n₃` rational,
and `f₁ ⊥ n` makes `r` a root of `f₁`, so both roots of `f₁` are rational. -/
theorem jacobian_disc_ne_zero {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} (ha₁ : a₁ ≠ 0) {x₁ : ℝ}
    (hirr : Irrational x₁) (hr₁ : (a₁ : ℝ) * x₁ ^ 2 + b₁ * x₁ + c₁ = 0)
    (hn : ¬ (b₁ * c₂ - b₂ * c₁ = 0 ∧ c₁ * a₂ - c₂ * a₁ = 0 ∧ a₁ * b₂ - a₂ * b₁ = 0)) :
    (c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) ≠ 0 := by
  obtain ⟨n₁, hn₁⟩ : ∃ m : ℤ, m = b₁ * c₂ - b₂ * c₁ := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ m : ℤ, m = c₁ * a₂ - c₂ * a₁ := ⟨_, rfl⟩
  obtain ⟨n₃, hn₃⟩ : ∃ m : ℤ, m = a₁ * b₂ - a₂ * b₁ := ⟨_, rfl⟩
  rw [← hn₁, ← hn₂, ← hn₃] at hn ⊢
  have horth : a₁ * n₁ + b₁ * n₂ + c₁ * n₃ = 0 := by rw [hn₁, hn₂, hn₃]; ring
  intro hD
  by_cases h3 : n₃ = 0
  · rw [h3, mul_zero, sub_zero] at hD
    have h2 : n₂ = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hD
    rw [h2, h3] at horth
    simp only [mul_zero, add_zero] at horth
    have h1 : n₁ = 0 := (mul_eq_zero.mp horth).resolve_left ha₁
    exact hn ⟨h1, h2, h3⟩
  · have hn3R : (n₃ : ℝ) ≠ 0 := by exact_mod_cast h3
    have hDR : (n₂ : ℝ) ^ 2 = n₁ * n₃ := by
      have : n₂ ^ 2 = n₁ * n₃ := sub_eq_zero.mp hD
      exact_mod_cast this
    have horthR : (a₁ : ℝ) * n₁ + b₁ * n₂ + c₁ * n₃ = 0 := by exact_mod_cast horth
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (n₂ : ℝ) / n₃ := ⟨_, rfl⟩
    have hrn : r * n₃ = n₂ := by rw [hr]; exact div_mul_cancel₀ _ hn3R
    have hq : (a₁ : ℝ) * r ^ 2 + b₁ * r + c₁ = 0 := by
      have e : ((a₁ : ℝ) * r ^ 2 + b₁ * r + c₁) * (n₃ : ℝ) ^ 2 = 0 := by
        have e2 : ((a₁ : ℝ) * r ^ 2 + b₁ * r + c₁) * (n₃ : ℝ) ^ 2 =
            a₁ * (r * n₃) ^ 2 + b₁ * (r * n₃) * n₃ + c₁ * n₃ ^ 2 := by ring
        rw [e2, hrn]
        linear_combination (a₁ : ℝ) * hDR + (n₃ : ℝ) * horthR
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hn3R
    have hfac : (x₁ - r) * ((a₁ : ℝ) * (x₁ + r) + b₁) = 0 := by
      linear_combination hr₁ - hq
    have ha₁R : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha₁
    rcases mul_eq_zero.mp hfac with h | h
    · apply hirr
      refine ⟨(n₂ : ℚ) / n₃, ?_⟩
      rw [show x₁ = r by linarith, hr]
      push_cast
      ring
    · apply hirr
      refine ⟨-(b₁ : ℚ) / a₁ - (n₂ : ℚ) / n₃, ?_⟩
      have hx : x₁ = -(b₁ : ℝ) / a₁ - r := by
        rw [eq_sub_iff_add_eq, eq_div_iff ha₁R]
        linear_combination h
      rw [hx, hr]
      push_cast
      ring

/-! ## The reduction to shared cells -/

/-- The roots of `cellRoots H n` that share their cell of depth `n` with another root. -/
def sharedRoots (H n : ℕ) : Set ℝ :=
  {x | x ∈ cellRoots H n ∧ ∃ y ∈ cellRoots H n, y ≠ x ∧ ⌊(2 : ℝ) ^ n * y⌋₊ = ⌊(2 : ℝ) ^ n * x⌋₊}

theorem sharedRoots_subset (H n : ℕ) : sharedRoots H n ⊆ cellRoots H n := fun _ hx => hx.1

/-- **Single-root cells are free of charge.**  A root alone in its cell is charged to the cell,
so `#cellRoots H n ≤ fib (n + 2) + #sharedRoots H n`. -/
theorem cellRoots_ncard_le (H n : ℕ) :
    (cellRoots H n).ncard ≤ Nat.fib (n + 2) + (sharedRoots H n).ncard := by
  have hfin := cellRoots_finite H n
  have hsplit := Set.ncard_sdiff_add_ncard_of_subset (sharedRoots_subset H n) hfin
  have hsingle : (cellRoots H n \ sharedRoots H n).ncard ≤ Nat.fib (n + 2) := by
    rw [← TopFloor.card_F_eq n, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun x => ⌊(2 : ℝ) ^ n * x⌋₊) ?_ ?_
    · intro x hx
      exact Finset.mem_coe.mpr hx.1.2.2.2.1
    · intro x hx x' hx' hxx'
      by_contra hne
      exact hx.2 ⟨hx.1, x', hx'.1, Ne.symm hne, hxx'.symm⟩
  omega

/-- **Open node: the shared-cell count at depth `3 log₂ H`** (the crux of `CubicCellCount`).
Not proved, not cited.  For `H ≤ 2^h`, the roots of height `≤ H` with a free cell of depth
`3h + 6` that hold another such root number at most `C fib (3h + 8)`.

Evidence: `experiments/ruler_zero/probe23_cube.py` (primitive triples, exact): at `h = 2..7`
there are `0, 0, 0, 0, 6, 16` such roots (`8` cells at `h = 7`, against `7649` roots with a free
cell and `fib 29 = 514229`); the random-cell control has `0, 0, 0, 0, 2, 22`.  Each shared pair
carries a nonzero resultant of size `O(H)` (`shared_pair`), which needs leading coefficients and
discriminants near their maxima; that is why the pairs are rare.

Conjectural.  Mechanism for a proof: none known.  The pairs are integer points on
`n₂² − n₁ n₃ = D`, `0 < |D| ≲ H`, `|n| ≤ 2H²`, and counting the ones whose centre `n₂ / n₃` lies
near a free cell is a fine-scale question about roots of `ν² ≡ D (mod m)` (module docstring).
Implies `CubicCellCount` (`cubicCellCount_of_sharedCellCount`). -/
def SharedCellCount : Prop :=
  ∃ C : ℕ, ∀ H h : ℕ, H ≤ 2 ^ h → (sharedRoots H (3 * h + 6)).ncard ≤ C * Nat.fib (3 * h + 8)

/-- **The crux is the shared cells.** -/
@[blueprint (title := "The cubic free-cell count reduces to the cells holding two roots")]
theorem cubicCellCount_of_sharedCellCount (hS : SharedCellCount) : CubicCellCount := by
  obtain ⟨C, hC⟩ := hS
  refine ⟨C + 1, fun H h hH => ?_⟩
  have h1 := cellRoots_ncard_le H (3 * h + 6)
  have h2 := hC H h hH
  have e : 3 * h + 6 + 2 = 3 * h + 8 := by omega
  rw [e] at h1
  calc (cellRoots H (3 * h + 6)).ncard
      ≤ Nat.fib (3 * h + 8) + (sharedRoots H (3 * h + 6)).ncard := h1
    _ ≤ Nat.fib (3 * h + 8) + C * Nat.fib (3 * h + 8) := Nat.add_le_add_left h2 _
    _ = (C + 1) * Nat.fib (3 * h + 8) := by ring

/-- **A shared cell carries a pair with a small nonzero resultant.**  If `x` shares its cell of
depth `n` with another root and `H < 2^n`, then `x` is a root of `f₁ = (a₁, b₁, c₁)` and some
`f₂ = (a₂, b₂, c₂)` of height `≤ H` has a root in the same cell, with resultant
`n₂² − n₁ n₃` (of `n = f₁ × f₂`) a nonzero integer of absolute value at most
`9 H⁴ 4^-n + 18 H⁴ 2^-n`.  (The two roots cannot be the two roots of one polynomial: those are
at least `1/H` apart.) -/
theorem shared_pair {H n : ℕ} (hn : H < 2 ^ n) {x : ℝ} (hx : x ∈ sharedRoots H n) :
    ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℤ, |a₁| ≤ (H : ℤ) ∧ |b₁| ≤ (H : ℤ) ∧ |a₂| ≤ (H : ℤ) ∧
      |b₂| ≤ (H : ℤ) ∧ (a₁ : ℝ) * x ^ 2 + b₁ * x + c₁ = 0 ∧
      (c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) ≠ 0 ∧
      |((((c₁ * a₂ - c₂ * a₁) ^ 2 - (b₁ * c₂ - b₂ * c₁) * (a₁ * b₂ - a₂ * b₁) : ℤ)) : ℝ)| ≤
        9 * (H : ℝ) ^ 4 * (1 / 2 ^ n) ^ 2 + 18 * (H : ℝ) ^ 4 * (1 / 2 ^ n) := by
  obtain ⟨hxc, y, hyc, hyx, hcell⟩ := hx
  obtain ⟨hirr, hx0, hx1, -, a₁, b₁, c₁, ha₁0, ha₁, hb₁, -, hr₁⟩ := hxc
  obtain ⟨-, hy0, hy1, -, a₂, b₂, c₂, ha₂0, ha₂, hb₂, -, hr₂⟩ := hyc
  have hd : |y - x| ≤ 1 / 2 ^ n := abs_sub_le_of_same_cell hx0.le hy0.le hcell.symm
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨a₁, b₁, c₁, a₂, b₂, c₂, ha₁, hb₁, ha₂, hb₂, hr₁, ?_,
    jacobian_disc_bound ha₁ hb₁ ha₂ hb₂ hx0.le hx1.le hy0.le hy1.le hr₁ hr₂ hd⟩
  refine jacobian_disc_ne_zero ha₁0 hirr hr₁ ?_
  rintro ⟨-, h2, h3⟩
  -- proportional polynomials: `y` is a root of `f₁` too
  have e2 : (a₂ : ℝ) * c₁ = a₁ * c₂ := by
    have : c₁ * a₂ = c₂ * a₁ := sub_eq_zero.mp h2
    have : ((c₁ * a₂ : ℤ) : ℝ) = ((c₂ * a₁ : ℤ) : ℝ) := by rw [this]
    push_cast at this; linarith
  have e3 : (a₂ : ℝ) * b₁ = a₁ * b₂ := by
    have : a₁ * b₂ = a₂ * b₁ := sub_eq_zero.mp h3
    have : ((a₁ * b₂ : ℤ) : ℝ) = ((a₂ * b₁ : ℤ) : ℝ) := by rw [this]
    push_cast at this; linarith
  have ha₂R : (a₂ : ℝ) ≠ 0 := by exact_mod_cast ha₂0
  have ha₁R : (a₁ : ℝ) ≠ 0 := by exact_mod_cast ha₁0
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
    have hq : (H : ℝ) * (1 / 2 ^ n) < 1 := by
      rw [mul_one_div, div_lt_one hp]; exact_mod_cast hn
    have hd' : |x - y| ≤ 1 / 2 ^ n := by rw [abs_sub_comm]; exact hd
    have hm : |(a₁ : ℝ)| * |x - y| ≤ (H : ℝ) * (1 / 2 ^ n) :=
      mul_le_mul hA hd' (abs_nonneg _) (Nat.cast_nonneg H)
    have h0 : 0 ≤ |(a₁ : ℝ)| * |x - y| := by positivity
    calc (a₁ : ℝ) ^ 2 * (x - y) ^ 2 = (|(a₁ : ℝ)| * |x - y|) ^ 2 := by
          rw [mul_pow, sq_abs, sq_abs]
      _ < 1 := by nlinarith
  have hposZ : 0 < b₁ ^ 2 - 4 * a₁ * c₁ := by exact_mod_cast hpos
  have h1 : (1 : ℝ) ≤ (((b₁ ^ 2 - 4 * a₁ * c₁ : ℤ)) : ℝ) := by exact_mod_cast hposZ
  linarith

end NormalNumbers.BorelClass.CubicCell
