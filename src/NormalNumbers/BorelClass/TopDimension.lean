/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopGolden
import NormalNumbers.BorelClass.TopFloor
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The joint set `{x : x and x² both 11-free}`: the dimension reading of `TopJ`

Lane E, lap 9; see `papers/literature-review.md` (lane E
chapter).

`JointSet` is `K ∩ f⁻¹(K)` for the golden-mean Cantor set `K = {x ∈ [0,1) : no 11 in binary}`
(`dim K = log₂ φ ≈ 0.694`) and `f(x) = x²`: the slice of `K × K` by the parabola `y = x²`.  Every
exception of the pencil `x² - 2^L x + c` lies in it (its shift by `L` bits is its square).

* `cells_subset`: a dyadic cell of side `2^(-n)` that meets `JointSet` is a member of `TopJ n`.
* `cells_ncard_below_golden`: so `JointSet` is covered by `O((8/5)^n)` such cells, i.e. its upper
  box dimension is at most `log₂ (8/5) ≈ 0.678 < log₂ φ = dim K` (a quantitative dimension drop).
* Open node: `JointSetExpectedRate` (the "sum minus one" value `2 log₂ φ − 1 ≈ 0.388`, rate
  `φ² / 2`).
* Node `JointSetCellsGrow` (an exponential lower bound on the cells): proved in `TopGrow.lean`
  (`TopGrow.jointSetCellsGrow`).  Hausdorff form of both bounds: `TopHausdorff.lean`
  (`1/15 ≤ dimH JointSet ≤ log₂ (8/5)`).
-/

namespace NormalNumbers.BorelClass.TopDimension

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare

/-- `x ∈ [0, 1)` has no `11` in binary (read as in `TopSquare.pencil_mem_topJ`). -/
def FreeReal (x : ℝ) : Prop := ∀ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3

/-- The joint set: `x ∈ [0, 1)` with `x` and `x²` both `11`-free. -/
def JointSet : Set ℝ := {x | 0 ≤ x ∧ x < 1 ∧ FreeReal x ∧ FreeReal (x ^ 2)}

/-- The dyadic cells of side `2^(-n)` that meet the joint set (indexed by `⌊2^n x⌋`). -/
def cells (n : ℕ) : Set ℕ := {X | ∃ x ∈ JointSet, ⌊(2 : ℝ) ^ n * x⌋₊ = X}

/-- The top `n` bits of `x²` are those of `X·X / 2^n` plus `0`, `1` or `2`, `X = ⌊2^n x⌋`. -/
theorem sq_floor_window (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ⌊(2 : ℝ) ^ n * x⌋₊ * ⌊(2 : ℝ) ^ n * x⌋₊ / 2 ^ n ≤ ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ ∧
      ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ ≤ ⌊(2 : ℝ) ^ n * x⌋₊ * ⌊(2 : ℝ) ^ n * x⌋₊ / 2 ^ n + 2 := by
  set c := ⌊(2 : ℝ) ^ n * x⌋₊ with hc
  set Y := ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ with hY
  have hn : (0 : ℝ) < 2 ^ n := by positivity
  have hcx : (c : ℝ) ≤ 2 ^ n * x := Nat.floor_le (by positivity)
  have hcx1 : 2 ^ n * x < (c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcL : c < 2 ^ n := by
    have : (c : ℝ) < 2 ^ n := by nlinarith
    exact_mod_cast this
  have hsqlo : (c : ℝ) ^ 2 ≤ (2 ^ n * x) ^ 2 := by
    have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  have hsqhi : (2 ^ n * x) ^ 2 < ((c : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ 2 ^ n * x := by positivity
    nlinarith
  have hYle : (Y : ℝ) ≤ 2 ^ n * x ^ 2 := Nat.floor_le (by positivity)
  have hYgt : 2 ^ n * x ^ 2 < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsplit : (2 ^ n * x) ^ 2 = 2 ^ n * (2 ^ n * x ^ 2) := by ring
  have hlo : c * c < 2 ^ n * (Y + 1) := by
    have : (c : ℝ) * c < 2 ^ n * ((Y : ℝ) + 1) := by nlinarith
    exact_mod_cast this
  have hhi : 2 ^ n * Y < (c + 1) * (c + 1) := by
    have : (2 : ℝ) ^ n * Y < ((c : ℝ) + 1) * (c + 1) := by nlinarith
    exact_mod_cast this
  constructor
  · rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    rw [mul_add, mul_one] at hlo
    have hp : 0 < 2 ^ n := by positivity
    omega
  · have hmlt := Nat.mod_lt (c * c) (show 0 < 2 ^ n by positivity)
    have hdm := Nat.div_add_mod (c * c) (2 ^ n)
    have h3 : 2 ^ n * Y < 2 ^ n * (c * c / 2 ^ n + 3) := by
      have : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
      rw [mul_add]
      omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega

/-- **Every cell meeting the joint set is a member of `TopJ n`.** -/
theorem cells_subset (n : ℕ) : cells n ⊆ ↑(TopJ n) := by
  rintro X ⟨x, ⟨hx0, hx1, hfx, hfx2⟩, rfl⟩
  rw [Finset.mem_coe, mem_TopJ]
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hXlt : ⌊(2 : ℝ) ^ n * x⌋₊ < 2 ^ n := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    nlinarith
  refine ⟨hXlt, free_floor hx0 hx1 hfx n, ?_⟩
  have hYf := free_floor (sq_nonneg x) hx2 hfx2 n
  obtain ⟨h1, h2⟩ := sq_floor_window n hx0 hx1
  generalize ⌊(2 : ℝ) ^ n * x ^ 2⌋₊ = Y at hYf h1 h2
  generalize ⌊(2 : ℝ) ^ n * x⌋₊ * ⌊(2 : ℝ) ^ n * x⌋₊ / 2 ^ n = q at h1 h2 ⊢
  obtain ⟨e, he, rfl⟩ : ∃ e, e ≤ 2 ∧ Y = q + e := ⟨Y - q, by omega, by omega⟩
  interval_cases e
  · left; simpa using hYf
  · right; left; exact hYf
  · right; right; exact hYf

theorem cells_ncard_le_topJ (n : ℕ) : (cells n).ncard ≤ (TopJ n).card := by
  calc (cells n).ncard ≤ (↑(TopJ n) : Set ℕ).ncard :=
        Set.ncard_le_ncard (cells_subset n) (Finset.finite_toSet _)
    _ = (TopJ n).card := Set.ncard_coe_finset _

/-- **The joint set has covering number `O((8/5)^n)` at scale `2^(-n)`**: upper box dimension
at most `log₂ (8/5) ≈ 0.678`, below `dim K = log₂ φ ≈ 0.694`.  Kernel-checked modulo the nine
`TopCert` certificates. -/
@[blueprint (title := "x and x^2 both 11-free: covered by O((8/5)^n) dyadic cells (box dim <= log2(8/5) < log2 phi)")]
theorem cells_ncard_below_golden : ∃ C : ℕ, ∀ n, 5 ^ n * (cells n).ncard ≤ C * 8 ^ n := by
  obtain ⟨C, hC⟩ := TopQueue.topJ_below_golden
  exact ⟨C, fun n => le_trans (Nat.mul_le_mul_left _ (cells_ncard_le_topJ n)) (hC n)⟩

/-! ## Content locator: the joint set is not empty -/

theorem freeReal_zero : FreeReal 0 := by
  intro n; simp

theorem freeReal_half_pow (k : ℕ) (hk : 1 ≤ k) : FreeReal ((1 / 2 : ℝ) ^ k) := by
  intro n
  by_cases h : k ≤ n + 2
  · have e : (2 : ℝ) ^ (n + 2) * (1 / 2) ^ k = ((2 ^ (n + 2 - k) : ℕ) : ℝ) := by
      push_cast
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity), ← pow_add]
      congr 1; omega
    rw [e, Nat.floor_natCast]
    rcases Nat.lt_or_ge (n + 2 - k) 2 with h2 | h2
    · interval_cases (n + 2 - k) <;> simp
    · obtain ⟨j, hj⟩ : ∃ j, n + 2 - k = j + 2 := ⟨n + 2 - k - 2, by omega⟩
      rw [hj, pow_add]; simp
  · have hlt : (2 : ℝ) ^ (n + 2) * (1 / 2) ^ k < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [Nat.floor_eq_zero.mpr hlt]; simp

theorem zero_mem_jointSet : (0 : ℝ) ∈ JointSet :=
  ⟨le_rfl, by norm_num, freeReal_zero, by simpa using freeReal_zero⟩

theorem half_mem_jointSet : (1 / 2 : ℝ) ∈ JointSet := by
  refine ⟨by norm_num, by norm_num, by simpa using freeReal_half_pow 1 le_rfl, ?_⟩
  exact freeReal_half_pow 2 (by norm_num)

/-! ## Open nodes -/

/-- **Open node: the expected exponent.**  For every `λ > φ² / 2 ≈ 1.309`,
`#TopJ n = O(λ^n)`, i.e. the joint set has box dimension at most `2 log₂ φ − 1 ≈ 0.388` (the
"sum minus one" value for the slice of `K × K` by a curve).

Evidence: `probe6_topjoint.py` (exact) gives per-bit rates `1.429, 1.388, 1.367` at `n = 20, 28,
36`, falling.  Literature: the analogous value for the unit circle against the middle-third Cantor
dust is stated as expected, not proved (arXiv:2507.16510); see `papers/literature-review.md`.
Why the certificates of `TopCert` cannot reach it: the product form loses a constant factor per
piece, and the rate of the exact single-row model is still `1.45` at rows of `6` bits, so the
exponent needs rows of unbounded length, i.e. equidistribution of dilates of `K` by real
multipliers away from dyadic resonances.  Believed true; no mechanism in hand. -/
def JointSetExpectedRate : Prop :=
  ∀ lam : ℝ, Real.goldenRatio ^ 2 / 2 < lam → ∃ C : ℝ, ∀ n : ℕ, ((TopJ n).card : ℝ) ≤ C * lam ^ n

/-- **Node (proved, lane E lap 10: `TopGrow.jointSetCellsGrow`): the joint set is large.**  The
number of dyadic cells meeting `JointSet` grows exponentially (positive lower box dimension).  `TopFloor.topJ_card_ge` gives the analogous floor
for `TopJ` only, whose members need not extend to points of `JointSet`.  The bounded research
thread of lane E (lap 9) targets this by robust-choice certificates (a choice of
each row of `x` that keeps `x` and `x²` free whatever the carries from below).  Stated in
lap 9; the certificate closed with a block length chosen per look-ahead box. -/
def JointSetCellsGrow : Prop :=
  ∃ p q : ℕ, q < p ∧ ∀ n, p ^ n ≤ (cells n).ncard * q ^ n

end NormalNumbers.BorelClass.TopDimension
