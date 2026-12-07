/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PowThreeCells
import NormalNumbers.SqrtTwoRoutes.FurstenbergWord

/-!
# From real doubling orbits to cell sequences

For a real `x` and a modulus `Q`, the level-`Q` cell at time `n` is `⌊Q · frac(2^n x)⌋`
(`cellQ`).  This file proves the generic facts a finite cell certificate needs in order to say
something about real numbers:

* `cellQ_lt`, `cellQ_step`: cells live in `[0, Q)` and one doubling sends cell `j` to `2j` or
  `2j + 1` modulo `Q`;
* `cellQ_div_three`: the level-`3Q` cell refines the level-`Q` cell;
* `occurs_of_code`: the five binary digits of `3^i x` at `n` are the level-`32 · 3^i` cell
  modulo `32`;
* `not_irrational_of_cell_periodic`: an eventually periodic cell itinerary (with `Q ≥ 4`) forces
  `x` to be rational, via `FurstenbergWord.doubling_escape`.

Scope.  Generic bridge only; the layered certificate that consumes it lives elsewhere.
-/

namespace NormalNumbers.SqrtTwoRoutes.PowThreeBridge

open NormalNumbers TriplePin TwoFrequency WindowedBlock FiveBitEscape PowThreeCells

/-- The cell of `frac(2^n x)` on the grid of width `1/Q`. -/
noncomputable def cellQ (Q : ℕ) (x : ℝ) (n : ℕ) : ℕ := ⌊(Q : ℝ) * orb x n⌋₊

/-- The real bounds `c ≤ Q · frac(2^n x) < c + 1` for the cell `c`. -/
theorem cellQ_bounds (Q : ℕ) (x : ℝ) (n : ℕ) :
    (cellQ Q x n : ℝ) ≤ Q * orb x n ∧ (Q : ℝ) * orb x n < cellQ Q x n + 1 :=
  ⟨Nat.floor_le (by have := orb_nonneg x n; positivity), Nat.lt_floor_add_one _⟩

/-- Cells lie in `[0, Q)`. -/
theorem cellQ_lt {Q : ℕ} (hQ : 0 < Q) (x : ℝ) (n : ℕ) : cellQ Q x n < Q := by
  have h := (cellQ_bounds Q x n).1
  have h1 := orb_lt_one x n
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have : (cellQ Q x n : ℝ) < Q := by nlinarith
  exact_mod_cast this

/-- The orbit of `x` equals the orbit of `frac x`. -/
theorem orb_fract (x : ℝ) (n : ℕ) : orb x n = orb (Int.fract x) n := by
  unfold orb
  have e : (2 : ℝ) ^ n * Int.fract x = 2 ^ n * x - ((2 ^ n * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [e, Int.fract_sub_intCast]

/-- The cells of `x` are the `pathQ` walk of the start cell `⌊Q · frac x⌋` driven by the digits of
`frac(Q · frac x)`. -/
theorem cellQ_eq_pathQ {Q : ℕ} (hQ : 0 < Q) (x : ℝ) (n : ℕ) :
    cellQ Q x n = pathQ Q (cellQ Q x 0) (Int.fract ((Q : ℝ) * Int.fract x)) n := by
  set j₀ := cellQ Q x 0
  set t := Int.fract ((Q : ℝ) * Int.fract x)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hj : j₀ < Q := cellQ_lt hQ x 0
  have h0 : orb x 0 = Int.fract x := by unfold orb; rw [pow_zero, one_mul]
  have hj₀ : (j₀ : ℝ) = ⌊(Q : ℝ) * Int.fract x⌋ := by
    simp only [j₀, cellQ, h0]
    rw [← Int.natCast_floor_eq_floor (by have := Int.fract_nonneg x; positivity)]
    push_cast; rfl
  have hfx : Int.fract x = (j₀ + t) / Q := by
    rw [eq_div_iff hQr.ne', hj₀]
    have := Int.floor_add_fract ((Q : ℝ) * Int.fract x)
    simp only [t]; linarith
  have key := orb_eq_pathQ (t := t) hj (Int.fract_nonneg _) (Int.fract_lt_one _) n
  rw [← hfx, ← orb_fract] at key
  unfold cellQ
  rw [key, add_comm, Nat.floor_add_natCast (orb_nonneg t n),
    Nat.floor_eq_zero.mpr (orb_lt_one t n), zero_add]

/-- **One doubling step on cells**: `j ↦ 2j` or `2j + 1`, modulo `Q`. -/
theorem cellQ_step {Q : ℕ} (hQ : 0 < Q) (x : ℝ) (n : ℕ) :
    cellQ Q x (n + 1) = 2 * cellQ Q x n % Q ∨ cellQ Q x (n + 1) = (2 * cellQ Q x n + 1) % Q := by
  rw [cellQ_eq_pathQ hQ x (n + 1), cellQ_eq_pathQ hQ x n]
  simp only [pathQ, stepQ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (dg_le (Int.fract ((Q : ℝ) * Int.fract x)) n)
    with h | h <;> rw [h]
  · left; rfl
  · right; rfl

/-- **Refinement**: the level-`3Q` cell determines the level-`Q` cell. -/
theorem cellQ_div_three (Q : ℕ) (x : ℝ) (n : ℕ) : cellQ (3 * Q) x n / 3 = cellQ Q x n := by
  unfold cellQ
  rw [← Nat.floor_div_natCast]
  congr 1
  push_cast
  ring

/-- **Five-bit code of `3^i x` at `n` from the level-`32 · 3^i` cell.** -/
theorem occurs_of_code {x : ℝ} {i n b0 b1 b2 b3 b4 : ℕ}
    (hb : b0 ≤ 1 ∧ b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1)
    (h : cellQ (32 * 3 ^ i) x n % 32 = 16 * b0 + 8 * b1 + 4 * b2 + 2 * b3 + b4) :
    OccursAt 2 ((3 : ℝ) ^ i * x) [b0, b1, b2, b3, b4] n := by
  set y := (3 : ℝ) ^ i * x
  have key := five_bits y n
  have hy : y = ((3 ^ i : ℕ) : ℝ) * x := by simp only [y]; push_cast; rfl
  rw [hy, orb_mul, floor_32_fract, ← hy] at key
  have hc : (cellQ (32 * 3 ^ i) x n : ℤ) = ⌊32 * (((3 ^ i : ℕ) : ℝ) * orb x n)⌋ := by
    unfold cellQ
    rw [Int.natCast_floor_eq_floor (by have := orb_nonneg x n; positivity)]
    push_cast; ring_nf
  rw [← hc] at key
  have hz : ((cellQ (32 * 3 ^ i) x n % 32 : ℕ) : ℤ) = (cellQ (32 * 3 ^ i) x n : ℤ) % 32 := by
    push_cast; rfl
  rw [← hz, h] at key
  have d0 := dg_le y n
  have d1 := dg_le y (n + 1)
  have d2 := dg_le y (n + 2)
  have d3 := dg_le y (n + 3)
  have d4 := dg_le y (n + 4)
  obtain ⟨h0, h1, h2, h3, h4⟩ := hb
  push_cast at key
  have e0 : dg y n = b0 := by omega
  have e1 : dg y (n + 1) = b1 := by omega
  have e2 : dg y (n + 2) = b2 := by omega
  have e3 : dg y (n + 3) = b3 := by omega
  have e4 : dg y (n + 4) = b4 := by omega
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  change dg y (n + j) = _
  interval_cases j
  · simpa using e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- Two points of `[0, 1)` in the same level-`Q` cell are within `1/Q`, in the form
`|Q (u - v)| < 1`. -/
theorem abs_sub_lt_of_cellQ_eq {Q : ℕ} {x : ℝ} {m n : ℕ} (h : cellQ Q x m = cellQ Q x n) :
    |(Q : ℝ) * (orb x m - orb x n)| < 1 := by
  have hm := cellQ_bounds Q x m
  have hn := cellQ_bounds Q x n
  rw [h] at hm
  rw [abs_lt]
  constructor <;> nlinarith

/-- **An eventually periodic cell itinerary forces a rational point** (for `Q ≥ 4`). -/
theorem not_irrational_of_cell_periodic {Q : ℕ} (hQ : 4 ≤ Q) {x : ℝ} {a p : ℕ} (hp : 0 < p)
    (h : ∀ n ≥ a, cellQ Q x (n + p) = cellQ Q x n) : ¬ Irrational x := by
  intro hx
  set m : ℤ := 2 ^ (a + p) - 2 ^ a
  have hm : m ≠ 0 := by
    have : (2 : ℤ) ^ a < 2 ^ (a + p) := pow_lt_pow_right₀ (by norm_num) (by omega)
    simp only [m]; omega
  have hy : Irrational ((m : ℝ) * x) := hx.intCast_mul hm
  obtain ⟨n, -, hn⟩ := FurstenbergWord.doubling_escape hy (H := 1) one_pos 0
  rw [FurstenbergWord.norm_coe_eq] at hn
  set u := (2 : ℝ) ^ (n + a + p) * x
  set v := (2 : ℝ) ^ (n + a) * x
  have hs : ((1 : ℕ) : ℝ) * 2 ^ n * ((m : ℝ) * x) = u - v := by
    simp only [m, u, v]; push_cast; ring
  rw [hs] at hn
  have hr := round_le (u - v) (⌊u⌋ - ⌊v⌋)
  have hcell := abs_sub_lt_of_cellQ_eq (h (n + a) (by omega))
  have he : orb x (n + a + p) - orb x (n + a) = (u - v) - ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ) := by
    simp only [orb, u, v, Int.fract]; push_cast; ring
  rw [he] at hcell
  set d := (u - v) - ((⌊u⌋ - ⌊v⌋ : ℤ) : ℝ)
  have hd : 1 / 4 ≤ |d| := le_trans hn hr
  have hQr : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Q)] at hcell
  nlinarith [abs_nonneg d]

end NormalNumbers.SqrtTwoRoutes.PowThreeBridge
