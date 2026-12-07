/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.UniversalIrrational
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge
import NormalNumbers.SqrtTwoRoutes.MenuCount

/-!
# An irrational class-1 stream at the trio-failure lag-4 floor (K1, square schedule)

Under trio failure the quints of `x`
lie in one of four six-word classes, and on the 96-cell graph of `y = x / 3` the lag-4 mismatch
fraction of `y` is at least `4/7`.  This file realizes the class-1 path that attains it, with
square-spaced detours, by an IRRATIONAL `y`.

* `UA`, `UB`: the 21-bit driving words of two closed walks from cell `2` on the 96-grid.  `UA`
  is the 7-cycle `[2,4,9,18,36,72,49]` three times; `UB` is the detour
  `[2,4,8,17,34,68,41,82,68,41,82,68,41,82,68,40,81,66,36,72,49]` (`walks_eq`, kernel).  Every cell
  of both has `cell mod 32` in class 1 = `{2,4,8,9,17,18}` (`blocks_ok`).
* `sq_aperiodic`: the perfect squares are an aperiodic selector.
* `y = (2 + blockReal 21 (sel IsSq UA UB)) / 96`: block `k` is the detour iff `k` is a square.
* `y_irrational`; **`cell_y`**: `cellQ 96 y (21 k + r)` is the `r`-th cell of block `k`'s walk;
  **`quint_x`**: the quint of `x = 3 y` at `n` is `cellQ 96 y n mod 32`; **`class_quints`**: every
  quint of `3 y`, at every `n`, lies in class 1; **`dg_y`**: the digit of `y` is the top bit
  `cellQ 96 y n / 48` of its cell.

With these, the 21-block count (`lag4(21 T) = 12 T + 2 H`, `H` = number of detour blocks
among the first `T`, `H ~ sqrt T` here) reads directly off the block selector.

Weight.  A sharpness control: the lag-4 floor `4/7` (and the `sqrt N` excess forced through
the lag-7 floor) is attained by an irrational stream in the class.  It says nothing about
`sqrt 2`: the stream is not claimed to be algebraic.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioLagSharp

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock DiophantineControl
open PowThreeCells
open PowThreeBridge MenuCount

/-- Class 1 of the trio-failure quint classes. -/
def class1 : List ℕ := [2, 4, 8, 9, 17, 18]

/-- The 7-cycle three times. -/
def UA : ℕ := 561442
/-- The 21-step detour. -/
def UB : ℕ := 299554

def cellsA : List ℕ := [2, 4, 9, 18, 36, 72, 49, 2, 4, 9, 18, 36, 72, 49, 2, 4, 9, 18, 36, 72, 49]
def cellsB : List ℕ :=
  [2, 4, 8, 17, 34, 68, 41, 82, 68, 41, 82, 68, 41, 82, 68, 40, 81, 66, 36, 72, 49]

/-- A 21-bit block returns to cell `2` and keeps every x-quint in class 1. -/
def blockOK (W : ℕ) : Bool :=
  walkQ 96 2 21 W 21 == 2 && (List.range 21).all fun r => class1.contains (walkQ 96 2 21 W r % 32)

theorem walks_eq : (List.range 21).map (walkQ 96 2 21 UA) = cellsA ∧
    (List.range 21).map (walkQ 96 2 21 UB) = cellsB := by decide

theorem blocks_ok : blockOK UA = true ∧ blockOK UB = true := by decide

theorem blockOK_spec {W : ℕ} (h : blockOK W = true) :
    walkQ 96 2 21 W 21 = 2 ∧ ∀ r < 21, walkQ 96 2 21 W r % 32 ∈ class1 := by
  unfold blockOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := h.2 r (List.mem_range.2 hr)
  simpa using this

/-! ## The square selector -/

/-- `k` is a perfect square. -/
def IsSq (k : ℕ) : Prop := ∃ i, i * i = k

theorem sq_aperiodic : Aperiodic IsSq := by
  intro j₀ q hq
  refine ⟨(j₀ + q) * (j₀ + q), by nlinarith, ⟨j₀ + q, rfl⟩, ?_⟩
  rintro ⟨i, hi⟩
  set m := j₀ + q
  have h1 : m * m < i * i := by omega
  have hqm : q ≤ m := by omega
  have e : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  have h2 : i * i < (m + 1) * (m + 1) := by omega
  have h3 : m < i := by nlinarith
  have h4 : i < m + 1 := by nlinarith
  omega

/-! ## The stream -/

/-- Block `k` is the detour iff `k` is a perfect square. -/
noncomputable def B : ℕ → ℕ := sel IsSq UA UB

/-- The driving digits. -/
noncomputable def t : ℝ := blockReal 21 B

/-- **The stream**: `y = (2 + t) / 96`. -/
noncomputable def y : ℝ := (2 + t) / 96

theorem hB : ∀ k, B k + 2 ≤ 2 ^ 21 := fun k => by
  rcases sel_cases IsSq UA UB k with h | h <;> rw [B, h] <;> decide

theorem hBok : ∀ k, blockOK (B k) = true := fun k => by
  rcases sel_cases IsSq UA UB k with h | h <;> rw [B, h]
  exacts [blocks_ok.1, blocks_ok.2]

theorem t_nonneg : 0 ≤ t := blockReal_nonneg

theorem t_lt_one : t < 1 := blockReal_lt_one (by norm_num) hB

theorem t_irrational : Irrational t :=
  sel_irrational_p (by norm_num) sq_aperiodic (by decide) (by decide) (by decide)

theorem y_irrational : Irrational y := by
  have h1 : Irrational ((2 : ℕ) + t) := by simpa [add_comm] using t_irrational.add_natCast 2
  unfold y
  simpa using h1.div_natCast (m := 96) (by norm_num)

/-- The cells of `(j₀ + t) / 96` are the digit path of `t`. -/
theorem cell_eq_path96 {j₀ : ℕ} (hj : j₀ < 96) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (n : ℕ) :
    cellQ 96 ((j₀ + s) / 96) n = pathQ 96 j₀ s n := by
  have key := orb_eq_pathQ (Q := 96) hj hs0 hs1 n
  push_cast at key
  unfold cellQ
  push_cast
  rw [key, add_comm, Nat.floor_add_natCast (orb_nonneg s n),
    Nat.floor_eq_zero.mpr (orb_lt_one s n), zero_add]

/-- Along the blocks the path is the block walks. -/
theorem walk_blocks96 : ∀ k, (∀ r, r ≤ 21 → pathQ 96 2 t (21 * k + r) = walkQ 96 2 21 (B k) r) ∧
    pathQ 96 2 t (21 * k) = 2 := by
  have hdig : ∀ k r, r < 21 → dg t (21 * k + r) = bitP 21 (B k) r := by
    intro k r hr
    rw [t, dg_blockReal (by norm_num) hB k r hr]; rfl
  intro k
  induction k with
  | zero =>
    have h0 : pathQ 96 2 t 0 = 2 := rfl
    refine ⟨fun r hr => ?_, h0⟩
    induction r with
    | zero => show pathQ 96 2 t (21 * 0 + 0) = 2; simpa using h0
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (21 * 0 + r)) (dg t (21 * 0 + r)) =
        stepQ 96 (walkQ 96 2 21 (B 0) r) _
      rw [ihr (by omega), hdig 0 r (by omega)]
  | succ k ih =>
    have hstart : pathQ 96 2 t (21 * (k + 1)) = 2 := by
      have := ih.1 21 le_rfl
      rw [show 21 * k + 21 = 21 * (k + 1) by ring] at this
      rw [this]
      exact (blockOK_spec (hBok k)).1
    refine ⟨fun r hr => ?_, hstart⟩
    induction r with
    | zero => show pathQ 96 2 t (21 * (k + 1) + 0) = 2; simpa using hstart
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (21 * (k + 1) + r)) (dg t (21 * (k + 1) + r))
        = stepQ 96 (walkQ 96 2 21 (B (k + 1)) r) _
      rw [ihr (by omega), hdig (k + 1) r (by omega)]

/-- **The cells of `y` are the block walks.** -/
theorem cell_y (k r : ℕ) (hr : r ≤ 21) : cellQ 96 y (21 * k + r) = walkQ 96 2 21 (B k) r := by
  have e : y = ((2 : ℕ) + t) / 96 := by unfold y; push_cast; ring
  rw [e, cell_eq_path96 (by norm_num) t_nonneg t_lt_one, (walk_blocks96 k).1 r hr]

theorem cell_y_mem (n : ℕ) : cellQ 96 y n % 32 ∈ class1 := by
  have hn : n = 21 * (n / 21) + n % 21 := (Nat.div_add_mod n 21).symm
  rw [hn, cell_y _ _ (Nat.mod_lt _ (by norm_num)).le]
  exact (blockOK_spec (hBok (n / 21))).2 _ (Nat.mod_lt _ (by norm_num))

/-! ## Reading quints of `x = 3 y` and digits of `y` off the cells -/

/-- The quint of `3 z` at `n` is the cell of `z` on the 96-grid, mod 32 (every real `z`). -/
theorem quint_x (z : ℝ) (n : ℕ) : code 5 ((2 : ℝ) ^ n * (3 * z)) = (cellQ 96 z n % 32 : ℕ) := by
  set f := orb z n
  have hf0 : 0 ≤ f := orb_nonneg z n
  have hf1 : f < 1 := orb_lt_one z n
  set c := cellQ 96 z n
  have hc : (c : ℝ) ≤ 96 * f ∧ 96 * f < c + 1 := by
    have h1 : (c : ℝ) ≤ (96 : ℕ) * f := Nat.floor_le (by positivity)
    have h2 : (96 : ℕ) * f < c + 1 := Nat.lt_floor_add_one _
    push_cast at h1 h2; exact ⟨h1, h2⟩
  set q := c / 32
  set s := c % 32
  have hcs : (c : ℝ) = 32 * q + s := by
    have := Nat.div_add_mod c 32
    have : ((32 * q + s : ℕ) : ℝ) = (c : ℝ) := by rw [this]
    push_cast at this; linarith
  have hs : (s : ℝ) + 1 ≤ 32 := by exact_mod_cast Nat.mod_lt c (by norm_num : 0 < 32)
  have hfr : Int.fract ((2 : ℝ) ^ n * (3 * z)) = 3 * f - q := by
    have e : (2 : ℝ) ^ n * (3 * z) = 3 * f + ((3 * ⌊(2 : ℝ) ^ n * z⌋ : ℤ) : ℝ) := by
      have := Int.floor_add_fract ((2 : ℝ) ^ n * z)
      push_cast
      have hfd : f = Int.fract ((2 : ℝ) ^ n * z) := rfl
      rw [hfd]; linear_combination (-3 : ℝ) * this
    rw [e, Int.fract_add_intCast, Int.fract_eq_iff]
    refine ⟨by nlinarith, by nlinarith, q, by push_cast; ring⟩
  unfold MenuCount.code
  rw [hfr, Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith

/-- **Every quint of `x = 3 y` lies in class 1**, at every position. -/
theorem class_quints (n : ℕ) : ∃ w ∈ class1, code 5 ((2 : ℝ) ^ n * (3 * y)) = (w : ℤ) :=
  ⟨_, cell_y_mem n, quint_x y n⟩

/-- The digit of `z` is the top bit of its 96-cell (every real `z`). -/
theorem dg_y (z : ℝ) (n : ℕ) : dg z n = cellQ 96 z n / 48 := by
  have h := PairSqrtCount.dg_eq_floor z n
  set f := Int.fract ((2 : ℝ) ^ n * z)
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  set c := cellQ 96 z n
  have hc : (c : ℝ) ≤ 96 * f ∧ 96 * f < c + 1 := by
    have h1 : (c : ℝ) ≤ (96 : ℕ) * orb z n := Nat.floor_le (by positivity [orb_nonneg z n])
    have h2 : (96 : ℕ) * orb z n < c + 1 := Nat.lt_floor_add_one _
    push_cast at h1 h2; exact ⟨h1, h2⟩
  have hc96 : c < 96 := cellQ_lt (by norm_num) z n
  have : ⌊2 * f⌋ = ((c / 48 : ℕ) : ℤ) := by
    have hq := Nat.div_add_mod c 48
    have hr := Nat.mod_lt c (by norm_num : 0 < 48)
    generalize c / 48 = q at hq ⊢
    generalize c % 48 = s at hq hr
    have hcq : (c : ℝ) = 48 * q + s := by
      have : ((48 * q + s : ℕ) : ℝ) = (c : ℝ) := by rw [hq]
      push_cast at this; linarith
    have hr' : (s : ℝ) + 1 ≤ 48 := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ s := by positivity
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor <;> nlinarith
  rw [this] at h
  exact_mod_cast h

end NormalNumbers.SqrtTwoRoutes.TrioLagSharp
