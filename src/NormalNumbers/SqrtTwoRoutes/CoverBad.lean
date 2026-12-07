/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CoverControl
import NormalNumbers.SqrtTwoRoutes.BadEight

/-!
# A badly approximable two-gap stream with the covered counts linear (joint control, BA)

Superblocks of 66 bits
`VA = UA ‖ UA` and `VB = UA ‖ V` (`CoverControl.UA`; `V` a second covering walk) both
BEGIN with the 33-bit covering walk `UA`, and every 33-bit half is a covering walk
(`cover_edges_V`), so every superblock contains a full traversal of the class-1 component,
whatever the selector.  The selector is `BadEight.badSelP 66` (the threat selector at base
`2^66`), so `t = VA/(2^66 - 1) + (VB - VA)/(2^66 - 1) zpt (2^66)` and `y = (2 + t)/96` is badly
approximable (`BadEight.bad_point`), hence irrational.

* `walk_blocks_gen`: for ANY block sequence `B` of return walks, the cells of
  `(2 + blockReal p B)/96` are the block walks.
* `prefix_UA` (kernel): the first 34 cells of both superblock walks are those of `UA`.
* **`window_floor`**: for ANY cost on windows of cells, positive at some window strictly inside
  `UA`, the count on `66 T` digits is at least `T` (no detour term).
* Instances: `edge_floor` (all 21 component edges), `lag_floor` (lag-`k` mismatches and
  agreements of `y`, `1 <= k <= 16`), `ones_floor` (ones and zeros of `y`).
* **`joint_control`**: `x = 3 y` is badly approximable, irrational, every quint of `x` is in
  class 1 (a two-gap `{3,4}` tail by `TwoGapTail.class_iff`), and the covered counts of
  `y = x / 3` are all linear.

Weight.  The conjunction of bad approximability with every covered local count does not exclude
the class-1 failure set (so, with `seven_iff`, `x, 3x, 5x` each miss eight
recurring five-bit words).  Exactly the proved costs; costs on longer words that vanish on `UA`
are not covered.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CoverBad

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock DiophantineControl
open PowThreeCells PowThreeBridge MenuCount TrioLagSharp BadEscape BadEight SchmidtGames

/-- `UA ‖ UA`. -/
def VA : ℕ := 20906312297117454882
/-- `UA ‖ V`, `V` the second covering walk. -/
def VB : ℕ := 20906312297118573090

theorem VA_eq : VA = CoverControl.UA * 2 ^ 33 + CoverControl.UA := by decide
/-- A second closed 33-walk covering every edge. -/
def V : ℕ := 2434933282

theorem VB_eq : VB = CoverControl.UA * 2 ^ 33 + V := by decide

theorem cover_edges_V : ∀ e ∈ CoverControl.edges, ∃ r < 32, walkQ 96 2 33 V r = e.1 ∧
    walkQ 96 2 33 V (r + 1) = e.2 := by decide

def blockOK (W : ℕ) : Bool :=
  walkQ 96 2 66 W 66 == 2 && (List.range 66).all fun r => class1.contains (walkQ 96 2 66 W r % 32)

theorem blocks_ok : blockOK VA = true ∧ blockOK VB = true := by decide +kernel

theorem blockOK_spec {W : ℕ} (h : blockOK W = true) :
    walkQ 96 2 66 W 66 = 2 ∧ ∀ r < 66, walkQ 96 2 66 W r % 32 ∈ class1 := by
  unfold blockOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := h.2 r (List.mem_range.2 hr)
  simpa using this

/-- Both superblocks begin with the covering walk. -/
theorem prefix_UA : ∀ r < 34, walkQ 96 2 66 VA r = walkQ 96 2 33 CoverControl.UA r ∧
    walkQ 96 2 66 VB r = walkQ 96 2 33 CoverControl.UA r := by decide +kernel

/-- The cells along any sequence of return blocks are the block walks. -/
theorem walk_blocks_gen {p : ℕ} (hp : 1 ≤ p) (B : ℕ → ℕ) (hB : ∀ k, B k + 2 ≤ 2 ^ p)
    (hret : ∀ k, walkQ 96 2 p (B k) p = 2) :
    ∀ k, (∀ r, r ≤ p → pathQ 96 2 (blockReal p B) (p * k + r) = walkQ 96 2 p (B k) r) ∧
      pathQ 96 2 (blockReal p B) (p * k) = 2 := by
  set t := blockReal p B
  have hdig : ∀ k r, r < p → dg t (p * k + r) = bitP p (B k) r := by
    intro k r hr
    rw [dg_blockReal hp hB k r hr]; rfl
  intro k
  induction k with
  | zero =>
    have h0 : pathQ 96 2 t 0 = 2 := rfl
    refine ⟨fun r hr => ?_, by simpa using h0⟩
    induction r with
    | zero => show pathQ 96 2 t (p * 0 + 0) = 2; simpa using h0
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (p * 0 + r)) (dg t (p * 0 + r)) =
        stepQ 96 (walkQ 96 2 p (B 0) r) _
      rw [ihr (by omega), hdig 0 r (by omega)]
  | succ k ih =>
    have hstart : pathQ 96 2 t (p * (k + 1)) = 2 := by
      have := ih.1 p le_rfl
      rw [show p * k + p = p * (k + 1) by ring] at this
      rw [this]
      exact hret k
    refine ⟨fun r hr => ?_, hstart⟩
    induction r with
    | zero => show pathQ 96 2 t (p * (k + 1) + 0) = 2; simpa using hstart
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (p * (k + 1) + r)) (dg t (p * (k + 1) + r))
        = stepQ 96 (walkQ 96 2 p (B (k + 1)) r) _
      rw [ihr (by omega), hdig (k + 1) r (by omega)]

/-- The badly approximable selector. -/
noncomputable def B : ℕ → ℕ := badSelP 66 VA VB

noncomputable def t : ℝ := blockReal 66 B

/-- **The stream.** -/
noncomputable def y : ℝ := (2 + t) / 96

theorem B_cases (k : ℕ) : B k = VA ∨ B k = VB := badSelP_cases 66 VA VB k

theorem hB : ∀ k, B k + 2 ≤ 2 ^ 66 := fun k => by
  rcases B_cases k with h | h <;> rw [h] <;> decide

theorem hBok : ∀ k, blockOK (B k) = true := fun k => by
  rcases B_cases k with h | h <;> rw [h]
  exacts [blocks_ok.1, blocks_ok.2]

theorem y_bad : y ∈ Bad := by
  have := bad_point (Q := 96) (j₀ := 2) (p := 66) (U := VA) (U' := VB) (by norm_num)
    (by norm_num) (by decide)
  unfold y t B
  simpa using this

theorem y_irrational : Irrational y := irrational_of_bad y_bad

theorem t_nonneg : 0 ≤ t := blockReal_nonneg

theorem t_lt_one : t < 1 := blockReal_lt_one (by norm_num) hB

theorem cell_y (k r : ℕ) (hr : r ≤ 66) : cellQ 96 y (66 * k + r) = walkQ 96 2 66 (B k) r := by
  have e : y = ((2 : ℕ) + t) / 96 := by unfold y; push_cast; ring
  rw [e, cell_eq_path96 (by norm_num) t_nonneg t_lt_one]
  exact (walk_blocks_gen (by norm_num) B hB (fun k => (blockOK_spec (hBok k)).1) k).1 r hr

/-- Inside the first 34 positions of every superblock the cells are those of `UA`. -/
theorem cell_y_UA (k r : ℕ) (hr : r < 34) :
    cellQ 96 y (66 * k + r) = walkQ 96 2 33 CoverControl.UA r := by
  rw [cell_y k r (by omega)]
  rcases B_cases k with h | h <;> rw [h]
  exacts [(prefix_UA r hr).1, (prefix_UA r hr).2]

theorem cell_y_mem (n : ℕ) : cellQ 96 y n % 32 ∈ class1 := by
  have hn : n = 66 * (n / 66) + n % 66 := (Nat.div_add_mod n 66).symm
  rw [hn, cell_y _ _ (Nat.mod_lt _ (by norm_num)).le]
  exact (blockOK_spec (hBok (n / 66))).2 _ (Nat.mod_lt _ (by norm_num))

theorem class_quints (n : ℕ) : ∃ w ∈ class1, code 5 ((2 : ℝ) ^ n * (3 * y)) = (w : ℤ) :=
  ⟨_, cell_y_mem n, quint_x y n⟩

/-! ## Linear counts, uniformly in the selector -/

/-- The window of `w + 1` consecutive cells of `y` at `n`. -/
noncomputable def win (w n : ℕ) : List ℕ := (List.range (w + 1)).map fun j => cellQ 96 y (n + j)

theorem win_UA {w k r : ℕ} (h : r + w < 33) :
    win w (66 * k + r) = CoverControl.wwin CoverControl.UA w r := by
  unfold win CoverControl.wwin
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [show 66 * k + r + j = 66 * k + (r + j) by ring, cell_y_UA k (r + j) (by omega)]

/-- **Window floor**: a cost `>= 1` at some window inside `UA` has count `>= T` on `66 T`
digits. -/
theorem window_floor (w : ℕ) (c : List ℕ → ℕ)
    (hc : ∃ r, r + w < 33 ∧ 1 ≤ c (CoverControl.wwin CoverControl.UA w r)) (T : ℕ) :
    T ≤ ∑ n ∈ Finset.range (66 * T), c (win w n) := by
  obtain ⟨r, hr, h1⟩ := hc
  induction T with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hs : ∑ n ∈ Finset.range (66 * (k + 1)), c (win w n) =
        ∑ n ∈ Finset.range (66 * k), c (win w n) +
          ∑ j ∈ Finset.range 66, c (win w (66 * k + j)) := by
      rw [show 66 * (k + 1) = 66 * k + 66 by ring, Finset.sum_range_add]
    have hb : 1 ≤ ∑ j ∈ Finset.range 66, c (win w (66 * k + j)) := by
      calc 1 ≤ c (win w (66 * k + r)) := by rw [win_UA hr]; exact h1
        _ ≤ _ := Finset.single_le_sum (f := fun j => c (win w (66 * k + j)))
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
    rw [hs]
    omega

theorem win_get (k n : ℕ) : (win k n).getD 0 0 = cellQ 96 y n ∧
    (win k n).getD k 0 = cellQ 96 y (n + k) := by
  simp [win]

/-- Every edge of the component has linear count. -/
theorem edge_floor (e : ℕ × ℕ) (he : e ∈ CoverControl.edges) (T : ℕ) :
    T ≤ ∑ n ∈ Finset.range (66 * T),
      (if cellQ 96 y n = e.1 ∧ cellQ 96 y (n + 1) = e.2 then 1 else 0) := by
  obtain ⟨r, hr, h1, h2⟩ := CoverControl.cover_edges e he
  have := window_floor 1 (fun l => if l = [e.1, e.2] then 1 else 0)
    ⟨r, by omega, by simp [CoverControl.wwin, h1, h2, List.range_succ]⟩ T
  convert this using 3 with n
  simp [win, List.range_succ]

/-- **Lag-`k` mismatches and agreements of `y` are both linear** (`1 <= k <= 16`). -/
theorem lag_floor (k : ℕ) (hk : k ∈ Finset.Icc 1 16) (T : ℕ) :
    T ≤ (∑ n ∈ Finset.range (66 * T), if dg y n ≠ dg y (n + k) then 1 else 0) ∧
    T ≤ (∑ n ∈ Finset.range (66 * T), if dg y n = dg y (n + k) then 1 else 0) := by
  obtain ⟨⟨r, -, hr, h⟩, ⟨r', -, hr', h'⟩⟩ :=
    CoverControl.lag_in_UA k (by have := (Finset.mem_Icc.1 hk).2; omega) (Finset.mem_Icc.1 hk).1
  constructor
  · have := window_floor k (fun l => if l.getD 0 0 / 48 ≠ l.getD k 0 / 48 then 1 else 0)
      ⟨r, hr, by rw [(CoverControl.wwin_get k r).1, (CoverControl.wwin_get k r).2]; simp [h]⟩ T
    convert this using 3 with n
    rw [(win_get k n).1, (win_get k n).2, dg_y, dg_y]
  · have := window_floor k (fun l => if l.getD 0 0 / 48 = l.getD k 0 / 48 then 1 else 0)
      ⟨r', hr', by rw [(CoverControl.wwin_get k r').1, (CoverControl.wwin_get k r').2]; simp [h']⟩ T
    convert this using 3 with n
    rw [(win_get k n).1, (win_get k n).2, dg_y, dg_y]

/-- **Ones and zeros of `y` are both linear.** -/
theorem ones_floor (T : ℕ) :
    T ≤ (∑ n ∈ Finset.range (66 * T), dg y n) ∧
    T ≤ (∑ n ∈ Finset.range (66 * T), (1 - dg y n)) := by
  constructor
  · have := window_floor 0 (fun l => l.getD 0 0 / 48) ⟨5, by norm_num, by decide⟩ T
    convert this using 3 with n
    rw [dg_y]; simp [win]
  · have := window_floor 0 (fun l => 1 - l.getD 0 0 / 48) ⟨0, by norm_num, by decide⟩ T
    convert this using 3 with n
    rw [dg_y]; simp [win]

/-- **The joint control**: `x = 3 y` is badly approximable, irrational, a class-1 (two-gap) tail
from `0`, and the covered counts of `y = x / 3` are linear. -/
theorem joint_control :
    3 * y ∈ Bad ∧ Irrational (3 * y) ∧
    (∀ n, ∃ w ∈ class1, code 5 ((2 : ℝ) ^ n * (3 * y)) = (w : ℤ)) ∧
    (∀ e ∈ CoverControl.edges, ∀ T, T ≤ ∑ n ∈ Finset.range (66 * T),
      (if cellQ 96 y n = e.1 ∧ cellQ 96 y (n + 1) = e.2 then 1 else 0)) ∧
    (∀ k ∈ Finset.Icc 1 16, ∀ T,
      T ≤ (∑ n ∈ Finset.range (66 * T), if dg y n ≠ dg y (n + k) then 1 else 0) ∧
      T ≤ (∑ n ∈ Finset.range (66 * T), if dg y n = dg y (n + k) then 1 else 0)) := by
  have h3 : 3 * y ∈ Bad := by
    simpa using bad_affine y_bad 0 3 (by norm_num) (E := 1) (by norm_num)
  exact ⟨h3, irrational_of_bad h3, class_quints, fun e he T => edge_floor e he T,
    fun k hk T => lag_floor k hk T⟩

end NormalNumbers.SqrtTwoRoutes.CoverBad
