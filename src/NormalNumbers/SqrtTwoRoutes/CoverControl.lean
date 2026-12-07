/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SharpLagRealization

/-!
# One irrational two-gap stream with every covered local count linear (joint control)

The question: can ONE aperiodic two-gap stream meet
the available simultaneous inequalities?  On the 96-cell graph of `y = x / 3`, the class-1
strongly connected component (18 cells, 21 edges) has a closed walk `UA` from cell `2` of length
33 traversing EVERY edge (`cover_edges`, kernel); `UB` is a second closed 33-walk.

* `y = (2 + blockReal 33 (sel IsSq UA UB)) / 96`: block `k` is the covering walk `UA` unless `k`
  is a perfect square (then `UB`); `y_irrational`; `cell_y`: the cells are the block walks;
  `class_quints`: every quint of `x = 3 y` is in class 1, so (`TwoGapTail.class_iff`) `x` is a
  two-gap `{3,4}` tail from `0`.
* **`window_floor`**: for ANY cost `c` on windows of `w + 1` consecutive cells that is `>= 1` at
  some window lying inside `UA`, `T <= sum_{n < 33 T} c (window at n) + detours T`, i.e. the
  count is at least `T - 1 - floor(sqrt (T - 1))`: LINEAR in `N = 33 T`.
* Instances (kernel): `edge_floor` (every SCC edge, so every edge cost positive somewhere on the
  component), `lag_floor` (lag-`k` mismatches AND agreements of `y`, `1 <= k <= 16`) and
  `ones_floor` (ones and zeros of `y`).

Weight.  A common control: lower bounds on counts of local patterns (the sqrt-scale floors and
the pair count, after the step where the polynomial identity is forgotten) are met
SIMULTANEOUSLY and linearly by one irrational stream whose `x = 3 y` misses eight recurring
five-bit words in each of `x, 3x, 5x` (class 1).  Exact numerics on multiples
(`experiments/trio_components/cover_joint.py`) extend this to `m y`, `m in {3,5,7,9,15,17,127}`.
Nonlocal inputs (bad approximability; Pell certificates, which are OPEN supplies) are not
covered.  Nothing about `sqrt 2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CoverControl

open NormalNumbers TriplePin TwoFrequency PeriodicSound WindowedBlock DiophantineControl
open PowThreeCells PowThreeBridge MenuCount TrioLagSharp SquareLagBlocks SharpLagRealization

/-- The covering closed walk (every edge of the class-1 component). -/
def UA : ℕ := 2433815074
/-- A second closed walk of the same length. -/
def UB : ℕ := 1145342242

/-- The 21 edges of the class-1 component of the 96-cell graph. -/
def edges : List (ℕ × ℕ) :=
  [(2,4),(4,8),(4,9),(8,17),(9,18),(17,34),(18,36),(34,68),(36,72),(36,73),(40,81),(41,82),
    (49,2),(50,4),(66,36),(68,40),(68,41),(72,49),(73,50),(81,66),(82,68)]

def blockOK (W : ℕ) : Bool :=
  walkQ 96 2 33 W 33 == 2 && (List.range 33).all fun r => class1.contains (walkQ 96 2 33 W r % 32)

theorem blocks_ok : blockOK UA = true ∧ blockOK UB = true := by decide

/-- Every edge of the component is traversed inside `UA`. -/
theorem cover_edges : ∀ e ∈ edges, ∃ r < 32, walkQ 96 2 33 UA r = e.1 ∧
    walkQ 96 2 33 UA (r + 1) = e.2 := by decide

/-- The edge list is closed: every edge out of a component cell into it is listed (teeth for
`edges` being the whole component). -/
theorem edges_closed : ∀ e ∈ edges, e.2 % 32 ∈ class1 ∧ e.1 % 32 ∈ class1 := by decide

theorem blockOK_spec {W : ℕ} (h : blockOK W = true) :
    walkQ 96 2 33 W 33 = 2 ∧ ∀ r < 33, walkQ 96 2 33 W r % 32 ∈ class1 := by
  unfold blockOK at h
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun r hr => ?_⟩
  have := h.2 r (List.mem_range.2 hr)
  simpa using this

/-- Block `k` is `UA` unless `k` is a square. -/
noncomputable def B : ℕ → ℕ := sel IsSq UA UB

noncomputable def t : ℝ := blockReal 33 B

/-- **The stream.** -/
noncomputable def y : ℝ := (2 + t) / 96

theorem hB : ∀ k, B k + 2 ≤ 2 ^ 33 := fun k => by
  rcases sel_cases IsSq UA UB k with h | h <;> rw [B, h] <;> decide

theorem hBok : ∀ k, blockOK (B k) = true := fun k => by
  rcases sel_cases IsSq UA UB k with h | h <;> rw [B, h]
  exacts [blocks_ok.1, blocks_ok.2]

theorem t_irrational : Irrational t :=
  sel_irrational_p (by norm_num) sq_aperiodic (by decide) (by decide) (by decide)

theorem y_irrational : Irrational y := by
  have h1 : Irrational ((2 : ℕ) + t) := by simpa [add_comm] using t_irrational.add_natCast 2
  unfold y
  simpa using h1.div_natCast (m := 96) (by norm_num)

theorem t_nonneg : 0 ≤ t := blockReal_nonneg

theorem t_lt_one : t < 1 := blockReal_lt_one (by norm_num) hB

theorem walk_blocks : ∀ k, (∀ r, r ≤ 33 → pathQ 96 2 t (33 * k + r) = walkQ 96 2 33 (B k) r) ∧
    pathQ 96 2 t (33 * k) = 2 := by
  have hdig : ∀ k r, r < 33 → dg t (33 * k + r) = bitP 33 (B k) r := by
    intro k r hr
    rw [t, dg_blockReal (by norm_num) hB k r hr]; rfl
  intro k
  induction k with
  | zero =>
    have h0 : pathQ 96 2 t 0 = 2 := rfl
    refine ⟨fun r hr => ?_, h0⟩
    induction r with
    | zero => show pathQ 96 2 t (33 * 0 + 0) = 2; simpa using h0
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (33 * 0 + r)) (dg t (33 * 0 + r)) =
        stepQ 96 (walkQ 96 2 33 (B 0) r) _
      rw [ihr (by omega), hdig 0 r (by omega)]
  | succ k ih =>
    have hstart : pathQ 96 2 t (33 * (k + 1)) = 2 := by
      have := ih.1 33 le_rfl
      rw [show 33 * k + 33 = 33 * (k + 1) by ring] at this
      rw [this]
      exact (blockOK_spec (hBok k)).1
    refine ⟨fun r hr => ?_, hstart⟩
    induction r with
    | zero => show pathQ 96 2 t (33 * (k + 1) + 0) = 2; simpa using hstart
    | succ r ihr =>
      show stepQ 96 (pathQ 96 2 t (33 * (k + 1) + r)) (dg t (33 * (k + 1) + r))
        = stepQ 96 (walkQ 96 2 33 (B (k + 1)) r) _
      rw [ihr (by omega), hdig (k + 1) r (by omega)]

/-- **The cells of `y` are the block walks.** -/
theorem cell_y (k r : ℕ) (hr : r ≤ 33) : cellQ 96 y (33 * k + r) = walkQ 96 2 33 (B k) r := by
  have e : y = ((2 : ℕ) + t) / 96 := by unfold y; push_cast; ring
  rw [e, cell_eq_path96 (by norm_num) t_nonneg t_lt_one, (walk_blocks k).1 r hr]

theorem cell_y_mem (n : ℕ) : cellQ 96 y n % 32 ∈ class1 := by
  have hn : n = 33 * (n / 33) + n % 33 := (Nat.div_add_mod n 33).symm
  rw [hn, cell_y _ _ (Nat.mod_lt _ (by norm_num)).le]
  exact (blockOK_spec (hBok (n / 33))).2 _ (Nat.mod_lt _ (by norm_num))

/-- **Every quint of `x = 3 y` lies in class 1.** -/
theorem class_quints (n : ℕ) : ∃ w ∈ class1, code 5 ((2 : ℝ) ^ n * (3 * y)) = (w : ℤ) :=
  ⟨_, cell_y_mem n, quint_x y n⟩

/-! ## Linear counts of every cost positive inside `UA` -/

/-- The window of `w + 1` consecutive cells of `y` at `n`. -/
noncomputable def win (w n : ℕ) : List ℕ := (List.range (w + 1)).map fun j => cellQ 96 y (n + j)

/-- The window of `w + 1` cells of the walk `W` at `r`. -/
def wwin (W w r : ℕ) : List ℕ := (List.range (w + 1)).map fun j => walkQ 96 2 33 W (r + j)

theorem win_block {w k r : ℕ} (h : r + w ≤ 33) : win w (33 * k + r) = wwin (B k) w r := by
  unfold win wwin
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [show 33 * k + r + j = 33 * k + (r + j) by ring, cell_y k (r + j) (by omega)]

theorem B_of_not_sq {k : ℕ} (h : ¬ IsSq k) : B k = UA := by
  unfold B sel; rw [if_neg h]

/-- **Window floor**: a cost `>= 1` at some window inside `UA` has count `>= T - detours T`. -/
theorem window_floor (w : ℕ) (c : List ℕ → ℕ) (hc : ∃ r, r + w < 33 ∧ 1 ≤ c (wwin UA w r))
    (T : ℕ) : T ≤ (∑ n ∈ Finset.range (33 * T), c (win w n)) + detours T := by
  obtain ⟨r, hr, h1⟩ := hc
  rw [← detours_eq]
  induction T with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hs : ∑ n ∈ Finset.range (33 * (k + 1)), c (win w n) =
        ∑ n ∈ Finset.range (33 * k), c (win w n) +
          ∑ j ∈ Finset.range 33, c (win w (33 * k + j)) := by
      rw [show 33 * (k + 1) = 33 * k + 33 by ring, Finset.sum_range_add]
    have hm : marks marker (k + 1) = marks marker k + flag (marker k) := Finset.sum_range_succ _ _
    rw [hs, hm]
    by_cases hq : IsSq k
    · have : flag (marker k) = 1 := by simp [flag, (marker_iff k).2 hq]
      omega
    · have hb : 1 ≤ ∑ j ∈ Finset.range 33, c (win w (33 * k + j)) := by
        have hr33 : r < 33 := by omega
        calc 1 ≤ c (win w (33 * k + r)) := by rw [win_block hr.le, B_of_not_sq hq]; exact h1
          _ ≤ _ := Finset.single_le_sum (f := fun j => c (win w (33 * k + j)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hr33)
      omega

/-- Every edge of the component has linear count. -/
theorem edge_floor (e : ℕ × ℕ) (he : e ∈ edges) (T : ℕ) :
    T ≤ (∑ n ∈ Finset.range (33 * T),
      (if cellQ 96 y n = e.1 ∧ cellQ 96 y (n + 1) = e.2 then 1 else 0)) + detours T := by
  obtain ⟨r, hr, h1, h2⟩ := cover_edges e he
  have := window_floor 1 (fun l => if l = [e.1, e.2] then 1 else 0)
    ⟨r, by omega, by simp [wwin, h1, h2, List.range_succ]⟩ T
  convert this using 3 with n
  simp [win, List.range_succ]

/-- Lag-`k` mismatch and agreement windows occur inside `UA` for `1 <= k <= 16`. -/
theorem lag_in_UA : ∀ k < 17, 1 ≤ k → (∃ r < 33, r + k < 33 ∧
    walkQ 96 2 33 UA r / 48 ≠ walkQ 96 2 33 UA (r + k) / 48) ∧
    (∃ r < 33, r + k < 33 ∧ walkQ 96 2 33 UA r / 48 = walkQ 96 2 33 UA (r + k) / 48) := by decide

theorem wwin_get (k r : ℕ) : (wwin UA k r).getD 0 0 = walkQ 96 2 33 UA r ∧
    (wwin UA k r).getD k 0 = walkQ 96 2 33 UA (r + k) := by
  simp [wwin]

theorem win_get (k n : ℕ) : (win k n).getD 0 0 = cellQ 96 y n ∧
    (win k n).getD k 0 = cellQ 96 y (n + k) := by
  simp [win]

/-- **Lag-`k` mismatches and agreements of `y` are both linear** (`1 <= k <= 16`). -/
theorem lag_floor (k : ℕ) (hk : k ∈ Finset.Icc 1 16) (T : ℕ) :
    T ≤ (∑ n ∈ Finset.range (33 * T), if dg y n ≠ dg y (n + k) then 1 else 0) + detours T ∧
    T ≤ (∑ n ∈ Finset.range (33 * T), if dg y n = dg y (n + k) then 1 else 0) + detours T := by
  obtain ⟨⟨r, -, hr, h⟩, ⟨r', -, hr', h'⟩⟩ :=
    lag_in_UA k (by have := (Finset.mem_Icc.1 hk).2; omega) (Finset.mem_Icc.1 hk).1
  constructor
  · have := window_floor k (fun l => if l.getD 0 0 / 48 ≠ l.getD k 0 / 48 then 1 else 0)
      ⟨r, hr, by rw [(wwin_get k r).1, (wwin_get k r).2]; simp [h]⟩ T
    convert this using 3 with n
    rw [(win_get k n).1, (win_get k n).2, dg_y, dg_y]
  · have := window_floor k (fun l => if l.getD 0 0 / 48 = l.getD k 0 / 48 then 1 else 0)
      ⟨r', hr', by rw [(wwin_get k r').1, (wwin_get k r').2]; simp [h']⟩ T
    convert this using 3 with n
    rw [(win_get k n).1, (win_get k n).2, dg_y, dg_y]

/-- **Ones and zeros of `y` are both linear.** -/
theorem ones_floor (T : ℕ) :
    T ≤ (∑ n ∈ Finset.range (33 * T), dg y n) + detours T ∧
    T ≤ (∑ n ∈ Finset.range (33 * T), (1 - dg y n)) + detours T := by
  constructor
  · have := window_floor 0 (fun l => l.getD 0 0 / 48) ⟨5, by norm_num, by decide⟩ T
    convert this using 3 with n
    rw [dg_y]; simp [win]
  · have := window_floor 0 (fun l => 1 - l.getD 0 0 / 48) ⟨0, by norm_num, by decide⟩ T
    convert this using 3 with n
    rw [dg_y]; simp [win]

end NormalNumbers.SqrtTwoRoutes.CoverControl
