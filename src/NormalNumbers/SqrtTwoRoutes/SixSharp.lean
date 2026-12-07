/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveWindow
import NormalNumbers.SqrtTwoRoutes.UniversalIrrational
import NormalNumbers.Bridge

/-!
# The six-count window theorem fails at every tolerance above `1 / 62`

The fixed bridges and four repeated circuits are packaged as an affine count family.  For key
`(0, 2, 1)` (`x, 3x, 5x` miss `000, 010, 001`), the LP circulation of `window_witness.py` gives four
circuits of lengths `120, 184, 44, 148` joined by bridges of lengths `3, 5, 7` (`affine_family.py`).
Repeating each circuit `R` times gives an allowed cell path with `T = 496 R + 15` steps whose six
counts are affine in `R`:

  `S1 = 256 R + 8`, `S3 = 256 R + 6`, `S5 = 240 R + 8`, `P1 = 116 R + 3`, `P3 = 128 R + 4`,
  `P5 = 132 R + 3`

(`counts`).  Five of the six normalized deviations tend to exactly `8 / 496 = 1 / 62` (the sixth,
`P3`, to `1 / 124`), and every deviation is at most `T / 62 + 1` (`dev_le`).

* **`six_sharp`**: for every `eps > 1 / 62` and every `L` there are a real `x` and `T ≥ L` such that
  over the starts `[0, T)` all six counts of `x, 3x, 5x` are within `eps T` of `T / 2` and `T / 4`,
  yet no member of `x, 3x, 5x` has all eight triples starting in `[0, T]`.  So
  `LocalWindow.window_member` (and every certified tolerance of `FiveWindow`) cannot reach any
  tolerance above `1 / 62`, at any window length.
* The real `x = (17 + t) / 120`, `t = realOfDigits 2 s` with `s` the path's bits then zeros
  (`realize`), DEPENDS on `R`: here each bad window comes with its own `x` (a rational number).
* **Equality `eps = 1 / 62`** is not covered: this family exceeds `T / 62` for every `R` (its
  bridges add `+ 1/2` to the `S1` deviation `8 R`; `family_misses_equality`), so the case is
  separate; `SixEqual` settles it (a corrected family fails at exactly `1 / 62`).

**Weight.**  A sharpness statement about the finite-window reduction (the potential method's
optimal tolerance for six counts is `1 / 62`, matching `window_observables.py`).  Nothing about
`√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixSharp

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord PowThreeCells
open DepthOneKeys hiding allowed
open BalanceDrift (dm nx)
open LocalWindow (pairM allowed winOnes winPairs pdm)
open FiveWindow (Member)

/-! ## Walks along bit lists -/

/-- The cells visited from `v` reading the bits `bs` (the final cell excluded). -/
def walkL : ℕ → List ℕ → List ℕ
  | _, [] => []
  | v, b :: bs => v :: walkL (nx v b) bs

/-- The cell reached from `v` after reading `bs`. -/
def endL : ℕ → List ℕ → ℕ
  | v, [] => v
  | v, b :: bs => endL (nx v b) bs

theorem walkL_append (v : ℕ) (as bs : List ℕ) :
    walkL v (as ++ bs) = walkL v as ++ walkL (endL v as) bs := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih => simp [walkL, endL, ih]

theorem endL_append (v : ℕ) (as bs : List ℕ) : endL v (as ++ bs) = endL (endL v as) bs := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih => simp [endL, ih]

theorem length_walkL (v : ℕ) (bs : List ℕ) : (walkL v bs).length = bs.length := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih => simp [walkL, ih]

/-- `R` copies of a list. -/
def rep (R : ℕ) (l : List ℕ) : List ℕ := (List.replicate R l).flatten

theorem rep_succ (R : ℕ) (l : List ℕ) : rep (R + 1) l = l ++ rep R l := by
  simp [rep, List.replicate_succ]

theorem walk_rep {v : ℕ} {bs : List ℕ} (h : endL v bs = v) (R : ℕ) :
    walkL v (rep R bs) = rep R (walkL v bs) ∧ endL v (rep R bs) = v := by
  induction R with
  | zero => exact ⟨rfl, rfl⟩
  | succ R ih => rw [rep_succ, rep_succ, walkL_append, endL_append, h, ih.1, ih.2]; exact ⟨rfl, rfl⟩

theorem getD_walkL (v : ℕ) (bs : List ℕ) {n : ℕ} (hn : n < bs.length) :
    (walkL v bs).getD n 0 = endL v (bs.take n) := by
  induction bs generalizing v n with
  | nil => simp at hn
  | cons b bs ih =>
    cases n with
    | zero => simp [walkL, endL]
    | succ n =>
      simp only [walkL, List.getD_cons_succ, List.take_succ_cons, endL]
      exact ih _ (by simpa using hn)

theorem sum_getD (f : ℕ → ℤ) (l : List ℕ) :
    ∑ t ∈ Finset.range l.length, f (l.getD t 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons, ih]
    ring

/-! ## The segments -/

/-- Bits of segment `B1` (start cell `17`, 120 steps). -/
def B1 : List ℕ := [
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]

/-- Bits of segment `D1` (start cell `17`, 3 steps). -/
def D1 : List ℕ := [
  1, 0, 0]

/-- Bits of segment `B2` (start cell `20`, 184 steps). -/
def B2 : List ℕ := [
  0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1,
  1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1,
  1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0,
  0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0,
  0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1,
  0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1,
  1, 1, 0, 0]

/-- Bits of segment `D2` (start cell `20`, 5 steps). -/
def D2 : List ℕ := [
  0, 1, 1, 1, 1]

/-- Bits of segment `B3` (start cell `55`, 44 steps). -/
def B3 : List ℕ := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Bits of segment `D3` (start cell `55`, 7 steps). -/
def D3 : List ℕ := [
  1, 0, 0, 0, 0, 0, 0]

/-- Bits of segment `B4` (start cell `24`, 148 steps). -/
def B4 : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The bits of the family member `R`. -/
def bits (R : ℕ) : List ℕ := rep R B1 ++ D1 ++ rep R B2 ++ D2 ++ rep R B3 ++ D3 ++ rep R B4

theorem ends : endL 17 B1 = 17 ∧ endL 17 D1 = 20 ∧ endL 20 B2 = 20 ∧ endL 20 D2 = 55 ∧
    endL 55 B3 = 55 ∧ endL 55 D3 = 24 ∧ endL 24 B4 = 24 := by decide +kernel

theorem walk_bits (R : ℕ) : walkL 17 (bits R) = rep R (walkL 17 B1) ++ walkL 17 D1 ++
    rep R (walkL 20 B2) ++ walkL 20 D2 ++ rep R (walkL 55 B3) ++ walkL 55 D3 ++
      rep R (walkL 24 B4) ∧ endL 17 (bits R) = 24 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := ends
  simp only [bits, walkL_append, endL_append, (walk_rep e1 R).1, (walk_rep e1 R).2, e2,
    (walk_rep e3 R).1, (walk_rep e3 R).2, e4, (walk_rep e5 R).1, (walk_rep e5 R).2, e6,
    (walk_rep e7 R).1, (walk_rep e7 R).2, List.append_assoc]
  constructor <;> first | rfl | trivial

theorem length_bits (R : ℕ) : (bits R).length = 496 * R + 15 := by
  simp only [bits, rep, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]
  have : B1.length = 120 ∧ D1.length = 3 ∧ B2.length = 184 ∧ D2.length = 5 ∧ B3.length = 44 ∧
    D3.length = 7 ∧ B4.length = 148 := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := this
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

/-- Every cell of every segment walk is allowed for key `(0, 2, 1)`, and so is the final cell. -/
theorem seg_allowed : (walkL 17 B1).all (allowed 17) ∧ (walkL 17 D1).all (allowed 17) ∧
    (walkL 20 B2).all (allowed 17) ∧ (walkL 20 D2).all (allowed 17) ∧
    (walkL 55 B3).all (allowed 17) ∧ (walkL 55 D3).all (allowed 17) ∧
    (walkL 24 B4).all (allowed 17) ∧ allowed 17 24 := by decide +kernel

theorem walk_allowed (R : ℕ) : ∀ v ∈ walkL 17 (bits R), allowed 17 v = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := seg_allowed
  simp only [List.all_eq_true] at a1 a2 a3 a4 a5 a6 a7
  rw [(walk_bits R).1]
  intro v hv
  simp only [rep, List.mem_append, List.mem_flatten, List.mem_replicate, or_assoc] at hv
  rcases hv with ⟨l, ⟨-, rfl⟩, h⟩ | h | ⟨l, ⟨-, rfl⟩, h⟩ | h | ⟨l, ⟨-, rfl⟩, h⟩ | h |
    ⟨l, ⟨-, rfl⟩, h⟩
  all_goals
    first
    | exact a1 v h
    | exact a2 v h
    | exact a3 v h
    | exact a4 v h
    | exact a5 v h
    | exact a6 v h
    | exact a7 v h

/-- The statistic of a cell, as a function of the cell. -/
def oneF (m v : ℕ) : ℤ := dm m v
def pairF (m v : ℕ) : ℤ := if m * v % 120 / 30 = 3 then 1 else 0

/-- Segment sums of the six statistics (`affine_family.py`). -/
theorem seg_sums :
    ((walkL 17 B1).map (oneF 1)).sum = 40 ∧ ((walkL 17 B1).map (oneF 3)).sum = 80 ∧
    ((walkL 17 B1).map (oneF 5)).sum = 80 ∧ ((walkL 17 B1).map (pairF 1)).sum = 0 ∧
    ((walkL 17 B1).map (pairF 3)).sum = 40 ∧ ((walkL 17 B1).map (pairF 5)).sum = 40 ∧
    ((walkL 17 D1).map (oneF 1)).sum = 1 ∧ ((walkL 17 D1).map (oneF 3)).sum = 2 ∧
    ((walkL 17 D1).map (oneF 5)).sum = 2 ∧ ((walkL 17 D1).map (pairF 1)).sum = 0 ∧
    ((walkL 17 D1).map (pairF 3)).sum = 2 ∧ ((walkL 17 D1).map (pairF 5)).sum = 1 ∧
    ((walkL 20 B2).map (oneF 1)).sum = 109 ∧ ((walkL 20 B2).map (oneF 3)).sum = 80 ∧
    ((walkL 20 B2).map (oneF 5)).sum = 138 ∧ ((walkL 20 B2).map (pairF 1)).sum = 57 ∧
    ((walkL 20 B2).map (pairF 3)).sum = 40 ∧ ((walkL 20 B2).map (pairF 5)).sum = 92 ∧
    ((walkL 20 D2).map (oneF 1)).sum = 2 ∧ ((walkL 20 D2).map (oneF 3)).sum = 1 ∧
    ((walkL 20 D2).map (oneF 5)).sum = 4 ∧ ((walkL 20 D2).map (pairF 1)).sum = 0 ∧
    ((walkL 20 D2).map (pairF 3)).sum = 0 ∧ ((walkL 20 D2).map (pairF 5)).sum = 2 ∧
    ((walkL 55 B3).map (oneF 1)).sum = 33 ∧ ((walkL 55 B3).map (oneF 3)).sum = 22 ∧
    ((walkL 55 B3).map (oneF 5)).sum = 22 ∧ ((walkL 55 B3).map (pairF 1)).sum = 22 ∧
    ((walkL 55 B3).map (pairF 3)).sum = 11 ∧ ((walkL 55 B3).map (pairF 5)).sum = 0 ∧
    ((walkL 55 D3).map (oneF 1)).sum = 5 ∧ ((walkL 55 D3).map (oneF 3)).sum = 3 ∧
    ((walkL 55 D3).map (oneF 5)).sum = 2 ∧ ((walkL 55 D3).map (pairF 1)).sum = 3 ∧
    ((walkL 55 D3).map (pairF 3)).sum = 2 ∧ ((walkL 55 D3).map (pairF 5)).sum = 0 ∧
    ((walkL 24 B4).map (oneF 1)).sum = 74 ∧ ((walkL 24 B4).map (oneF 3)).sum = 74 ∧
    ((walkL 24 B4).map (oneF 5)).sum = 0 ∧ ((walkL 24 B4).map (pairF 1)).sum = 37 ∧
    ((walkL 24 B4).map (pairF 3)).sum = 37 ∧ ((walkL 24 B4).map (pairF 5)).sum = 0 := by
  decide +kernel

theorem sum_rep (f : ℕ → ℤ) (R : ℕ) (l : List ℕ) : ((rep R l).map f).sum = R * (l.map f).sum := by
  simp [rep, List.map_flatten, List.sum_flatten, List.map_replicate, List.sum_replicate]

/-- **The affine counts.** -/
theorem counts (R : ℕ) :
    ((walkL 17 (bits R)).map (oneF 1)).sum = 256 * R + 8 ∧
    ((walkL 17 (bits R)).map (oneF 3)).sum = 256 * R + 6 ∧
    ((walkL 17 (bits R)).map (oneF 5)).sum = 240 * R + 8 ∧
    ((walkL 17 (bits R)).map (pairF 1)).sum = 116 * R + 3 ∧
    ((walkL 17 (bits R)).map (pairF 3)).sum = 128 * R + 4 ∧
    ((walkL 17 (bits R)).map (pairF 5)).sum = 132 * R + 3 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42⟩ := seg_sums
  simp only [(walk_bits R).1, List.map_append, List.sum_append, sum_rep, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ## Realization by a real number -/

/-- The digit sequence: the bits of member `R`, then zeros. -/
def sq (R : ℕ) (i : ℕ) : ℕ := (bits R).getD i 0

theorem bits_lt (R : ℕ) : ∀ b ∈ bits R, b < 2 := by
  have : B1.all (· < 2) ∧ D1.all (· < 2) ∧ B2.all (· < 2) ∧ D2.all (· < 2) ∧ B3.all (· < 2) ∧
      D3.all (· < 2) ∧ B4.all (· < 2) := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := this
  intro b hb
  simp only [bits, rep, List.mem_append, List.mem_flatten, List.mem_replicate, or_assoc] at hb
  rcases hb with ⟨l, ⟨-, rfl⟩, h⟩ | h | ⟨l, ⟨-, rfl⟩, h⟩ | h | ⟨l, ⟨-, rfl⟩, h⟩ | h |
    ⟨l, ⟨-, rfl⟩, h⟩
  all_goals
    first
    | exact a1 b h
    | exact a2 b h
    | exact a3 b h
    | exact a4 b h
    | exact a5 b h
    | exact a6 b h
    | exact a7 b h

theorem sq_lt (R i : ℕ) : sq R i < 2 := by
  unfold sq
  rcases lt_or_ge i (bits R).length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact bits_lt R _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

theorem sq_proper (R : ℕ) : ProperDigits 2 (sq R) := fun N =>
  ⟨N + (bits R).length, by omega, by
    unfold sq; rw [List.getD_eq_default _ _ (by omega)]; norm_num⟩

/-- The real number of member `R`. -/
noncomputable def xR (R : ℕ) : ℝ := ((17 : ℕ) + realOfDigits 2 (sq R)) / 120

theorem cell_xR (R : ℕ) {n : ℕ} (hn : n ≤ (bits R).length) :
    cell (xR R) n = endL 17 ((bits R).take n) := by
  have hI := realOfDigits_mem_Ico 2 le_rfl _ (sq_lt R) (sq_proper R)
  have hd := digitOf_realOfDigits 2 le_rfl _ (sq_lt R) (sq_proper R)
  rw [xR, UniversalIrrational.cell_eq_path (by norm_num) hI.1 hI.2]
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n < (bits R).length := by omega
    rw [pathQ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some,
      endL_append]
    have : dg (realOfDigits 2 (sq R)) n = (bits R)[n] := by
      rw [dg, Int.fract_eq_self.2 hI, hd]
      unfold sq; rw [List.getD_eq_getElem _ _ h1]
    rw [this]; rfl

theorem cell_xR_lt (R : ℕ) {n : ℕ} (hn : n < (bits R).length) :
    cell (xR R) n = (walkL 17 (bits R)).getD n 0 := by
  rw [cell_xR R hn.le, getD_walkL _ _ hn]

theorem allowed_xR (R : ℕ) {n : ℕ} (hn : n ≤ (bits R).length) :
    allowed 17 (cell (xR R) n) = true := by
  rcases lt_or_eq_of_le hn with h | h
  · rw [cell_xR_lt R h]
    exact walk_allowed R _ (by
      rw [List.getD_eq_getElem _ _ (by rw [length_walkL]; exact h)]; exact List.getElem_mem _)
  · rw [cell_xR R hn, h, List.take_length, (walk_bits R).2]; exact seg_allowed.2.2.2.2.2.2.2

/-- No member has all eight triples on `[0, T]`: each misses its key triple. -/
theorem not_member (R : ℕ) : ¬ Member (xR R) 0 (bits R).length := by
  have hk : Key (0, 2, 1) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hal : ∀ n ≤ (bits R).length, ¬ Hit (0, 2, 1) (xR R) n := fun n hn =>
    not_hit_of_allowed hk (by
      have := allowed_xR R hn
      simpa [LocalWindow.allowed, DepthOneKeys.allowed] using this)
  rintro (h | h | h)
  · obtain ⟨n, -, hn, ho⟩ := h 0 (by norm_num); exact hal n (by omega) (Or.inl ho)
  · obtain ⟨n, -, hn, ho⟩ := h 2 (by norm_num); exact hal n (by omega) (Or.inr (Or.inl ho))
  · obtain ⟨n, -, hn, ho⟩ := h 1 (by norm_num); exact hal n (by omega) (Or.inr (Or.inr ho))

/-- The window counts of `xR R` over `[0, T)` are the path counts. -/
theorem win_counts (R : ℕ) :
    (winOnes ((1 : ℕ) * xR R) 0 (bits R).length : ℤ) = 256 * R + 8 ∧
    (winOnes ((3 : ℕ) * xR R) 0 (bits R).length : ℤ) = 256 * R + 6 ∧
    (winOnes ((5 : ℕ) * xR R) 0 (bits R).length : ℤ) = 240 * R + 8 ∧
    (winPairs ((1 : ℕ) * xR R) 0 (bits R).length : ℤ) = 116 * R + 3 ∧
    (winPairs ((3 : ℕ) * xR R) 0 (bits R).length : ℤ) = 128 * R + 4 ∧
    (winPairs ((5 : ℕ) * xR R) 0 (bits R).length : ℤ) = 132 * R + 3 := by
  have hl := length_walkL 17 (bits R)
  have ho : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) → (winOnes ((m : ℕ) * xR R) 0 (bits R).length : ℤ) =
      ((walkL 17 (bits R)).map (oneF m)).sum := fun m hm => by
    rw [LocalWindow.winOnes_eq hm, BalanceDrift.W, ← hl, ← sum_getD]
    refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
    rw [Finset.mem_range, hl] at ht
    rw [zero_add, BalanceDrift.dg_mul hm, cell_xR_lt R ht, oneF]
  have hp : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) → (winPairs ((m : ℕ) * xR R) 0 (bits R).length : ℤ) =
      ((walkL 17 (bits R)).map (pairF m)).sum := fun m hm => by
    rw [LocalWindow.winPairs_eq, ← hl, ← sum_getD]
    refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
    rw [Finset.mem_range, hl] at ht
    have e := LocalWindow.pairM_cell hm (xR R) (0 + t)
    rw [zero_add] at e ⊢
    rw [cell_xR_lt R ht] at e
    unfold pairM at e
    unfold pairF
    split_ifs at e ⊢ <;> omega
  obtain ⟨c1, c3, c5, q1, q3, q5⟩ := counts R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho 1 (by norm_num), c1]
  · rw [ho 3 (by norm_num), c3]
  · rw [ho 5 (by norm_num), c5]
  · rw [hp 1 (by norm_num), q1]
  · rw [hp 3 (by norm_num), q3]
  · rw [hp 5 (by norm_num), q5]

/-- Every normalized deviation is at most `T / 62 + 1`. -/
theorem dev_le {R : ℕ} (hR1 : 1 ≤ R) : ∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
    |(winOnes ((m : ℕ) * xR R) 0 (bits R).length : ℝ) - (bits R).length / 2| ≤
        (bits R).length / 62 + 1 ∧
      |(winPairs ((m : ℕ) * xR R) 0 (bits R).length : ℝ) - (bits R).length / 4| ≤
        (bits R).length / 62 + 1 := by
  obtain ⟨c1, c3, c5, q1, q3, q5⟩ := win_counts R
  have r1 : (winOnes ((1 : ℕ) * xR R) 0 (bits R).length : ℝ) = 256 * R + 8 := by exact_mod_cast c1
  have r3 : (winOnes ((3 : ℕ) * xR R) 0 (bits R).length : ℝ) = 256 * R + 6 := by exact_mod_cast c3
  have r5 : (winOnes ((5 : ℕ) * xR R) 0 (bits R).length : ℝ) = 240 * R + 8 := by exact_mod_cast c5
  have s1 : (winPairs ((1 : ℕ) * xR R) 0 (bits R).length : ℝ) = 116 * R + 3 := by exact_mod_cast q1
  have s3 : (winPairs ((3 : ℕ) * xR R) 0 (bits R).length : ℝ) = 128 * R + 4 := by exact_mod_cast q3
  have s5 : (winPairs ((5 : ℕ) * xR R) 0 (bits R).length : ℝ) = 132 * R + 3 := by exact_mod_cast q5
  have hT : ((bits R).length : ℝ) = 496 * R + 15 := by rw [length_bits]; push_cast; ring
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  rintro m (rfl | rfl | rfl)
  · rw [r1, s1, hT]; constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [r3, s3, hT]; constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [r5, s5, hT]; constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- **The equality case is separate**: at tolerance exactly `1 / 62` this family fails for every
`R` (the `S1` deviation is `8 R + 1 / 2 > T / 62 = 8 R + 15 / 62`). -/
theorem family_misses_equality (R : ℕ) :
    ((bits R).length : ℝ) / 62 <
      |(winOnes ((1 : ℕ) * xR R) 0 (bits R).length : ℝ) - (bits R).length / 2| := by
  have c1 := (win_counts R).1
  have r1 : (winOnes ((1 : ℕ) * xR R) 0 (bits R).length : ℝ) = 256 * R + 8 := by exact_mod_cast c1
  have hT : ((bits R).length : ℝ) = 496 * R + 15 := by rw [length_bits]; push_cast; ring
  rw [r1, hT, abs_of_pos (by linarith)]
  linarith

/-- **Sharpness above `1 / 62`.**  For every `eps > 1 / 62` and every `L` there are a real `x` and
`T ≥ L` with all six window counts over `[0, T)` within `eps T`, yet no member of `x, 3x, 5x` has
all eight triples starting in `[0, T]`. -/
theorem six_sharp {eps : ℝ} (he : 1 / 62 < eps) (L : ℕ) :
    ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧ (∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * x) 0 T : ℝ) - T / 2| ≤ eps * T ∧
        |(winPairs ((m : ℕ) * x) 0 T : ℝ) - T / 4| ≤ eps * T) ∧ ¬ Member x 0 T := by
  obtain ⟨R, hR⟩ := exists_nat_ge (max (max (L : ℝ) 1) (1 / (eps - 1 / 62)))
  have hRL : (L : ℝ) ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    exact_mod_cast this
  have hRe : 1 / (eps - 1 / 62) ≤ R := le_trans (le_max_right _ _) hR
  have hpos : 0 < eps - 1 / 62 := by linarith
  have hT : ((bits R).length : ℝ) = 496 * R + 15 := by rw [length_bits]; push_cast; ring
  have hgap : 1 ≤ (eps - 1 / 62) * (bits R).length := by
    rw [hT]
    have : 1 ≤ (eps - 1 / 62) * R := by rwa [div_le_iff₀' hpos] at hRe
    have : (0 : ℝ) ≤ R := by positivity
    nlinarith
  refine ⟨xR R, (bits R).length, ?_, fun m hm => ?_, not_member R⟩
  · have : (L : ℝ) ≤ (bits R).length := by rw [hT]; linarith
    exact_mod_cast this
  · obtain ⟨a, b⟩ := dev_le hR1 m hm
    constructor <;> nlinarith

end NormalNumbers.SqrtTwoRoutes.SixSharp
