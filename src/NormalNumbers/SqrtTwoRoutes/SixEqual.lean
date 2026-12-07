/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixSharp

/-!
# The six-count window threshold is exactly `1 / 62`, and the endpoint fails

The equality construction (an exact 248-step base), with the lower half from the `LocalWindow`
certificates.

* **`six_below`** (lower theorem): for every `D > 62` there is `L` such that for every real `x`,
  `N` and `T ≥ L`, the six window counts within `T / D` force one member of `x, 3x, 5x` with all
  eight triples starting in `[N, N + T]`.  Inputs: every `LocalWindow` certificate has
  `cost ≤ 62 slope` and `span ≤ 160` (`cert_bounds`, kernel); `L = ⌈160 D / (D - 62)⌉ + 1`.
* **`six_equal`** (the endpoint fails): the `SixSharp` segments with a fixed closed insert before
  each repeated circuit (`19 × [17, 34, 68]`, `O[:6] + 9 I + O[6:] + O` at `20`,
  `4 × [55, 111, 103, 87]`, `18 × [24, 48, 96, 72]`) give, for EVERY `R ≥ 0`, an allowed path with
  `T = 496 R + 248` and counts `(256R+128, 256R+128, 240R+120, 116R+58, 128R+65, 132R+66)`
  (`countsE`): five deviations equal `T / 62` exactly and the sixth is smaller, yet no member
  has all eight triples in `[0, T]`.  `six_equal_long`: arbitrarily long such windows.
* With `SixSharp.six_sharp` (every tolerance above `1/62`): the long-window six-count theorem
  holds exactly for tolerances `< 1 / 62`.  The bad windows use a rational `x` that depends on
  the length.  Check: `experiments/trio_components/equality_family.py`.

**Weight.**  Pins down the optimal tolerance of the six-count reduction exactly, endpoint
included.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixSharp

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord PowThreeCells
open DepthOneKeys hiding allowed
open BalanceDrift (dm nx)
open LocalWindow (pairM allowed winOnes winPairs pdm)
open FiveWindow (Member)

/-! ## Realizing any bit list from cell `17` -/

/-- The digit sequence of a bit list, then zeros. -/
def sqOf (bs : List ℕ) (i : ℕ) : ℕ := bs.getD i 0

/-- The real number reading `bs` from cell `17`. -/
noncomputable def xOf (bs : List ℕ) : ℝ := ((17 : ℕ) + realOfDigits 2 (sqOf bs)) / 120

section
variable {bs : List ℕ} (hb : ∀ b ∈ bs, b < 2)
include hb

theorem sqOf_lt (i : ℕ) : sqOf bs i < 2 := by
  unfold sqOf
  rcases lt_or_ge i bs.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact hb _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

omit hb in
theorem sqOf_proper : ProperDigits 2 (sqOf bs) := fun N =>
  ⟨N + bs.length, by omega, by unfold sqOf; rw [List.getD_eq_default _ _ (by omega)]; norm_num⟩

theorem cell_xOf {n : ℕ} (hn : n ≤ bs.length) : cell (xOf bs) n = endL 17 (bs.take n) := by
  have hI := realOfDigits_mem_Ico 2 le_rfl _ (sqOf_lt hb) (sqOf_proper (bs := bs))
  have hd := digitOf_realOfDigits 2 le_rfl _ (sqOf_lt hb) (sqOf_proper (bs := bs))
  rw [xOf, UniversalIrrational.cell_eq_path (by norm_num) hI.1 hI.2]
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n < bs.length := by omega
    rw [pathQ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some,
      endL_append]
    have : dg (realOfDigits 2 (sqOf bs)) n = bs[n] := by
      rw [dg, Int.fract_eq_self.2 hI, hd]
      unfold sqOf; rw [List.getD_eq_getElem _ _ h1]
    rw [this]; rfl

theorem cell_xOf_lt {n : ℕ} (hn : n < bs.length) : cell (xOf bs) n = (walkL 17 bs).getD n 0 := by
  rw [cell_xOf hb hn.le, getD_walkL _ _ hn]

theorem not_member_of (hall : ∀ v ∈ walkL 17 bs, allowed 17 v = true)
    (hend : allowed 17 (endL 17 bs) = true) : ¬ Member (xOf bs) 0 bs.length := by
  have hk : Key (0, 2, 1) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hA : ∀ n ≤ bs.length, allowed 17 (cell (xOf bs) n) = true := fun n hn => by
    rcases lt_or_eq_of_le hn with h | h
    · rw [cell_xOf_lt hb h]
      exact hall _ (by
        rw [List.getD_eq_getElem _ _ (by rw [length_walkL]; exact h)]; exact List.getElem_mem _)
    · rw [cell_xOf hb hn, h, List.take_length]; exact hend
  have hal : ∀ n ≤ bs.length, ¬ Hit (0, 2, 1) (xOf bs) n := fun n hn =>
    not_hit_of_allowed hk (by
      have := hA n hn
      simpa [LocalWindow.allowed, DepthOneKeys.allowed] using this)
  rintro (h | h | h)
  · obtain ⟨n, -, hn, ho⟩ := h 0 (by norm_num); exact hal n (by omega) (Or.inl ho)
  · obtain ⟨n, -, hn, ho⟩ := h 2 (by norm_num); exact hal n (by omega) (Or.inr (Or.inl ho))
  · obtain ⟨n, -, hn, ho⟩ := h 1 (by norm_num); exact hal n (by omega) (Or.inr (Or.inr ho))

theorem winOnes_of {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    (winOnes ((m : ℕ) * xOf bs) 0 bs.length : ℤ) = ((walkL 17 bs).map (oneF m)).sum := by
  have hl := length_walkL 17 bs
  rw [LocalWindow.winOnes_eq hm, BalanceDrift.W, ← hl, ← sum_getD]
  refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
  rw [Finset.mem_range, hl] at ht
  rw [zero_add, BalanceDrift.dg_mul hm, cell_xOf_lt hb ht, oneF]

theorem winPairs_of {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    (winPairs ((m : ℕ) * xOf bs) 0 bs.length : ℤ) = ((walkL 17 bs).map (pairF m)).sum := by
  have hl := length_walkL 17 bs
  rw [LocalWindow.winPairs_eq, ← hl, ← sum_getD]
  refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
  rw [Finset.mem_range, hl] at ht
  have e := LocalWindow.pairM_cell hm (xOf bs) (0 + t)
  rw [zero_add] at e ⊢
  rw [cell_xOf_lt hb ht] at e
  unfold pairM at e
  unfold pairF
  split_ifs at e ⊢ <;> omega

end

/-! ## The equality family -/

/-- Bits of the closed insert `J1` at cell `17` (57 steps). -/
def J1 : List ℕ := [
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1,
  0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]

/-- Bits of the closed insert `J2` at cell `20` (88 steps). -/
def J2 : List ℕ := [
  0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1,
  1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1,
  1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0]

/-- Bits of the closed insert `J3` at cell `55` (16 steps). -/
def J3 : List ℕ := [
  1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Bits of the closed insert `J4` at cell `24` (72 steps). -/
def J4 : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The bits of equality member `R`. -/
def bitsE (R : ℕ) : List ℕ :=
  J1 ++ rep R B1 ++ D1 ++ J2 ++ rep R B2 ++ D2 ++ J3 ++ rep R B3 ++ D3 ++ J4 ++ rep R B4

theorem endsJ : endL 17 J1 = 17 ∧ endL 20 J2 = 20 ∧ endL 55 J3 = 55 ∧ endL 24 J4 = 24 := by
  decide +kernel

theorem walk_bitsE (R : ℕ) : walkL 17 (bitsE R) = walkL 17 J1 ++ rep R (walkL 17 B1) ++
    walkL 17 D1 ++ walkL 20 J2 ++ rep R (walkL 20 B2) ++ walkL 20 D2 ++ walkL 55 J3 ++
      rep R (walkL 55 B3) ++ walkL 55 D3 ++ walkL 24 J4 ++ rep R (walkL 24 B4) ∧
    endL 17 (bitsE R) = 24 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := ends
  obtain ⟨j1, j2, j3, j4⟩ := endsJ
  simp only [bitsE, walkL_append, endL_append, j1, j2, j3, j4, (walk_rep e1 R).1,
    (walk_rep e1 R).2, e2, (walk_rep e3 R).1, (walk_rep e3 R).2, e4, (walk_rep e5 R).1,
    (walk_rep e5 R).2, e6, (walk_rep e7 R).1, (walk_rep e7 R).2, List.append_assoc]
  constructor <;> first | rfl | trivial

theorem length_bitsE (R : ℕ) : (bitsE R).length = 496 * R + 248 := by
  simp only [bitsE, rep, List.length_append, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]
  have : B1.length = 120 ∧ D1.length = 3 ∧ B2.length = 184 ∧ D2.length = 5 ∧ B3.length = 44 ∧
    D3.length = 7 ∧ B4.length = 148 ∧ J1.length = 57 ∧ J2.length = 88 ∧ J3.length = 16 ∧
    J4.length = 72 := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := this
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]; ring

theorem ins_allowed : (walkL 17 J1).all (allowed 17) ∧ (walkL 20 J2).all (allowed 17) ∧
    (walkL 55 J3).all (allowed 17) ∧ (walkL 24 J4).all (allowed 17) := by decide +kernel

theorem walkE_allowed (R : ℕ) : ∀ v ∈ walkL 17 (bitsE R), allowed 17 v = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := seg_allowed
  obtain ⟨i1, i2, i3, i4⟩ := ins_allowed
  simp only [List.all_eq_true] at a1 a2 a3 a4 a5 a6 a7 i1 i2 i3 i4
  rw [(walk_bitsE R).1]
  intro v hv
  simp only [rep, List.mem_append, List.mem_flatten, List.mem_replicate, or_assoc] at hv
  rcases hv with h | ⟨l, ⟨-, rfl⟩, h⟩ | h | h | ⟨l, ⟨-, rfl⟩, h⟩ | h | h | ⟨l, ⟨-, rfl⟩, h⟩ | h |
    h | ⟨l, ⟨-, rfl⟩, h⟩
  · exact i1 v h
  · exact a1 v h
  · exact a2 v h
  · exact i2 v h
  · exact a3 v h
  · exact a4 v h
  · exact i3 v h
  · exact a5 v h
  · exact a6 v h
  · exact i4 v h
  · exact a7 v h

theorem bitsE_lt (R : ℕ) : ∀ b ∈ bitsE R, b < 2 := by
  have : B1.all (· < 2) ∧ D1.all (· < 2) ∧ B2.all (· < 2) ∧ D2.all (· < 2) ∧ B3.all (· < 2) ∧
      D3.all (· < 2) ∧ B4.all (· < 2) ∧ J1.all (· < 2) ∧ J2.all (· < 2) ∧ J3.all (· < 2) ∧
      J4.all (· < 2) := by decide +kernel
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, i1, i2, i3, i4⟩ := this
  intro b hb
  simp only [bitsE, rep, List.mem_append, List.mem_flatten, List.mem_replicate, or_assoc] at hb
  rcases hb with h | ⟨l, ⟨-, rfl⟩, h⟩ | h | h | ⟨l, ⟨-, rfl⟩, h⟩ | h | h | ⟨l, ⟨-, rfl⟩, h⟩ | h |
    h | ⟨l, ⟨-, rfl⟩, h⟩
  · exact i1 b h
  · exact a1 b h
  · exact a2 b h
  · exact i2 b h
  · exact a3 b h
  · exact a4 b h
  · exact i3 b h
  · exact a5 b h
  · exact a6 b h
  · exact i4 b h
  · exact a7 b h

/-- Insert sums (`equality_family.py`). -/
theorem ins_sums :
    ((walkL 17 J1).map (oneF 1)).sum = 19 ∧ ((walkL 17 J1).map (oneF 3)).sum = 38 ∧
    ((walkL 17 J1).map (oneF 5)).sum = 38 ∧ ((walkL 17 J1).map (pairF 1)).sum = 0 ∧
    ((walkL 17 J1).map (pairF 3)).sum = 19 ∧ ((walkL 17 J1).map (pairF 5)).sum = 19 ∧
    ((walkL 20 J2).map (oneF 1)).sum = 53 ∧ ((walkL 20 J2).map (oneF 3)).sum = 40 ∧
    ((walkL 20 J2).map (oneF 5)).sum = 66 ∧ ((walkL 20 J2).map (pairF 1)).sum = 29 ∧
    ((walkL 20 J2).map (pairF 3)).sum = 20 ∧ ((walkL 20 J2).map (pairF 5)).sum = 44 ∧
    ((walkL 55 J3).map (oneF 1)).sum = 12 ∧ ((walkL 55 J3).map (oneF 3)).sum = 8 ∧
    ((walkL 55 J3).map (oneF 5)).sum = 8 ∧ ((walkL 55 J3).map (pairF 1)).sum = 8 ∧
    ((walkL 55 J3).map (pairF 3)).sum = 4 ∧ ((walkL 55 J3).map (pairF 5)).sum = 0 ∧
    ((walkL 24 J4).map (oneF 1)).sum = 36 ∧ ((walkL 24 J4).map (oneF 3)).sum = 36 ∧
    ((walkL 24 J4).map (oneF 5)).sum = 0 ∧ ((walkL 24 J4).map (pairF 1)).sum = 18 ∧
    ((walkL 24 J4).map (pairF 3)).sum = 18 ∧ ((walkL 24 J4).map (pairF 5)).sum = 0 := by
  decide +kernel

/-- **The affine counts of the equality family.** -/
theorem countsE (R : ℕ) :
    ((walkL 17 (bitsE R)).map (oneF 1)).sum = 256 * R + 128 ∧
    ((walkL 17 (bitsE R)).map (oneF 3)).sum = 256 * R + 128 ∧
    ((walkL 17 (bitsE R)).map (oneF 5)).sum = 240 * R + 120 ∧
    ((walkL 17 (bitsE R)).map (pairF 1)).sum = 116 * R + 58 ∧
    ((walkL 17 (bitsE R)).map (pairF 3)).sum = 128 * R + 65 ∧
    ((walkL 17 (bitsE R)).map (pairF 5)).sum = 132 * R + 66 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38,
    h39, h40, h41, h42⟩ := seg_sums
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19,
    k20, k21, k22, k23, k24⟩ := ins_sums
  simp only [(walk_bitsE R).1, List.map_append, List.sum_append, sum_rep, h1, h2, h3, h4, h5, h6,
    h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25,
    h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, k1, k2,
    k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22,
    k23, k24]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **The endpoint fails**: for every `R`, the window `[0, T)`, `T = 496 R + 248`, of
`xOf (bitsE R)` has all six counts within `T / 62` (five of them exactly at distance `T / 62`),
yet no member of `x, 3x, 5x` has all eight triples starting in `[0, T]`. -/
theorem six_equal (R : ℕ) :
    (∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * xOf (bitsE R)) 0 (bitsE R).length : ℝ) - (bitsE R).length / 2| ≤
          (bitsE R).length / 62 ∧
        |(winPairs ((m : ℕ) * xOf (bitsE R)) 0 (bitsE R).length : ℝ) -
          (bitsE R).length / 4| ≤ (bitsE R).length / 62) ∧
      ¬ Member (xOf (bitsE R)) 0 (bitsE R).length := by
  have hb := bitsE_lt R
  refine ⟨fun m hm => ?_, not_member_of hb (walkE_allowed R)
    (by rw [(walk_bitsE R).2]; exact seg_allowed.2.2.2.2.2.2.2)⟩
  obtain ⟨c1, c3, c5, q1, q3, q5⟩ := countsE R
  have hT : ((bitsE R).length : ℝ) = 496 * R + 248 := by rw [length_bitsE]; push_cast; ring
  have ro : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) →
      (winOnes ((m : ℕ) * xOf (bitsE R)) 0 (bitsE R).length : ℝ) =
        (((walkL 17 (bitsE R)).map (oneF m)).sum : ℤ) := fun m hm => by
    exact_mod_cast winOnes_of hb hm
  have rp : ∀ m, (m = 1 ∨ m = 3 ∨ m = 5) →
      (winPairs ((m : ℕ) * xOf (bitsE R)) 0 (bitsE R).length : ℝ) =
        (((walkL 17 (bitsE R)).map (pairF m)).sum : ℤ) := fun m hm => by
    exact_mod_cast winPairs_of hb hm
  have hR : (0 : ℝ) ≤ R := by positivity
  rcases hm with rfl | rfl | rfl
  · rw [ro 1 (by norm_num), rp 1 (by norm_num), c1, q1, hT]; push_cast
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [ro 3 (by norm_num), rp 3 (by norm_num), c3, q3, hT]; push_cast
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  · rw [ro 5 (by norm_num), rp 5 (by norm_num), c5, q5, hT]; push_cast
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Arbitrarily long bad windows at tolerance exactly `1 / 62`. -/
theorem six_equal_long (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧ (∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * x) 0 T : ℝ) - T / 2| ≤ T / 62 ∧
        |(winPairs ((m : ℕ) * x) 0 T : ℝ) - T / 4| ≤ T / 62) ∧ ¬ Member x 0 T :=
  ⟨xOf (bitsE L), (bitsE L).length, by rw [length_bitsE]; omega, (six_equal L).1, (six_equal L).2⟩

/-! ## The lower theorem below `1 / 62` -/

/-- Every six-count certificate has `cost ≤ 62 slope` and `span ≤ 160`. -/
theorem cert_bounds : (List.range 512).all (fun i =>
    decide ((LocalWindow.cert i).cost ≤ 62 * (LocalWindow.cert i).slope) &&
      decide ((LocalWindow.cert i).span ≤ 160)) = true := by
  decide +kernel

/-- **Below `1 / 62`**: for every `D > 62` the six window counts within `T / D` force one member
with all eight triples on every long enough window. -/
theorem six_below {D : ℝ} (hD : 62 < D) : ∃ L : ℕ, ∀ (x : ℝ) (N T : ℕ), L ≤ T →
    (∀ m : ℕ, (m = 1 ∨ m = 3 ∨ m = 5) →
      |(winOnes ((m : ℕ) * x) N T : ℝ) - T / 2| ≤ T / D ∧
        |(winPairs ((m : ℕ) * x) N T : ℝ) - T / 4| ≤ T / D) → Member x N T := by
  refine ⟨⌈160 * D / (D - 62)⌉₊ + 1, fun x N T hT hf => ?_⟩
  by_contra h
  obtain ⟨i, hi, hA⟩ := LocalWindow.key_of_missing h
  have hc := LocalWindow.all_ok i hi
  have hb := List.all_eq_true.1 cert_bounds i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  set c := LocalWindow.cert i
  have hDm : 0 < D - 62 := by linarith
  set L : ℕ := ⌈160 * D / (D - 62)⌉₊ + 1 with hLdef
  have h1 : 160 * D / (D - 62) < (L : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by rw [hLdef]; push_cast; linarith)
  have h2 : 160 * D < L * (D - 62) := by rwa [div_lt_iff₀ hDm] at h1
  have hs1 : (1 : ℝ) ≤ c.slope := by exact_mod_cast (c.check_head hc).1
  have hcost : (c.cost : ℝ) ≤ 62 * c.slope := by exact_mod_cast hb.1
  have hspan : (c.span : ℝ) ≤ 160 := by exact_mod_cast hb.2
  have h3 : D - 62 ≤ D * c.slope - c.cost := by nlinarith [mul_nonneg hDm.le (sub_nonneg.2 hs1)]
  have hL0 : (0 : ℝ) < L := by rw [hLdef]; positivity
  have hcon : D * (c.span : ℝ) < L * (D * c.slope - c.cost) := by
    calc D * (c.span : ℝ) ≤ D * 160 := by gcongr
      _ = 160 * D := by ring
      _ < L * (D - 62) := h2
      _ ≤ L * (D * c.slope - c.cost) := by gcongr
  exact LocalWindow.window_core hc (by linarith) hL0 (by exact_mod_cast hT) hcon hA hf

end NormalNumbers.SqrtTwoRoutes.SixSharp
