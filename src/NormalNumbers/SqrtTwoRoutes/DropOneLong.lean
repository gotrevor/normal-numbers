/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixEqual

/-!
# Each of the five counts of `FiveWindow` is needed, at every tolerance and every length

The question: do multiple discarded-statistic controls make the same long-window
distinction?  For each statistic `S1, S3, S5, P1, P5` an affine family of allowed cell paths
(`affine_family.py KEY J`, circuits repeated `R` times joined by bridges) keeps the other five
counts at limit deviation exactly `0`, so for EVERY `eps > 0` there are arbitrarily long windows
with those five within `eps T`, yet no member of `x, 3x, 5x` has all eight triples (`drop_S1`,
`drop_S3`, `drop_S5`, `drop_P1`, `drop_P5`).  The dropped count is affine in `R` with a nonzero
limit deviation (`1/12, 1/4, 1/4, 1/20, 1/4`).  `p1_needed` in `FiveWindow` is the `R = 4` member
of `drop_P1`.

Generic machinery: a family is a list of segments (`Seg`: circuit or bridge, start cell, bits);
`chainOK` checks that bridges and circuits chain and circuits close; `long_window` turns a family
checked by `famOK` and per-statistic exactness `tk j * cS = cL` into the long-window statement.
Realization from any start cell `v0 < 120` under any key `i < 512` (`xAt`, `cell_xAt`,
`not_member_at`).

**Weight.**  Sharpness of the statistic set: `{S1, S3, S5, P1, P5}` is minimal for every tolerance
and window length (together with `FiveWindow` it is the exact set used).  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.DropOneLong

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord PowThreeCells
open DepthOneKeys hiding allowed
open BalanceDrift (dm nx)
open LocalWindow (pairM allowed winOnes winPairs pdm)
open FiveWindow (Member)
open SixSharp (walkL endL walkL_append endL_append length_walkL rep walk_rep getD_walkL sum_getD
  sum_rep oneF pairF sqOf)

/-! ## Realization from any start cell -/

/-- The real number reading `bs` from cell `v0`. -/
noncomputable def xAt (v0 : ℕ) (bs : List ℕ) : ℝ := ((v0 : ℕ) + realOfDigits 2 (sqOf bs)) / 120

section
variable {v0 : ℕ} (hv0 : v0 < 120) {bs : List ℕ} (hb : ∀ b ∈ bs, b < 2)
include hv0 hb

theorem cell_xAt {n : ℕ} (hn : n ≤ bs.length) : cell (xAt v0 bs) n = endL v0 (bs.take n) := by
  have hI := realOfDigits_mem_Ico 2 le_rfl _ (SixSharp.sqOf_lt hb) (SixSharp.sqOf_proper (bs := bs))
  have hd := digitOf_realOfDigits 2 le_rfl _ (SixSharp.sqOf_lt hb) (SixSharp.sqOf_proper (bs := bs))
  rw [xAt, UniversalIrrational.cell_eq_path hv0 hI.1 hI.2]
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

theorem cell_xAt_lt {n : ℕ} (hn : n < bs.length) :
    cell (xAt v0 bs) n = (walkL v0 bs).getD n 0 := by
  rw [cell_xAt hv0 hb hn.le, getD_walkL _ _ hn]

theorem not_member_at {i : ℕ} (hi : i < 512) (hall : ∀ v ∈ walkL v0 bs, allowed i v = true)
    (hend : allowed i (endL v0 bs) = true) : ¬ Member (xAt v0 bs) 0 bs.length := by
  have hk : Key (i / 64, i / 8 % 8, i % 8) := ⟨by simp; omega, by simp; omega, by simp; omega⟩
  have hA : ∀ n ≤ bs.length, allowed i (cell (xAt v0 bs) n) = true := fun n hn => by
    rcases lt_or_eq_of_le hn with h | h
    · rw [cell_xAt_lt hv0 hb h]
      exact hall _ (by
        rw [List.getD_eq_getElem _ _ (by rw [length_walkL]; exact h)]; exact List.getElem_mem _)
    · rw [cell_xAt hv0 hb hn, h, List.take_length]; exact hend
  have hal : ∀ n ≤ bs.length, ¬ Hit (i / 64, i / 8 % 8, i % 8) (xAt v0 bs) n := fun n hn =>
    not_hit_of_allowed hk (hA n hn)
  rintro (h | h | h)
  · obtain ⟨n, -, hn, ho⟩ := h (i / 64) (by omega); exact hal n (by omega) (Or.inl ho)
  · obtain ⟨n, -, hn, ho⟩ := h (i / 8 % 8) (by omega); exact hal n (by omega) (Or.inr (Or.inl ho))
  · obtain ⟨n, -, hn, ho⟩ := h (i % 8) (by omega); exact hal n (by omega) (Or.inr (Or.inr ho))

theorem winOnes_at {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    (winOnes ((m : ℕ) * xAt v0 bs) 0 bs.length : ℤ) = ((walkL v0 bs).map (oneF m)).sum := by
  have hl := length_walkL v0 bs
  rw [LocalWindow.winOnes_eq hm, BalanceDrift.W, ← hl, ← sum_getD]
  refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
  rw [Finset.mem_range, hl] at ht
  rw [zero_add, BalanceDrift.dg_mul hm, cell_xAt_lt hv0 hb ht, oneF]

theorem winPairs_at {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) :
    (winPairs ((m : ℕ) * xAt v0 bs) 0 bs.length : ℤ) = ((walkL v0 bs).map (pairF m)).sum := by
  have hl := length_walkL v0 bs
  rw [LocalWindow.winPairs_eq, ← hl, ← sum_getD]
  refine Finset.sum_congr (by rw [hl]) fun t ht => ?_
  rw [Finset.mem_range, hl] at ht
  have e := LocalWindow.pairM_cell hm (xAt v0 bs) (0 + t)
  rw [zero_add] at e ⊢
  rw [cell_xAt_lt hv0 hb ht] at e
  unfold pairM at e
  unfold pairF
  split_ifs at e ⊢ <;> omega

end

/-! ## The six statistics, indexed -/

/-- Statistic `j` of a cell: ones of `x, 3x, 5x` (`j = 0, 1, 2`), `11` pairs (`j = 3, 4, 5`). -/
def stF (j v : ℕ) : ℤ :=
  match j with
  | 0 => oneF 1 v
  | 1 => oneF 3 v
  | 2 => oneF 5 v
  | 3 => pairF 1 v
  | 4 => pairF 3 v
  | _ => pairF 5 v

/-- The window count of statistic `j`. -/
noncomputable def cnt (j : ℕ) (x : ℝ) (T : ℕ) : ℝ :=
  match j with
  | 0 => winOnes ((1 : ℕ) * x) 0 T
  | 1 => winOnes ((3 : ℕ) * x) 0 T
  | 2 => winOnes ((5 : ℕ) * x) 0 T
  | 3 => winPairs ((1 : ℕ) * x) 0 T
  | 4 => winPairs ((3 : ℕ) * x) 0 T
  | _ => winPairs ((5 : ℕ) * x) 0 T

/-- The target denominator: `T / 2` for ones, `T / 4` for pairs. -/
def tk (j : ℕ) : ℕ := if j < 3 then 2 else 4

theorem cnt_at {v0 : ℕ} (hv0 : v0 < 120) {bs : List ℕ} (hb : ∀ b ∈ bs, b < 2) {j : ℕ}
    (hj : j < 6) : cnt j (xAt v0 bs) bs.length = (((walkL v0 bs).map (stF j)).sum : ℤ) := by
  interval_cases j
  · show (winOnes ((1 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) = (((walkL v0 bs).map (oneF 1)).sum : ℤ)
    exact_mod_cast winOnes_at hv0 hb (m := 1) (by norm_num)
  · show (winOnes ((3 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) = (((walkL v0 bs).map (oneF 3)).sum : ℤ)
    exact_mod_cast winOnes_at hv0 hb (m := 3) (by norm_num)
  · show (winOnes ((5 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) = (((walkL v0 bs).map (oneF 5)).sum : ℤ)
    exact_mod_cast winOnes_at hv0 hb (m := 5) (by norm_num)
  · show (winPairs ((1 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) =
      (((walkL v0 bs).map (pairF 1)).sum : ℤ)
    exact_mod_cast winPairs_at hv0 hb (m := 1) (by norm_num)
  · show (winPairs ((3 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) =
      (((walkL v0 bs).map (pairF 3)).sum : ℤ)
    exact_mod_cast winPairs_at hv0 hb (m := 3) (by norm_num)
  · show (winPairs ((5 : ℕ) * xAt v0 bs) 0 bs.length : ℝ) =
      (((walkL v0 bs).map (pairF 5)).sum : ℤ)
    exact_mod_cast winPairs_at hv0 hb (m := 5) (by norm_num)

/-! ## Families of segments -/

/-- A circuit (repeated) or a bridge (once): start cell and bits. -/
structure Seg where
  circ : Bool
  start : ℕ
  bits : List ℕ

def Seg.bitsR (R : ℕ) (s : Seg) : List ℕ := if s.circ then rep R s.bits else s.bits

def Seg.walkR (R : ℕ) (s : Seg) : List ℕ :=
  if s.circ then rep R (walkL s.start s.bits) else walkL s.start s.bits

def famBits (R : ℕ) (segs : List Seg) : List ℕ := (segs.map (Seg.bitsR R)).flatten

def famWalk (R : ℕ) (segs : List Seg) : List ℕ := (segs.map (Seg.walkR R)).flatten

/-- The segments chain from `v` to `fin`, and every circuit closes. -/
def chainOK : ℕ → List Seg → ℕ → Bool
  | v, [], fin => v == fin
  | v, s :: ss, fin => s.start == v && (!s.circ || endL v s.bits == v) &&
      chainOK (endL v s.bits) ss fin

theorem fam_walk (R : ℕ) : ∀ (segs : List Seg) (v fin : ℕ), chainOK v segs fin = true →
    walkL v (famBits R segs) = famWalk R segs ∧ endL v (famBits R segs) = fin
  | [], v, fin, h => by
    simp only [chainOK, beq_iff_eq] at h
    exact ⟨rfl, h⟩
  | s :: ss, v, fin, h => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hs, hc⟩, hrest⟩ := h
    have ih := fam_walk R ss _ fin hrest
    simp only [famBits, famWalk, List.map_cons, List.flatten_cons] at ih ⊢
    cases hcirc : s.circ with
    | false =>
      have e1 : s.bitsR R = s.bits := by simp [Seg.bitsR, hcirc]
      have e2 : s.walkR R = walkL s.start s.bits := by simp [Seg.walkR, hcirc]
      rw [e1, e2, hs, walkL_append, endL_append]
      exact ⟨by rw [ih.1], ih.2⟩
    | true =>
      have hcl : endL v s.bits = v := by simpa [hcirc] using hc
      have e1 : s.bitsR R = rep R s.bits := by simp [Seg.bitsR, hcirc]
      have e2 : s.walkR R = rep R (walkL s.start s.bits) := by simp [Seg.walkR, hcirc]
      rw [e1, e2, hs, walkL_append, endL_append, (walk_rep hcl R).1, (walk_rep hcl R).2]
      rw [hcl] at ih
      exact ⟨by rw [ih.1], ih.2⟩

/-- Circuit and bridge sums of a statistic. -/
def cS (f : ℕ → ℤ) (segs : List Seg) : ℤ :=
  (segs.map fun s => if s.circ then ((walkL s.start s.bits).map f).sum else 0).sum
def bS (f : ℕ → ℤ) (segs : List Seg) : ℤ :=
  (segs.map fun s => if s.circ then 0 else ((walkL s.start s.bits).map f).sum).sum

/-- Circuit and bridge lengths. -/
def cL (segs : List Seg) : ℕ := (segs.map fun s => if s.circ then s.bits.length else 0).sum
def bL (segs : List Seg) : ℕ := (segs.map fun s => if s.circ then 0 else s.bits.length).sum

theorem sum_famWalk (f : ℕ → ℤ) (R : ℕ) (segs : List Seg) :
    ((famWalk R segs).map f).sum = R * cS f segs + bS f segs := by
  induction segs with
  | nil => simp [famWalk, cS, bS]
  | cons s ss ih =>
    simp only [famWalk, List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      cS, bS, List.sum_cons] at ih ⊢
    rw [ih]
    unfold Seg.walkR
    split_ifs <;> simp [sum_rep] <;> ring

theorem length_famBits (R : ℕ) (segs : List Seg) :
    (famBits R segs).length = R * cL segs + bL segs := by
  induction segs with
  | nil => simp [famBits, cL, bL]
  | cons s ss ih =>
    simp only [famBits, List.map_cons, List.flatten_cons, List.length_append, cL, bL,
      List.sum_cons] at ih ⊢
    rw [ih]
    unfold Seg.bitsR
    split_ifs <;> simp [rep, List.length_flatten, List.map_replicate, List.sum_replicate] <;> ring

/-- The whole check of a family for key `i`. -/
def famOK (i v0 fin : ℕ) (segs : List Seg) : Bool :=
  decide (i < 512) && decide (v0 < 120) && chainOK v0 segs fin &&
    segs.all (fun s => (walkL s.start s.bits).all (allowed i) && s.bits.all (· < 2)) &&
    allowed i fin

theorem famBits_lt {segs : List Seg} (h : segs.all (fun s => s.bits.all (· < 2)) = true)
    (R : ℕ) : ∀ b ∈ famBits R segs, b < 2 := by
  intro b hb
  simp only [famBits, List.mem_flatten, List.mem_map] at hb
  obtain ⟨l, ⟨s, hs, rfl⟩, hb⟩ := hb
  have := List.all_eq_true.1 h s hs
  simp only [List.all_eq_true, decide_eq_true_eq] at this
  unfold Seg.bitsR at hb
  split_ifs at hb
  · simp only [rep, List.mem_flatten, List.mem_replicate] at hb
    obtain ⟨l', ⟨-, rfl⟩, hb⟩ := hb
    exact this b hb
  · exact this b hb

theorem famWalk_allowed {i : ℕ} {segs : List Seg}
    (h : segs.all (fun s => (walkL s.start s.bits).all (allowed i)) = true) (R : ℕ) :
    ∀ v ∈ famWalk R segs, allowed i v = true := by
  intro v hv
  simp only [famWalk, List.mem_flatten, List.mem_map] at hv
  obtain ⟨l, ⟨s, hs, rfl⟩, hv⟩ := hv
  have := List.all_eq_true.1 h s hs
  simp only [List.all_eq_true] at this
  unfold Seg.walkR at hv
  split_ifs at hv
  · simp only [rep, List.mem_flatten, List.mem_replicate] at hv
    obtain ⟨l', ⟨-, rfl⟩, hv⟩ := hv
    exact this v hv
  · exact this v hv

/-- **Long windows from a family.**  If the family checks and each statistic `j ∈ J` has exact
circuit density `1 / tk j` (with bridge offset at most `bL`), then for every `eps > 0` and `L`
some member `R` gives a window of length `T ≥ L` with the `J` counts within `eps T`, no trio member
with all eight triples, and every count affine in `R`. -/
theorem long_window {i v0 fin : ℕ} {segs : List Seg} (hok : famOK i v0 fin segs = true)
    (J : List ℕ) (hJ : J.all (fun j => decide (j < 6) &&
      decide ((tk j : ℤ) * cS (stF j) segs = cL segs) &&
      decide (|(tk j : ℤ) * bS (stF j) segs - bL segs| ≤ tk j * bL segs)) = true)
    (hcL : 0 < cL segs) {eps : ℝ} (he : 0 < eps) (L : ℕ) :
    ∃ R : ℕ, L ≤ (famBits R segs).length ∧
      (∀ j ∈ J, |cnt j (xAt v0 (famBits R segs)) (famBits R segs).length -
        (famBits R segs).length / tk j| ≤ eps * (famBits R segs).length) ∧
      ¬ Member (xAt v0 (famBits R segs)) 0 (famBits R segs).length ∧
      (famBits R segs).length = R * cL segs + bL segs ∧
      ∀ j < 6, cnt j (xAt v0 (famBits R segs)) (famBits R segs).length =
        R * cS (stF j) segs + bS (stF j) segs := by
  simp only [famOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hi, hv0⟩, hch⟩, hseg⟩, hfin⟩ := hok
  have hA : segs.all (fun s => (walkL s.start s.bits).all (allowed i)) = true :=
    List.all_eq_true.2 fun s hs => List.all_eq_true.2 (hseg s hs).1
  have hB : segs.all (fun s => s.bits.all (· < 2)) = true :=
    List.all_eq_true.2 fun s hs =>
      List.all_eq_true.2 fun b hb => decide_eq_true ((hseg s hs).2 b hb)
  obtain ⟨R, hR⟩ := exists_nat_ge (max (L : ℝ) (bL segs / eps))
  refine ⟨R, ?_, ?_, ?_, length_famBits R segs, ?_⟩
  · have h1 : (L : ℝ) ≤ R := le_trans (le_max_left _ _) hR
    have h2 : (L : ℕ) ≤ R := by exact_mod_cast h1
    rw [length_famBits]; nlinarith
  · intro j hj
    have hJj := List.all_eq_true.1 hJ j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hJj
    obtain ⟨⟨hj6, hex⟩, hoff⟩ := hJj
    have hb := famBits_lt hB R
    rw [cnt_at hv0 hb hj6, (fam_walk R segs v0 fin hch).1, sum_famWalk, length_famBits]
    have htk : (0 : ℝ) < tk j := by unfold tk; split_ifs <;> norm_num
    have hexR : (tk j : ℝ) * (cS (stF j) segs : ℝ) = (cL segs : ℝ) := by exact_mod_cast hex
    have hoffR : |(tk j : ℝ) * (bS (stF j) segs : ℝ) - bL segs| ≤ tk j * bL segs := by
      exact_mod_cast hoff
    have key : ((R * cS (stF j) segs + bS (stF j) segs : ℤ) : ℝ) -
        ((R * cL segs + bL segs : ℕ) : ℝ) / tk j =
          ((tk j : ℝ) * (bS (stF j) segs : ℝ) - bL segs) / tk j := by
      push_cast; field_simp; rw [← hexR]; ring
    rw [key, abs_div, abs_of_pos htk, div_le_iff₀ htk]
    have hR2 : (bL segs : ℝ) / eps ≤ R := le_trans (le_max_right _ _) hR
    have hR3 : (bL segs : ℝ) ≤ eps * R := by rwa [div_le_iff₀ he, mul_comm] at hR2
    have hcL1 : (1 : ℝ) ≤ cL segs := by exact_mod_cast hcL
    have hT : (R : ℝ) ≤ ((R * cL segs + bL segs : ℕ) : ℝ) := by push_cast; nlinarith
    calc |(tk j : ℝ) * (bS (stF j) segs : ℝ) - bL segs| ≤ tk j * bL segs := hoffR
      _ ≤ tk j * (eps * R) := by gcongr
      _ ≤ eps * ((R * cL segs + bL segs : ℕ) : ℝ) * tk j := by
        nlinarith [mul_le_mul_of_nonneg_left hT (mul_pos he htk).le]
  · have hb := famBits_lt hB R
    have hw := fam_walk R segs v0 fin hch
    exact not_member_at hv0 hb hi (by rw [hw.1]; exact famWalk_allowed hA R)
      (by rw [hw.2]; exact hfin)
  · intro j hj
    rw [cnt_at hv0 (famBits_lt hB R) hj, (fam_walk R segs v0 fin hch).1, sum_famWalk]
    push_cast; ring

/-! ## The five families -/

/-- Drop-`S1` family, key `3` (`affine_family.py 3 12345`). -/
def famS1 : List Seg := [
  ⟨true, 23, [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]⟩,
  ⟨false, 23, [1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨true, 24, [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0]⟩,
  ⟨false, 24, [0, 0, 0, 1, 1]⟩,
  ⟨true, 51, [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1]⟩
]

/-- Drop-`S3` family, key `300` (`affine_family.py 300 02345`). -/
def famS3 : List Seg := [
  ⟨true, 0, [0]⟩,
  ⟨false, 0, [1, 0, 1, 0, 0, 0]⟩,
  ⟨true, 40, [0, 0]⟩,
  ⟨false, 40, [0, 1, 0, 0, 1, 1, 1]⟩,
  ⟨true, 119, [1]⟩
]

/-- Drop-`S5` family, key `1` (`affine_family.py 1 01345`). -/
def famS5 : List Seg := [
  ⟨true, 23, [1, 1, 1, 1]⟩,
  ⟨false, 23, [1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨true, 24, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
]

/-- Drop-`P1` family, key `17` (`affine_family.py 17 01245`). -/
def famP1 : List Seg := [
  ⟨true, 17, [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1]⟩,
  ⟨false, 17, [1, 0, 0]⟩,
  ⟨true, 20, [
    0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0,
    0, 0, 1, 1, 1, 1, 0, 0]⟩,
  ⟨false, 20, [0, 1, 0, 0, 0, 0, 0, 0]⟩,
  ⟨true, 24, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
]

/-- Drop-`P5` family, key `1` (`affine_family.py 1 01234`). -/
def famP5 : List Seg := [
  ⟨true, 23, [1, 1, 1, 1]⟩,
  ⟨false, 23, [1, 0, 1, 0, 0, 0, 0]⟩,
  ⟨true, 24, [0, 0, 0, 0]⟩
]

/-- **Drop `S1`** (key `3`): for every `eps > 0` arbitrarily long windows with the other five
counts within `eps T`, no member with all eight triples, and `S1` affine with limit deviation
`|28 / 48 - 1 / 2|`. -/
theorem drop_S1 {eps : ℝ} (he : 0 < eps) (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧
    (∀ j ∈ [1, 2, 3, 4, 5], |cnt j x T - T / tk j| ≤ eps * T) ∧ ¬ Member x 0 T ∧
    ∃ R : ℕ, (T : ℝ) = R * 48 + 12 ∧ cnt 0 x T = R * 28 + 5 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := long_window (i := 3) (v0 := 23) (fin := 51) (segs := famS1)
    (by decide +kernel) [1, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel) he L
  refine ⟨_, _, h1, h2, h3, R, ?_, ?_⟩
  · rw [h4]; have : cL famS1 = 48 ∧ bL famS1 = 12 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
  · rw [h5 0 (by norm_num)]
    have : cS (stF 0) famS1 = 28 ∧ bS (stF 0) famS1 = 5 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring

/-- **Drop `S3`** (key `300`): for every `eps > 0` arbitrarily long windows with the other five
counts within `eps T`, no member with all eight triples, and `S3` affine with limit deviation
`|1 / 4 - 1 / 2|`. -/
theorem drop_S3 {eps : ℝ} (he : 0 < eps) (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧
    (∀ j ∈ [0, 2, 3, 4, 5], |cnt j x T - T / tk j| ≤ eps * T) ∧ ¬ Member x 0 T ∧
    ∃ R : ℕ, (T : ℝ) = R * 4 + 13 ∧ cnt 1 x T = R * 1 + 1 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := long_window (i := 300) (v0 := 0) (fin := 119) (segs := famS3)
    (by decide +kernel) [0, 2, 3, 4, 5] (by decide +kernel) (by decide +kernel) he L
  refine ⟨_, _, h1, h2, h3, R, ?_, ?_⟩
  · rw [h4]; have : cL famS3 = 4 ∧ bL famS3 = 13 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
  · rw [h5 1 (by norm_num)]
    have : cS (stF 1) famS3 = 1 ∧ bS (stF 1) famS3 = 1 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring

/-- **Drop `S5`** (key `1`): for every `eps > 0` arbitrarily long windows with the other five
counts within `eps T`, no member with all eight triples, and `S5` affine with limit deviation
`|4 / 16 - 1 / 2|`. -/
theorem drop_S5 {eps : ℝ} (he : 0 < eps) (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧
    (∀ j ∈ [0, 1, 3, 4, 5], |cnt j x T - T / tk j| ≤ eps * T) ∧ ¬ Member x 0 T ∧
    ∃ R : ℕ, (T : ℝ) = R * 16 + 7 ∧ cnt 2 x T = R * 4 + 6 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := long_window (i := 1) (v0 := 23) (fin := 24) (segs := famS5)
    (by decide +kernel) [0, 1, 3, 4, 5] (by decide +kernel) (by decide +kernel) he L
  refine ⟨_, _, h1, h2, h3, R, ?_, ?_⟩
  · rw [h4]; have : cL famS5 = 16 ∧ bL famS5 = 7 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
  · rw [h5 2 (by norm_num)]
    have : cS (stF 2) famS5 = 4 ∧ bS (stF 2) famS5 = 6 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring

/-- **Drop `P1`** (key `17`): for every `eps > 0` arbitrarily long windows with the other five
counts within `eps T`, no member with all eight triples, and `P1` affine with limit deviation
`|16 / 80 - 1 / 4|`. -/
theorem drop_P1 {eps : ℝ} (he : 0 < eps) (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧
    (∀ j ∈ [0, 1, 2, 4, 5], |cnt j x T - T / tk j| ≤ eps * T) ∧ ¬ Member x 0 T ∧
    ∃ R : ℕ, (T : ℝ) = R * 80 + 11 ∧ cnt 3 x T = R * 16 + 1 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := long_window (i := 17) (v0 := 17) (fin := 24) (segs := famP1)
    (by decide +kernel) [0, 1, 2, 4, 5] (by decide +kernel) (by decide +kernel) he L
  refine ⟨_, _, h1, h2, h3, R, ?_, ?_⟩
  · rw [h4]; have : cL famP1 = 80 ∧ bL famP1 = 11 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
  · rw [h5 3 (by norm_num)]
    have : cS (stF 3) famP1 = 16 ∧ bS (stF 3) famP1 = 1 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring

/-- **Drop `P5`** (key `1`): for every `eps > 0` arbitrarily long windows with the other five
counts within `eps T`, no member with all eight triples, and `P5` affine with limit deviation
`|4 / 8 - 1 / 4|`. -/
theorem drop_P5 {eps : ℝ} (he : 0 < eps) (L : ℕ) : ∃ x : ℝ, ∃ T : ℕ, L ≤ T ∧
    (∀ j ∈ [0, 1, 2, 3, 4], |cnt j x T - T / tk j| ≤ eps * T) ∧ ¬ Member x 0 T ∧
    ∃ R : ℕ, (T : ℝ) = R * 8 + 7 ∧ cnt 5 x T = R * 4 + 5 := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := long_window (i := 1) (v0 := 23) (fin := 24) (segs := famP5)
    (by decide +kernel) [0, 1, 2, 3, 4] (by decide +kernel) (by decide +kernel) he L
  refine ⟨_, _, h1, h2, h3, R, ?_, ?_⟩
  · rw [h4]; have : cL famP5 = 8 ∧ bL famP5 = 7 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
  · rw [h5 5 (by norm_num)]
    have : cS (stF 5) famP5 = 4 ∧ bS (stF 5) famP5 = 5 := by decide +kernel
    rw [this.1, this.2]; push_cast; ring
end NormalNumbers.SqrtTwoRoutes.DropOneLong
