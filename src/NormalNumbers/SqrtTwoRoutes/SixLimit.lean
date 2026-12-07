/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixEndpoint
import NormalNumbers.SqrtTwoRoutes.SixInsufficient
import NormalNumbers.SqrtTwoRoutes.UniversalIrrational

/-!
# The endpoint `3/1552` is sharp: one irrational defeats every looser tolerance

`SixPhase.member_of_six_endpoint` (phase `p₀ = 0`): balance of the trio and the six `S0` streams
within `3N/1552` at arbitrarily large `N` forces a fully recurrent trio member.  Here is the
matching construction (a staged limiting walk; data
`experiments/hexcount/six_phase_limiting_walk.json`):

* eight closed phase-zero tours of maximal set 19 (total length `6208`) and connectors (total
  `96`) chaining them (`okChain`, kernel); stage `k` runs `k` copies of each tour, each followed
  by its connector (`stageOf`); `pre K` is stages `1..K`, of length
  `N_K = 3104 K (K + 1) + 96 K` (`pre_props`);
* `x = (34 + t)/360` with `t = realOfDigits 2 e`, `e` the edge labels (`fine_eq`, `path_eq`:
  the fine cells of `x` follow the walk); every visited cell lies in set 19 (`trapped`), so no
  trio member is fully recurrent (`not_member`);
* at `N_K` each of the nine centered counts is `T_s K(K+1)/2 + C_s K` with `|T_s| = 24`,
  `|C_s| ≤ 18` (`stream_end`, kernel data `stream_data`); since `24/6208 = 3/776`, for every
  `τ > 3/1552` the nine streams are within `τ N_K` of `N_K/2` for all large `K` (`sharp`);
* `x_irrational`: for `x` itself `2·ones(N_K) = 3116 K(K+1) + 104 K`, which is not affine in
  `N_K` along `K ∈ q M ℕ`; eventually periodic digits would make it affine.

With `member_of_six_endpoint`, the sufficient cofinal tolerance for `S0` at phase `0` is exactly
`3/1552`, inclusive.  Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.SixLimit

open NormalNumbers TriplePin OnesTransfer DepthOneKeys TrioMaximalComponents UniversalEscapeWord
  TranslateRecurrence PowThreeCells PeriodicSound SixPhase

/-! ## Finite walks on the 360-cell phase graph -/

/-- One doubling step with edge label `e`. -/
def step (v e : ℕ) : ℕ := (2 * v + e) % 360

/-- The cell after reading `w` from `v`. -/
def walk : ℕ → List ℕ → ℕ
  | v, [] => v
  | v, e :: w => walk (step v e) w

/-- The sum of `f` over the states `(cell, time mod 4)` visited while reading `w` from time `p`. -/
def wsum (f : ℕ → ℕ → ℤ) : ℕ → ℕ → List ℕ → ℤ
  | _, _, [] => 0
  | v, p, e :: w => f v (p % 4) + wsum f (step v e) (p + 1) w

theorem walk_append (v : ℕ) (w₁ w₂ : List ℕ) : walk v (w₁ ++ w₂) = walk (walk v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons e w ih => exact ih _

theorem wsum_append (f : ℕ → ℕ → ℤ) (v p : ℕ) (w₁ w₂ : List ℕ) :
    wsum f v p (w₁ ++ w₂) = wsum f v p w₁ + wsum f (walk v w₁) (p + w₁.length) w₂ := by
  induction w₁ generalizing v p with
  | nil => simp [wsum, walk]
  | cons e w ih =>
    simp only [List.cons_append, wsum, walk, ih, List.length_cons]
    rw [show p + 1 + w.length = p + (w.length + 1) by ring]
    ring

theorem wsum_shift (f : ℕ → ℕ → ℤ) (v p k : ℕ) (hk : 4 ∣ k) (w : List ℕ) :
    wsum f v (p + k) w = wsum f v p w := by
  induction w generalizing v p with
  | nil => rfl
  | cons e w ih =>
    simp only [wsum]
    rw [show p + k + 1 = (p + 1) + k by ring, ih]
    congr 2
    omega

/-- `k` copies of `T`. -/
def rep (k : ℕ) (T : List ℕ) : List ℕ := (List.replicate k T).flatten

theorem rep_succ (k : ℕ) (T : List ℕ) : rep (k + 1) T = T ++ rep k T := by
  simp [rep, List.replicate_succ]

theorem rep_length (k : ℕ) (T : List ℕ) : (rep k T).length = k * T.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ, List.length_append, ih]; ring

theorem rep_walk {v : ℕ} {T : List ℕ} (h : walk v T = v) (k : ℕ) : walk v (rep k T) = v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, walk_append, h, ih]

theorem rep_wsum (f : ℕ → ℕ → ℤ) {v : ℕ} {T : List ℕ} (h : walk v T = v) (hl : 4 ∣ T.length)
    (k : ℕ) : wsum f v 0 (rep k T) = k * wsum f v 0 T := by
  induction k with
  | zero => simp [rep, wsum]
  | succ k ih =>
    rw [rep_succ, wsum_append, h, zero_add, show T.length = 0 + T.length by ring,
      wsum_shift f v 0 _ hl, ih]
    push_cast; ring

theorem rep_mem {k : ℕ} {T : List ℕ} {a : ℕ} (h : a ∈ rep k T) : a ∈ T := by
  induction k with
  | zero => simp [rep] at h
  | succ k ih =>
    rw [rep_succ, List.mem_append] at h
    rcases h with h | h
    · exact h
    · exact ih h

/-! ## Pieces, stages and the prefix words -/

/-- A closed tour from `start` (bits `tw`, length `tl`) and the connector leaving it. -/
structure Piece where
  start : ℕ
  tw : ℕ
  tl : ℕ
  bw : ℕ
  bl : ℕ

/-- The first `l` bits of `w`, least significant first. -/
def bits (w l : ℕ) : List ℕ := (List.range l).map fun i => w / 2 ^ i % 2

theorem bits_length (w l : ℕ) : (bits w l).length = l := by simp [bits]

theorem bits_lt {w l a : ℕ} (h : a ∈ bits w l) : a < 2 := by
  simp only [bits, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h
  exact Nat.mod_lt _ (by norm_num)

/-- The tour word. -/
def Piece.T (r : Piece) : List ℕ := bits r.tw r.tl

/-- The connector word. -/
def Piece.B (r : Piece) : List ℕ := bits r.bw r.bl

/-- Stage `k`: `k` tours of each piece, each followed by its connector. -/
def stageOf (k : ℕ) : List Piece → List ℕ
  | [] => []
  | r :: rs => rep k r.T ++ (r.B ++ stageOf k rs)

/-- The pieces chain from `v` back to `v₀`: each tour is closed at its start, each connector
leads to the next start, all lengths are multiples of `4`. -/
def okChain (v₀ : ℕ) : ℕ → List Piece → Bool
  | v, [] => v == v₀
  | v, r :: rs => r.start == v && walk v r.T == v && r.tl % 4 == 0 && r.bl % 4 == 0 &&
      okChain v₀ (walk v r.B) rs

/-- Total over the tours. -/
def tsum (f : ℕ → ℕ → ℤ) (ps : List Piece) : ℤ := (ps.map fun r => wsum f r.start 0 r.T).sum

/-- Total over the connectors. -/
def bsum (f : ℕ → ℕ → ℤ) (ps : List Piece) : ℤ := (ps.map fun r => wsum f r.start 0 r.B).sum

/-- Total tour length. -/
def tlen (ps : List Piece) : ℕ := (ps.map (·.tl)).sum

/-- Total connector length. -/
def blen (ps : List Piece) : ℕ := (ps.map (·.bl)).sum

theorem stage_props {v₀ : ℕ} (f : ℕ → ℕ → ℤ) (k : ℕ) :
    ∀ (ps : List Piece) (v : ℕ), okChain v₀ v ps = true →
      walk v (stageOf k ps) = v₀ ∧ (stageOf k ps).length = k * tlen ps + blen ps ∧
      4 ∣ (stageOf k ps).length ∧ wsum f v 0 (stageOf k ps) = k * tsum f ps + bsum f ps
  | [], v, h => by
    simp only [okChain, beq_iff_eq] at h
    simp [stageOf, walk, wsum, tlen, blen, tsum, bsum, h]
  | r :: rs, v, h => by
    simp only [okChain, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, hT⟩, hl⟩, hb⟩, hc⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := stage_props f k rs _ hc
    have hTl : r.T.length = r.tl := bits_length _ _
    have hBl : r.B.length = r.bl := bits_length _ _
    have h4T : 4 ∣ r.T.length := by rw [hTl]; omega
    have h4B : 4 ∣ r.B.length := by rw [hBl]; omega
    have h4R : 4 ∣ (rep k r.T).length := by
      rw [rep_length]; exact Dvd.dvd.mul_left h4T _
    subst hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [stageOf, walk_append, rep_walk hT, h1]
    · simp only [stageOf, List.length_append, rep_length, h2, hTl, hBl, tlen, blen,
        List.map_cons, List.sum_cons]
      ring
    · simp only [stageOf, List.length_append]
      exact Nat.dvd_add h4R (Nat.dvd_add h4B h3)
    · rw [stageOf, wsum_append, rep_walk hT, zero_add, show (rep k r.T).length =
        0 + (rep k r.T).length by ring, wsum_shift f _ 0 _ h4R, wsum_append, zero_add,
        show r.B.length = 0 + r.B.length by ring, wsum_shift f _ 0 _ h4B, h4,
        rep_wsum f hT h4T]
      simp only [tsum, bsum, List.map_cons, List.sum_cons]
      ring

theorem stage_lt {k : ℕ} : ∀ {ps : List Piece} {a : ℕ}, a ∈ stageOf k ps → a < 2
  | [], _, h => by simp [stageOf] at h
  | r :: rs, a, h => by
    simp only [stageOf, List.mem_append] at h
    rcases h with h | h | h
    · exact bits_lt (rep_mem h)
    · exact bits_lt h
    · exact stage_lt h

/-- Piece 0: tour and connector from cell 34. -/
def p0 : Piece where
  start := 34
  tw := Nat.ofDigits (2 ^ 320) [
      0x92492492492492492492492492492492492492492492492492492492492492492492492492492492,
      0x24924924924924924924924924924924924924924924924924924924924924924924924924924924,
      0x49249249249249249249249249249249249249249249249249249249249249249249249249249249,
      0x92492492492492492492492492492492492492492492492492492492492492492492492492492492,
      0x4924924924924924924924924924924924924924924924924]
  tl := 1476
  bw := 0x7
  bl := 4

/-- Piece 1: tour and connector from cell 198. -/
def p1 : Piece where
  start := 198
  tw := 0x7d287d287d287d287d287d287d287d287d287d287d287d28
  tl := 192
  bw := 0xe5a8
  bl := 16

/-- Piece 2: tour and connector from cell 71. -/
def p2 : Piece where
  start := 71
  tw := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  tl := 296
  bw := 0xf93
  bl := 12

/-- Piece 3: tour and connector from cell 287. -/
def p3 : Piece where
  start := 287
  tw := Nat.ofDigits (2 ^ 320) [
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
  tl := 1260
  bw := 0x41
  bl := 12

/-- Piece 4: tour and connector from cell 72. -/
def p4 : Piece where
  start := 72
  tw := 0x0
  tl := 1536
  bw := 0x3f
  bl := 12

/-- Piece 5: tour and connector from cell 144. -/
def p5 : Piece where
  start := 144
  tw := 0x0
  tl := 728
  bw := 0x1f8
  bl := 12

/-- Piece 6: tour and connector from cell 288. -/
def p6 : Piece where
  start := 288
  tw := Nat.ofDigits (2 ^ 320) [
      0xe21de21de21dffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe2,
      0x1de21de21de21de21de21de21de21de21de21de21de21de21de21de21de21de21de21de21d]
  tl := 616
  bw := 0x864
  bl := 12

/-- Piece 7: tour and connector from cell 177. -/
def p7 : Piece where
  start := 177
  tw := 0x87878787878787878787878787
  tl := 104
  bw := 0x4b53
  bl := 16

/-- The eight pieces. -/
def pieces : List Piece := [p0, p1, p2, p3, p4, p5, p6, p7]

theorem chain_ok : okChain 34 34 pieces = true := by decide +kernel

/-- Stages `1..K`. -/
def pre (K : ℕ) : List ℕ := (List.range K).flatMap fun k => stageOf (k + 1) pieces

theorem pre_succ (K : ℕ) : pre (K + 1) = pre K ++ stageOf (K + 1) pieces := by
  simp [pre, List.range_succ, List.flatMap_append]

theorem tlen_eq : tlen pieces = 6208 := by decide +kernel
theorem blen_eq : blen pieces = 96 := by decide +kernel

theorem pre_props (f : ℕ → ℕ → ℤ) (K : ℕ) :
    walk 34 (pre K) = 34 ∧ (pre K).length = 3104 * K * (K + 1) + 96 * K ∧ 4 ∣ (pre K).length ∧
      2 * wsum f 34 0 (pre K) = tsum f pieces * (K * (K + 1)) + 2 * bsum f pieces * K := by
  induction K with
  | zero => simp [pre, walk, wsum]
  | succ K ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨s1, s2, s3, s4⟩ := stage_props f (K + 1) pieces 34 chain_ok
    rw [tlen_eq, blen_eq] at s2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pre_succ, walk_append, h1, s1]
    · rw [pre_succ, List.length_append, h2, s2]; ring
    · rw [pre_succ, List.length_append]; exact Nat.dvd_add h3 s3
    · have hsh := wsum_shift f 34 0 _ h3 (stageOf (K + 1) pieces)
      rw [zero_add] at hsh
      rw [pre_succ, wsum_append, h1, zero_add, hsh, mul_add, h4, s4]
      push_cast; ring

theorem pre_lt {K a : ℕ} (h : a ∈ pre K) : a < 2 := by
  simp only [pre, List.mem_flatMap] at h
  obtain ⟨k, -, hk⟩ := h
  exact stage_lt hk

theorem pre_prefix (K d : ℕ) : pre K <+: pre (K + d) := by
  induction d with
  | zero => exact List.prefix_refl _
  | succ d ih =>
    rw [← add_assoc, pre_succ]
    exact ih.trans (List.prefix_append _ _)

theorem le_len (K : ℕ) : K ≤ (pre K).length := by
  rw [(pre_props (fun _ _ => 0) K).2.1]; nlinarith

/-! ## The labels and the real number -/

/-- The edge labels of the infinite staged walk. -/
def e (n : ℕ) : ℕ := (pre (n + 1)).getD n 0

theorem getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₁.getD n 0 = l₂.getD n 0 := by
  rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ (lt_of_lt_of_le hn h.length_le),
    h.getElem hn]

theorem e_eq {K n : ℕ} (hn : n < (pre K).length) : e n = (pre K).getD n 0 := by
  unfold e
  rcases le_total K (n + 1) with h | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    exact (getD_prefix (pre_prefix K d) hn).symm
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rw [hd]
    exact getD_prefix (pre_prefix (n + 1) d) (by have := le_len (n + 1); omega)

theorem e_lt (n : ℕ) : e n < 2 := by
  unfold e
  rcases lt_or_ge n (pre (n + 1)).length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact pre_lt (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; norm_num

theorem p0_head (k : ℕ) : (stageOf (k + 1) pieces).getD 0 0 = 0 := by
  have hT : p0.T.getD 0 0 = 0 := by decide +kernel
  have hl : 0 < p0.T.length := by rw [Piece.T, bits_length]; decide
  simp only [pieces, stageOf, rep_succ, List.append_assoc]
  rw [List.getD_append _ _ _ _ hl, hT]

theorem e_proper : ProperDigits 2 e := fun N => by
  refine ⟨(pre N).length, le_len N, ?_⟩
  have hlt : (pre N).length < (pre (N + 1)).length := by
    have := (pre_props (fun _ _ => 0) N).2.1
    have := (pre_props (fun _ _ => 0) (N + 1)).2.1
    nlinarith
  rw [e_eq hlt, pre_succ, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, p0_head]
  norm_num

/-- The digit real of the labels. -/
noncomputable def t : ℝ := realOfDigits 2 e

/-- **The witness.** -/
noncomputable def x : ℝ := ((34 : ℕ) + t) / 360

theorem t_mem : t ∈ Set.Ico (0 : ℝ) 1 := realOfDigits_mem_Ico 2 le_rfl _ e_lt e_proper

theorem dg_t (n : ℕ) : dg t n = e n := by
  rw [dg, Int.fract_eq_self.2 t_mem, t, digitOf_realOfDigits 2 le_rfl _ e_lt e_proper]

theorem fine_eq (n : ℕ) : fine x n = pathQ 360 34 t n := by
  have key := orb_eq_pathQ (Q := 360) (j₀ := 34) (by norm_num) t_mem.1 t_mem.2 n
  push_cast at key
  unfold fine
  have h : (360 : ℝ) * Int.fract (2 ^ n * x) = pathQ 360 34 t n + TwoFrequency.orb t n := by
    unfold x; push_cast; exact key
  rw [h, add_comm, Nat.floor_add_natCast (WindowedBlock.orb_nonneg t n),
    Nat.floor_eq_zero.mpr (WindowedBlock.orb_lt_one t n), zero_add]

theorem path_eq {K n : ℕ} (hn : n ≤ (pre K).length) :
    pathQ 360 34 t n = walk 34 ((pre K).take n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : n < (pre K).length := by omega
    rw [pathQ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem h1, Option.toList_some,
      walk_append, dg_t, e_eq h1, List.getD_eq_getElem _ _ h1]
    rfl

theorem sum_eq (f : ℕ → ℕ → ℤ) {K N : ℕ} (hN : N ≤ (pre K).length) :
    ∑ n ∈ Finset.range N, f (fine x n) (n % 4) = wsum f 34 0 ((pre K).take N) := by
  induction N with
  | zero => simp [wsum]
  | succ N ih =>
    have h1 : N < (pre K).length := by omega
    rw [Finset.sum_range_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem h1,
      Option.toList_some, wsum_append, fine_eq, path_eq h1.le, List.length_take,
      min_eq_left h1.le]
    simp [wsum]

/-! ## Trapped in set 19 -/

/-- The cell mask of maximal set 19. -/
def mask19 : ℕ := TranslateRecurrence.q19.mask

/-- Cells outside set 19. -/
def bad (v _p : ℕ) : ℤ := if mask19.testBit (v / 3) then 0 else 1

theorem bad_data : tsum bad pieces = 0 ∧ bsum bad pieces = 0 := by decide +kernel

theorem trapped (n : ℕ) : mask19.testBit (cell x n) = true := by
  have hn : n < (pre (n + 1)).length := by have := le_len (n + 1); omega
  have hs := sum_eq bad (K := n + 1) le_rfl
  rw [List.take_length] at hs
  have h2 := (pre_props bad (n + 1)).2.2.2
  rw [bad_data.1, bad_data.2] at h2
  simp only [zero_mul, mul_zero, add_zero] at h2
  have hz : ∑ k ∈ Finset.range (pre (n + 1)).length, bad (fine x k) (k % 4) = 0 := by
    rw [hs]; linarith
  have hnn : ∀ k ∈ Finset.range (pre (n + 1)).length, 0 ≤ bad (fine x k) (k % 4) := by
    intro k _; unfold bad; split_ifs <;> norm_num
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz n (Finset.mem_range.mpr hn)
  rw [← coarse]
  unfold bad at h0
  split_ifs at h0 with hb
  · exact hb
  · norm_num at h0

theorem mask19_mem : maxima.any (fun p => p.2 == mask19) = true := by decide +kernel

theorem not_member :
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) := by
  rw [member_iff_escapes]
  intro h
  obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp mask19_mem
  obtain ⟨n, -, hn⟩ := h p hp 0
  rw [beq_iff_eq.mp heq, trapped] at hn
  exact Bool.noConfusion hn

/-! ## Stream counts at the stage ends -/

/-- The digit of stream `s` at phase `p` in cell `v`. -/
def fs (s : ℕ × ℕ) (v p : ℕ) : ℤ := tz s.1 s.2 p v

theorem stream_data : streams9.all (fun s => (tsum (fs s) pieces).natAbs == 24 &&
    decide ((bsum (fs s) pieces).natAbs ≤ 18)) = true := by decide +kernel

theorem x_data : tsum (fs (1, 0)) pieces = 24 ∧ bsum (fs (1, 0)) pieces = 8 := by decide +kernel

theorem valid_of_mem {s : ℕ × ℕ} (hs : s ∈ streams9) : valid s.1 (2 ^ 0 * s.2 % 15) ∧
    2 ^ 0 * s.2 % 15 = s.2 := by
  unfold streams9 at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- The centered count of stream `s` at the end of stage `K`. -/
theorem stream_end {s : ℕ × ℕ} (hs : s ∈ streams9) (K : ℕ) :
    2 * TranslateRecurrence.pre s.1 s.2 x (pre K).length =
      tsum (fs s) pieces * (K * (K + 1)) + 2 * bsum (fs s) pieces * K := by
  obtain ⟨hv, hj⟩ := valid_of_mem hs
  have h := sum_eq (fs s) (K := K) le_rfl
  rw [List.take_length] at h
  rw [← (pre_props (fs s) K).2.2.2, ← h, TranslateRecurrence.pre]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have := digit (p₀ := 0) hv x n
  rw [hj, add_zero] at this
  rw [← this]; rfl

/-! ## Sharpness -/

/-- **Every strictly looser tolerance is met** at arbitrarily large `N`. -/
theorem sharp {τ : ℝ} (hτ : 3 / 1552 < τ) (L : ℕ) : ∃ N ≥ L, ∀ s ∈ streams9,
    |(onesCount (stream s.1 s.2 x) N : ℝ) - N / 2| ≤ τ * N := by
  set δ : ℝ := 6208 * τ - 12 with hδdef
  have hδ : 0 < δ := by simp only [δ]; linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (18 / δ)
  set K := max L K₀
  refine ⟨(pre K).length, le_trans (le_max_left _ _) (le_len K), fun s hs => ?_⟩
  have hd := List.all_eq_true.mp stream_data s hs
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
  obtain ⟨hT, hC⟩ := hd
  have he := stream_end hs K
  rw [pre_count] at he
  have hN := (pre_props (fun _ _ => 0) K).2.1
  generalize hTg : tsum (fs s) pieces = T at hT he
  generalize hCg : bsum (fs s) pieces = C at hC he
  generalize hNg : (pre K).length = N at hN he ⊢
  generalize hcg : onesCount (stream s.1 s.2 x) N = c at he ⊢
  clear hTg hCg hNg hcg hs
  have hT' : T = 24 ∨ T = -24 := by omega
  have hC' : -18 ≤ C ∧ C ≤ 18 := by omega
  have her : 2 * (2 * (c : ℝ) - N) = T * (K * (K + 1)) + 2 * C * K := by exact_mod_cast he
  have hNr : (N : ℝ) = 3104 * K * (K + 1) + 96 * K := by rw [hN]; push_cast; ring
  have hCr1 : (-18 : ℝ) ≤ C := by exact_mod_cast hC'.1
  have hCr2 : (C : ℝ) ≤ 18 := by exact_mod_cast hC'.2
  have hK : (18 : ℝ) / δ ≤ K := le_trans hK₀ (by exact_mod_cast le_max_right L K₀)
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hKK : (0 : ℝ) ≤ K * (K + 1) := by positivity
  have hKδ : 18 ≤ δ * (K + 1) := by
    rw [div_le_iff₀ hδ] at hK; nlinarith
  have hb : |2 * (2 * (c : ℝ) - N)| ≤ 24 * (K * (K + 1)) + 36 * K := by
    rw [her, abs_le]
    have p1 : 0 ≤ ((C : ℝ) + 18) * K := mul_nonneg (by linarith) hK0
    have p2 : 0 ≤ (18 - (C : ℝ)) * K := mul_nonneg (by linarith) hK0
    rcases hT' with h | h <;> rw [h] <;> push_cast <;> constructor <;> nlinarith
  have hgoal : |(c : ℝ) - N / 2| = |2 * (2 * (c : ℝ) - N)| / 4 := by
    rw [show 2 * (2 * (c : ℝ) - N) = 4 * ((c : ℝ) - N / 2) by ring, abs_mul]
    norm_num
  rw [hgoal, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have : 24 * (K * (K + 1)) + 36 * K ≤ τ * N * 4 := by
    rw [hNr]
    have hτ0 : 0 ≤ τ := by linarith
    nlinarith [mul_nonneg hK0 (le_of_lt hδ), hKδ, mul_le_mul_of_nonneg_left hKδ hK0,
      mul_nonneg hτ0 hK0, hδdef]
  linarith

/-! ## Irrationality -/

/-- Ones of `x` in the first `N` digits. -/
noncomputable def S (N : ℕ) : ℤ := onesCount x N

theorem two_S (K : ℕ) : 2 * S (pre K).length = 3116 * K * (K + 1) + 104 * K := by
  have he := stream_end (s := (1, 0)) (by decide) K
  rw [x_data.1, x_data.2, pre_count] at he
  have hs : stream 1 0 x = x := by simp [stream]
  rw [hs] at he
  have hN := (pre_props (fun _ _ => 0) K).2.1
  unfold S
  rw [hN] at he ⊢
  push_cast at he ⊢
  linarith

theorem x_irrational : Irrational x := by
  by_contra hx
  obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
  have hS (N : ℕ) : S N = ∑ n ∈ Finset.range N, (dg x n : ℤ) := HexSixNine.onesCount_int x N
  -- window sums are constant past `n₀`
  have win (N : ℕ) (hN : n₀ ≤ N) : S (N + q) - S N = S (n₀ + q) - S n₀ := by
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [hS, hS, show N + 1 + q = (N + q) + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ← hS, ← hS]
      have := hper (N - n₀)
      rw [show N - n₀ + n₀ + q = N + q by omega, show N - n₀ + n₀ = N by omega] at this
      rw [this]; linarith
  set c := S (n₀ + q) - S n₀
  have aff (N : ℕ) (hN : n₀ ≤ N) (j : ℕ) : S (N + j * q) = S N + j * c := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show N + (j + 1) * q = (N + j * q) + q by ring, ← sub_add_cancel (S (N + j * q + q))
        (S (N + j * q)), win _ (le_trans hN (Nat.le_add_right _ _)), ih]
      push_cast; ring
  -- endpoints with `K = i q (n₀ + 1)`
  set M := q * (n₀ + 1)
  have hM : 0 < M := by positivity
  have hNK (i : ℕ) : (pre (i * M)).length = 3104 * (i * M) * (i * M + 1) + 96 * (i * M) :=
    (pre_props (fun _ _ => 0) _).2.1
  have hge : n₀ ≤ (pre (1 * M)).length := by
    have h1 := le_len (1 * M)
    have h2 : n₀ + 1 ≤ M := Nat.le_mul_of_pos_left _ hq
    omega
  have step (i : ℕ) (hi : 1 ≤ i) : q * (S (pre (i * M)).length - S (pre (1 * M)).length) =
      c * ((pre (i * M)).length - (pre (1 * M)).length : ℤ) := by
    obtain ⟨j, hj⟩ : ∃ j, (pre (i * M)).length = (pre (1 * M)).length + j * q := by
      refine ⟨(3104 * (i * (n₀ + 1)) * (i * M + 1) + 96 * (i * (n₀ + 1))) -
        (3104 * (1 * (n₀ + 1)) * (1 * M + 1) + 96 * (1 * (n₀ + 1))), ?_⟩
      rw [hNK, hNK, Nat.sub_mul]
      have hle : (3104 * (1 * (n₀ + 1)) * (1 * M + 1) + 96 * (1 * (n₀ + 1))) * q ≤
          (3104 * (i * (n₀ + 1)) * (i * M + 1) + 96 * (i * (n₀ + 1))) * q := by
        apply Nat.mul_le_mul_right; gcongr
      have e1 : (3104 * (1 * (n₀ + 1)) * (1 * M + 1) + 96 * (1 * (n₀ + 1))) * q =
          3104 * (1 * M) * (1 * M + 1) + 96 * (1 * M) := by simp only [M]; ring
      have e2 : (3104 * (i * (n₀ + 1)) * (i * M + 1) + 96 * (i * (n₀ + 1))) * q =
          3104 * (i * M) * (i * M + 1) + 96 * (i * M) := by simp only [M]; ring
      omega
    rw [hj, aff _ hge j]
    push_cast; ring
  have h2 := step 2 (by norm_num)
  have h3 := step 3 (by norm_num)
  have f1 := two_S (1 * M)
  have f2 := two_S (2 * M)
  have f3 := two_S (3 * M)
  have e1 : ((pre (1 * M)).length : ℤ) = 3104 * (1 * M) * (1 * M + 1) + 96 * (1 * M) := by
    rw [hNK]; push_cast; ring
  have e2 : ((pre (2 * M)).length : ℤ) = 3104 * (2 * M) * (2 * M + 1) + 96 * (2 * M) := by
    rw [hNK]; push_cast; ring
  have e3 : ((pre (3 * M)).length : ℤ) = 3104 * (3 * M) * (3 * M + 1) + 96 * (3 * M) := by
    rw [hNK]; push_cast; ring
  set L1 : ℤ := ((pre (1 * M)).length : ℤ)
  set L2 : ℤ := ((pre (2 * M)).length : ℤ)
  set L3 : ℤ := ((pre (3 * M)).length : ℤ)
  push_cast at f1 f2 f3 e1 e2 e3 h2 h3
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  -- eliminate `c`: the stage-end counts are not affine in the stage-end lengths
  have key : (q : ℤ) * (47360 * (M : ℤ) ^ 3) = 0 := by
    linear_combination 2 * (L3 - L1) * h2 - 2 * (L2 - L1) * h3 -
      (q : ℤ) * (L3 - L1) * (f2 - f1) + (q : ℤ) * (L2 - L1) * (f3 - f1) -
      (q : ℤ) * ((3116 * (2 * (M : ℤ)) * (2 * M + 1) + 104 * (2 * M)) -
        (3116 * (1 * (M : ℤ)) * (1 * M + 1) + 104 * (1 * M))) * (e3 - e1) +
      (q : ℤ) * ((3116 * (3 * (M : ℤ)) * (3 * M + 1) + 104 * (3 * M)) -
        (3116 * (1 * (M : ℤ)) * (1 * M + 1) + 104 * (1 * M))) * (e2 - e1)
  have : (q : ℤ) * (47360 * (M : ℤ) ^ 3) > 0 := by positivity
  linarith

/-- **The endpoint is sharp.**  One irrational `x` with no fully recurrent trio member meets
every cofinal tolerance strictly above `3/1552` for the trio and the `S0` streams. -/
theorem six_limit : Irrational x ∧
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) ∧
    ∀ τ : ℝ, 3 / 1552 < τ → ∀ L : ℕ, ∃ N ≥ L, ∀ s ∈ streams9,
      |(onesCount (stream s.1 s.2 x) N : ℝ) - N / 2| ≤ τ * N :=
  ⟨x_irrational, not_member, fun _ hτ L => sharp hτ L⟩

end NormalNumbers.SqrtTwoRoutes.SixLimit
