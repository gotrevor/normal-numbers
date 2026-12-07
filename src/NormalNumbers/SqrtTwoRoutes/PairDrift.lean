/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.BalanceDrift

/-!
# Four frequencies at a fixed tolerance force one trio member to show all eight triples

The certificate data is copied into
`experiments/trio_components/pair42_certs.json` and re-checked there with exact integer arithmetic
(`pair_cert_check.py`).

Besides the centered digits `2 d_m - 1` of `m x` (`m = 1, 3, 5`), one extra observable: at cell `v`,
`pairInd v = 3` if the binary pair of `5 x` starting now is `11`, else `-1` (`pairInd_cell`).  For
each of the 42 maximal sets, an integer potential with positive slope `a` and
`rawCost = 2 (|w₁| + |w₃| + |w₅|) + 4 |w₁₁| ≤ 180 a` (`all_ok`, `all_cover`; teeth
`all_ok_teeth`).

* `drift`: if `x` is trapped in `C` from `M` on, `a N - K ≤ D N` for all `N ≥ M`, where
  `D N = Σ_m w_m (2 S_m N - N) + w₁₁ (4 P N - N)`, `S_m = onesCount (m x)`,
  `P N = pairCount x N` (overlapping `11` pairs of `5 x` with start `< N`).
* **`member_of_freq_tol`** (every real `x`, any `0 ≤ ε` with `180 ε < 1`): if at arbitrarily large
  `N` each of `S_1, S_3, S_5` is within `ε N` of `N / 2` and `P` is within `ε N` of `N / 4`, then
  one fixed member of the trio `x, 3x, 5x` has all eight binary triples recurrent.
  **`member_of_freq`**: the readable case `ε = 1/200`.  No convergence, no vanishing tolerance.
* Control `byte_control`: the bytes `15 = 00001111` and `30 = 00011110` times `1, 3, 5` stay inside
  a byte, each product has four ones, and concatenations of the three product pairs omit `010`,
  `111`, `000` respectively (also across seams).  So three exactly balanced digit streams do not
  suffice; the pair statistic is what separates (finite arithmetic check only).

**Weight.**  A fixed-tolerance sufficient condition for the full trio target, with four frequency
returns.  Not known for `√2`: no result in the repo gives any of the four frequency returns for
`√2` (OPEN).
-/

namespace NormalNumbers.SqrtTwoRoutes.PairDrift

open NormalNumbers TriplePin DepthOneKeys TrioMaximalComponents OnesTransfer UniversalEscapeWord
open BalanceDrift (centered dm dg_mul nx telescope step_bit trapped_of_not_escapes)

/-- The centered indicator that the pair of `5 x` starting at the shift of cell `v` is `11`. -/
def pairInd (v : ℕ) : ℤ := if (5 * v / 30) % 4 = 3 then 3 else -1

/-- The pair indicator of `5 x` at `n`. -/
noncomputable def pd (x : ℝ) (n : ℕ) : ℕ :=
  if dg ((5 : ℕ) * x) n = 1 ∧ dg ((5 : ℕ) * x) (n + 1) = 1 then 1 else 0

theorem pairInd_cell (x : ℝ) (n : ℕ) : pairInd (cell x n) = 4 * (pd x n : ℤ) - 1 := by
  have h0 := occurs_code (m := 5) (by norm_num) x n 0 (by simp [word3])
  have h1 := occurs_code (m := 5) (by norm_num) x n 1 (by simp [word3])
  have e0 : dg ((5 : ℕ) * x) n = digitOf 2 (Int.fract ((5 : ℕ) * x)) (n + 0) := rfl
  have e1 : dg ((5 : ℕ) * x) (n + 1) = digitOf 2 (Int.fract ((5 : ℕ) * x)) (n + 1) := rfl
  rw [← e0] at h0
  rw [← e1] at h1
  -- v4.36 port: qualified (`_root_.code` now also resolves).
  simp only [word3, DepthOneKeys.code, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  have hc := (cell_bounds x n).2.2
  unfold pairInd pd
  rw [h0, h1]
  split_ifs with ha hb hb <;> omega

/-- Overlapping `11` pairs of `5 x` with start `< N`. -/
noncomputable def pairCount (x : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n => dg ((5 : ℝ) * x) n = 1 ∧ dg ((5 : ℝ) * x) (n + 1) = 1).card

theorem pairCount_eq_sum (x : ℝ) (N : ℕ) :
    (pairCount x N : ℤ) = ∑ n ∈ Finset.range N, (pd x n : ℤ) := by
  simp only [pairCount, pd, Nat.cast_ofNat, Finset.card_filter]
  push_cast
  rfl

/-- A pair certificate. -/
structure Cert where
  cells : ℕ
  w1 : ℤ
  w3 : ℤ
  w5 : ℤ
  w11 : ℤ
  slope : ℕ
  span : ℕ
  height : List ℕ

/-- The score at cell `v`. -/
def Cert.score (c : Cert) (v : ℕ) : ℤ :=
  c.w1 * centered 1 v + c.w3 * centered 3 v + c.w5 * centered 5 v + c.w11 * pairInd v

/-- The potential. -/
def Cert.pot (c : Cert) (v : ℕ) : ℤ := (c.height.getD v 0 : ℕ)

/-- The weighted cost of a unit tolerance. -/
def Cert.rawCost (c : Cert) : ℤ := 2 * (|c.w1| + |c.w3| + |c.w5|) + 4 * |c.w11|

/-- The finite check. -/
def Cert.check (c : Cert) : Bool :=
  decide (0 < c.slope) && decide (c.rawCost ≤ 180 * c.slope) && (List.range 120).all fun v =>
    !(c.cells.testBit v) || (decide (c.pot v ≤ c.span) && (List.range 2).all fun b =>
      !(c.cells.testBit (nx v b)) ||
        decide (c.pot (nx v b) - c.pot v ≤ c.score v - c.slope))

theorem Cert.check_head {c : Cert} (h : c.check = true) :
    0 < c.slope ∧ c.rawCost ≤ 180 * c.slope := by
  simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem Cert.check_span {c : Cert} (h : c.check = true) {v : ℕ} (hv : v < 120)
    (hC : c.cells.testBit v = true) : c.pot v ≤ c.span := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hC, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem Cert.check_edge {c : Cert} (h : c.check = true) {v b : ℕ} (hv : v < 120) (hb : b < 2)
    (hC : c.cells.testBit v = true) (hC' : c.cells.testBit (nx v b) = true) :
    c.pot (nx v b) - c.pot v ≤ c.score v - c.slope := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 v hv
  simp only [hC, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at this
  have := this.2 b hb
  simpa [hC'] using this

theorem score_le (c : Cert) (v : ℕ) : -(|c.w1| + |c.w3| + |c.w5| + 3 * |c.w11|) ≤ c.score v := by
  have hz : ∀ m, |centered m v| ≤ 1 := fun m => by
    unfold centered dm; rw [abs_le]
    have : m * v % 120 / 60 ≤ 1 := by omega
    constructor <;> omega
  have hp : |pairInd v| ≤ 3 := by unfold pairInd; split_ifs <;> norm_num
  have a1 := abs_mul c.w1 (centered 1 v); have a3 := abs_mul c.w3 (centered 3 v)
  have a5 := abs_mul c.w5 (centered 5 v); have a11 := abs_mul c.w11 (pairInd v)
  have b1 : |c.w1 * centered 1 v| ≤ |c.w1| := by
    rw [a1]; nlinarith [abs_nonneg c.w1, hz 1, abs_nonneg (centered 1 v)]
  have b3 : |c.w3 * centered 3 v| ≤ |c.w3| := by
    rw [a3]; nlinarith [abs_nonneg c.w3, hz 3, abs_nonneg (centered 3 v)]
  have b5 : |c.w5 * centered 5 v| ≤ |c.w5| := by
    rw [a5]; nlinarith [abs_nonneg c.w5, hz 5, abs_nonneg (centered 5 v)]
  have b11 : |c.w11 * pairInd v| ≤ 3 * |c.w11| := by
    rw [a11]; nlinarith [abs_nonneg c.w11, abs_nonneg (pairInd v)]
  unfold Cert.score
  have := neg_abs_le (c.w1 * centered 1 v); have := neg_abs_le (c.w3 * centered 3 v)
  have := neg_abs_le (c.w5 * centered 5 v); have := neg_abs_le (c.w11 * pairInd v)
  linarith

/-- The total score of the first `N` cells is the weighted centered count. -/
theorem sum_score (c : Cert) (x : ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, c.score (cell x t) =
      c.w1 * (2 * (onesCount ((1 : ℕ) * x) N : ℤ) - N) +
        c.w3 * (2 * (onesCount ((3 : ℕ) * x) N : ℤ) - N) +
        c.w5 * (2 * (onesCount ((5 : ℕ) * x) N : ℤ) - N) +
        c.w11 * (4 * (pairCount x N : ℤ) - N) := by
  have hs := fun (m : ℕ) (hm : m = 1 ∨ m = 3 ∨ m = 5) => BalanceDrift.sum_centered hm x 0 N
  simp only [zero_add] at hs
  have hW : ∀ m, BalanceDrift.W m x 0 N = (onesCount ((m : ℕ) * x) N : ℤ) := fun m => by
    simp only [BalanceDrift.W, zero_add, WindowDeficit.onesCount_eq_sum]; push_cast; rfl
  have hp : ∑ t ∈ Finset.range N, pairInd (cell x t) = 4 * (pairCount x N : ℤ) - N := by
    simp only [pairInd_cell, Finset.sum_sub_distrib, ← Finset.mul_sum, pairCount_eq_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  simp only [Cert.score, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs 1 (by norm_num), hs 3 (by norm_num), hs 5 (by norm_num), hp, hW, hW, hW]

/-- **The drift**: a trapped orbit has `a N - K ≤` the total score. -/
theorem drift {c : Cert} (hc : c.check = true) {x : ℝ} {M : ℕ}
    (H : ∀ n, M ≤ n → c.cells.testBit (cell x n) = true) :
    ∃ K : ℤ, ∀ N, M ≤ N → (c.slope : ℤ) * N - K ≤ ∑ t ∈ Finset.range N, c.score (cell x t) := by
  set R := |c.w1| + |c.w3| + |c.w5| + 3 * |c.w11|
  refine ⟨c.slope * M + c.span + M * R, fun N hN => ?_⟩
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hstep : ∀ i, c.pot (cell x (M + (i + 1))) - c.pot (cell x (M + i)) ≤
      1 * c.score (cell x (M + i)) - c.slope := by
    intro i
    obtain ⟨b, hb, e⟩ := step_bit x (M + i)
    rw [one_mul, show M + (i + 1) = M + i + 1 by ring, e]
    exact c.check_edge hc (cell_bounds x _).2.2 hb (H _ (by omega))
      (by rw [← e]; exact H _ (by omega))
  have ht := telescope (fun i => c.score (cell x (M + i))) (fun i => c.pot (cell x (M + i)))
    c.slope 1 hstep T
  have h0 : c.pot (cell x (M + 0)) ≤ c.span :=
    c.check_span hc (cell_bounds x _).2.2 (H _ (by omega))
  have h1 : 0 ≤ c.pot (cell x (M + T)) := by unfold Cert.pot; positivity
  have hpre : -(M * R) ≤ ∑ t ∈ Finset.range M, c.score (cell x t) := by
    have := Finset.card_nsmul_le_sum (Finset.range M) (fun t => c.score (cell x t)) (-R)
      (fun t _ => score_le c _)
    simp only [Finset.card_range, nsmul_eq_mul] at this
    linarith
  rw [Finset.sum_range_add]
  push_cast
  linarith

/-- **Escape at a fixed tolerance.** -/
theorem escape_of_tol {c : Cert} (hc : c.check = true) {x : ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : 180 * ε < 1)
    (h : ∀ N₀ : ℕ, ∃ N ≥ N₀, |(onesCount x N : ℝ) - N / 2| ≤ ε * N ∧
      |(onesCount (3 * x) N : ℝ) - N / 2| ≤ ε * N ∧ |(onesCount (5 * x) N : ℝ) - N / 2| ≤ ε * N ∧
      |(pairCount x N : ℝ) - N / 4| ≤ ε * N) :
    Escapes c.cells x := by
  by_contra hE
  obtain ⟨M, H⟩ := trapped_of_not_escapes hE
  obtain ⟨K, hK⟩ := drift hc H
  obtain ⟨hs, hraw⟩ := c.check_head hc
  have hsR : (1 : ℝ) ≤ c.slope := by exact_mod_cast hs
  have hrawR : (c.rawCost : ℝ) ≤ 180 * c.slope := by exact_mod_cast hraw
  have hgap : 0 < 1 - 180 * ε := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K : ℝ) / (1 - 180 * ε))
  obtain ⟨N, hN, h1, h3, h5, hp⟩ := h (max N₀ M)
  have hk := hK N (le_trans (le_max_right _ _) hN)
  rw [sum_score] at hk
  have hkR : ((c.slope : ℤ) : ℝ) * N - K ≤ (c.w1 : ℝ) * (2 * (onesCount ((1 : ℕ) * x) N : ℝ) - N) +
      c.w3 * (2 * (onesCount ((3 : ℕ) * x) N : ℝ) - N) +
      c.w5 * (2 * (onesCount ((5 : ℕ) * x) N : ℝ) - N) + c.w11 * (4 * (pairCount x N : ℝ) - N) := by
    exact_mod_cast hk
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hkR
  have hNn : (0 : ℝ) ≤ N := by positivity
  have bnd : ∀ (w : ℤ) (k : ℝ) (s : ℝ), 0 < k → |s - N / k| ≤ ε * N →
      (w : ℝ) * (k * s - N) ≤ |(w : ℝ)| * (k * ε * N) := by
    intro w k s hk hs
    calc (w : ℝ) * (k * s - N) ≤ |(w : ℝ) * (k * s - N)| := le_abs_self _
      _ = |(w : ℝ)| * (k * |s - N / k|) := by
          rw [abs_mul, show k * s - (N : ℝ) = k * (s - N / k) by field_simp, abs_mul,
            abs_of_pos hk]
      _ ≤ |(w : ℝ)| * (k * (ε * N)) := by gcongr
      _ = |(w : ℝ)| * (k * ε * N) := by ring
  have e1 := bnd c.w1 2 _ (by norm_num) h1
  have e3 := bnd c.w3 2 _ (by norm_num) h3
  have e5 := bnd c.w5 2 _ (by norm_num) h5
  have e11 := bnd c.w11 4 _ (by norm_num) (by simpa using hp)
  have hraw' : ((c.rawCost : ℤ) : ℝ) = 2 * (|(c.w1 : ℝ)| + |(c.w3 : ℝ)| + |(c.w5 : ℝ)|) +
      4 * |(c.w11 : ℝ)| := by simp [Cert.rawCost]
  have hD : (c.slope : ℝ) * N - K ≤ c.rawCost * (ε * N) := by
    push_cast at hkR
    rw [hraw']
    nlinarith
  have hEN : (c.rawCost : ℝ) * (ε * N) ≤ 180 * c.slope * (ε * N) :=
    mul_le_mul_of_nonneg_right hrawR (by positivity)
  have hNbig : (K : ℝ) / (1 - 180 * ε) < N :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  rw [div_lt_iff₀ hgap] at hNbig
  have hmul : (N : ℝ) * (1 - 180 * ε) ≤ c.slope * ((N : ℝ) * (1 - 180 * ε)) :=
    le_mul_of_one_le_left (by positivity) hsR
  nlinarith

/-! ## The 42 certificates -/

/-- The 42 certificates (re-checked by `pair_cert_check.py`). -/
def certs : List Cert := [
  ⟨36792537371125557002475301209633247, -5, 6, 0, -5, 2, 44,
   [20, 20, 16, 20, 18, 0, 20, 20, 20, 0, 0, 0, 22, 22, 22, 0, 22, 22, 0, 0, 0, 0, 0, 0, 24,
    0, 24, 8, 24, 0, 2, 2, 24, 24, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 38, 0, 0, 0,
    38, 38, 22, 0, 38, 38, 0, 0, 16, 16, 14, 16, 16, 0, 38, 38, 38, 0, 0, 0, 20, 20, 20, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 44, 44, 0, 0, 0, 28, 28, 0, 0, 0, 0, 0, 0,
    0, 40, 40, 0, 24, 0, 0, 0, 36, 40, 40, 0, 0, 0, 0, 0]⟩,
  ⟨10105380597948615515285406621311, -6, -10, -44, 15, 1, 140,
   [36, 36, 36, 36, 36, 36, 80, 0, 0, 80, 52, 80, 124, 0, 0, 0, 0, 0, 124, 124, 0, 96, 96,
    96, 80, 0, 0, 0, 0, 0, 88, 88, 0, 0, 0, 88, 132, 140, 140, 0, 0, 0, 92, 0, 0, 92, 0, 92,
    0, 52, 52, 52, 0, 0, 0, 0, 0, 0, 0, 0, 112, 112, 112, 0, 0, 0, 0, 0, 0, 0, 112, 112, 68,
    0, 0, 76, 0, 76, 128, 128, 0, 108, 60, 108, 108, 108, 0, 0, 0, 0, 108, 108, 0, 0, 0, 108,
    36, 44, 44, 96, 96, 96, 96, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨7526738118861183995490944784383, 0, -1, 0, -7, 2, 38,
   [26, 26, 26, 26, 26, 26, 6, 6, 6, 26, 32, 0, 12, 0, 0, 12, 12, 0, 32, 32, 38, 0, 0, 0, 18,
    0, 0, 0, 0, 0, 18, 18, 18, 0, 0, 0, 10, 10, 10, 10, 14, 0, 26, 0, 0, 0, 0, 0, 2, 4, 10,
    10, 0, 0, 0, 0, 0, 0, 0, 0, 22, 22, 22, 22, 22, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 14, 14, 0,
    14, 6, 8, 20, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 10, 10, 16, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨3960245147752789432974773001255, -8, -4, -2, 1, 1, 68,
   [44, 0, 12, 0, 0, 24, 0, 0, 0, 0, 36, 36, 48, 0, 0, 0, 48, 48, 0, 0, 44, 48, 48, 48, 52,
    52, 0, 0, 0, 0, 0, 0, 0, 56, 56, 0, 0, 0, 0, 0, 48, 48, 52, 0, 0, 52, 52, 52, 56, 0, 56,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 60, 60, 0, 0, 60, 60, 0, 60, 0, 60, 60, 64, 0, 0, 0, 0, 0,
    0, 0, 0, 56, 56, 56, 64, 64, 0, 0, 0, 0, 64, 64, 64, 64, 64, 64, 68, 0, 0, 0, 68, 68, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨28958452309581609150569854779027659, 0, 0, -1, -2, 1, 14,
   [6, 2, 0, 4, 0, 0, 6, 6, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 8, 8, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 10, 0, 2, 10, 10, 10,
    0, 0, 6, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 10,
    10, 14, 0, 14, 14, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 8, 8, 12, 12, 0, 0, 4, 0, 0, 12, 12, 0,
    12, 0, 0, 0, 0, 0]⟩,
  ⟨1188423614061682568345685033887, -2, 2, -1, 0, 1, 8,
   [4, 4, 4, 4, 4, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0,
    2, 2, 2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    6, 6, 6, 6, 6, 0, 0, 6, 6, 0, 0, 0, 4, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨21377975396994857778358546679953447, -2, 3, -5, 3, 1, 12,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 0, 12, 12, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0,
    2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 8, 8, 0, 0, 0, 8,
    0, 0, 8, 8, 8, 0, 0, 8, 8, 8, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 10, 10, 10, 10, 10, 10, 4, 4, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 12, 0, 0, 0, 0, 0, 8,
    0, 0, 0, 0, 0]⟩,
  ⟨1228056966235743688533539029527, -2, 3, -4, 2, 1, 20,
   [6, 6, 6, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 14, 0, 10, 2, 0, 0, 0, 0,
    0, 6, 6, 0, 0, 6, 6, 2, 6, 6, 0, 0, 0, 20, 0, 0, 0, 0, 16, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 12, 12, 12, 0, 0, 0, 0, 0, 0, 8, 12, 8, 0, 0, 0, 4, 0, 4, 4, 4, 0, 0, 0, 0, 20, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 4, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]⟩,
  ⟨21380490905661500359673386614421543, 0, 1, -5, 3, 1, 12,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 0, 4, 0, 4, 4, 0, 0, 0, 4, 0,
    0, 8, 8, 8, 0, 0, 8, 8, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 0, 0, 0,
    0, 6, 6, 6, 6, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0,
    0]⟩,
  ⟨22693772111137443837748187163031791, 3, -5, -8, 3, 1, 30,
   [4, 10, 10, 16, 0, 16, 22, 22, 0, 0, 0, 22, 28, 28, 28, 0, 0, 0, 0, 0, 0, 0, 28, 28, 18,
    18, 18, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 14, 0, 0, 14,
    14, 14, 14, 14, 0, 14, 0, 0, 30, 30, 30, 0, 0, 0, 30, 30, 0, 0, 0, 30, 16, 16, 16, 0, 0,
    0, 0, 0, 0, 0, 8, 8, 18, 22, 22, 0, 0, 0, 22, 22, 0, 22, 0, 22, 4, 4, 0, 0, 0, 6, 20, 20,
    0, 20, 20, 20, 18, 0, 20, 0, 0, 0, 20, 0, 0, 0, 0, 0]⟩,
  ⟨4247447387595344046334223846967, -2, -2, -4, 3, 1, 24,
   [12, 0, 4, 0, 8, 8, 0, 0, 0, 12, 12, 12, 0, 0, 0, 0, 0, 0, 16, 16, 12, 8, 8, 12, 12, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 12, 24, 0, 24, 0, 16, 16, 12, 0, 0, 12, 12, 0, 12, 12, 12, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 0, 24, 0, 0, 0, 0, 0, 12, 12, 16, 0, 0, 0, 0, 16, 0, 0,
    0, 12, 12, 12, 20, 20, 0, 0, 0, 0, 20, 20, 20, 0, 0, 8, 16, 0, 16, 0, 16, 16, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨9006088747547960288612339162223, 1, -3, -2, 1, 1, 10,
   [2, 4, 2, 4, 0, 4, 6, 0, 0, 0, 6, 6, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 6, 6, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 4, 4, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0,
    10, 10, 10, 0, 0, 0, 10, 0, 0, 0, 10, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0,
    0, 0, 6, 6, 0, 6, 0, 6, 4, 0, 0, 0, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0]⟩,
  ⟨15860922300280956709020476836661688, 0, -2, 13, -4, 1, 28,
   [0, 0, 0, 26, 26, 26, 0, 18, 14, 0, 0, 18, 0, 0, 10, 10, 6, 2, 0, 0, 0, 0, 10, 10, 0, 0,
    0, 0, 28, 0, 24, 28, 24, 24, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0,
    0, 0, 16, 0, 0, 0, 0, 12, 12, 4, 0, 4, 0, 12, 8, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 10, 10, 2, 10, 6, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 22, 22, 0,
    0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0]⟩,
  ⟨78005942566612050327243034040, -3, -1, 1, 0, 1, 12,
   [0, 0, 0, 0, 4, 4, 0, 2, 6, 0, 4, 6, 0, 0, 0, 4, 6, 6, 0, 0, 6, 0, 4, 6, 0, 0, 0, 0, 0, 0,
    4, 8, 10, 10, 10, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 6, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 4, 8, 6, 10, 10, 0, 8, 10, 0, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 10, 12, 0, 0,
    0, 0, 0, 0, 10, 10, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0]⟩,
  ⟨19793155249939559240894810087778536, 3, -5, 13, -4, 1, 42,
   [0, 0, 0, 40, 0, 40, 32, 32, 0, 0, 0, 32, 0, 24, 24, 0, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0,
    42, 42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 0, 0, 0, 42, 42, 42,
    0, 24, 24, 0, 0, 0, 0, 26, 26, 26, 0, 18, 26, 26, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 18, 18, 0, 18, 18, 0, 0, 0, 18, 18, 10, 18, 0, 18, 0, 0, 0, 0, 0, 30, 30, 30, 18, 30,
    30, 30, 0, 0, 16, 16, 16, 16, 0, 0, 0, 0, 0, 0]⟩,
  ⟨48296552291035330455892103096, -8, 0, 12, -3, 3, 44,
   [0, 0, 0, 12, 24, 24, 0, 8, 20, 20, 16, 20, 0, 0, 0, 4, 0, 4, 16, 16, 12, 0, 12, 12, 0, 0,
    0, 0, 0, 0, 12, 24, 20, 0, 0, 24, 0, 24, 24, 24, 20, 20, 0, 0, 0, 20, 16, 20, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 20, 4, 16, 0, 0, 0, 0, 0, 20, 20, 0, 0, 0, 44, 44, 44, 44,
    44, 40, 0, 40, 40, 0, 0, 0, 0, 0, 0, 16, 28, 24, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1172214493065933312983960, -2, 1, 0, 0, 1, 2,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1095858667637585062716831591479626144, 0, 0, 9, -2, 1, 20,
   [0, 0, 0, 0, 0, 18, 0, 18, 14, 0, 0, 10, 0, 0, 10, 10, 6, 4, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0,
    20, 20, 0, 20, 16, 16, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0,
    0, 12, 0, 12, 12, 0, 0, 8, 8, 4, 0, 0, 8, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 6, 6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 14, 14, 0, 0, 0, 0, 4,
    4, 0, 0, 4, 0, 2, 4]⟩,
  ⟨472893329783339868250648287776, -4, 0, -2, 1, 1, 16,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 8, 0, 0, 0, 8, 8, 8, 8, 0, 0, 4, 8, 8, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 8, 8, 12, 0, 12, 0, 0, 0, 0, 0, 0, 8, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 8, 0, 12, 12, 12, 0, 12, 12, 0, 12, 12, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 12, 16, 16, 16, 16, 16, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1184467657635314704396825773874378784, 2, -3, -7, 3, 1, 20,
   [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 12, 20, 20, 20, 0, 0, 0, 0, 0, 0, 0, 16, 16, 10, 10, 10,
    10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 8, 0, 0, 8, 8, 8, 8,
    0, 0, 8, 8, 8, 0, 0, 20, 0, 0, 0, 20, 20, 0, 0, 0, 20, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 14, 14, 0, 0, 0, 0, 14, 0, 14, 0, 14, 0, 0, 0, 0, 0, 0, 12, 12, 0, 12, 12, 12, 12,
    0, 0, 0, 0, 0, 12, 0, 0, 12, 12, 12]⟩,
  ⟨1260224138891650159754638792736, -13, 5, -11, 5, 4, 46,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 20, 0, 0, 0, 0, 0, 8, 8, 0, 0, 20, 20, 8, 0, 0, 0,
    0, 0, 0, 8, 0, 8, 8, 8, 16, 16, 16, 0, 0, 0, 0, 0, 0, 38, 38, 38, 28, 28, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 28, 0, 0, 16, 0, 28, 14, 0, 0, 14, 14, 14, 22, 22, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 46, 34, 46, 30, 30, 38, 38, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨1283106110783018538374370167886412320, -3, 5, -4, 3, 1, 22,
   [0, 0, 0, 0, 0, 8, 0, 0, 0, 8, 0, 6, 20, 20, 20, 0, 16, 16, 6, 0, 0, 0, 4, 4, 10, 0, 10,
    0, 10, 10, 0, 0, 0, 6, 6, 6, 8, 8, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 18, 0, 0, 0, 18, 18,
    0, 0, 0, 18, 18, 18, 0, 0, 14, 0, 14, 12, 14, 14, 10, 0, 0, 14, 8, 8, 8, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 18, 18, 14, 18, 16, 16, 0, 0, 0, 0, 0, 0, 0, 16, 16,
    16, 22, 0, 0, 0, 22, 22, 16, 0, 16, 10, 16, 10]⟩,
  ⟨1184452465519096305820646576067213344, -1, 0, -7, 3, 1, 14,
   [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 14, 14, 14, 0, 0, 0, 10, 0, 0, 0, 10, 10, 4, 0, 4, 4,
    4, 4, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 8, 0, 0, 0, 8, 8, 8, 0,
    0, 8, 8, 8, 0, 0, 14, 0, 0, 0, 14, 14, 0, 10, 0, 14, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 14, 0, 14, 10, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 0, 0,
    0, 0, 0, 12, 0, 0, 12, 12, 12]⟩,
  ⟨1306182166017265516975419902553778400, 3, -3, 9, -2, 1, 30,
   [0, 0, 0, 0, 0, 28, 28, 28, 0, 0, 0, 20, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0,
    30, 30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 26, 26, 26, 0,
    16, 16, 14, 16, 14, 0, 0, 18, 18, 0, 10, 18, 18, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 10, 10, 0, 10, 10, 0, 10, 10, 10, 0, 2, 0, 0, 0, 0, 0, 0, 18, 18, 18, 18, 18,
    10, 0, 0, 0, 8, 8, 8, 0, 6, 8, 4, 6, 4]⟩,
  ⟨76753457045957775873989905312, -5, 2, 3, 0, 2, 14,
   [0, 0, 0, 0, 0, 6, 0, 4, 4, 4, 0, 4, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0,
    0, 6, 4, 2, 4, 4, 0, 6, 6, 6, 0, 0, 0, 0, 0, 10, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 8, 6, 6, 6, 0, 4, 4, 6, 0, 6, 0, 0, 0, 14, 14, 14, 14, 14, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 14, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0]⟩,
  ⟨153573576276104636308243425303490752, 0, 5, 0, -4, 1, 20,
   [0, 0, 0, 0, 0, 0, 10, 10, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 4, 6,
    6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 10, 14, 0, 6, 6, 6, 14,
    14, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 16,
    16, 16, 16, 0, 20, 0, 0, 0, 0, 4, 6, 0, 0, 0, 0, 4, 8, 8, 12, 0, 0, 4, 0, 0, 4, 4, 0, 12,
    12, 12, 0, 0, 0]⟩,
  ⟨1188423614127399094107201573824, -3, 1, -1, 0, 1, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0,
    0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 4, 4, 0, 6, 6, 6, 0, 0, 0, 4, 0, 0, 2, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨119869285869742751991363017103635392, -1, 5, 1, -4, 1, 28,
   [0, 0, 0, 0, 0, 0, 18, 18, 18, 18, 0, 0, 16, 16, 16, 2, 16, 16, 16, 0, 0, 0, 0, 0, 16, 0,
    16, 0, 8, 16, 0, 2, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 24,
    24, 8, 0, 16, 16, 24, 0, 0, 0, 0, 10, 10, 0, 24, 24, 24, 0, 0, 0, 10, 10, 10, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 28, 0, 0, 0, 14, 14, 0, 0, 0, 0, 0, 0, 0, 22, 22,
    0, 6, 0, 0, 0, 14, 14, 14, 0, 22, 0, 0, 0]⟩,
  ⟨1328776119062107194896170302123409408, 2, 0, 10, -1, 1, 36,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 16, 16, 8, 8, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 20, 20, 0, 0, 20, 20, 20, 20, 0, 20, 12, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0,
    36, 28, 28, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 0, 0, 0, 0, 0, 28, 0, 28, 28, 28,
    20, 20, 0, 0, 0, 24, 16, 8, 0, 0, 0, 0, 0, 16, 0, 0, 0, 36, 36, 36, 0, 32, 24, 0, 0, 24,
    0, 24, 24, 24, 12, 12, 16, 16, 4, 8, 0, 8]⟩,
  ⟨1321281689348205919609091429177884672, 6, 10, -16, 15, 1, 136,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 104, 104, 104, 104, 52, 104, 104, 56,
    0, 0, 0, 56, 56, 0, 0, 0, 0, 56, 56, 116, 116, 116, 0, 136, 136, 84, 0, 84, 0, 0, 32, 60,
    60, 0, 0, 0, 0, 0, 0, 0, 60, 16, 60, 0, 0, 0, 0, 0, 0, 0, 0, 60, 60, 60, 60, 40, 0, 40,
    0, 0, 40, 0, 0, 0, 88, 88, 36, 96, 0, 0, 0, 96, 96, 0, 0, 0, 0, 0, 44, 44, 44, 44, 0, 72,
    72, 0, 0, 0, 0, 0, 28, 60, 60, 88, 0, 0, 44, 16, 44, 0, 0, 44, 44]⟩,
  ⟨1278441456155818995649447593748856832, 0, 4, -2, 1, 1, 12,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 8, 8, 0, 8, 0, 4, 8,
    0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 0, 0, 0, 12, 0, 0, 0, 8,
    12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 0, 0, 0, 8, 4, 0, 4,
    0, 8, 8]⟩,
  ⟨1184995958451658229123493760403767296, 8, 4, -2, 1, 1, 80,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 80, 0, 0, 0, 80, 72, 72, 68,
    72, 72, 72, 0, 0, 0, 0, 72, 72, 68, 68, 68, 0, 0, 0, 0, 0, 0, 0, 0, 76, 68, 68, 0, 68, 0,
    64, 60, 0, 0, 68, 36, 68, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68, 0, 68, 60, 60, 60, 0, 0, 60, 60,
    56, 0, 0, 0, 0, 0, 68, 64, 0, 0, 0, 0, 0, 0, 0, 64, 64, 56, 56, 56, 56, 0, 0, 56, 52, 0,
    0, 0, 52, 48, 48, 0, 0, 0, 0, 36, 0, 0, 24, 12, 0]⟩,
  ⟨1227658719510675034290137380965580800, 4, 3, -5, 2, 1, 40,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 39, 0, 40, 0, 40, 32, 0, 0, 32,
    32, 32, 0, 0, 0, 0, 32, 32, 32, 32, 32, 0, 0, 0, 39, 0, 0, 0, 0, 39, 25, 25, 0, 0, 0, 0,
    0, 33, 0, 33, 19, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33, 33, 33, 23, 23, 23, 0, 0, 23, 23,
    23, 0, 36, 0, 36, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 20, 20, 20, 20, 27, 27, 0, 0, 0,
    0, 0, 0, 28, 28, 28, 0, 0, 0, 21, 21, 0, 14, 7, 0]⟩,
  ⟨19672709877444971822123539646906368, 8, -4, 0, 1, 3, 20,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 20, 20, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 0, 0, 8, 0, 0, 0, 12, 12, 12, 0, 12,
    12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 4, 0, 0, 4, 4, 4, 4, 0,
    0, 0, 0, 0, 0]⟩,
  ⟨1205915185104976041028150794610802688, 5, -9, -9, 6, 3, 38,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 22, 22, 22, 34, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 14, 14, 14, 0, 14, 0, 0, 14, 20, 20, 20, 0, 0, 0, 0,
    0, 0, 20, 18, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 38, 0, 0, 0, 0, 38, 0, 0, 0, 0,
    0, 0, 24, 24, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 24, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0,
    0, 26, 0, 0, 0, 0, 24, 0, 22, 20, 24]⟩,
  ⟨21260045976842696805417956313923584, 13, -5, -9, 5, 4, 50,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 50, 50, 50, 50, 38, 30, 38,
    0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 34, 26, 26, 26, 0, 0, 26, 20, 0, 12, 0, 0,
    20, 0, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 40, 40, 30, 30, 30, 0, 0, 0, 0, 0,
    0, 8, 8, 8, 20, 20, 20, 0, 20, 0, 0, 0, 0, 0, 0, 20, 12, 12, 0, 0, 0, 4, 0, 0, 0, 0, 0,
    12, 22, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0]⟩,
  ⟨1296815478419153375719723313350574080, 8, -4, 0, 1, 3, 24,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 20, 24, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 12, 8, 0, 0, 12, 0, 0, 0, 16, 12, 0, 0,
    16, 12, 12, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 20, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4,
    0, 4, 0, 8, 8, 8, 4, 4, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 8, 8, 8, 8, 4, 0, 0, 0, 0, 0, 8, 8,
    4, 0, 0, 4, 0, 0, 4, 0]⟩,
  ⟨22573331684358429421839060161265664, 4, 0, -2, 1, 1, 16,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 16, 12, 12, 12, 12,
    8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 12, 8, 0, 8, 8, 0, 8, 8, 8, 0,
    4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 8, 8, 8, 0, 0, 0, 0, 0, 0, 8, 0, 8, 8, 8,
    8, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 4, 0, 0, 4, 4, 4, 4, 0, 0, 0, 4, 4, 0, 4, 0, 0, 0, 0, 0,
    0, 0, 0, 0]⟩,
  ⟨30219760951451047605244088085905408, 5, -1, -1, -1, 2, 16,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16,
    16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 0, 0, 0, 10, 0, 10, 10, 6, 0, 8,
    8, 4, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 12, 0, 0, 0, 0, 0, 10, 10,
    10, 0, 6, 6, 2, 4, 6, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 6, 6, 6, 6, 2, 0, 0, 0, 4, 0, 4,
    4, 0, 0, 6, 0, 0, 0, 0, 0]⟩,
  ⟨154182679914540907106804682289315840, 3, 1, -1, -1, 2, 8,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8,
    0, 0, 0, 0, 0, 0, 8, 8, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 6, 6, 0, 6, 4, 4, 6, 6, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6,
    0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0]⟩,
  ⟨155484556992723713845538153536946176, 8, 0, 0, -3, 3, 36,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 28, 32,
    32, 0, 0, 0, 0, 0, 0, 32, 32, 0, 32, 36, 36, 36, 36, 36, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0,
    20, 8, 24, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, 24, 0, 0, 0, 24, 24, 28,
    28, 28, 0, 16, 0, 0, 12, 16, 4, 0, 0, 0, 0, 0, 0, 16, 16, 0, 16, 20, 20, 20, 20, 8, 0, 0,
    0, 12, 12, 12, 12, 0, 0, 16, 16, 4, 0, 0, 0]⟩,
  ⟨133740942483595780889468563301072896, 2, -1, 0, 0, 1, 2,
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩]

set_option maxRecDepth 100000 in
theorem all_ok : certs.all Cert.check = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem all_cover : maxima.all (fun p => certs.any fun c => c.cells == p.2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Teeth**: raising every slope by one breaks the check (the slopes are tight). -/
theorem all_ok_teeth : (certs.map fun c => ({ c with slope := c.slope + 1 } : Cert)).all
    Cert.check = false := by decide +kernel

/-- **Four frequency returns at a fixed tolerance `ε < 1/180` give one trio member with all eight
triples recurrent.** -/
theorem member_of_freq_tol {x : ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : 180 * ε < 1)
    (h : ∀ N₀ : ℕ, ∃ N ≥ N₀, |(onesCount x N : ℝ) - N / 2| ≤ ε * N ∧
      |(onesCount (3 * x) N : ℝ) - N / 2| ≤ ε * N ∧ |(onesCount (5 * x) N : ℝ) - N / 2| ≤ ε * N ∧
      |(pairCount x N : ℝ) - N / 4| ≤ ε * N) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ (∀ t < 8, Rec3 (5 * x) t) := by
  rw [member_iff_escapes]
  intro p hp
  obtain ⟨c, hc, hcp⟩ := List.any_eq_true.1 (List.all_eq_true.1 all_cover p hp)
  rw [← beq_iff_eq.1 hcp]
  exact escape_of_tol (List.all_eq_true.1 all_ok c hc) hε hε1 h

/-- **The `1/200` form.** -/
theorem member_of_freq {x : ℝ}
    (h : ∀ N₀ : ℕ, ∃ N ≥ N₀, |(onesCount x N : ℝ) - N / 2| ≤ N / 200 ∧
      |(onesCount (3 * x) N : ℝ) - N / 2| ≤ N / 200 ∧
      |(onesCount (5 * x) N : ℝ) - N / 2| ≤ N / 200 ∧ |(pairCount x N : ℝ) - N / 4| ≤ N / 200) :
    (∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ (∀ t < 8, Rec3 (5 * x) t) := by
  refine member_of_freq_tol (ε := 1 / 200) (by norm_num) (by norm_num) fun N₀ => ?_
  obtain ⟨N, hN, h1, h3, h5, hp⟩ := h N₀
  exact ⟨N, hN, by linarith, by linarith, by linarith, by linarith⟩

/-! ## Control: three balanced streams are not enough -/

/-- The binary digits of a byte, most significant first. -/
def bits8 (b : ℕ) : List ℕ := (List.range 8).reverse.map fun i => b / 2 ^ i % 2

/-- `u` occurs in some two-byte concatenation of `B`. -/
def occursIn (B : List ℕ) (u : List ℕ) : Bool :=
  B.any fun b => B.any fun b' => (List.range 16).any fun i =>
    decide (u.length + i ≤ 16) && ((bits8 b ++ bits8 b').drop i).take u.length == u

/-- **Control** (finite arithmetic): `15, 30` times `1, 3, 5` stay below `256` with four ones each;
the `x`, `3x`, `5x` byte pairs omit `010`, `111`, `000` within and across seams. -/
theorem byte_control :
    [1, 3, 5].all (fun m => [15, 30].all fun b => decide (m * b < 256) &&
      ((bits8 (m * b)).sum == 4)) = true ∧
    occursIn [15, 30] [0, 1, 0] = false ∧ occursIn [45, 90] [1, 1, 1] = false ∧
      occursIn [75, 150] [0, 0, 0] = false := by decide

end NormalNumbers.SqrtTwoRoutes.PairDrift
