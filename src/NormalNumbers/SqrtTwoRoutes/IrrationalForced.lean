/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveDrift
import NormalNumbers.SqrtTwoRoutes.TriplePinCert

/-!
# 196 drift constraints that every irrational number breaks, and 54 unavoidable keys

A survival census (196 of 718 drift constraints lose on every irrational tail, five normalized
directions), with an independent count
(`experiments/trio_components/irrational_forced.py`) and Lean proof.

A `FiveWindow` certificate `c` is **forced by** a cell set `B` (`forcedBy`) if `score ≤ slope` on
all 120 cells and `score < slope` on `B`; then every visit to `B` costs at least `1`, so `span + 1`
visits give a subwindow escape (`escape_of_forced`).  Five sets, each visited infinitely often by
every irrational `x` (`visits`): the digit of `3x` is `0` or is `1`, the digit of `x` is `1`, the
pair of `x` is not `11`, the pair of `x` is `10`.

* `forced_count`: exactly 196 of the 718 certificates are forced (kernel).
* **`unavoidable`**: for each of the 54 keys all of whose certificates are forced
  (`unavoidable_count`), no irrational `x` stays in the key's allowed cells on a whole tail: `x`,
  `3x`, `5x` cannot eventually all miss their key triples.  Proof: a whole-tail path lies in one
  mask on every long window (`cover`), so its certificate drifts on every subwindow (`drift_sub`), but
  every certificate of the key escapes on some finite window.  Control `rational_control`: the
  rational `x = 0` avoids the unavoidable key `(1, 1, 1)` forever.

**Weight.**  The irrationality-forced part of `SubwindowEscape`, subtracted from the arithmetic
target: the remaining 522 constraints admit irrational controls with permanent drift
(numerics).  The 54 keys are a statement about every irrational number, nothing specific to `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveWindow

open NormalNumbers TriplePin TrioMaximalComponents UniversalEscapeWord
open DepthOneKeys hiding allowed
open BalanceDrift (dm nx step_bit)
open LocalWindow (allowed pairM)

/-- The five cell sets: digit of `3x` is `0` / `1`, digit of `x` is `1`, pair of `x` not `11`,
pair of `x` is `10`. -/
def Bset (k v : ℕ) : Bool :=
  match k with
  | 0 => dm 3 v == 0
  | 1 => dm 3 v == 1
  | 2 => dm 1 v == 1
  | 3 => 1 * v % 120 / 30 != 3
  | _ => 1 * v % 120 / 30 == 2

/-- Certificate `c` is forced by set `k`. -/
def forcedBy (k : ℕ) (c : FCert) : Bool :=
  (List.range 120).all fun v => decide (c.score v ≤ c.slope) &&
    (!(Bset k v) || decide (c.score v < c.slope))

/-- Certificate `c` is forced by one of the five sets. -/
def forced (c : FCert) : Bool := (List.range 5).any fun k => forcedBy k c

theorem forced_count :
    ((List.range 512).map fun i => ((keyData i).certs.filter forced).length).sum = 196 := by
  decide +kernel

/-- The keys all of whose certificates are forced. -/
def unavoidableKeys : List ℕ := (List.range 512).filter fun i => (keyData i).certs.all forced

theorem unavoidable_count : unavoidableKeys.length = 54 := by decide +kernel

/-! ## Visits of irrational numbers -/

theorem exists_zero_digit {x : ℝ} (hx : Irrational x) (n : ℕ) : ∃ p, n ≤ p ∧ dg x p = 0 := by
  obtain ⟨j, hj, hne⟩ := irrational_no_period_two hx n
  have a := dg_le x j
  have b := dg_le x (j + 2)
  by_cases h : dg x j = 0
  · exact ⟨j, hj, h⟩
  · exact ⟨j + 2, by omega, by omega⟩

theorem exists_one_digit' {x : ℝ} (hx : Irrational x) (n : ℕ) : ∃ p, n ≤ p ∧ dg x p = 1 := by
  obtain ⟨j, hj, hne⟩ := irrational_no_period_two hx n
  have a := dg_le x j
  have b := dg_le x (j + 2)
  by_cases h : dg x j = 1
  · exact ⟨j, hj, h⟩
  · exact ⟨j + 2, by omega, by omega⟩

/-- A `10` at or beyond every position. -/
theorem exists_ten {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ∃ p, n ≤ p ∧ dg x p = 1 ∧ dg x (p + 1) = 0 := by
  classical
  obtain ⟨p, hp, h1⟩ := exists_one_digit' hx n
  have hex : ∃ q, p < q ∧ dg x q = 0 := by
    obtain ⟨q, hq, h0⟩ := exists_zero_digit hx (p + 1)
    exact ⟨q, by omega, h0⟩
  let q := Nat.find hex
  have hq : p < q ∧ dg x q = 0 := Nat.find_spec hex
  have hmin : ∀ r, p < r → r < q → dg x r ≠ 0 := fun r h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  refine ⟨q - 1, by omega, ?_, by rw [show q - 1 + 1 = q by omega]; exact hq.2⟩
  rcases Nat.lt_or_ge p (q - 1) with h | h
  · have := hmin (q - 1) h (by omega)
    have := dg_le x (q - 1)
    omega
  · rwa [show q - 1 = p by omega]

theorem dg_one_cell (x : ℝ) (n : ℕ) : dg x n = dm 1 (cell x n) := by
  have := BalanceDrift.dg_mul (m := 1) (by norm_num) x n
  simpa using this

/-- The pair code of `x` at `n` is `2 d_n + d_(n+1)`. -/
theorem pair_code (x : ℝ) (n : ℕ) : 1 * cell x n % 120 / 30 = 2 * dg x n + dg x (n + 1) := by
  have h0 := occurs_code (m := 1) (by norm_num) x n 0 (by simp [word3])
  have h1 := occurs_code (m := 1) (by norm_num) x n 1 (by simp [word3])
  have e0 : dg x n = digitOf 2 (Int.fract ((1 : ℕ) * x)) (n + 0) := by simp [dg]
  have e1 : dg x (n + 1) = digitOf 2 (Int.fract ((1 : ℕ) * x)) (n + 1) := by simp [dg]
  rw [← e0] at h0
  rw [← e1] at h1
  -- v4.36 port: qualified (`_root_.code` now also resolves).
  simp only [word3, DepthOneKeys.code, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
  have hc := (cell_bounds x n).2.2
  rw [h0, h1]
  omega

/-- **Every irrational number visits each of the five sets infinitely often.** -/
theorem visits {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : k < 5) (M : ℕ) :
    ∃ n, M ≤ n ∧ Bset k (cell x n) = true := by
  have h3 : Irrational ((3 : ℕ) * x) := hx.natCast_mul (by norm_num)
  interval_cases k
  · obtain ⟨p, hp, h⟩ := exists_zero_digit h3 M
    refine ⟨p, hp, ?_⟩
    rw [BalanceDrift.dg_mul (by norm_num)] at h
    simp [Bset, h]
  · obtain ⟨p, hp, h⟩ := exists_one_digit' h3 M
    refine ⟨p, hp, ?_⟩
    rw [BalanceDrift.dg_mul (by norm_num)] at h
    simp [Bset, h]
  · obtain ⟨p, hp, h⟩ := exists_one_digit' hx M
    refine ⟨p, hp, ?_⟩
    rw [dg_one_cell] at h
    simp [Bset, h]
  · obtain ⟨p, hp, h⟩ := exists_zero_digit hx (M + 1)
    refine ⟨p - 1, by omega, ?_⟩
    have := pair_code x (p - 1)
    rw [show p - 1 + 1 = p by omega, h] at this
    have := dg_le x (p - 1)
    simp only [Bset, bne_iff_ne, ne_eq]
    omega
  · obtain ⟨p, hp, h1, h0⟩ := exists_ten hx M
    refine ⟨p, hp, ?_⟩
    have := pair_code x p
    rw [h1, h0] at this
    simp only [Bset, beq_iff_eq]
    omega

/-! ## Forced escapes -/

/-- Enough visits in one window. -/
theorem many_visits {x : ℝ} {k : ℕ} (hv : ∀ M, ∃ n, M ≤ n ∧ Bset k (cell x n) = true) (N : ℕ) :
    ∀ K, ∃ L, K ≤ ((Finset.range L).filter fun t => Bset k (cell x (N + t)) = true).card := by
  intro K
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨n, hn, hb⟩ := hv (N + L)
    refine ⟨n - N + 1, ?_⟩
    set A := (Finset.range L).filter fun t => Bset k (cell x (N + t)) = true
    set A' := (Finset.range (n - N + 1)).filter fun t => Bset k (cell x (N + t)) = true
    have hnot : n - N ∉ A := by simp [A]; omega
    have hsub : insert (n - N) A ⊆ A' := by
      intro t ht
      simp only [Finset.mem_insert, A, A', Finset.mem_filter, Finset.mem_range] at ht ⊢
      rcases ht with rfl | ⟨h1, h2⟩
      · exact ⟨by omega, by rwa [show N + (n - N) = n by omega]⟩
      · exact ⟨by omega, h2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

/-- **A forced certificate escapes on every tail.** -/
theorem escape_of_forced {c : FCert} {k : ℕ} (hk : forcedBy k c = true) {x : ℝ}
    (hv : ∀ M, ∃ n, M ≤ n ∧ Bset k (cell x n) = true) (N : ℕ) :
    ∃ L, signed c x N L < (c.slope : ℤ) * L - c.span := by
  simp only [forcedBy, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hk
  obtain ⟨L, hL⟩ := many_visits hv N (c.span + 1)
  refine ⟨L, ?_⟩
  rw [signed_eq]
  have hle : ∀ t ∈ Finset.range L, c.score (cell x (N + t)) - c.slope ≤
      -(if Bset k (cell x (N + t)) = true then 1 else 0) := by
    intro t _
    have hc := (cell_bounds x (N + t)).2.2
    obtain ⟨h1, h2⟩ := hk _ hc
    split_ifs with hb
    · rcases h2 with h2 | h2
      · rw [hb] at h2; exact absurd h2 (by decide)
      · omega
    · omega
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_boole] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have : ((c.span + 1 : ℕ) : ℤ) ≤
      (((Finset.range L).filter fun t => Bset k (cell x (N + t)) = true).card : ℤ) := by
    exact_mod_cast hL
  push_cast at this
  linarith

/-- Finitely many escapes fit in one window. -/
theorem common_window {x : ℝ} {N : ℕ} :
    ∀ l : List FCert, (∀ c ∈ l, ∃ L, signed c x N L < (c.slope : ℤ) * L - c.span) →
      ∃ T, ∀ c ∈ l, ∃ L ≤ T, signed c x N L < (c.slope : ℤ) * L - c.span
  | [], _ => ⟨0, by simp⟩
  | c :: l, h => by
    obtain ⟨L, hL⟩ := h c (by simp)
    obtain ⟨T, hT⟩ := common_window l fun c' hc' => h c' (by simp [hc'])
    refine ⟨max L T, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨L, le_max_left _ _, hL⟩
    · obtain ⟨L', h1, h2⟩ := hT c' hc'
      exact ⟨L', le_trans h1 (le_max_right _ _), h2⟩

/-- **The 54 unavoidable keys**: no irrational `x` stays in the allowed cells of such a key on a
whole tail. -/
theorem unavoidable {i : ℕ} (hi : i ∈ unavoidableKeys) {x : ℝ} (hx : Irrational x) (N : ℕ) :
    ∃ n, N ≤ n ∧ allowed i (cell x n) = false := by
  simp only [unavoidableKeys, List.mem_filter, List.mem_range, List.all_eq_true] at hi
  obtain ⟨hi, hall⟩ := hi
  by_contra hno
  push Not at hno
  have hA : ∀ n, N ≤ n → allowed i (cell x n) = true := fun n hn => by
    have := hno n hn
    cases h : allowed i (cell x n) <;> simp_all
  have hesc : ∀ c ∈ (keyData i).certs, ∃ L, signed c x N L < (c.slope : ℤ) * L - c.span := by
    intro c hc
    have hf := hall c hc
    simp only [forced, List.any_eq_true, List.mem_range] at hf
    obtain ⟨k, hk, hkc⟩ := hf
    exact escape_of_forced hkc (visits hx hk) N
  obtain ⟨T, hT⟩ := common_window _ hesc
  have hok := all_ok i hi
  obtain ⟨c, hcm, hM⟩ := cover hok (f := fun k => cell x (N + k)) (T := T)
    (fun k => (cell_bounds x _).2.2)
    (fun k _ => by
      obtain ⟨b, hb, e⟩ := step_bit x (N + k)
      exact ⟨b, hb, by simpa [add_assoc] using e⟩)
    (fun k _ => hA _ (by omega))
  have hcc : c.check i = true := by
    simp only [KeyData.ok, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1 c hcm
  obtain ⟨L, hLT, hlt⟩ := hT c hcm
  have hd := drift_sub hcc (N := N) (T := T) (fun n h1 _ => hA n h1)
    (fun n h1 h2 => by
      have := hM (n - N) (by omega)
      rwa [show N + (n - N) = n by omega] at this) (u := 0) (v := L) (Nat.zero_le _) hLT
  simp only [add_zero, Nat.sub_zero] at hd
  linarith

/-- **Control**: irrationality is needed.  Key `73 = (1, 1, 1)` is unavoidable, yet the rational
`x = 0` stays in its allowed cells forever (`x, 3x, 5x` are all `0`, missing `001`). -/
theorem rational_control : 73 ∈ unavoidableKeys ∧ ∀ n, allowed 73 (cell 0 n) = true := by
  refine ⟨by decide +kernel, fun n => ?_⟩
  have : cell 0 n = 0 := by simp [cell]
  rw [this]; decide

end NormalNumbers.SqrtTwoRoutes.FiveWindow
