/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPell

/-!
# A growing legal head for actual Pell subset sums (coin construction)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

* `cover`: coins whose values are each at most `D` plus the mass of the strictly smaller coins
  represent every integer below `D + Σ coins` as `r + Σ (chosen coins)` with `r < D`.
* `sum_range_px` (`Σ_{i<j} px i = py j`), `two_px_le` (`2 px j ≤ 3 py j` for `j ≥ 1`),
  `pell_mass`, `pow_mass`: the Pell coins `px i` (`n < i`, `px i < H`) together with the powers
  `D 4^e` (`e < q`, `H = D 4^q`) satisfy the covering condition once `3 py (n+1) ≤ 2D`.
* `legal_head`: with `D = 4^s` and the feasibility input `H ≤ px n + Σ (Pell coins)`,
  `px n + Σ_P px = 4^s (4^q + Σ_{e ∈ Q} 4^e) + r` with `r < 4^s`.  So every binary digit of
  the numerator above the bottom `2s` is legal (`head_legal`: `(F >>> 2s)` has no `11`), and the
  index set `{n} ∪ P` has least element `n`, so `MultiPell.subset_gap` applies when `n` is odd.

**POSITIVE (kernel), elementary.**  The feasibility inequality is an input here; nothing is claimed
about the low `2s` bits.
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellHead

open Finset MultiPell

/-- **Coin covering.** -/
theorem cover {ι : Type*} [DecidableEq ι] (c : ι → ℕ) (D : ℕ) (C : Finset ι)
    (hC : ∀ t ∈ C, c t ≤ D + ∑ u ∈ C.filter (fun u => c u < c t), c u) (v : ℕ)
    (hv : v < D + ∑ u ∈ C, c u) : ∃ S ⊆ C, ∃ r < D, v = r + ∑ u ∈ S, c u := by
  induction C using Finset.strongInduction generalizing v with
  | H C ih =>
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, empty_subset _, v, by simpa using hv, by simp⟩
  obtain ⟨t, ht, hmax⟩ := C.exists_max_image c hne
  have hC' : ∀ u ∈ C.erase t,
      c u ≤ D + ∑ w ∈ (C.erase t).filter (fun w => c w < c u), c w := by
    intro u hu
    have hu' := mem_of_mem_erase hu
    have e : (C.erase t).filter (fun w => c w < c u) = C.filter (fun w => c w < c u) := by
      ext w
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hw⟩, h⟩
        exact ⟨hw, h⟩
      · rintro ⟨hw, h⟩
        refine ⟨⟨?_, hw⟩, h⟩
        rintro rfl
        exact absurd (hmax u hu') (not_le.2 h)
    rw [e]
    exact hC u hu'
  have hsum : ∑ u ∈ C, c u = c t + ∑ u ∈ C.erase t, c u := (add_sum_erase C c ht).symm
  rw [hsum] at hv
  by_cases hv' : v < D + ∑ u ∈ C.erase t, c u
  · obtain ⟨S, hS, r, hr, e⟩ := ih (C.erase t) (erase_ssubset ht) hC' v hv'
    exact ⟨S, hS.trans (erase_subset _ _), r, hr, e⟩
  · push Not at hv'
    have hct : c t ≤ D + ∑ u ∈ C.erase t, c u := by
      refine (hC t ht).trans (Nat.add_le_add_left (sum_le_sum_of_subset ?_) _)
      intro w hw
      simp only [mem_filter] at hw
      exact mem_erase.2 ⟨by rintro rfl; exact lt_irrefl _ hw.2, hw.1⟩
    obtain ⟨S, hS, r, hr, e⟩ := ih (C.erase t) (erase_ssubset ht) hC' (v - c t) (by omega)
    have htS : t ∉ S := fun h => by simpa using hS h
    refine ⟨insert t S, insert_subset ht (hS.trans (erase_subset _ _)), r, hr, ?_⟩
    rw [sum_insert htS]
    omega

theorem px_mono : Monotone px := monotone_nat_of_le_succ fun i => by rw [px_succ]; omega

theorem le_px (i : ℕ) : i ≤ px i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [px_succ]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [px_zero]
    · have := py_pos i hi
      omega

theorem sum_range_px (j : ℕ) : ∑ i ∈ range j, px i = py j := by
  induction j with
  | zero => simp [py_zero]
  | succ j ih => rw [sum_range_succ, ih, py_succ]; ring

theorem py_le_px (i : ℕ) : py i ≤ px i := by
  induction i with
  | zero => simp [px_zero, py_zero]
  | succ i ih => rw [px_succ, py_succ]; omega

theorem two_px_le (j : ℕ) (hj : 1 ≤ j) : 2 * px j ≤ 3 * py j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [px_succ, py_succ]
  have := py_le_px i
  omega

/-- The available Pell coins below `H`. -/
def coins (n H : ℕ) : Finset ℕ := (Ioo n H).filter (fun i => px i < H)

/-- **Pell coin mass below `t`.** -/
theorem pell_mass (n H t : ℕ) (ht1 : 1 < t) (htH : t ≤ H) :
    2 * t ≤ 3 * ∑ i ∈ (coins n H).filter (fun i => px i < t), px i + 3 * py (n + 1) := by
  have hex : ∃ j, t ≤ px j := ⟨t, le_px t⟩
  set j := Nat.find hex with hjdef
  have hj : t ≤ px j := Nat.find_spec hex
  have hmin : ∀ i < j, px i < t := fun i hi => not_le.1 (Nat.find_min hex hi)
  have hj0 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this, px_zero] at hj
    omega
  have h23 := two_px_le j hj0
  rcases le_or_gt (n + 1) j with hnj | hnj
  · have hsub : Ico (n + 1) j ⊆ (coins n H).filter (fun i => px i < t) := by
      intro i hi
      rw [mem_Ico] at hi
      have hpi := hmin i hi.2
      have := le_px i
      simp only [coins, mem_filter, mem_Ioo]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hpi⟩
    have hle := sum_le_sum_of_subset (f := px) hsub
    have hsplit := sum_range_add_sum_Ico px hnj
    rw [sum_range_px, sum_range_px] at hsplit
    omega
  · have h1 := px_mono (show j ≤ n + 1 by omega)
    have h2 := two_px_le (n + 1) (by omega)
    omega

/-- **Power-of-four coin mass below `t`.** -/
theorem pow_mass (D t : ℕ) (q : ℕ) :
    min t (D * 4 ^ q) ≤ 3 * ∑ e ∈ (range q).filter (fun e => D * 4 ^ e < t), D * 4 ^ e + D := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.range_add_one, filter_insert]
    have hp : D * 4 ^ (q + 1) = D * 4 ^ q * 4 := by ring
    split_ifs with h
    · rw [sum_insert (by simp)]
      omega
    · omega

/-- Coin values: Pell coins on the left, powers `D 4^e` on the right. -/
def val (D : ℕ) : ℕ ⊕ ℕ → ℕ := Sum.elim px (fun e => D * 4 ^ e)

theorem mass_split (D t n H q : ℕ) :
    ∑ u ∈ ((coins n H).disjSum (range q)).filter (fun u => val D u < t), val D u =
      ∑ i ∈ (coins n H).filter (fun i => px i < t), px i +
        ∑ e ∈ (range q).filter (fun e => D * 4 ^ e < t), D * 4 ^ e := by
  rw [sum_filter, sum_disjSum, sum_filter, sum_filter]
  rfl

/-- **The covering condition holds for the Pell and power-of-four coins.** -/
theorem cover_cond (n s q : ℕ) (hD : 3 * py (n + 1) ≤ 2 * 4 ^ s) :
    ∀ u ∈ (coins n (4 ^ s * 4 ^ q)).disjSum (range q),
      val (4 ^ s) u ≤ 4 ^ s + ∑ w ∈ ((coins n (4 ^ s * 4 ^ q)).disjSum (range q)).filter
        (fun w => val (4 ^ s) w < val (4 ^ s) u), val (4 ^ s) w := by
  intro u hu
  have hD0 : 0 < 4 ^ s := by positivity
  have htH : val (4 ^ s) u ≤ 4 ^ s * 4 ^ q := by
    rcases u with i | e
    · rw [inl_mem_disjSum] at hu
      exact (mem_filter.1 hu).2.le
    · rw [inr_mem_disjSum, mem_range] at hu
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hu.le)
  rw [mass_split]
  by_cases htD : val (4 ^ s) u ≤ 4 ^ s
  · omega
  have h1 := pell_mass n (4 ^ s * 4 ^ q) (val (4 ^ s) u) (by omega) htH
  have h2 := pow_mass (4 ^ s) (val (4 ^ s) u) q
  rw [min_eq_left htH] at h2
  omega

/-- **The growing legal head** (feasibility as input). -/
theorem legal_head (n s q : ℕ) (hD : 3 * py (n + 1) ≤ 2 * 4 ^ s)
    (hlt : px n < 4 ^ s * 4 ^ q)
    (hfeas : 4 ^ s * 4 ^ q ≤ px n + ∑ i ∈ coins n (4 ^ s * 4 ^ q), px i) :
    ∃ P ⊆ coins n (4 ^ s * 4 ^ q), ∃ Q ⊆ range q, ∃ r < 4 ^ s,
      px n + ∑ i ∈ P, px i = 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) + r := by
  have hD0 : 0 < 4 ^ s := by positivity
  have hCsum : ∑ u ∈ (coins n (4 ^ s * 4 ^ q)).disjSum (range q), val (4 ^ s) u =
      ∑ i ∈ coins n (4 ^ s * 4 ^ q), px i + ∑ e ∈ range q, 4 ^ s * 4 ^ e := by
    rw [sum_disjSum]
    rfl
  obtain ⟨Sel, hSel, r, hr, hv⟩ := cover (val (4 ^ s)) (4 ^ s) _ (cover_cond n s q hD)
    (4 ^ s * 4 ^ q + ∑ e ∈ range q, 4 ^ s * 4 ^ e + 4 ^ s - 1 - px n) (by rw [hCsum]; omega)
  have hSelsum : ∑ u ∈ Sel, val (4 ^ s) u =
      ∑ i ∈ (coins n (4 ^ s * 4 ^ q)).filter (fun i => Sum.inl i ∈ Sel), px i +
        ∑ e ∈ (range q).filter (fun e => Sum.inr e ∈ Sel), 4 ^ s * 4 ^ e := by
    have e : Sel = ((coins n (4 ^ s * 4 ^ q)).disjSum (range q)).filter (· ∈ Sel) := by
      ext u
      simp only [mem_filter]
      exact ⟨fun h => ⟨hSel h, h⟩, fun h => h.2⟩
    conv_lhs => rw [e]
    rw [sum_filter, sum_disjSum, sum_filter, sum_filter]
    rfl
  have hS := sum_filter_add_sum_filter_not (range q) (fun e => Sum.inr e ∈ Sel)
    (fun e => 4 ^ s * 4 ^ e)
  refine ⟨(coins n (4 ^ s * 4 ^ q)).filter (fun i : ℕ => (Sum.inl i : ℕ ⊕ ℕ) ∈ Sel),
    filter_subset _ _, (range q).filter (fun e : ℕ => ¬ (Sum.inr e : ℕ ⊕ ℕ) ∈ Sel),
    filter_subset _ _,
    4 ^ s - 1 - r, by omega, ?_⟩
  rw [mul_add, mul_sum]
  omega

/-- No two adjacent binary ones (the `hfib` form of `MultiPell.good_of_subset`). -/
def Legal (a : ℕ) : Prop := a &&& (a >>> 1) = 0

theorem sum_range_two_pow_lt (a : ℕ) : ∑ j ∈ range a, 2 ^ j < 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, pow_succ]; omega

theorem sum_two_pow_lt (s : Finset ℕ) (a : ℕ) (h : ∀ x ∈ s, x < a) :
    ∑ j ∈ s, 2 ^ j < 2 ^ a :=
  lt_of_le_of_lt (sum_le_sum_of_subset fun x hx => mem_range.2 (h x hx))
    (sum_range_two_pow_lt a)

theorem testBit_sum_two_pow (s : Finset ℕ) :
    ∀ i, (∑ j ∈ s, 2 ^ j).testBit i = decide (i ∈ s) := by
  refine Finset.induction_on_max s (fun i => by simp) ?_
  intro a s hlt ih i
  have ha : a ∉ s := fun h => lt_irrefl _ (hlt a h)
  rw [sum_insert ha]
  have hx := sum_two_pow_lt s a hlt
  rcases lt_trichotomy i a with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h, ih]
    simp [mem_insert, h.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
    simp
  · have hb : 2 ^ a + ∑ j ∈ s, 2 ^ j < 2 ^ i := by
      calc 2 ^ a + ∑ j ∈ s, 2 ^ j < 2 ^ a + 2 ^ a := by omega
        _ = 2 ^ (a + 1) := by ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.testBit_lt_two_pow hb]
    have : i ∉ s := fun hi => absurd (hlt i hi) (by omega)
    simp [mem_insert, h.ne', this]

/-- **Sums of distinct powers of four are legal.** -/
theorem legal_sum_four_pow (Q : Finset ℕ) : Legal (∑ e ∈ Q, 4 ^ e) := by
  have e : ∑ e ∈ Q, 4 ^ e = ∑ j ∈ Q.image (2 * ·), 2 ^ j := by
    rw [sum_image (fun x _ y _ h => by simpa using h)]
    refine sum_congr rfl fun e _ => ?_
    rw [pow_mul]
    norm_num
  unfold Legal
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_sum_two_pow, testBit_sum_two_pow,
    Nat.zero_testBit]
  simp only [mem_image, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and]
  by_cases h : ∃ x ∈ Q, 2 * x = i
  · right
    obtain ⟨x, -, rfl⟩ := h
    intro y _ hy
    omega
  · left
    push Not at h
    exact h

theorem sum_range_four_pow (q : ℕ) : 3 * ∑ e ∈ range q, 4 ^ e + 1 = 4 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, pow_succ]; omega

open scoped Classical in
/-- **The legal-head family.**  For odd `n`, `D = 4^s` with `3 py (n+1) ≤ 2D`, `H = D 4^q > px n`
and the feasibility input, some `J` with least element `n` (all other indices among the Pell coins
below `H`) has `F = Σ_J px` with a legal head `F >>> 2s` of `2q + 1` bits, and the uniform
one-sided approximation of `MultiPell.subset_gap`. -/
theorem legal_head_family (n s q : ℕ) (hodd : n % 2 = 1) (hD : 3 * py (n + 1) ≤ 2 * 4 ^ s)
    (hlt : px n < 4 ^ s * 4 ^ q)
    (hfeas : 4 ^ s * 4 ^ q ≤ px n + ∑ i ∈ coins n (4 ^ s * 4 ^ q), px i) :
    ∃ J : Finset ℕ, n ∈ J ∧ (∀ j ∈ J, n ≤ j) ∧ J.erase n ⊆ coins n (4 ^ s * 4 ^ q) ∧
      Legal ((∑ j ∈ J, px j) >>> (2 * s)) ∧
      4 ^ s * 4 ^ q ≤ ∑ j ∈ J, px j ∧ ∑ j ∈ J, px j < 2 * (4 ^ s * 4 ^ q) ∧
      0 < (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) ∧
      (∑ j ∈ J, (py j : ℝ)) * √2 - ∑ j ∈ J, (px j : ℝ) < (1 + 1 / √2) * (√2 - 1) ^ n := by
  obtain ⟨P, hP, Q, hQ, r, hr, e⟩ := legal_head n s q hD hlt hfeas
  have hnP : n ∉ P := fun h => by
    have := hP h
    simp only [coins, mem_filter, mem_Ioo] at this
    omega
  have hJ : ∑ j ∈ insert n P, px j = 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) + r := by
    rw [sum_insert hnP, e]
  have hqQ : q ∉ Q := fun h => by simpa using hQ h
  have hQq : ∑ e ∈ Q, 4 ^ e ≤ ∑ e ∈ range q, 4 ^ e := sum_le_sum_of_subset hQ
  have h3 := sum_range_four_pow q
  have hmin : ∀ j ∈ insert n P, n ≤ j := by
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact le_rfl
    · have := hP hj
      simp only [coins, mem_filter, mem_Ioo] at this
      omega
  obtain ⟨g1, g2⟩ := subset_gap (insert n P) n (mem_insert_self _ _) hodd hmin
  refine ⟨insert n P, mem_insert_self _ _, hmin, ?_, ?_, ?_, ?_, g1, g2⟩
  · rw [erase_insert hnP]
    exact hP
  · have hshift : (∑ j ∈ insert n P, px j) >>> (2 * s) = ∑ e ∈ insert q Q, 4 ^ e := by
      rw [Nat.shiftRight_eq_div_pow, hJ, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num,
        Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero, sum_insert hqQ]
    rw [hshift]
    exact legal_sum_four_pow _
  · rw [hJ]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · rw [hJ]
    have hA : 4 ^ q + ∑ e ∈ Q, 4 ^ e + 1 ≤ 2 * 4 ^ q := by omega
    calc 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) + r < 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e) + 4 ^ s := by
          omega
      _ = 4 ^ s * (4 ^ q + ∑ e ∈ Q, 4 ^ e + 1) := by ring
      _ ≤ 4 ^ s * (2 * 4 ^ q) := Nat.mul_le_mul_left _ hA
      _ = 2 * (4 ^ s * 4 ^ q) := by ring

end NormalNumbers.SqrtTwoRoutes.MultiPellHead
