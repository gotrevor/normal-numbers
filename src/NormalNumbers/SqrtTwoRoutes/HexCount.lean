/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HexRuns
import NormalNumbers.SqrtTwoRoutes.OnesTransfer

/-!
# Every multiple of the paired-run hex number has ones-frequency one half

Second milestone of the construction, part (b): the counting.  The selector is the direct
square-root selector:
`sel k = [k < s (s + 1)]` with `s = Nat.sqrt k`, so stage `j + 1` is the six run
`[j (j + 1), (j + 1)^2)` followed by the nine run `[(j + 1)^2, (j + 1)(j + 2))`, both of
length `j + 1`.  Put `X = xe sel` (hexadecimal digits `6 + 3 sel k`, `HexSixNine`).

* `stage_pair`: for `m ≥ 1` and `i + m + 1 ≤ j + 1`, nibble `i` of the six run and nibble `i`
  of the nine run of `m X` carry four ones together.  This is `HexRuns.six_dg` / `nine_dg`
  at depth `h = m + 1` (`16 m < 16^(m+1)`) and `six_ones` / `nine_ones`, so it covers the
  two-ones case `5 ∤ m` and the complementary `0 + 4` case `5 ∣ m` alike.
* `stage_error`: a stage of
  `j + 1` pairs is off by at most `4 (m + 1)`.
* `ones_dev`: `|2 · onesCount (m X) N - N| ≤ (8 m + 23) · Nat.sqrt N` for every `N`.
* `ones_tendsto`: `onesCount (m X) N / N → 1/2` for every `m ≥ 1`.

With `HexSixNine.never_member` (`X`, `3X`, `5X` all miss binary triples), this is the
all-multiples obstruction: one-stream ones-frequencies of all multiples, even with an explicit
`O(√N)` rate, do not force the trio claim.  `X_irrational`: if `X = p/q` then
`q X` has no fractional ones, against `ones_tendsto`.
Nothing about `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.HexSixNine

open NormalNumbers TriplePin OnesTransfer Filter

/-! ## The square-root selector -/

/-- The selector: `1` on `[s^2, s (s + 1))`, `0` on `[s (s + 1), (s + 1)^2)`. -/
def sel (k : ℕ) : ℕ := if k < Nat.sqrt k * (Nat.sqrt k + 1) then 1 else 0

theorem sel_lt (k : ℕ) : sel k < 2 := by unfold sel; split_ifs <;> norm_num

/-- The six run of stage `j + 1`. -/
theorem sel_six {j i : ℕ} (hi : i ≤ j) : sel (j * (j + 1) + i) = 0 := by
  have hs : Nat.sqrt (j * (j + 1) + i) = j := by
    rw [show j * (j + 1) + i = j * j + (j + i) by ring]
    exact Nat.sqrt_add_eq j (by omega)
  unfold sel
  rw [hs, if_neg (by omega)]

/-- The nine run of stage `j + 1`. -/
theorem sel_nine {j i : ℕ} (hi : i ≤ j) : sel (j * (j + 1) + (j + 1) + i) = 1 := by
  have hs : Nat.sqrt (j * (j + 1) + (j + 1) + i) = j + 1 := by
    rw [show j * (j + 1) + (j + 1) + i = (j + 1) * (j + 1) + i by ring]
    exact Nat.sqrt_add_eq (j + 1) (by omega)
  unfold sel
  rw [hs, if_pos (by nlinarith)]

theorem sel_late (N : ℕ) : ∃ k, N ≤ k ∧ sel k = 0 :=
  ⟨N * (N + 1) + 0, by nlinarith, sel_six (Nat.zero_le N)⟩

/-- The paired-run hexadecimal number. -/
noncomputable def X : ℝ := xe sel

/-- The ones of nibble `k` of `m X`. -/
noncomputable def W (m k : ℕ) : ℤ := ∑ r ∈ Finset.range 4, (dg ((m : ℝ) * X) (4 * k + r) : ℤ)

theorem W_bounds (m k : ℕ) : 0 ≤ W m k ∧ W m k ≤ 4 := by
  unfold W
  refine ⟨Finset.sum_nonneg fun r _ => by positivity, ?_⟩
  calc ∑ r ∈ Finset.range 4, (dg ((m : ℝ) * X) (4 * k + r) : ℤ)
      ≤ ∑ _r ∈ Finset.range 4, (1 : ℤ) :=
        Finset.sum_le_sum fun r _ => by exact_mod_cast dg_le _ _
    _ = 4 := by simp

/-! ## One stage -/

/-- **Pairing.**  Deep nibbles of the six run and the nine run carry four ones together. -/
theorem stage_pair {m : ℕ} (hm : 1 ≤ m) {j i : ℕ} (hi : i + (m + 1) ≤ j + 1) :
    W m (j * (j + 1) + i) + W m (j * (j + 1) + (j + 1) + i) = 4 := by
  have hh : 16 * m < 16 ^ (m + 1) := by
    have : m < 16 ^ m := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]; omega
  have h6 : ∀ i' < m + 1, sel (j * (j + 1) + i + i') = 0 := fun i' hi' => by
    rw [add_assoc]; exact sel_six (by omega)
  have h9 : ∀ i' < m + 1, sel (j * (j + 1) + (j + 1) + i + i') = 1 := fun i' hi' => by
    rw [add_assoc _ i]; exact sel_nine (by omega)
  unfold W X
  rw [Finset.sum_congr rfl fun r hr => six_dg sel_lt hh (Finset.mem_range.1 hr) h6,
    Finset.sum_congr rfl fun r hr => nine_dg sel_lt sel_late hm hh (Finset.mem_range.1 hr) h9,
    six_ones, nine_ones]
  split_ifs <;> norm_num

/-- `stage_error`: a stage consists of `j` sixes followed by `j` nines, and at most `H`
unmatched pairs occur at the two right-hand boundaries. -/
theorem stage_error (A B : ℕ → ℤ) {j H : ℕ} (ha : ∀ i < j, 0 ≤ A i ∧ A i ≤ 4)
    (hb : ∀ i < j, 0 ≤ B i ∧ B i ≤ 4)
    (paired : ∀ i < j - H, A i + B i = 4) :
    |(∑ i ∈ Finset.range j, (A i + B i)) - 4 * (j : ℤ)| ≤ 4 * (H : ℤ) := by
  let g (i : ℕ) := A i + B i - 4
  have all : (∑ i ∈ Finset.range j, (A i + B i)) - 4 * (j : ℤ) =
      ∑ i ∈ Finset.range j, g i := by
    simp [g, Finset.sum_sub_distrib, mul_comm]
  rw [all]
  let p := j - H
  have pre : ∑ i ∈ Finset.range p, g i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [g, paired i (Finset.mem_range.mp hi), sub_self]
  let q := j - p
  have hj : j = p + q := by dsimp [p, q]; omega
  have hq : (q : ℤ) ≤ (H : ℤ) := by dsimp [p, q]; omega
  rw [hj, Finset.sum_range_add, pre, zero_add]
  calc
    _ ≤ ∑ i ∈ Finset.range q, |g (p + i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range q, (4 : ℤ) := by
      apply Finset.sum_le_sum
      intro i hi
      have lt : p + i < j := by have := Finset.mem_range.mp hi; omega
      obtain ⟨a, b⟩ := ha (p + i) lt
      obtain ⟨c, d⟩ := hb (p + i) lt
      rw [abs_le]; dsimp [g]; omega
    _ ≤ _ := by simp; omega

/-- Stage `j + 1` (nibbles `[j (j + 1), (j + 1)(j + 2))`) is off by at most `4 (m + 1)`. -/
theorem stage_block {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    |∑ i ∈ Finset.range ((j + 1) + (j + 1)), (W m (j * (j + 1) + i) - 2)| ≤ 4 * (m + 1) := by
  rw [Finset.sum_range_add]
  have e : ∑ i ∈ Finset.range (j + 1), (W m (j * (j + 1) + i) - 2) +
      ∑ i ∈ Finset.range (j + 1), (W m (j * (j + 1) + (j + 1 + i)) - 2) =
      (∑ i ∈ Finset.range (j + 1),
        (W m (j * (j + 1) + i) + W m (j * (j + 1) + (j + 1) + i))) - 4 * ((j + 1 : ℕ) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, add_assoc]
    simp; ring
  rw [e]
  have := stage_error (fun i => W m (j * (j + 1) + i)) (fun i => W m (j * (j + 1) + (j + 1) + i))
    (j := j + 1) (H := m + 1) (fun i _ => W_bounds m _) (fun i _ => W_bounds m _)
    (fun i hi => stage_pair hm (by omega))
  push_cast at this ⊢
  exact this

/-! ## Counting -/

/-- Centered nibble count. -/
noncomputable def T (m K : ℕ) : ℤ := ∑ k ∈ Finset.range K, (W m k - 2)

theorem T_stages {m : ℕ} (hm : 1 ≤ m) (j : ℕ) : |T m (j * (j + 1))| ≤ 4 * (m + 1) * j := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
    unfold T at ih ⊢
    rw [show (j + 1) * (j + 1 + 1) = j * (j + 1) + ((j + 1) + (j + 1)) by ring,
      Finset.sum_range_add]
    have := stage_block hm j
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

theorem T_step (m p d : ℕ) : |T m (p + d) - T m p| ≤ 2 * d := by
  unfold T
  rw [Finset.sum_range_add, add_sub_cancel_left]
  calc _ ≤ ∑ i ∈ Finset.range d, |W m (p + i) - 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range d, (2 : ℤ) := Finset.sum_le_sum fun i _ => by
        obtain ⟨a, b⟩ := W_bounds m (p + i); rw [abs_le]; omega
    _ = 2 * d := by simp; ring

theorem T_bound {m : ℕ} (hm : 1 ≤ m) (K : ℕ) : |T m K| ≤ (4 * m + 10) * Nat.sqrt K := by
  have h1 := Nat.sqrt_le K
  have h2 := Nat.lt_succ_sqrt K
  rcases hs : Nat.sqrt K with _ | s
  · rw [hs] at h2
    have : K = 0 := by simpa using h2
    subst this; simp [T]
  · rw [hs] at h1 h2
    have hp : s * (s + 1) ≤ K := by nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hd : d ≤ 3 * s + 3 := by simp only [Nat.succ_eq_add_one] at h2; nlinarith
    have a := T_stages hm s
    have b := T_step m (s * (s + 1)) d
    have : |T m (s * (s + 1) + d)| ≤ 4 * (m + 1) * s + 2 * d := by
      calc _ = |(T m (s * (s + 1) + d) - T m (s * (s + 1))) + T m (s * (s + 1))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith
    have hd' : (d : ℤ) ≤ 3 * s + 3 := by exact_mod_cast hd
    push_cast
    nlinarith

/-- Regroup binary digits into nibbles. -/
theorem sum_nibbles (m K : ℕ) :
    ∑ n ∈ Finset.range (4 * K), (dg ((m : ℝ) * X) n : ℤ) = ∑ k ∈ Finset.range K, W m k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 4 * (K + 1) = 4 * K + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ K]
    rfl

theorem onesCount_int (y : ℝ) (N : ℕ) :
    (onesCount y N : ℤ) = ∑ n ∈ Finset.range N, (dg y n : ℤ) := by
  unfold onesCount
  rw [Finset.card_filter]; push_cast
  apply Finset.sum_congr rfl; intro n _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (dg_le y n) with h | h <;> simp [h]

/-- **Square-root discrepancy** for every multiple. -/
theorem ones_dev {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    |2 * (onesCount ((m : ℝ) * X) N : ℤ) - N| ≤ (8 * m + 23) * Nat.sqrt N := by
  have hN : N = 4 * (N / 4) + N % 4 := (Nat.div_add_mod N 4).symm
  set K := N / 4
  set r := N % 4
  have hr : r < 4 := Nat.mod_lt _ (by norm_num)
  rw [onesCount_int, hN, Finset.sum_range_add, sum_nibbles]
  have hT : ∑ k ∈ Finset.range K, W m k = T m K + 2 * K := by
    unfold T; rw [Finset.sum_sub_distrib]; simp; ring
  have hpart : 0 ≤ ∑ i ∈ Finset.range r, (dg ((m : ℝ) * X) (4 * K + i) : ℤ) ∧
      ∑ i ∈ Finset.range r, (dg ((m : ℝ) * X) (4 * K + i) : ℤ) ≤ r := by
    refine ⟨Finset.sum_nonneg fun i _ => by positivity, ?_⟩
    calc _ ≤ ∑ _i ∈ Finset.range r, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast dg_le _ _
      _ = r := by simp
  have hTb := T_bound hm K
  have hsq : Nat.sqrt K ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (Nat.div_le_self N 4)
  rw [hT]
  rw [← hN]
  have hsq' : ((Nat.sqrt K : ℕ) : ℤ) ≤ Nat.sqrt N := by exact_mod_cast hsq
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp [K, r, T]
  have hs1 : (1 : ℤ) ≤ Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.2 hpos
  have hNe : (N : ℤ) = 4 * K + r := by exact_mod_cast hN
  rw [abs_le] at hTb ⊢
  obtain ⟨p1, p2⟩ := hpart
  have hr' : (r : ℤ) ≤ 3 := by exact_mod_cast (by omega : r ≤ 3)
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hc : (4 * (m : ℤ) + 10) * Nat.sqrt K ≤ (4 * m + 10) * Nat.sqrt N :=
    mul_le_mul_of_nonneg_left hsq' (by positivity)
  constructor <;> nlinarith

/-- **Ones-frequency one half for every multiple** `m X`, `m ≥ 1`. -/
theorem ones_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ => (onesCount ((m : ℝ) * X) N : ℝ) / N) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C : ℝ := 8 * m + 23
  have hC : 0 < C := by positivity
  set M := ⌈C / ε⌉₊ + 1
  refine ⟨M * M, fun N hN => ?_⟩
  have hsM : M ≤ Nat.sqrt N := Nat.le_sqrt.2 hN
  have hM1 : 1 ≤ M := by omega
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hM1 hM1) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hss : ((Nat.sqrt N : ℕ) : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
  have hcs : C / ε < Nat.sqrt N := by
    have := Nat.le_ceil (C / ε)
    have : ((M : ℕ) : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsM
    push_cast [M] at this
    linarith
  have hes : C < ε * Nat.sqrt N := by rwa [div_lt_iff₀ hε, mul_comm] at hcs
  have hdev := ones_dev hm N
  have hdev' : |2 * (onesCount ((m : ℝ) * X) N : ℝ) - N| ≤ C * Nat.sqrt N := by
    have : ((|2 * (onesCount ((m : ℝ) * X) N : ℤ) - N| : ℤ) : ℝ) ≤
        (((8 * m + 23) * Nat.sqrt N : ℤ) : ℝ) := by exact_mod_cast hdev
    push_cast at this
    exact this
  rw [Real.dist_eq]
  have e : (onesCount ((m : ℝ) * X) N : ℝ) / N - 1 / 2 =
      (2 * (onesCount ((m : ℝ) * X) N : ℝ) - N) / (2 * N) := by
    field_simp
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 * N by linarith),
    div_lt_iff₀ (by linarith)]
  have hs0 : (0 : ℝ) < Nat.sqrt N := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have : ((M : ℕ) : ℝ) ≤ Nat.sqrt N := by exact_mod_cast hsM
    linarith
  have a1 := mul_lt_mul_of_pos_right hes hs0
  have a2 := mul_le_mul_of_nonneg_left hss hε.le
  nlinarith

/-- **`X` is irrational**: a rational `p/q`
would make `q X` an integer, whose ones-frequency is `0`, not `1/2`. -/
theorem X_irrational : Irrational X := by
  rintro ⟨r, hr⟩
  have hm : 1 ≤ r.den := r.den_pos
  have eq : (r.den : ℝ) * X = (r.num : ℝ) := by
    rw [← hr, Rat.cast_def]
    field_simp
  have hz (n : ℕ) : (dg (r.num : ℝ) n : ℤ) = 0 := by
    rw [PairSqrtCount.dg_eq_floor]
    have h : (2 : ℝ) ^ n * (r.num : ℝ) = (((2 : ℤ) ^ n * r.num : ℤ) : ℝ) := by push_cast; rfl
    rw [h, Int.fract_intCast]; norm_num
  have hcount (N : ℕ) : onesCount ((r.den : ℝ) * X) N = 0 := by
    rw [eq]
    exact_mod_cast (show (onesCount (r.num : ℝ) N : ℤ) = 0 by simp [onesCount_int, hz])
  have ht := ones_tendsto hm
  simp only [hcount, Nat.cast_zero, zero_div] at ht
  have bad := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at bad

end NormalNumbers.SqrtTwoRoutes.HexSixNine
