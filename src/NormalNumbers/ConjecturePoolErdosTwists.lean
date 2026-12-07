/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import Architect
import NormalNumbers.StonehamArith
import NormalNumbers.UniformPMF
import NormalNumbers.PadicValNatBridge

/-!
# Erdős's ternary conjecture against the 3-adic twist family: the finite statements

Paper source: `docs/conjecture-pool/erdos-twists.md` (pool row A1 against the twisted triangle).

**Vocabulary.**  A twist is represented by a natural number `c` (a residue of the 3-adic unit),
and row `n` at level `j` is the natural number `twistRow c n j = c * 2 ^ n % 3 ^ j`.  This is the
numerator of `twistPoint c n j = (c * 2 ^ n % 3 ^ j) / 3 ^ j` in
`ConjecturePoolTwist.lean`, so the two identify by `twistPoint c n j =
twistRow c n j / 3 ^ j`.  The row length is `rowLen n = Nat.log 3 (2 ^ n) = ⌊n log₃ 2⌋`.

* `TwoFree x`: the base-3 digits of `x` omit 2.  `twoFree_iff_digit` puts it in the form
  `∀ i, x / 3 ^ i % 3 ≠ 2`.  Row `n` is **clean** (`CleanRow c n`) when `twistRow c n (rowLen n)`
  is 2-free.
* `twoFree_mod_mono` (2.4 / 3.1): a 2-free residue stays 2-free at every lower level.
* `cleanRow_double` (2.4, forward doubling): row `n + 1` of `c` clean ⇒ row `n` of `2c` clean.
* `digits_two_mul_of_twoFree` (2.4, no carries): if `s` is 2-free, the digits of `2s` are twice
  those of `s`; in particular no digit of `2s` is 1.
* `twoFree_two_pow_iff` (section 1, c = 1): `2 ^ n` is 2-free iff row `n` of `c = 1` is clean and
  `2 ^ n < 2 · 3 ^ L_n`.  Examples: `n = 6` (row clean, `64 = (2101)₃` not 2-free) and `n = 8`.
* `sum_runCap_eq_card_sites` (identity 3.1): `Σ_{n≤N} min(τ_n, L_n) = #{sites (n, j) : twistRow
  c n j is 2-free}`, with `τ` defined from the digits (`tau`, valued in `ℕ∞`).
* `card_period_twoFree` (3.4, the fixed-`k` trailing-run law): for `3 ∤ a` and `k ≥ 1`, exactly
  `2 ^ (k-1)` of any `2 · 3 ^ (k-1)` consecutive `n` have `τ_n(a) ≥ k`.  The input is
  `StonehamArith.orderOf_two_zmod_three_pow` (2 is a primitive root mod `3 ^ k`).
* `card_cleanRows_le` (3.2, the uniform count): for every twist and every `k ≥ 1`,
  `#{n ≤ N : row n clean} ≤ (N / (2 · 3^(k-1)) + 1) · 2^(k-1) + #{n ≤ N : L_n < k}`, and the
  explicit form `card_cleanRows_le_clog` with `k = ⌈log₃ N⌉`: at most `2 ^ k + 2k`.
* Named statements, no proofs: `TrailingRunMean c` (3.4) and `CantorTwistNormality` (2.3).
* `finite_cleanRows_of_trailingRunMean`: `TrailingRunMean c` ⇒ only finitely
  many clean rows; for `c = 1`, only finitely many 2-free powers of 2
  (`finite_twoFree_two_pow_of_trailingRunMean`, weak Erdős).
-/

namespace NormalNumbers.ConjecturePoolErdosTwists

open Finset Filter Topology

/-! ## Definitions -/

/-- The base-3 digits of `x` omit the digit 2. -/
def TwoFree (x : ℕ) : Prop := ∀ d ∈ Nat.digits 3 x, d ≠ 2

instance (x : ℕ) : Decidable (TwoFree x) := by unfold TwoFree; infer_instance

/-- Row `n` of the twist `c` at level `j`: the lowest `j` ternary digits of `c · 2 ^ n`.  Same
shape as the numerator of `twistPoint c n j` in `ConjecturePoolTwist.lean`. -/
def twistRow (c n j : ℕ) : ℕ := c * 2 ^ n % 3 ^ j

/-- The row length `L_n = ⌊n log₃ 2⌋`: the position of the leading ternary digit of `2 ^ n`. -/
def rowLen (n : ℕ) : ℕ := Nat.log 3 (2 ^ n)

/-- Row `n` of the twist `c` is clean: its `L_n` digits omit 2. -/
def CleanRow (c n : ℕ) : Prop := TwoFree (twistRow c n (rowLen n))

instance (c n : ℕ) : Decidable (CleanRow c n) := by unfold CleanRow; infer_instance

/-- The trailing 2-free run of `x`: the position of its lowest digit 2, or `⊤` if there is none. -/
noncomputable def tau (x : ℕ) : ℕ∞ := by
  classical
  exact if h : ∃ i, x / 3 ^ i % 3 = 2 then (Nat.find h : ℕ∞) else ⊤

/-- The capped run `min(τ_n, L_n)` as a count: the levels `1 ≤ j ≤ L_n` at which row `n` is
2-free.  `runCap_eq_min_tau` identifies it with `min (tau (c * 2 ^ n)) L_n`. -/
def runCap (c n : ℕ) : ℕ := ((Icc 1 (rowLen n)).filter fun j => TwoFree (twistRow c n j)).card

/-- The sites `(n, j)` of the triangle through row `N`: `n ≤ N` and `1 ≤ j ≤ L_n`. -/
def sites (N : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (N + 1)).sigma fun n => Icc 1 (rowLen n)

/-! ## Digits -/

theorem twoFree_iff_digit (x : ℕ) : TwoFree x ↔ ∀ i, x / 3 ^ i % 3 ≠ 2 := by
  constructor
  · intro h i hi
    rw [← Nat.getD_digits x i (by norm_num)] at hi
    by_cases hl : i < (Nat.digits 3 x).length
    · rw [List.getD_eq_getElem _ _ hl] at hi
      exact h _ (List.getElem_mem hl) hi
    · rw [List.getD_eq_default _ _ (by omega)] at hi
      omega
  · intro h d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have := h i
    rwa [← Nat.getD_digits x i (by norm_num), List.getD_eq_getElem _ _ hi] at this

theorem digit_mod_of_lt {x L i : ℕ} (hi : i < L) : x % 3 ^ L / 3 ^ i % 3 = x / 3 ^ i % 3 := by
  have hL : 3 ^ L = 3 ^ i * 3 ^ (L - i) := by rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 3 (by omega)

/-- The digits of `x % 3 ^ L` are those of `x` below position `L`. -/
theorem twoFree_mod_iff (x L : ℕ) : TwoFree (x % 3 ^ L) ↔ ∀ i < L, x / 3 ^ i % 3 ≠ 2 := by
  rw [twoFree_iff_digit]
  constructor
  · intro h i hi
    rw [← digit_mod_of_lt hi]
    exact h i
  · intro h i
    by_cases hi : i < L
    · rw [digit_mod_of_lt hi]
      exact h i hi
    · rw [Nat.div_eq_of_lt]
      · simp
      · calc x % 3 ^ L < 3 ^ L := Nat.mod_lt _ (by positivity)
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Monotonicity.**  A residue that is 2-free at level `L` is 2-free at every `L' ≤ L`. -/
@[blueprint (title := "Erdős twists: 2-free residues stay 2-free at lower levels")]
theorem twoFree_mod_mono {x L L' : ℕ} (h : TwoFree (x % 3 ^ L)) (hL : L' ≤ L) :
    TwoFree (x % 3 ^ L') := by
  rw [twoFree_mod_iff] at h ⊢
  exact fun i hi => h i (by omega)

theorem rowLen_mono {m n : ℕ} (h : m ≤ n) : rowLen m ≤ rowLen n :=
  Nat.log_mono_right (Nat.pow_le_pow_right (by norm_num) h)

/-- One ternary digit off the bottom: `d + 3q` is 2-free iff `d ≠ 2` and `q` is 2-free. -/
theorem twoFree_add_three_mul {d q : ℕ} (hd : d < 3) :
    TwoFree (d + 3 * q) ↔ d ≠ 2 ∧ TwoFree q := by
  rcases Nat.eq_zero_or_pos (d + 3 * q) with h0 | hpos
  · obtain rfl : d = 0 := by omega
    obtain rfl : q = 0 := by omega
    simp [TwoFree]
  · rw [TwoFree, Nat.digits_add 3 (by norm_num) d q hd (by omega)]
    simp [TwoFree]

/-! ## Invariances (paper 2.4) -/

/-- **Forward doubling.**  If row `n + 1` of `c` is clean, then row `n` of `2c` is clean: it is
the lowest `L_n ≤ L_{n+1}` digits of the same integer `c · 2 ^ (n+1)`. -/
@[blueprint (title := "Erdős twists: a clean row of c gives a clean earlier row of 2c")]
theorem cleanRow_double {c n : ℕ} (h : CleanRow c (n + 1)) : CleanRow (2 * c) n := by
  unfold CleanRow twistRow at *
  have : 2 * c * 2 ^ n = c * 2 ^ (n + 1) := by ring
  rw [this]
  exact twoFree_mod_mono h (rowLen_mono (Nat.le_succ n))

/-- **No carries under doubling.**  If `s` is 2-free, the digits of `2s` are twice those of `s`. -/
@[blueprint (title := "Erdős twists: doubling a 2-free integer has no carries")]
theorem digits_two_mul_of_twoFree {s : ℕ} (h : TwoFree s) :
    Nat.digits 3 (2 * s) = (Nat.digits 3 s).map (2 * ·) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · have hsplit : s = s % 3 + 3 * (s / 3) := (Nat.mod_add_div s 3).symm
      have hh := h
      rw [hsplit, twoFree_add_three_mul (Nat.mod_lt _ (by norm_num))] at hh
      have hlt : 2 * (s % 3) < 3 := by omega
      have h2 : 2 * s = 2 * (s % 3) + 3 * (2 * (s / 3)) := by omega
      rw [h2, Nat.digits_add 3 (by norm_num) _ _ hlt (by omega),
        ih (s / 3) (Nat.div_lt_self hs (by norm_num)) hh.2]
      conv_rhs => rw [hsplit, Nat.digits_add 3 (by norm_num) _ _ (Nat.mod_lt _ (by norm_num))
        (by omega)]
      simp

/-- In particular the double of a 2-free integer has no digit 1. -/
theorem not_one_mem_digits_two_mul {s : ℕ} (h : TwoFree s) :
    ∀ d ∈ Nat.digits 3 (2 * s), d ≠ 1 := by
  rw [digits_two_mul_of_twoFree h]
  intro d hd
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd
  omega

/-- A 2-free residue below `3 ^ L` stays below `3 ^ L` when doubled. -/
theorem two_mul_lt_of_twoFree {r L : ℕ} (h : TwoFree r) (hr : r < 3 ^ L) : 2 * r < 3 ^ L := by
  induction L generalizing r with
  | zero => simp at hr; subst hr; simp
  | succ L ih =>
    have hsplit : r = r % 3 + 3 * (r / 3) := (Nat.mod_add_div r 3).symm
    have hh := h
    rw [hsplit, twoFree_add_three_mul (Nat.mod_lt _ (by norm_num))] at hh
    have hq : r / 3 < 3 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      rw [pow_succ] at hr
      exact hr
    have := ih hh.2 hq
    rw [pow_succ]
    omega

/-- Row version: if row `n` of `c` is 2-free at level `L`, the lowest `L` digits of
`c · 2 ^ (n+1)` contain no 1. -/
theorem not_one_mem_digits_twistRow_succ {c n L : ℕ} (h : TwoFree (twistRow c n L)) :
    ∀ d ∈ Nat.digits 3 (twistRow c (n + 1) L), d ≠ 1 := by
  have hlt := two_mul_lt_of_twoFree h (Nat.mod_lt _ (by positivity))
  have heq : twistRow c (n + 1) L = 2 * twistRow c n L := by
    unfold twistRow at hlt ⊢
    rw [show c * 2 ^ (n + 1) = 2 * (c * 2 ^ n) by ring, ← Nat.mod_eq_of_lt hlt]
    simp [Nat.mul_mod]
  rw [heq]
  exact not_one_mem_digits_two_mul h

/-! ## `c = 1`: a clean row against a 2-free power (paper section 1) -/

/-- If `3 ^ L ≤ x < 3 ^ (L+1)`, then `x` is 2-free iff its lowest `L` digits are and its leading
digit is 1. -/
theorem twoFree_iff_of_log {x L : ℕ} (h1 : 3 ^ L ≤ x) (h2 : x < 3 ^ (L + 1)) :
    TwoFree x ↔ TwoFree (x % 3 ^ L) ∧ x < 2 * 3 ^ L := by
  have hq3 : x / 3 ^ L < 3 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [pow_succ] at h2
    linarith
  have hq1 : 1 ≤ x / 3 ^ L := (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)
  have hlead : x < 2 * 3 ^ L ↔ x / 3 ^ L < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
  rw [twoFree_iff_digit, twoFree_mod_iff, hlead]
  constructor
  · intro h
    refine ⟨fun i _ => h i, ?_⟩
    have := h L
    rw [Nat.mod_eq_of_lt hq3] at this
    omega
  · rintro ⟨hlo, hq⟩ i
    rcases lt_trichotomy i L with hi | rfl | hi
    · exact hlo i hi
    · rw [Nat.mod_eq_of_lt hq3]
      omega
    · rw [Nat.div_eq_of_lt]
      · simp
      · calc x < 3 ^ (L + 1) := h2
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi

/-- **c = 1.**  `2 ^ n` is 2-free iff row `n` of the twist `1` is clean and `2 ^ n < 2 · 3 ^ L_n`
(the leading digit is 1). -/
@[blueprint (title := "Erdős twists: a 2-free power of 2 is a clean row with leading digit 1")]
theorem twoFree_two_pow_iff (n : ℕ) :
    TwoFree (2 ^ n) ↔ CleanRow 1 n ∧ 2 ^ n < 2 * 3 ^ rowLen n := by
  unfold CleanRow twistRow
  rw [one_mul]
  exact twoFree_iff_of_log (Nat.pow_log_le_self 3 (by positivity))
    (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem rowLen_six : rowLen 6 = 3 := by
  unfold rowLen
  rw [Nat.log_eq_iff (Or.inl (by norm_num))]
  norm_num

theorem rowLen_eight : rowLen 8 = 5 := by
  unfold rowLen
  rw [Nat.log_eq_iff (Or.inl (by norm_num))]
  norm_num

/-- `n = 6`: `64 = (2101)₃`, so row 6 (`101`) is clean while `2 ^ 6` is not 2-free. -/
theorem cleanRow_one_six : CleanRow 1 6 ∧ ¬ TwoFree (2 ^ 6) := by
  unfold CleanRow twistRow
  rw [rowLen_six]
  norm_num [TwoFree]

/-- `n = 8`: `256 = (100111)₃` is 2-free, so row 8 is clean. -/
theorem cleanRow_one_eight : CleanRow 1 8 ∧ TwoFree (2 ^ 8) := by
  unfold CleanRow twistRow
  rw [rowLen_eight]
  norm_num [TwoFree]

/-! ## Identity 3.1 -/

/-- A row is 2-free at level `j` iff `j ≤ τ`. -/
theorem twoFree_mod_iff_le_tau (x j : ℕ) : TwoFree (x % 3 ^ j) ↔ (j : ℕ∞) ≤ tau x := by
  classical
  rw [twoFree_mod_iff, tau]
  split_ifs with h
  · rw [Nat.cast_le, Nat.le_find_iff]
  · simp only [not_exists] at h
    simp only [le_top, iff_true]
    exact fun i _ => h i

theorem card_filter_le_enat (t : ℕ∞) (L : ℕ) :
    (((Icc (1 : ℕ) L).filter fun j : ℕ => (j : ℕ∞) ≤ t).card : ℕ∞) = min t L := by
  induction t using ENat.recTopCoe with
  | top => simp
  | coe t =>
    have : ((Icc (1 : ℕ) L).filter fun j : ℕ => (j : ℕ∞) ≤ t) = Icc 1 (min t L) := by
      ext j
      simp only [mem_filter, mem_Icc, Nat.cast_le]
      omega
    rw [this, Nat.card_Icc]
    norm_cast

/-- The capped run count is `min(τ_n, L_n)`. -/
theorem runCap_eq_min_tau (c n : ℕ) :
    (runCap c n : ℕ∞) = min (tau (c * 2 ^ n)) (rowLen n) := by
  rw [← card_filter_le_enat, runCap]
  congr 2
  exact filter_congr fun j _ => by rw [twistRow, twoFree_mod_iff_le_tau]

/-- **Identity 3.1.**  `Σ_{n≤N} min(τ_n, L_n)` equals the number of sites `(n, j)` through row
`N` whose point lies in `K_j` (the first `j` digits omit 2). -/
@[blueprint (title := "Erdős twists: the trailing-run sum counts the 2-free sites")]
theorem sum_runCap_eq_card_sites (c N : ℕ) :
    ∑ n ∈ range (N + 1), (min (tau (c * 2 ^ n)) (rowLen n) : ℕ∞) =
      ((sites N).filter fun p => TwoFree (twistRow c p.1 p.2)).card := by
  simp_rw [← runCap_eq_min_tau]
  rw [← Nat.cast_sum]
  congr 1
  rw [card_filter, sites, sum_sigma]
  refine sum_congr rfl fun n _ => ?_
  rw [runCap, card_filter]

/-! ## The fixed-`k` trailing-run law (paper 3.4) -/

theorem sum_twoFree_three_mul (M : ℕ) :
    ∑ r ∈ range (3 * M), (if TwoFree r then 1 else 0) =
      2 * ∑ q ∈ range M, (if TwoFree q then 1 else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h0 : TwoFree (3 * M) ↔ TwoFree M := by
      simpa using twoFree_add_three_mul (d := 0) (q := M) (by norm_num)
    have h1 : TwoFree (3 * M + 1) ↔ TwoFree M := by
      rw [show 3 * M + 1 = 1 + 3 * M by ring]
      simpa using twoFree_add_three_mul (d := 1) (q := M) (by norm_num)
    have h2 : ¬ TwoFree (3 * M + 1 + 1) := by
      rw [show 3 * M + 1 + 1 = 2 + 3 * M by ring]
      simpa using twoFree_add_three_mul (d := 2) (q := M) (by norm_num)
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    by_cases hM : TwoFree M <;> simp [h0, h1, h2, hM]; ring

theorem sum_unit_twoFree_three_mul (M : ℕ) :
    ∑ r ∈ range (3 * M), (if ¬ 3 ∣ r ∧ TwoFree r then 1 else 0) =
      ∑ q ∈ range M, (if TwoFree q then 1 else 0) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : TwoFree (3 * M + 1) ↔ TwoFree M := by
      rw [show 3 * M + 1 = 1 + 3 * M by ring]
      simpa using twoFree_add_three_mul (d := 1) (q := M) (by norm_num)
    have h2 : ¬ TwoFree (3 * M + 1 + 1) := by
      rw [show 3 * M + 1 + 1 = 2 + 3 * M by ring]
      simpa using twoFree_add_three_mul (d := 2) (q := M) (by norm_num)
    have d0 : 3 ∣ 3 * M := dvd_mul_right 3 M
    have d1 : ¬ 3 ∣ 3 * M + 1 := by omega
    rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    simp [h1, h2, d0, d1]

/-- There are `2 ^ k` residues below `3 ^ k` that are 2-free. -/
theorem card_twoFree_range (k : ℕ) : ((range (3 ^ k)).filter TwoFree).card = 2 ^ k := by
  rw [card_filter]
  induction k with
  | zero => rw [pow_zero, sum_range_one]; simp [TwoFree]
  | succ k ih => rw [pow_succ', sum_twoFree_three_mul, ih, pow_succ']

/-- There are `2 ^ (k-1)` units below `3 ^ k` that are 2-free (the units digit is 1). -/
theorem card_twoFree_units (k : ℕ) (hk : 1 ≤ k) :
    ((range (3 ^ k)).filter fun r => ¬ 3 ∣ r ∧ TwoFree r).card = 2 ^ (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [card_filter, pow_succ', sum_unit_twoFree_three_mul, ← card_filter, card_twoFree_range]
  simp

/-- The unit residues below `3 ^ k` number `2 · 3 ^ (k-1)`. -/
theorem card_units_range (k : ℕ) (hk : 1 ≤ k) :
    ((range (3 ^ k)).filter fun r => ¬ 3 ∣ r).card = 2 * 3 ^ (k - 1) := by
  have h := Nat.totient_prime_pow Nat.prime_three hk
  rw [Nat.totient_eq_card_coprime] at h
  rw [show ((range (3 ^ k)).filter fun r => ¬ 3 ∣ r) = (range (3 ^ k)).filter (3 ^ k).Coprime
    from ?_, h]
  · ring
  · ext r
    simp only [mem_filter, Nat.coprime_pow_left_iff (by omega : 0 < k),
      Nat.Prime.coprime_iff_not_dvd Nat.prime_three]

theorem not_three_dvd_twistRow {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ¬ 3 ∣ twistRow a n k := by
  unfold twistRow
  rw [Nat.dvd_mod_iff (dvd_pow_self 3 (by omega))]
  intro h
  rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h with h | h
  · exact ha h
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
    omega

theorem twistRow_injOn {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Set.InjOn (fun n => twistRow a n k) (Ico m (m + 2 * 3 ^ (k - 1)) : Set ℕ) := by
  intro n hn n' hn' heq
  simp only [coe_Ico, Set.mem_Ico] at hn hn'
  have hz : ((a * 2 ^ n : ℕ) : ZMod (3 ^ k)) = ((a * 2 ^ n' : ℕ) : ZMod (3 ^ k)) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
  push_cast at hz
  have hau : IsUnit (a : ZMod (3 ^ k)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 ha).symm
  have h2 : (2 : ZMod (3 ^ k)) ^ n = 2 ^ n' := hau.mul_left_cancel hz
  have hu : NormalNumbers.twoUnit k ^ n = NormalNumbers.twoUnit k ^ n' := by
    ext
    simp only [Units.val_pow_eq_pow_val, NormalNumbers.twoUnit, ZMod.coe_unitOfCoprime,
      Nat.cast_ofNat]
    exact h2
  rw [pow_eq_pow_iff_modEq, NormalNumbers.orderOf_twoUnit k hk] at hu
  rcases le_total n n' with hle | hle
  · have := (Nat.modEq_iff_dvd' hle).1 hu
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega
  · have := (Nat.modEq_iff_dvd' hle).1 hu.symm
    have := Nat.eq_zero_of_dvd_of_lt this (by omega)
    omega

/-- **The trailing-run law for every unit twist.**  For `3 ∤ a` and `k ≥ 1`, exactly
`2 ^ (k-1)` of any `2 · 3 ^ (k-1)` consecutive exponents `n` have row `n` 2-free at level `k`,
i.e. `τ_n(a) ≥ k`.  The map `n ↦ a 2 ^ n mod 3 ^ k` is a bijection of the window onto the units,
since 2 is a primitive root mod `3 ^ k`. -/
@[blueprint (title := "Erdős twists: exactly 2^(k-1) of each 2·3^(k-1) consecutive rows have a trailing run ≥ k")]
theorem card_period_twoFree {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((Ico m (m + 2 * 3 ^ (k - 1))).filter fun n => TwoFree (twistRow a n k)).card =
      2 ^ (k - 1) := by
  set S := Ico m (m + 2 * 3 ^ (k - 1))
  set U := (range (3 ^ k)).filter fun r => ¬ 3 ∣ r
  have hinj := twistRow_injOn ha hk m
  have hsub : S.image (fun n => twistRow a n k) ⊆ U := by
    intro r hr
    obtain ⟨n, -, rfl⟩ := mem_image.1 hr
    simp only [U, mem_filter, mem_range]
    exact ⟨Nat.mod_lt _ (by positivity), not_three_dvd_twistRow ha hk n⟩
  have himg : S.image (fun n => twistRow a n k) = U := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injOn hinj, card_units_range k hk, Nat.card_Ico]
    omega
  rw [← card_image_of_injOn (hinj.mono fun x hx => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      simpa [S] using hx.1), ← filter_image, himg, filter_filter,
    card_twoFree_units k hk]

/-- The same law in terms of `τ`. -/
theorem card_period_le_tau {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ((Ico m (m + 2 * 3 ^ (k - 1))).filter fun n => (k : ℕ∞) ≤ tau (a * 2 ^ n)).card =
      2 ^ (k - 1) := by
  rw [← card_period_twoFree ha hk m]
  congr 1
  ext n
  simp only [mem_filter, twistRow, twoFree_mod_iff_le_tau]

/-! ## The uniform clean-row count (paper 3.2) -/

/-- Over `q` complete periods there are exactly `q · 2 ^ (k-1)` exponents with `τ_n ≥ k`. -/
theorem card_range_periods_twoFree {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    ((range (q * (2 * 3 ^ (k - 1)))).filter fun n => TwoFree (twistRow a n k)).card =
      q * 2 ^ (k - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hP := card_period_twoFree ha hk (q * (2 * 3 ^ (k - 1)))
    rw [card_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hP
    rw [card_filter, add_mul, one_mul, sum_range_add, ← card_filter, ih, hP, add_mul, one_mul]

/-- **Uniform clean-row count, every twist.**  For `3 ∤ a`, `k ≥ 1` and every `N`,
`#{n ≤ N : row n clean} ≤ (N / (2·3^(k-1)) + 1) · 2^(k-1) + #{n ≤ N : L_n < k}`. -/
@[blueprint (title := "Erdős twists: every unit twist has O(N^(log_3 2)) clean rows, uniformly")]
theorem card_cleanRows_le {a : ℕ} (ha : ¬ 3 ∣ a) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ((range (N + 1)).filter fun n => CleanRow a n).card ≤
      (N / (2 * 3 ^ (k - 1)) + 1) * 2 ^ (k - 1) +
        ((range (N + 1)).filter fun n => rowLen n < k).card := by
  set P := 2 * 3 ^ (k - 1)
  have hP : 0 < P := by positivity
  calc ((range (N + 1)).filter fun n => CleanRow a n).card
      ≤ (((range (N + 1)).filter fun n => TwoFree (twistRow a n k)) ∪
          ((range (N + 1)).filter fun n => rowLen n < k)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_union] at hn ⊢
        by_cases hL : rowLen n < k
        · exact Or.inr ⟨hn.1, hL⟩
        · exact Or.inl ⟨hn.1, twoFree_mod_mono hn.2 (by omega)⟩
    _ ≤ ((range (N + 1)).filter fun n => TwoFree (twistRow a n k)).card +
          ((range (N + 1)).filter fun n => rowLen n < k).card := card_union_le _ _
    _ ≤ (N / P + 1) * 2 ^ (k - 1) + ((range (N + 1)).filter fun n => rowLen n < k).card := by
        gcongr
        rw [← card_range_periods_twoFree ha hk (N / P + 1)]
        apply card_le_card
        apply filter_subset_filter
        rw [range_subset_range]
        have := Nat.lt_div_mul_add (a := N) hP
        have e : N / P * (2 * 3 ^ (k - 1)) = N / P * P := rfl
        rw [add_mul, one_mul]
        omega

/-- Few short rows: `L_n < k` forces `n < 2k`. -/
theorem card_short_rows_le (k N : ℕ) :
    ((range (N + 1)).filter fun n => rowLen n < k).card ≤ 2 * k := by
  calc ((range (N + 1)).filter fun n => rowLen n < k).card ≤ (range (2 * k)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_range] at hn ⊢
        by_contra hge
        rw [not_lt] at hge
        have h3 : 3 ^ k ≤ 2 ^ n :=
          calc 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
            _ = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hge
        have := Nat.le_log_of_pow_le (by norm_num) h3
        unfold rowLen at hn
        omega
    _ = 2 * k := card_range _

/-- **Explicit form**, `k = ⌈log₃ N⌉`: for `3 ∤ a` and `N ≥ 2`, at most `2 ^ k + 2k` rows
`n ≤ N` are clean.  Since `3 ^ (k-1) < N`, `2 ^ k < 2 N ^ (log₃ 2)`. -/
@[blueprint (title := "Erdős twists: at most 2^⌈log_3 N⌉ + 2⌈log_3 N⌉ clean rows up to N")]
theorem card_cleanRows_le_clog {a : ℕ} (ha : ¬ 3 ∣ a) {N : ℕ} (hN : 2 ≤ N) :
    ((range (N + 1)).filter fun n => CleanRow a n).card ≤
      2 ^ Nat.clog 3 N + 2 * Nat.clog 3 N := by
  set k := Nat.clog 3 N
  have hk : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have hNk : N ≤ 3 ^ k := Nat.le_pow_clog (by norm_num) N
  have hq : N / (2 * 3 ^ (k - 1)) ≤ 1 := by
    have h3 : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have : N / (2 * 3 ^ (k - 1)) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      omega
    omega
  have h2 : (N / (2 * 3 ^ (k - 1)) + 1) * 2 ^ (k - 1) ≤ 2 ^ k := by
    calc (N / (2 * 3 ^ (k - 1)) + 1) * 2 ^ (k - 1) ≤ 2 * 2 ^ (k - 1) := by
          gcongr; omega
      _ = 2 ^ k := by rw [← pow_succ']; congr 1; omega
  have := card_cleanRows_le ha hk N
  have := card_short_rows_le k N
  omega

/-- The power `2 ^ ⌈log₃ N⌉` is below `2 N ^ (log₃ 2)`. -/
theorem two_pow_clog_le (N : ℕ) (hN : 2 ≤ N) :
    (2 : ℝ) ^ Nat.clog 3 N ≤ 2 * (N : ℝ) ^ Real.logb 3 2 := by
  set k := Nat.clog 3 N
  have hk : 1 ≤ k := Nat.clog_pos (by norm_num) (by omega)
  have h1 : ((3 : ℝ) ^ (k - 1)) ≤ N := by
    have := Nat.pow_pred_clog_lt_self 3 (by omega : 1 < N)
    rw [Nat.pred_eq_sub_one] at this
    exact_mod_cast this.le
  have hθ : 0 ≤ Real.logb 3 2 := Real.logb_nonneg (by norm_num) (by norm_num)
  have h2 : ((3 : ℝ) ^ (k - 1)) ^ Real.logb 3 2 = 2 ^ (k - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
  calc (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    _ = 2 * ((3 : ℝ) ^ (k - 1)) ^ Real.logb 3 2 := by rw [h2]
    _ ≤ 2 * (N : ℝ) ^ Real.logb 3 2 := by
        gcongr

/-! ## Named statements -/

/-- **TrailingRunMean(c)** (paper 3.4, named, not proved): the mean of the capped trailing runs
`min(τ_n, L_n)` tends to `3/2`. -/
def TrailingRunMean (c : ℕ) : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ range N, (runCap c n : ℝ)) / N) atTop (𝓝 (3 / 2))

/-- Cesàro convergence forces the summands to be `o(N)`. -/
theorem tendsto_div_of_cesaro {a : ℕ → ℝ} {μ : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, a n) / N) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ => a N / (N + 1)) atTop (𝓝 0) := by
  have hS : ∀ N : ℕ, a N / (N + 1) = (∑ n ∈ range (N + 1), a n) / ((N + 1 : ℕ) : ℝ) -
      ((N : ℝ) / (N + 1)) * ((∑ n ∈ range N, a n) / N) := by
    intro N
    rw [sum_range_succ]
    push_cast
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (N : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  have h1 : Tendsto (fun N : ℕ => (∑ n ∈ range (N + 1), a n) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 μ) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) / (N + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have := h1.sub (h2.mul h)
  rw [one_mul, sub_self] at this
  exact this.congr (fun N => (hS N).symm)

/-- A clean row has `min(τ_n, L_n) = L_n`. -/
theorem runCap_of_cleanRow {c n : ℕ} (h : CleanRow c n) : runCap c n = rowLen n := by
  unfold runCap
  rw [filter_true_of_mem, Nat.card_Icc]
  · omega
  · intro j hj
    exact twoFree_mod_mono h (mem_Icc.1 hj).2

/-- `L_n ≥ ⌊n/2⌋`, since `3 ^ ⌊n/2⌋ ≤ 4 ^ ⌊n/2⌋ ≤ 2 ^ n`. -/
theorem half_le_rowLen (n : ℕ) : n / 2 ≤ rowLen n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 3 ^ (n / 2) ≤ 4 ^ (n / 2) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * (n / 2)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **TrailingRunMean ⇒ finitely many clean rows**.  A clean row `N` has
`min(τ_N, L_N) = L_N ≥ ⌊N/2⌋`, which a convergent Cesàro mean forbids infinitely often. -/
@[blueprint (title := "Erdős twists: the trailing-run mean law forces finitely many clean rows")]
theorem finite_cleanRows_of_trailingRunMean {c : ℕ} (h : TrailingRunMean c) :
    {n | CleanRow c n}.Finite := by
  by_contra hinf
  have hfreq : ∃ᶠ n in atTop, CleanRow c n := Nat.frequently_atTop_iff_infinite.2 hinf
  have hsmall : ∀ᶠ N : ℕ in atTop, (runCap c N : ℝ) / (N + 1) < 1 / 4 :=
    (tendsto_div_of_cesaro h).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N, hN, hlt, h3⟩ := (hfreq.and_eventually (hsmall.and (eventually_ge_atTop 3))).exists
  have hL := half_le_rowLen N
  rw [runCap_of_cleanRow hN] at hlt
  have hpos : (0 : ℝ) < N + 1 := by positivity
  rw [div_lt_iff₀ hpos] at hlt
  have : (4 * rowLen N : ℝ) < N + 1 := by linarith
  have : 4 * rowLen N < N + 1 := by exact_mod_cast this
  omega

/-- **c = 1: TrailingRunMean(1) ⇒ weak Erdős**: only finitely many powers of 2 are 2-free. -/
@[blueprint (title := "Erdős twists: TrailingRunMean(1) implies only finitely many 2-free powers of 2")]
theorem finite_twoFree_two_pow_of_trailingRunMean (h : TrailingRunMean 1) :
    {n | TwoFree (2 ^ n)}.Finite :=
  (finite_cleanRows_of_trailingRunMean h).subset fun n hn => ((twoFree_two_pow_iff n).1 hn).1

/-- The value of the first `j` Cantor digits of a 2-free twist `s = Σ d_i 3^i`. -/
def cantorVal (d : ℕ → Fin 2) (j : ℕ) : ℕ := ∑ i ∈ range j, (d i : ℕ) * 3 ^ i

/-- The uniform Bernoulli measure on the digits of the 2-free twists `Σ`. -/
noncomputable def cantorMeasure : MeasureTheory.Measure (ℕ → Fin 2) :=
  MeasureTheory.Measure.infinitePi fun _ => (uniformPMF (Fin 2)).toMeasure

/-- A twist, given by its residues `res j` mod `3 ^ j`, is **normal**: its site points
`(res j · 2 ^ n mod 3 ^ j) / 3 ^ j` through row `N` are equidistributed in `[0, 1)`. -/
def TwistNormal (res : ℕ → ℕ) : Prop :=
  ∀ l u : ℚ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun N => (((sites N).filter fun p =>
        ((twistRow (res p.2) p.1 p.2 : ℕ) : ℚ) / 3 ^ p.2 ∈ Set.Ico l u).card : ℚ) /
          (sites N).card) atTop (𝓝 (u - l))

/-- **CantorTwistNormality** (paper 2.3): for the uniform Bernoulli measure on the digits of the
2-free units `Σ_u` (units digit 1), almost every such twist is normal.  A paper proof derives it
from `RudolphCylinderRigidity` (column martingales, Azuma, Borel–Cantelli); the implication
`RudolphCylinderRigidity → CantorTwistNormality` belongs to the consumer file, so this def is
the almost-everywhere assertion alone. -/
def CantorTwistNormality : Prop :=
  ∀ᵐ d ∂cantorMeasure, (d 0 : ℕ) = 1 → TwistNormal (cantorVal d)

end NormalNumbers.ConjecturePoolErdosTwists
