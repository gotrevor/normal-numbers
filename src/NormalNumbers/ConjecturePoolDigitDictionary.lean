/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolDigits

/-!
# The row-prefix dictionary between orbit visits and digit sites

`concatenation a b` writes `a, a², a³, …` one after another in base `b`.
After the first `N` rows, `prefixLength a b N` digits have been written.

Fix a depth `k` and a cell `[m/b^k, (m+1)/b^k)`.  Two counts of visits to
this cell are compared:

* the multiply-by-`b` orbit of `concatenation a b`, over the first
  `prefixLength a b N` steps (one step per written digit);
* the digit sites `(n, j)` of `sites a b N`, whose points are
  `Int.fract (a^n / b^j)`.

A step that starts inside row `n` with `j` digits of the row left has orbit
point `point a b n j + t / b^j`, where `0 < t < 1` is the tail of the
concatenation after row `n`.  For `j ≥ k` both points lie in the same
depth-`k` cell.  The counts therefore differ only at the leading digit of
each row (an orbit step with no site) and at the fewer than `k` steps of each
row with `j < k`.  This gives the bound `(k + 1) * N`.

Paper source: `docs/conjecture-pool/ternary-senary-check.md`, section C1.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Finset

/-! ### Row lengths and prefix lengths -/

/-- The row-`n` term of the concatenation series (row `i+1` at index `i`). -/
private noncomputable def term (a b i : ℕ) : ℝ :=
  (a : ℝ) ^ (i + 1) / (b : ℝ) ^ (prefixLength a b (i + 1))

private theorem prefixLength_succ (a b n : ℕ) :
    prefixLength a b (n + 1) = prefixLength a b n + (Nat.digits b (a ^ (n + 1))).length := by
  simp [prefixLength, Finset.sum_range_succ]

private theorem prefixLength_mono (a b : ℕ) {n n' : ℕ} (h : n ≤ n') :
    prefixLength a b n ≤ prefixLength a b n' :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

/-- One row of the series against the telescoping bound. -/
private theorem term_le {a b : ℕ} (hb : 2 ≤ b) (i : ℕ) :
    term a b i ≤ 1 / (b : ℝ) ^ prefixLength a b i - 1 / (b : ℝ) ^ prefixLength a b (i + 1) := by
  unfold term
  rw [prefixLength_succ, pow_add (b : ℝ)]
  have hlt : a ^ (i + 1) + 1 ≤ b ^ (Nat.digits b (a ^ (i + 1))).length :=
    Nat.lt_base_pow_length_digits (by omega)
  have hR : ((a : ℝ) ^ (i + 1)) + 1 ≤ (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length := by
    exact_mod_cast hlt
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB := pow_pos hb0 (prefixLength a b i)
  have hC := pow_pos hb0 (Nat.digits b (a ^ (i + 1))).length
  rw [show 1 / (b : ℝ) ^ prefixLength a b i - 1 / ((b : ℝ) ^ prefixLength a b i *
      (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length) =
      ((b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length - 1) / ((b : ℝ) ^ prefixLength a b i *
      (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem term_lt {a b : ℕ} (hb : 2 ≤ b) (i : ℕ)
    (h : a ^ (i + 1) + 1 < b ^ (Nat.digits b (a ^ (i + 1))).length) :
    term a b i < 1 / (b : ℝ) ^ prefixLength a b i - 1 / (b : ℝ) ^ prefixLength a b (i + 1) := by
  unfold term
  rw [prefixLength_succ, pow_add (b : ℝ)]
  have hR : ((a : ℝ) ^ (i + 1)) + 1 < (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length := by
    exact_mod_cast h
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB := pow_pos hb0 (prefixLength a b i)
  have hC := pow_pos hb0 (Nat.digits b (a ^ (i + 1))).length
  rw [show 1 / (b : ℝ) ^ prefixLength a b i - 1 / ((b : ℝ) ^ prefixLength a b i *
      (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length) =
      ((b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length - 1) / ((b : ℝ) ^ prefixLength a b i *
      (b : ℝ) ^ (Nat.digits b (a ^ (i + 1))).length) by field_simp]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

private theorem term_nonneg (a b i : ℕ) : 0 ≤ term a b i := by
  unfold term; positivity

private theorem sum_term_le {a b : ℕ} (hb : 2 ≤ b) (n M : ℕ) :
    ∑ i ∈ range M, term a b (i + n) ≤
      1 / (b : ℝ) ^ prefixLength a b n - 1 / (b : ℝ) ^ prefixLength a b (n + M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h := term_le (a := a) hb (M + n)
    rw [show M + n + 1 = n + (M + 1) by omega, show M + n = n + M by omega] at h
    rw [show M + n = n + M by omega]
    linarith

private theorem sum_term_lt {a b : ℕ} (hb : 2 ≤ b) (n M i₀ : ℕ) (hi : i₀ < M)
    (h : a ^ (i₀ + n + 1) + 1 < b ^ (Nat.digits b (a ^ (i₀ + n + 1))).length) :
    ∑ i ∈ range M, term a b (i + n) <
      1 / (b : ℝ) ^ prefixLength a b n - 1 / (b : ℝ) ^ prefixLength a b (n + M) := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · have h1 := ih hi
      have h2 := term_le (a := a) hb (M + n)
      rw [show M + n + 1 = n + (M + 1) by omega, show M + n = n + M by omega] at h2
      rw [show M + n = n + M by omega]
      linarith
    · subst hi
      have h1 := sum_term_le (a := a) hb n i₀
      have h2 := term_lt (a := a) hb (i₀ + n) h
      rw [show i₀ + n + 1 = n + (i₀ + 1) by omega, show i₀ + n = n + i₀ by omega] at h2
      rw [show i₀ + n = n + i₀ by omega]
      linarith

private theorem summable_term {a b : ℕ} (hb : 2 ≤ b) : Summable (term a b) := by
  refine summable_of_sum_range_le (c := 1) (term_nonneg a b) fun M => ?_
  have h := sum_term_le (a := a) hb 0 M
  simp only [add_zero, zero_add] at h
  have : (0 : ℝ) ≤ 1 / (b : ℝ) ^ prefixLength a b M := by positivity
  have h0 : prefixLength a b 0 = 0 := by simp [prefixLength]
  rw [h0, pow_zero, div_one] at h
  linarith

/-- The rows after row `n`, unscaled. -/
private noncomputable def rest (a b n : ℕ) : ℝ := ∑' i, term a b (i + n)

private theorem rest_nonneg (a b n : ℕ) : 0 ≤ rest a b n :=
  tsum_nonneg fun _ => term_nonneg _ _ _

private theorem rest_le {a b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    rest a b n ≤ 1 / (b : ℝ) ^ prefixLength a b n := by
  refine Real.tsum_le_of_sum_range_le (fun i => term_nonneg a b _) fun M => ?_
  have h := sum_term_le (a := a) hb n M
  have : (0 : ℝ) ≤ 1 / (b : ℝ) ^ prefixLength a b (n + M) := by positivity
  linarith

/-- No two rows `a^s` and `a^(2s)` both consist only of maximal digits. -/
private theorem not_both_maximal {b x p q : ℕ} (hb : 2 ≤ b) (hx : 2 ≤ x)
    (hp : x + 1 = b ^ p) (hq : x ^ 2 + 1 = b ^ q) : False := by
  have hpq : p < q := by
    have : b ^ p < b ^ q := by rw [← hp, ← hq]; nlinarith
    exact (Nat.pow_lt_pow_iff_right (by omega)).mp this
  have key : b ^ (2 * p) + 2 = b ^ q + 2 * b ^ p := by
    rw [pow_mul', ← hp, ← hq]; ring
  have hd : b ^ p ∣ b ^ (2 * p) + 2 := by
    rw [key]
    exact dvd_add (pow_dvd_pow b hpq.le) (dvd_mul_left _ _)
  have h2 : b ^ p ∣ 2 := (Nat.dvd_add_right (pow_dvd_pow b (by omega))).mp hd
  have := Nat.le_of_dvd (by norm_num) h2
  omega

private theorem rest_lt {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) :
    rest a b n < 1 / (b : ℝ) ^ prefixLength a b n := by
  have hs : Summable fun i => term a b (i + n) :=
    (summable_nat_add_iff n).mpr (summable_term hb)
  have split : ∀ M, rest a b n = ∑ i ∈ range M, term a b (i + n) + rest a b (n + M) := by
    intro M
    rw [rest, ← hs.sum_add_tsum_nat_add M, rest]
    congr 1
    refine tsum_congr fun i => ?_
    congr 1; omega
  suffices ∃ M i₀, i₀ < M ∧
      a ^ (i₀ + n + 1) + 1 < b ^ (Nat.digits b (a ^ (i₀ + n + 1))).length by
    obtain ⟨M, i₀, hi, h⟩ := this
    have h1 := sum_term_lt (a := a) hb n M i₀ hi h
    have h2 := rest_le (a := a) hb (n + M)
    rw [split M]
    linarith
  by_cases h : a ^ (n + 1) + 1 < b ^ (Nat.digits b (a ^ (n + 1))).length
  · exact ⟨1, 0, by norm_num, by simpa using h⟩
  · refine ⟨n + 2, n + 1, by omega, ?_⟩
    have hlt : a ^ (n + 1) + 1 ≤ b ^ (Nat.digits b (a ^ (n + 1))).length :=
      Nat.lt_base_pow_length_digits (by omega)
    have heq : a ^ (n + 1) + 1 = b ^ (Nat.digits b (a ^ (n + 1))).length := by omega
    have hx : 2 ≤ a ^ (n + 1) :=
      ha.trans (Nat.le_self_pow (by omega) a)
    rw [show n + 1 + n + 1 = (n + 1) * 2 by ring]
    have hlt2 : a ^ ((n + 1) * 2) + 1 ≤ b ^ (Nat.digits b (a ^ ((n + 1) * 2))).length :=
      Nat.lt_base_pow_length_digits (by omega)
    by_contra hc
    have heq2 : a ^ ((n + 1) * 2) + 1 = b ^ (Nat.digits b (a ^ ((n + 1) * 2))).length := by
      omega
    rw [pow_mul] at heq2
    exact not_both_maximal hb hx heq heq2

/-- The tail of the concatenation after row `n`, scaled to `[0,1)`. -/
private noncomputable def tail (a b n : ℕ) : ℝ := rest a b n * (b : ℝ) ^ prefixLength a b n

private theorem tail_nonneg (a b n : ℕ) : 0 ≤ tail a b n := by
  unfold tail; have := rest_nonneg a b n; positivity

private theorem tail_lt_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : ℕ) : tail a b n < 1 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hB := pow_pos hb0 (prefixLength a b n)
  have h := rest_lt ha hb n
  unfold tail
  rw [lt_div_iff₀ hB] at h
  exact h

/-! ### The orbit at a row position -/

private theorem point_eq (a b n j : ℕ) :
    point a b n j = ((a ^ n % b ^ j : ℕ) : ℚ) / (b : ℚ) ^ j := by
  unfold point
  have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℚ) (m := a ^ n) (n := b ^ j)
  push_cast at h
  exact h

private theorem orbit_row {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n' j : ℕ)
    (hj : j ≤ (Nat.digits b (a ^ (n' + 1))).length) :
    orbit b (concatenation a b) (prefixLength a b (n' + 1) - j) =
      (((a ^ (n' + 1) % b ^ j : ℕ) : ℝ) + tail a b (n' + 1)) / (b : ℝ) ^ j := by
  set L := (Nat.digits b (a ^ (n' + 1))).length with hL
  set t := prefixLength a b (n' + 1) - j with ht
  have hP : prefixLength a b (n' + 1) = prefixLength a b n' + L := prefixLength_succ a b n'
  have hPt : prefixLength a b (n' + 1) = t + j := by omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbj := pow_pos hb0 j
  have hbt := pow_pos hb0 t
  -- split the series at row `n' + 1`
  have hx : concatenation a b =
      ∑ i ∈ range n', term a b i + term a b n' + rest a b (n' + 1) := by
    rw [← Finset.sum_range_succ, rest, (summable_term hb).sum_add_tsum_nat_add]
    rfl
  -- the earlier rows give an integer
  have h1 : (∑ i ∈ range n', term a b i) * (b : ℝ) ^ t =
      ((∑ i ∈ range n', a ^ (i + 1) * b ^ (t - prefixLength a b (i + 1)) : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : prefixLength a b (i + 1) ≤ t :=
      (prefixLength_mono a b (Finset.mem_range.mp hi)).trans (by omega)
    have hpow : (b : ℝ) ^ t = (b : ℝ) ^ prefixLength a b (i + 1) *
        (b : ℝ) ^ (t - prefixLength a b (i + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle]
    have := pow_pos hb0 (prefixLength a b (i + 1))
    rw [term, hpow]
    field_simp
  -- row `n' + 1` itself
  have hdm : ((a : ℝ) ^ (n' + 1)) = (b : ℝ) ^ j * ((a ^ (n' + 1) / b ^ j : ℕ) : ℝ) +
      ((a ^ (n' + 1) % b ^ j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (a ^ (n' + 1)) (b ^ j)).symm
  have h2 : term a b n' * (b : ℝ) ^ t = ((a ^ (n' + 1) / b ^ j : ℕ) : ℝ) +
      ((a ^ (n' + 1) % b ^ j : ℕ) : ℝ) / (b : ℝ) ^ j := by
    rw [term, hPt, pow_add (b : ℝ), hdm]
    field_simp
  -- the later rows
  have h3 : rest a b (n' + 1) * (b : ℝ) ^ t = tail a b (n' + 1) / (b : ℝ) ^ j := by
    rw [tail, hPt, pow_add (b : ℝ)]
    field_simp
  have key : concatenation a b * (b : ℝ) ^ t =
      ((∑ i ∈ range n', a ^ (i + 1) * b ^ (t - prefixLength a b (i + 1)) +
        a ^ (n' + 1) / b ^ j : ℕ) : ℝ) +
      (((a ^ (n' + 1) % b ^ j : ℕ) : ℝ) + tail a b (n' + 1)) / (b : ℝ) ^ j := by
    rw [hx, add_mul, add_mul, h1, h2, h3, add_div]
    push_cast
    ring
  rw [orbit, key, Int.fract_natCast_add, Int.fract_eq_self]
  have hr : a ^ (n' + 1) % b ^ j + 1 ≤ b ^ j := Nat.mod_lt _ (by positivity)
  have hr' : ((a ^ (n' + 1) % b ^ j : ℕ) : ℝ) + 1 ≤ (b : ℝ) ^ j := by exact_mod_cast hr
  have hT0 := tail_nonneg a b (n' + 1)
  have hT1 := tail_lt_one ha hb (n' + 1)
  constructor
  · positivity
  · rw [div_lt_one hbj]; linarith

/-- Cell membership of `(r + T)/b^j` at depth `k ≤ j` does not see `T ∈ [0,1)`. -/
private theorem cell_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b : ℕ} (hb : 2 ≤ b) {k j : ℕ} (hkj : k ≤ j) (m r : ℕ) {T : K} (h0 : 0 ≤ T) (h1 : T < 1) :
    ((r : K) + T) / (b : K) ^ j ∈ Set.Ico ((m : K) / (b : K) ^ k) (((m : K) + 1) / (b : K) ^ k) ↔
      m * b ^ (j - k) ≤ r ∧ r < (m + 1) * b ^ (j - k) := by
  have hb0 : (0 : K) < b := by exact_mod_cast (by omega : 0 < b)
  have hbk := pow_pos hb0 k
  have hbj := pow_pos hb0 j
  have hpow : (b : K) ^ j = (b : K) ^ k * (b : K) ^ (j - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  have e1 : (m : K) / (b : K) ^ k = ((m * b ^ (j - k) : ℕ) : K) / (b : K) ^ j := by
    push_cast; rw [hpow]; field_simp
  have e2 : ((m : K) + 1) / (b : K) ^ k = (((m + 1) * b ^ (j - k) : ℕ) : K) / (b : K) ^ j := by
    push_cast; rw [hpow]; field_simp
  rw [Set.mem_Ico, e1, e2, div_le_div_iff_of_pos_right hbj, div_lt_div_iff_of_pos_right hbj]
  generalize m * b ^ (j - k) = M
  generalize (m + 1) * b ^ (j - k) = M'
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra h
      have : (r : K) + 1 ≤ M := by exact_mod_cast not_le.mp h
      linarith
    · have : (r : K) < M' := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (M : K) ≤ r := by exact_mod_cast h1
    have h2' : (r : K) + 1 ≤ M' := by exact_mod_cast h2
    constructor <;> linarith

/-- **Row-local dictionary.**  Take the orbit step that starts inside row `n' + 1` with
`j` digits of that row left (`j` may be the full row length, the leading digit).  If
`k ≤ j`, the orbit point lies in the depth-`k` real cell exactly when `point a b (n' + 1) j`
lies in the rational cell with the same endpoints.  No bound on `m` is needed. -/
theorem orbit_mem_cell_iff_point_mem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n' j k m : ℕ)
    (hj : j ≤ (Nat.digits b (a ^ (n' + 1))).length) (hkj : k ≤ j) :
    orbit b (concatenation a b) (prefixLength a b (n' + 1) - j) ∈
        Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) ↔
      point a b (n' + 1) j ∈ Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k) := by
  have hq := cell_iff (K := ℚ) hb hkj m (a ^ (n' + 1) % b ^ j) (T := 0) le_rfl zero_lt_one
  rw [add_zero] at hq
  rw [orbit_row ha hb n' j hj, cell_iff hb hkj m _ (tail_nonneg a b _) (tail_lt_one ha hb _),
    point_eq, hq]

/-! ### Counting row by row -/

open Classical in
private noncomputable def orbitRow (a b k m n' : ℕ) : Finset ℕ :=
  (Ico (prefixLength a b n') (prefixLength a b (n' + 1))).filter fun t =>
    orbit b (concatenation a b) t ∈ Set.Ico ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k)

open Classical in
private noncomputable def siteRow (a b n' : ℕ) (E : Set ℚ) : Finset ℕ :=
  (Icc 1 ((Nat.digits b (a ^ (n' + 1))).length - 1)).filter fun j => point a b (n' + 1) j ∈ E

private theorem visitCount_eq_sum (a b k m N : ℕ) :
    visitCount (orbit b (concatenation a b))
        ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k) (prefixLength a b N) =
      ∑ n' ∈ range N, (orbitRow a b k m n').card := by
  induction N with
  | zero => simp [visitCount, prefixLength]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold visitCount orbitRow
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (prefixLength_mono a b (Nat.le_succ N)),
      Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem sites_card_eq_sum {a b : ℕ} (hb : 2 ≤ b) (N : ℕ) (E : Set ℚ) :
    (sites a b N E).card = ∑ n' ∈ range N, (siteRow a b n' E).card := by
  classical
  have hset : sites a b N E = (range N).biUnion fun n' =>
      (siteRow a b n' E).image fun j => (n' + 1, j) := by
    ext ⟨n, j⟩
    rw [mem_sites hb, Finset.mem_biUnion]
    simp only [Finset.mem_range, Finset.mem_image, siteRow, Finset.mem_filter, Finset.mem_Icc,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hn, hnN, hj, hp, he⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have := (Nat.lt_digits_length_iff (by omega) _).mpr hp
      exact ⟨n', by omega, j, ⟨⟨hj, by omega⟩, he⟩, rfl, rfl⟩
    · rintro ⟨n', hn', j', ⟨⟨hj1, hj2⟩, he⟩, rfl, rfl⟩
      exact ⟨by omega, by omega, hj1, (Nat.lt_digits_length_iff (by omega) _).mp (by omega), he⟩
  rw [hset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n' _ => ?_
    exact Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).2
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨i, _, rfl⟩ ⟨i', _, h⟩
    simp only [Prod.mk.injEq] at h
    omega

private theorem row_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k m n' : ℕ) :
    (orbitRow a b k m n').card ≤
      (siteRow a b n' (Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k))).card
        + (k + 1) := by
  classical
  set L := (Nat.digits b (a ^ (n' + 1))).length with hL
  have hP : prefixLength a b (n' + 1) = prefixLength a b n' + L := prefixLength_succ a b n'
  refine (Finset.card_le_card_of_injOn (fun t => prefixLength a b (n' + 1) - t)
    (t := siteRow a b n' (Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k))
      ∪ (range k ∪ {L})) ?_ ?_).trans ?_
  · intro t ht
    simp only [orbitRow, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨ht1, ht2⟩, hmem⟩ := ht
    simp only [Finset.coe_union, Finset.coe_range, Finset.coe_singleton, Set.mem_union,
      Set.mem_Iio, Set.mem_singleton_iff, Finset.mem_coe]
    by_cases hjL : prefixLength a b (n' + 1) - t = L
    · exact Or.inr (Or.inr hjL)
    by_cases hjk : prefixLength a b (n' + 1) - t < k
    · exact Or.inr (Or.inl hjk)
    left
    simp only [siteRow, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    refine (orbit_mem_cell_iff_point_mem ha hb n' _ k m (by omega) (by omega)).mp ?_
    rwa [show prefixLength a b (n' + 1) - (prefixLength a b (n' + 1) - t) = t by omega]
  · intro t ht t' ht' h
    simp only [orbitRow, Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht ht'
    simp only at h
    omega
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_union_le (range k) {L}
    rw [Finset.card_range, Finset.card_singleton] at this
    omega

private theorem row_ge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k m n' : ℕ) :
    (siteRow a b n' (Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k))).card ≤
      (orbitRow a b k m n').card + k := by
  classical
  set L := (Nat.digits b (a ^ (n' + 1))).length with hL
  have hP : prefixLength a b (n' + 1) = prefixLength a b n' + L := prefixLength_succ a b n'
  have hsub : siteRow a b n' (Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k)) ⊆
      (orbitRow a b k m n').image (fun t => prefixLength a b (n' + 1) - t) ∪ range k := by
    intro j hj
    simp only [siteRow, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hj2⟩, hmem⟩ := hj
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    by_cases hjk : j < k
    · exact Or.inr hjk
    left
    refine ⟨prefixLength a b (n' + 1) - j, ?_, by omega⟩
    simp only [orbitRow, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, (orbit_mem_cell_iff_point_mem ha hb n' j k m (by omega) (by omega)).mpr hmem⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_range]
  have := Finset.card_image_le (s := orbitRow a b k m n')
    (f := fun t => prefixLength a b (n' + 1) - t)
  omega


/-- **Row-prefix dictionary.**  Through the first `N` rows, the number of
orbit visits of `concatenation a b` to a depth-`k` base-`b` cell and the
number of digit sites in the same cell differ by at most `(k + 1) * N`. -/
theorem abs_visitCount_prefix_sub_sites_card_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (N k m : ℕ) (hm : m < b ^ k) :
    |((visitCount (orbit b (concatenation a b))
          ((m : ℝ) / (b : ℝ) ^ k) (((m : ℝ) + 1) / (b : ℝ) ^ k)
          (prefixLength a b N) : ℤ)
        - ((sites a b N
            (Set.Ico ((m : ℚ) / (b : ℚ) ^ k) (((m : ℚ) + 1) / (b : ℚ) ^ k))).card : ℤ))|
      ≤ (((k + 1) * N : ℕ) : ℤ) := by
  rw [visitCount_eq_sum, sites_card_eq_sum hb]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ n' ∈ range N, |((orbitRow a b k m n').card : ℤ) -
      ((siteRow a b n' (Set.Ico ((m : ℚ) / (b : ℚ) ^ k)
        (((m : ℚ) + 1) / (b : ℚ) ^ k))).card : ℤ)| ≤ (k : ℤ) + 1 := by
    intro n' _
    have h1 := row_le ha hb k m n'
    have h2 := row_ge ha hb k m n'
    rw [abs_le]
    constructor <;> omega
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_comm]

end NormalNumbers.ConjecturePoolDigits
