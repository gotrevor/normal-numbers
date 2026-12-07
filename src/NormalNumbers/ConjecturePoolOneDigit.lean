/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjecturePoolWeakestRung
import NormalNumbers.ConjecturePoolGrowth

/-!
# The weakest rung is the density of the ternary digit 1 (word-decay lane, lap 7)

`NoRunLimit` (the weakest open rung of the lane, strips.md E4) asks for one run length `r` and
one share `η > 0` of sites of the triangle of `2^n` whose `r`-window is neither all `0` nor all
`2`.  This file proves that it is equivalent to a statement about a single digit:

* **`noRunLimit_iff_oneDigitDensity`**: `NoRunLimit ↔ OneDigitDensity`, where `OneDigitDensity`
  says that the ternary digit `1` has positive lower density in the triangle: for some `η > 0`,
  eventually at least `η·#sites` sites `(n, j)` have digit `j − 1` of `2^n` equal to `1`.
* `noRunLimit_iff_two`: the run length may be fixed to `r = 2`.

The proof uses the `×2` link between rows once, through the carry of doubling in base 3.  The
carry into digit `j` of `2m` is `1` exactly when the nearest digit of `m` below `j` that is not
`1` is a `2`.  So an alternation `20` (digit `j` is `0`, digit `j−1` is `2`) or `02` in row `n`
becomes a digit `1` of row `n+1` at the upper position (`adjacent_pair_cases`).  A window that is
neither `0^r` nor `2^r` contains a digit `1` or such an alternation (`exists_adjacent_pair_of_not_run`).
Counting: `#non-run r-windows ≤ (r−1)(3·#ones + 4N + 2)` (`card_sdiff_run_le`,
`card_sdiff_run_two_le`, `card_oneSites_succ_le`), and `N = o(#sites)`.

Exact form behind it (not formalized; checked by hand on `2^3, 2^4, 2^5`): the number of digits
`1` of `2m` equals the number of `0↔2` alternations of the word of `m` with its `1`s deleted and a
`0` added at both ends.

**What this does and does not do.**  It changes no difficulty: `OneDigitDensity` is open
(conjectural, like `NoRunLimit`; numerically the digit `1` has frequency close to
`1/3` up to `n = 10^6`, Roettger–Ren, arXiv:2511.03861).  It names the cleanest form of the
weakest rung: a positive density of digits `1` in the ternary expansions of `2^n`, on average
over `n ≤ N`.  The best proved statements are Theorem A (`card_word_sub_le`, the lowest
`(2 − ε) log₃ N` digits) and Stewart's `≫ log n / log log n` nonzero digits per row; both are a
vanishing share.  Prior-work check (2026-12-05, web search only): no averaged density result for a
fixed ternary digit of `2^n` found; the literature proves omission bounds for the digit `2`
(Narkiewicz, Lagarias arXiv:math/0512006), which are density statements over `n`, not over digits.
-/

namespace NormalNumbers.ConjecturePoolDigits

open Filter

/-! ### Residue arithmetic -/

/-- An adjacent digit pair (positions `j−2`, `j−1` of the residue `x < 9q`, `q = 3^(j−2)`) that
is neither `00` nor `22` has a digit `1` at the top, a digit `1` at the bottom, or is an
alternation, which doubling turns into a digit `1` at the top. -/
theorem adjacent_pair_cases {q x : ℕ} (hq : q ≤ x) (hx : x < 8 * q) :
    (9 * q ≤ 3 * x ∧ 3 * x < 2 * (9 * q)) ∨
    (3 * q ≤ 3 * (x % (3 * q)) ∧ 3 * (x % (3 * q)) < 2 * (3 * q)) ∨
    (9 * q ≤ 3 * ((2 * x) % (9 * q)) ∧ 3 * ((2 * x) % (9 * q)) < 2 * (9 * q)) := by
  rcases Nat.lt_or_ge x (2 * q) with h | h
  · right; left
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases Nat.lt_or_ge x (3 * q) with h' | h'
  · right; right
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases Nat.lt_or_ge x (6 * q) with h'' | h''
  · left; omega
  rcases Nat.lt_or_ge x (7 * q) with h3 | h3
  · right; right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · right; left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

/-- A window of `r ≥ 2` digits (positions `a … a+r−1` of the residue `x`) that is neither all
`0` nor all `2` contains an adjacent pair (positions `a+k`, `a+k+1`) that is neither `00` nor
`22`. -/
theorem exists_adjacent_pair_of_not_run {r : ℕ} (hr : 2 ≤ r) : ∀ {a x : ℕ}, x < 3^(a+r) →
    3^a ≤ x → x + 3^a < 3^(a+r) →
    ∃ k, k + 2 ≤ r ∧ 3^(a+k) ≤ x % 3^(a+k+2) ∧ x % 3^(a+k+2) + 3^(a+k) < 3^(a+k+2) := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro a x hx h1 h2
    exact ⟨0, le_refl _, by simpa [Nat.mod_eq_of_lt hx] using h1,
      by simpa [Nat.mod_eq_of_lt hx] using h2⟩
  | succ r hr ih =>
    intro a x hx h1 h2
    have hq : 1 ≤ 3^a := Nat.one_le_pow _ _ (by norm_num)
    have e1 : 3^(a+1) = 3 * 3^a := by ring
    have e2 : 3^(a+2) = 9 * 3^a := by ring
    by_cases hlo : 3^(a+1) ≤ x
    · by_cases hhi : x + 3^(a+1) < 3^(a+1+r)
      · have hx' : x < 3^(a+1+r) := by
          rw [show a + 1 + r = a + (r+1) by omega]; exact hx
        obtain ⟨k, hk, hk1, hk2⟩ := ih hx' hlo hhi
        refine ⟨k+1, by omega, ?_⟩
        rw [show a + (k+1) = a + 1 + k by omega]
        exact ⟨hk1, hk2⟩
      · -- the top `r` digits of the window are all `2`; the bottom pair is `20` or `21`
        push Not at hhi
        refine ⟨0, by omega, ?_⟩
        simp only [Nat.add_zero]
        obtain ⟨M, hM⟩ : ∃ M, 3^(a+(r+1)) = 9 * 3^a * (M + 1) := by
          refine ⟨3^(r-1) - 1, ?_⟩
          have h1' : 1 ≤ 3^(r-1) := Nat.one_le_pow _ _ (by norm_num)
          rw [Nat.sub_add_cancel h1', show a + (r+1) = a + 2 + (r-1) by omega]
          ring
        have hM' : 3^(a+1+r) = 3^(a+(r+1)) := by rw [show a + 1 + r = a + (r+1) by omega]
        rw [hM', hM] at hhi
        rw [hM] at hx
        rw [e2]
        set q := 3^a
        have hK : 9 * q * (M + 1) = 9 * (q * M) + 9 * q := by ring
        rw [hK] at hhi hx
        rw [e1] at hhi
        set K := q * M
        have hxw : x = (x - 9 * K) + 9 * q * M := by
          have : 9 * q * M = 9 * K := by simp only [K]; ring
          omega
        rw [hxw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        constructor <;> omega
    · -- `x < 3^(a+1)`: the bottom pair is `01` or `02`
      push Not at hlo
      refine ⟨0, by omega, ?_⟩
      simp only [Nat.add_zero]
      rw [e2, Nat.mod_eq_of_lt (by omega)]
      constructor <;> omega

/-- The residue of `2m` mod `Q` from the residue of `m`. -/
theorem two_mul_mod_eq (m Q : ℕ) : (2 * m) % Q = (2 * (m % Q)) % Q := by
  rw [Nat.mul_mod, Nat.mul_mod 2 (m % Q), Nat.mod_mod]

/-- A window whose top digit is `1` is not a run of `0`s or `2`s of length 2. -/
theorem not_run_two_of_digit_one {Q x : ℕ} (h1 : Q ≤ 3 * x) (h2 : 3 * x < 2 * Q) :
    ¬ (3^2 * x < Q ∨ 3^2 * (Q - x) ≤ Q) := by
  rw [show (3:ℕ)^2 = 9 by norm_num]
  omega

/-- `adjacent_pair_cases` at column `j`: the residue `x = m mod 3^j` with digits `j−2, j−1`
neither `00` nor `22` has digit `j−1` equal to `1`, or digit `j−2` equal to `1`, or digit `j−1`
of `2m` equal to `1`. -/
theorem pair_res_cases {j x : ℕ} (hj : 2 ≤ j) (hx : x < 3^j) (h1 : ¬ 3^2 * x < 3^j)
    (h2 : ¬ 3^2 * (3^j - x) ≤ 3^j) :
    (3^j ≤ 3 * x ∧ 3 * x < 2 * 3^j) ∨
    (3^(j-1) ≤ 3 * (x % 3^(j-1)) ∧ 3 * (x % 3^(j-1)) < 2 * 3^(j-1)) ∨
    (3^j ≤ 3 * ((2 * x) % 3^j) ∧ 3 * ((2 * x) % 3^j) < 2 * 3^j) := by
  have e9 : 3^j = 9 * 3^(j-2) := by
    rw [show j = (j - 2) + 2 by omega]; simp only [Nat.add_sub_cancel]; ring
  have e3 : 3^(j-1) = 3 * 3^(j-2) := by
    rw [show j - 1 = (j - 2) + 1 by omega]; ring
  rw [e3, e9]
  rw [e9, show (3:ℕ)^2 = 9 by norm_num] at h1 h2
  rw [e9] at hx
  exact adjacent_pair_cases (by omega) (by omega)

/-- `exists_adjacent_pair_of_not_run` in the run-site form of `twistRunSites`. -/
theorem exists_pair_res_of_not_run {r a x : ℕ} (hr : 2 ≤ r) (hx : x < 3^(a+r))
    (h1 : ¬ 3^r * x < 3^(a+r)) (h2 : ¬ 3^r * (3^(a+r) - x) ≤ 3^(a+r)) :
    ∃ k, k + 2 ≤ r ∧ ¬ 3^2 * (x % 3^(a+k+2)) < 3^(a+k+2) ∧
      ¬ 3^2 * (3^(a+k+2) - x % 3^(a+k+2)) ≤ 3^(a+k+2) := by
  have e : 3^(a+r) = 3^r * 3^a := by rw [pow_add, mul_comm]
  have hpos : 0 < 3^r := by positivity
  have hlo : 3^a ≤ x := by
    by_contra h
    push Not at h
    exact h1 (by rw [e]; exact Nat.mul_lt_mul_of_pos_left h hpos)
  have hhi : x + 3^a < 3^(a+r) := by
    by_contra h
    push Not at h
    apply h2
    rw [e] at h ⊢
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨k, hk, hk1, hk2⟩ := exists_adjacent_pair_of_not_run hr hx hlo hhi
  refine ⟨k, hk, ?_, ?_⟩
  · have e' : 3^(a+k+2) = 9 * 3^(a+k) := by ring
    rw [e', show (3:ℕ)^2 = 9 by norm_num]
    rw [e'] at hk1
    omega
  · have e' : 3^(a+k+2) = 9 * 3^(a+k) := by ring
    have hy : x % 3^(a+k+2) < 3^(a+k+2) := Nat.mod_lt _ (by positivity)
    rw [e', show (3:ℕ)^2 = 9 by norm_num]
    rw [e'] at hk2 hy
    omega

/-! ### Sites -/

/-- The sites `(n, j)` of the triangle at which digit `j − 1` of `d·2^n` is `1`. -/
noncomputable def oneSites (d N : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (sites 2 3 N Set.univ).filter fun p =>
    3^p.2 ≤ 3 * ((d * 2^p.1) % 3^p.2) ∧ 3 * ((d * 2^p.1) % 3^p.2) < 2 * 3^p.2

theorem mem_oneSites {d N : ℕ} {p : ℕ × ℕ} :
    p ∈ oneSites d N ↔ p ∈ sites 2 3 N Set.univ ∧
      (3^p.2 ≤ 3 * ((d * 2^p.1) % 3^p.2) ∧ 3 * ((d * 2^p.1) % 3^p.2) < 2 * 3^p.2) := by
  classical
  unfold oneSites
  exact Finset.mem_filter

theorem mem_twistRunSites {d N r : ℕ} {p : ℕ × ℕ} :
    p ∈ twistRunSites d N r ↔ p ∈ sites 2 3 N Set.univ ∧
      (3^r * ((d * 2^p.1) % 3^p.2) < 3^p.2 ∨ 3^r * (3^p.2 - (d * 2^p.1) % 3^p.2) ≤ 3^p.2) := by
  classical
  unfold twistRunSites
  exact Finset.mem_filter

theorem oneSites_subset (d N : ℕ) : oneSites d N ⊆ sites 2 3 N Set.univ :=
  fun _ hp => (mem_oneSites.1 hp).1

theorem twistRunSites_subset (d N r : ℕ) : twistRunSites d N r ⊆ sites 2 3 N Set.univ :=
  fun _ hp => (mem_twistRunSites.1 hp).1

/-- A digit `1` at the top of a window excludes a run of length 2 there. -/
theorem disjoint_oneSites_twistRunSites_two (d N : ℕ) :
    Disjoint (oneSites d N) (twistRunSites d N 2) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  exact not_run_two_of_digit_one (mem_oneSites.1 hp).2.1 (mem_oneSites.1 hp).2.2
    (mem_twistRunSites.1 hq).2

theorem card_oneSites_add_card_le (d N : ℕ) :
    (oneSites d N).card + (twistRunSites d N 2).card ≤ (sites 2 3 N Set.univ).card := by
  classical
  rw [← Finset.card_union_of_disjoint (disjoint_oneSites_twistRunSites_two d N)]
  exact Finset.card_le_card (Finset.union_subset (oneSites_subset d N)
    (twistRunSites_subset d N 2))

theorem OneDigit.le_of_three_pow_le_two_pow {n j : ℕ} (h : 3^j ≤ 2^n) : j ≤ n :=
  (Nat.pow_le_pow_iff_right (by norm_num)).1
    (h.trans (Nat.pow_le_pow_left (by norm_num) n))

/-- **The `×2` carry step.**  A site whose 2-window is neither `00` nor `22` has a digit `1` at
the top of its window, or at the top of the window one column down, or (after doubling) at the
top of the same window one row up. -/
theorem mem_oneSites_of_not_run_two {d N n j : ℕ} (hp : (n, j) ∈ sites 2 3 N Set.univ)
    (hj : 2 ≤ j) (hnr : (n, j) ∉ twistRunSites d N 2) :
    (n, j) ∈ oneSites d N ∨ (n, j-1) ∈ oneSites d N ∨ (n+1, j) ∈ oneSites d (N+1) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp
  have hnr' : ¬ (3^2 * ((d * 2^n) % 3^j) < 3^j ∨ 3^2 * (3^j - (d * 2^n) % 3^j) ≤ 3^j) :=
    fun h => hnr (mem_twistRunSites.2 ⟨hp, h⟩)
  have hx : (d * 2^n) % 3^j < 3^j := Nat.mod_lt _ (by positivity)
  rcases pair_res_cases hj hx (fun h => hnr' (Or.inl h)) (fun h => hnr' (Or.inr h))
    with h | h | h
  · exact Or.inl (mem_oneSites.2 ⟨hp, h⟩)
  · refine Or.inr (Or.inl (mem_oneSites.2 ⟨(mem_sites (by norm_num)).mpr ⟨h1, h2, by omega,
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h4, Set.mem_univ _⟩, ?_⟩))
    show 3^(j-1) ≤ 3 * ((d * 2^n) % 3^(j-1)) ∧ 3 * ((d * 2^n) % 3^(j-1)) < 2 * 3^(j-1)
    rw [← Nat.mod_mod_of_dvd (d * 2^n) (Nat.pow_dvd_pow 3 (by omega : j - 1 ≤ j))]
    exact h
  · refine Or.inr (Or.inr (mem_oneSites.2 ⟨(mem_sites (by norm_num)).mpr ⟨by omega, by omega,
      h3, le_trans h4 (Nat.pow_le_pow_right (by norm_num) (by omega)), Set.mem_univ _⟩, ?_⟩))
    show 3^j ≤ 3 * ((d * 2^(n+1)) % 3^j) ∧ 3 * ((d * 2^(n+1)) % 3^j) < 2 * 3^j
    have e : d * 2^(n+1) = 2 * (d * 2^n) := by ring
    rw [e, two_mul_mod_eq]
    exact h

/-- A site whose `r`-window (`r ≥ 2`, `r ≤ j`) is not a run has a 2-window inside it that is not
a run. -/
theorem exists_not_run_two_of_not_run {d N r n j : ℕ} (hr : 2 ≤ r)
    (hp : (n, j) ∈ sites 2 3 N Set.univ) (hj : r ≤ j) (hnr : (n, j) ∉ twistRunSites d N r) :
    ∃ i, i + 2 ≤ r ∧ (n, j - i) ∈ sites 2 3 N Set.univ ∧ (n, j - i) ∉ twistRunSites d N 2 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hp
  have hnr' : ¬ (3^r * ((d * 2^n) % 3^j) < 3^j ∨ 3^r * (3^j - (d * 2^n) % 3^j) ≤ 3^j) :=
    fun h => hnr (mem_twistRunSites.2 ⟨hp, h⟩)
  obtain ⟨a, rfl⟩ : ∃ a, j = a + r := ⟨j - r, by omega⟩
  have hx : (d * 2^n) % 3^(a+r) < 3^(a+r) := Nat.mod_lt _ (by positivity)
  obtain ⟨k, hk, hk1, hk2⟩ :=
    exists_pair_res_of_not_run hr hx (fun h => hnr' (Or.inl h)) (fun h => hnr' (Or.inr h))
  have hidx : a + r - (r - 2 - k) = a + k + 2 := by omega
  refine ⟨r - 2 - k, by omega, ?_, ?_⟩
  · rw [hidx]
    exact (mem_sites (by norm_num)).mpr ⟨h1, h2, by omega,
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h4, Set.mem_univ _⟩
  · rw [hidx]
    intro hmem
    have hrun := (mem_twistRunSites.1 hmem).2
    change 3^2 * ((d * 2^n) % 3^(a+k+2)) < 3^(a+k+2) ∨
      3^2 * (3^(a+k+2) - (d * 2^n) % 3^(a+k+2)) ≤ 3^(a+k+2) at hrun
    rw [← Nat.mod_mod_of_dvd (d * 2^n) (Nat.pow_dvd_pow 3 (by omega : a + k + 2 ≤ a + r))]
      at hrun
    rcases hrun with h | h
    · exact hk1 h
    · exact hk2 h

/-! ### Counting -/

/-- Non-run `r`-windows are at most `r − 1` times the non-run 2-windows, plus the bottom
columns `j < r`. -/
theorem card_sdiff_run_le {d N r : ℕ} (hr : 2 ≤ r) :
    (sites 2 3 N Set.univ \ twistRunSites d N r).card ≤
      (r - 1) * (sites 2 3 N Set.univ \ twistRunSites d N 2).card + (r - 1) * N := by
  classical
  set B := sites 2 3 N Set.univ \ twistRunSites d N 2
  have hsub : sites 2 3 N Set.univ \ twistRunSites d N r ⊆
      (Finset.range (r - 1)).biUnion (fun i => B.image (fun p => (p.1, p.2 + i))) ∪
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 (r - 1)) := by
    intro p hp
    obtain ⟨hs, hnr⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨n, j⟩ := p
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    rcases Nat.lt_or_ge j r with hj | hj
    · apply Finset.mem_union_right
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    obtain ⟨i, hi, hs', hnr'⟩ := exists_not_run_two_of_not_run hr hs hj hnr
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨(n, j - i), Finset.mem_sdiff.2 ⟨hs', hnr'⟩,
        Prod.ext rfl (by show j - i + i = j; omega)⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (r - 1) * B.card + (r - 1) * N := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine Finset.card_biUnion_le.trans ?_
        calc ∑ i ∈ Finset.range (r-1), (B.image fun p => (p.1, p.2 + i)).card
            ≤ ∑ _i ∈ Finset.range (r-1), B.card :=
              Finset.sum_le_sum fun i _ => Finset.card_image_le
          _ = (r - 1) * B.card := by simp
      · rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
          Nat.add_sub_cancel, mul_comm]

/-- Non-run 2-windows are at most `2·#ones(N) + #ones(N+1)`, plus the column `j = 1`. -/
theorem card_sdiff_run_two_le (d N : ℕ) :
    (sites 2 3 N Set.univ \ twistRunSites d N 2).card ≤
      2 * (oneSites d N).card + (oneSites d (N+1)).card + N := by
  classical
  have hsub : sites 2 3 N Set.univ \ twistRunSites d N 2 ⊆
      (oneSites d N ∪ (oneSites d N).image (fun p => (p.1, p.2 + 1))) ∪
      ((oneSites d (N+1)).image (fun p => (p.1 - 1, p.2)) ∪ (Finset.Icc 1 N ×ˢ ({1} : Finset ℕ))) := by
    intro p hp
    obtain ⟨hs, hnr⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨n, j⟩ := p
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    rcases Nat.lt_or_ge j 2 with hj | hj
    · apply Finset.mem_union_right; apply Finset.mem_union_right
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton]
      omega
    rcases mem_oneSites_of_not_run_two hs hj hnr with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      exact Finset.mem_image.2 ⟨(n, j-1), h, Prod.ext rfl (by show j - 1 + 1 = j; omega)⟩
    · apply Finset.mem_union_right; apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨(n+1, j), h, Prod.ext (by show n + 1 - 1 = n; omega) rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((oneSites d N).card + (oneSites d N).card) + ((oneSites d (N+1)).card + N) := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le ?_)
          simp
    _ = _ := by ring

/-- One more row adds at most `2(N+1)` sites. -/
theorem card_oneSites_succ_le (d N : ℕ) :
    (oneSites d (N+1)).card ≤ (oneSites d N).card + 2 * (N + 1) := by
  classical
  have hsub : oneSites d (N+1) ⊆ oneSites d N ∪ (({N+1} : Finset ℕ) ×ˢ Finset.Icc 1 (2 * (N+1))) := by
    intro p hp
    obtain ⟨hs, hone⟩ := mem_oneSites.1 hp
    obtain ⟨n, j⟩ := p
    obtain ⟨h1, h2, h3, h4, -⟩ := (mem_sites (by norm_num)).mp hs
    rcases Nat.lt_or_ge n (N+1) with hn | hn
    · apply Finset.mem_union_left
      exact mem_oneSites.2 ⟨(mem_sites (by norm_num)).mpr ⟨h1, by omega, h3, h4, Set.mem_univ _⟩, hone⟩
    · apply Finset.mem_union_right
      have hjn : j ≤ n := OneDigit.le_of_three_pow_le_two_pow h4
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
      omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (oneSites d N).card + (({N+1} : Finset ℕ) ×ˢ Finset.Icc 1 (2 * (N+1))).card :=
        Finset.card_union_le _ _
    _ = _ := by simp

/-- The final inequality, abstracted. -/
theorem oneDensity_arith {η m S R O O' D2 Dr N : ℚ} (hη : 0 < η) (hm : 1 ≤ m) (hN1 : 1 ≤ N)
    (ha : R ≤ (1 - η) * S) (hb : Dr + R = S) (hc : Dr ≤ m * D2 + m * N)
    (hd : D2 ≤ 2 * O + O' + N) (he : O' ≤ O + 2 * (N + 1)) (hf : N^2 ≤ 64 * S)
    (hg : 768 * m < η * N) :
    η / (6 * m) * S ≤ O := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m * D2 ≤ m * (3 * O + 3 * N + 2) := mul_le_mul_of_nonneg_left (by linarith) hm0
  have h2 : η * S ≤ m * (3 * O + 4 * N + 2) := by nlinarith
  have h3 : 768 * m * N ≤ η * N * N := mul_le_mul_of_nonneg_right hg.le (by linarith)
  have h4 : η * N^2 ≤ η * (64 * S) := mul_le_mul_of_nonneg_left hf hη.le
  have h5 : m * (4 * N + 2) ≤ 6 * m * N := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### The equivalence -/

/-- **Open node, equivalent to `NoRunLimit`** (`noRunLimit_iff_oneDigitDensity`).  The ternary
digit `1` has positive lower density in the triangle of `2^n`: for some `η > 0`, eventually at
least `η·#sites` sites `(n, j)`, `n ≤ N`, have digit `j − 1` of `2^n` equal to `1`.

Conjectural (follows from normality of `C₃`; the digit `1` has frequency near `1/3`
numerically).  Mechanism: none known; see the module docstring. -/
def OneDigitDensity : Prop :=
  ∃ η : ℚ, 0 < η ∧ ∀ᶠ N in atTop,
    η * (sites 2 3 N Set.univ).card ≤ (oneSites 1 N).card

/-- `NoRunLimit` at the fixed run length `r = 2`. -/
def NoRunLimitTwo : Prop :=
  ∃ η : ℚ, 0 < η ∧ ∀ᶠ N in atTop,
    ((twistRunSites 1 N 2).card : ℚ) ≤ (1 - η) * (sites 2 3 N Set.univ).card

theorem noRunLimitTwo_of_oneDigitDensity (h : OneDigitDensity) : NoRunLimitTwo := by
  obtain ⟨η, hη, hN⟩ := h
  refine ⟨η, hη, hN.mono fun N hN => ?_⟩
  have hq : ((oneSites 1 N).card : ℚ) + (twistRunSites 1 N 2).card ≤
      (sites 2 3 N Set.univ).card := by exact_mod_cast card_oneSites_add_card_le 1 N
  linarith

theorem noRunLimit_of_noRunLimitTwo (h : NoRunLimitTwo) : NoRunLimit := ⟨2, h⟩

theorem oneDigitDensity_of_noRunLimit (h : NoRunLimit) : OneDigitDensity := by
  obtain ⟨r₀, η, hη, hN⟩ := h
  obtain ⟨r, hr, hN'⟩ : ∃ r, 2 ≤ r ∧ ∀ᶠ N in atTop,
      ((twistRunSites 1 N r).card : ℚ) ≤ (1 - η) * (sites 2 3 N Set.univ).card :=
    ⟨max r₀ 2, le_max_right _ _, noRunLimit_mono (le_max_left r₀ 2) hN⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℚ, m = ((r - 1 : ℕ) : ℚ) := ⟨_, rfl⟩
  have hm : (1 : ℚ) ≤ m := by
    rw [hmdef]; exact_mod_cast (show 1 ≤ r - 1 by omega)
  refine ⟨η / (6 * m), by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (768 * m / η)
  filter_upwards [hN', eventually_ge_atTop (max N₀ 4)] with N hrun hNbig
  have h4 : 4 ≤ N := le_of_max_le_right hNbig
  have hN0 : (N₀ : ℚ) ≤ N := by exact_mod_cast le_of_max_le_left hNbig
  have hg : 768 * m < η * N := by
    have : 768 * m / η < N := lt_of_lt_of_le hN₀ hN0
    rw [div_lt_iff₀ hη] at this
    linarith [mul_comm (N : ℚ) η]
  have hN1 : (1 : ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hf : (N : ℚ)^2 ≤ 64 * (sites 2 3 N Set.univ).card := by
    exact_mod_cast ternary_sq_le_mass h4
  have hb : ((sites 2 3 N Set.univ \ twistRunSites 1 N r).card : ℚ) +
      (twistRunSites 1 N r).card = (sites 2 3 N Set.univ).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (twistRunSites_subset 1 N r)
  have hc : ((sites 2 3 N Set.univ \ twistRunSites 1 N r).card : ℚ) ≤
      m * (sites 2 3 N Set.univ \ twistRunSites 1 N 2).card + m * N := by
    rw [hmdef]; exact_mod_cast card_sdiff_run_le (d := 1) (N := N) hr
  have hd : ((sites 2 3 N Set.univ \ twistRunSites 1 N 2).card : ℚ) ≤
      2 * (oneSites 1 N).card + (oneSites 1 (N+1)).card + N := by
    exact_mod_cast card_sdiff_run_two_le 1 N
  have he : ((oneSites 1 (N+1)).card : ℚ) ≤ (oneSites 1 N).card + 2 * (N + 1) := by
    exact_mod_cast card_oneSites_succ_le 1 N
  exact oneDensity_arith hη hm hN1 hrun hb hc hd he hf hg

/-- **The weakest rung is the density of the digit `1`.**  `NoRunLimit` (some `r`, `η > 0`
with a share `≥ η` of non-run `r`-windows in the triangle of `2^n`) holds iff the ternary digit
`1` has positive lower density in the triangle.  The `×2` carry turns every `0↔2` alternation of
row `n` into a digit `1` of row `n+1`. -/
@[blueprint (title := "The weakest rung NoRunLimit is equivalent to positive density of the ternary digit 1 in the powers of 2")]
theorem noRunLimit_iff_oneDigitDensity : NoRunLimit ↔ OneDigitDensity :=
  ⟨oneDigitDensity_of_noRunLimit, fun h =>
    noRunLimit_of_noRunLimitTwo (noRunLimitTwo_of_oneDigitDensity h)⟩

/-- The run length in `NoRunLimit` may be fixed to `2`. -/
theorem noRunLimit_iff_two : NoRunLimit ↔ NoRunLimitTwo :=
  ⟨fun h => noRunLimitTwo_of_oneDigitDensity (oneDigitDensity_of_noRunLimit h),
    noRunLimit_of_noRunLimitTwo⟩

end NormalNumbers.ConjecturePoolDigits
