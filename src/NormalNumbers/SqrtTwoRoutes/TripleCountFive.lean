/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal
import NormalNumbers.SqrtTwoRoutes.PowThreeCells

/-!
# The generic triple threshold for `{x, 3x, 5x}` is exactly five

Read `WindowedBlockApprox.lean`, `WindowedBlockReal.lean`, `PowThreeCells.lean`.

A binary triple *recurs* in `y` if it occurs at arbitrarily late positions of the binary digits
of `frac y`.  For an irrational `x`, one of `x, 3x, 5x` has at least five recurrent triples, and
five is the best possible bound.

**Lower bound.**  If every one of `x, 3x, 5x` eventually stops showing some two-bit word, then no
window starting past those last occurrences is covered, so `twoPieceExtraction_seven` gives, for
every window length `L`, two periodic pieces of `x` (periods at most `3`) leaving at most `7`
positions uncovered.  Either the end of the first piece is unbounded in `L`, or it is bounded and
then the second piece starts at a bounded place and ends at `N + L - 7`.  Either way
`periodicOn_approx_twentyone` approximates `21x` by dyadics with bounded denominators to
arbitrary precision, so `2^K · 21x` is an integer (`no_dyadic_approx`), contradicting
irrationality (`four_pairs`).  On the winning multiple `y` all four pairs recur, which forces
`001, 110` (a late `00`, then the next `1`) and `100, 011` (the last `1` before a late `00`).  If
those four were the only recurrent triples, the digits would eventually satisfy
`d(n + 2) = 1 - d(n)`, hence have period `4`, and `y` would be rational (`five_of_pairs`).

**Sharpness.**  `xSharp = blockReal 5 (sel IsPow2 0 4)` is built from the 5-bit blocks `00000`
and `00100`, with `00100` exactly at the powers of two; it is irrational by `sel_irrational_p`.
Since `5 · 4 + 2 ≤ 32`, multiplication is blockwise (`mul_blockReal`), so `3 xSharp` and
`5 xSharp` are block reals over `{00000, 01100}` and `{00000, 10100}`.  Every triple lies in two
consecutive blocks, and a finite check gives triple values in `{0, 1, 2, 4}`, `{0, 1, 3, 4, 6}`
and `{0, 1, 2, 4, 5}`.

Scope.  Proved, with `twoPieceExtraction_seven` as the only finite-graph input:
* `five_recurrent`: for every irrational `x`, some `m ∈ {1, 3, 5}` has at least five of the
  eight binary triples recurring in `m x`.
* `five_sharp`: there is an irrational `x` such that each of `x, 3x, 5x` shows, at any position
  at all, at most five of the eight triples.
* Intermediate results: `four_pairs` (for every irrational `x`, some `m x` has all four two-bit
  words recurring) and `five_of_pairs` (an irrational `y` with all four pairs recurring has at
  least five recurrent triples).

Weight.  For arbitrary irrationals, one of `x, 3x, 5x` always has at least five recurrent triples
and six is not forced, so `5` is the exact generic threshold for this multiplier set.  Nothing is
claimed about `√2` beyond being an instance of `five_recurrent`; no frequency or window-length
statement is made for triples.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleCountFive

open NormalNumbers TriplePin WindowedBlock PeriodicSound DiophantineControl PowThreeCells

/-! ## Definitions -/

/-- The eight binary triples. -/
def triples : Finset (List ℕ) :=
  {[0,0,0], [0,0,1], [0,1,0], [0,1,1], [1,0,0], [1,0,1], [1,1,0], [1,1,1]}

/-- The word `w` occurs in `y` at arbitrarily late positions. -/
def Recurs (y : ℝ) (w : List ℕ) : Prop := ∀ N, ∃ n ≥ N, OccursAt 2 y w n

open Classical in
/-- Triples recurring (arbitrarily late) in `y`. -/
noncomputable def recTriples (y : ℝ) : Finset (List ℕ) :=
  triples.filter (fun w => ∀ N, ∃ n ≥ N, OccursAt 2 y w n)

theorem occursAt_triple_iff (y : ℝ) (a b c n : ℕ) :
    OccursAt 2 y [a, b, c] n ↔ dg y n = a ∧ dg y (n + 1) = b ∧ dg y (n + 2) = c := by
  unfold OccursAt dg
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp)⟩
  · rintro ⟨ha, hb, hc⟩ j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc

/-! ## Dyadic approximation with bounded denominators -/

/-- An irrational number has no dyadic approximations `P / 2^s` with `s ≤ K` of arbitrarily
good quality `C / 2^t`. -/
theorem no_dyadic_approx {z : ℝ} (hz : Irrational z) (K : ℕ) (C : ℝ) :
    ¬ ∀ M : ℕ, ∃ s ≤ K, ∃ t ≥ M, ∃ P : ℤ, |z - P / 2 ^ s| < C / 2 ^ t := by
  intro H
  set w : ℝ := 2 ^ K * z with hwdef
  have hw : Irrational w := by
    have := hz.natCast_mul (m := 2 ^ K) (by positivity)
    simpa [hwdef] using this
  have hδ : 0 < |w - round w| := abs_pos.mpr (sub_ne_zero.mpr (hw.ne_int _))
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (|C| * 2 ^ K / |w - round w|)
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨s, hs, t, ht, P, hP⟩ := H M
  have hK : (2 : ℝ) ^ K = 2 ^ s * 2 ^ (K - s) := by rw [← pow_add]; congr 1; omega
  have hround := round_le w (P * 2 ^ (K - s))
  have e : w - ((P * 2 ^ (K - s) : ℤ) : ℝ) = 2 ^ K * (z - P / 2 ^ s) := by
    rw [hwdef, hK]; push_cast; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K)] at hround
  have h1 : (2 : ℝ) ^ K * |z - P / 2 ^ s| < 2 ^ K * (C / 2 ^ t) :=
    mul_lt_mul_of_pos_left hP (by positivity)
  have h2 : C / 2 ^ t ≤ |C| / 2 ^ M := by
    calc C / 2 ^ t ≤ |C| / 2 ^ t := by gcongr; exact le_abs_self C
      _ ≤ |C| / 2 ^ M := by gcongr; norm_num
  have h3 : (2 : ℝ) ^ K * (|C| / 2 ^ M) < |w - round w| := by
    rw [div_lt_iff₀ hδ] at hM
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 ^ K by positivity)
  linarith

/-! ## Step 1: four recurrent pairs for some multiple -/

/-- **For every irrational `x`, one of `x, 3x, 5x` has all four two-bit words recurring.** -/
theorem four_pairs (x : ℝ) (hx : Irrational x) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), ∀ d < 2, ∀ e < 2, Recurs ((m : ℝ) * x) [d, e] := by
  by_contra hno
  have stop : ∀ m ∈ ({1, 3, 5} : Finset ℕ), ∃ d < 2, ∃ e < 2, ∃ N, ∀ n ≥ N,
      ¬ OccursAt 2 ((m : ℝ) * x) [d, e] n := by
    intro m hm
    by_contra h
    apply hno
    refine ⟨m, hm, fun d hd e he N => ?_⟩
    by_contra h'
    exact h ⟨d, hd, e, he, N, fun n hn hocc => h' ⟨n, hn, hocc⟩⟩
  obtain ⟨d1, hd1, e1, he1, N1, h1⟩ := stop 1 (by simp)
  obtain ⟨d3, hd3, e3, he3, N3, h3⟩ := stop 3 (by simp)
  obtain ⟨d5, hd5, e5, he5, N5, h5⟩ := stop 5 (by simp)
  have hnc : ∀ L, ¬ CoversTwoBits x (N1 + N3 + N5) L := by
    rintro L ⟨m, hm, hcov⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · obtain ⟨i, hi, -, hocc⟩ := hcov d1 hd1 e1 he1
      exact h1 i (by omega) hocc
    · obtain ⟨i, hi, -, hocc⟩ := hcov d3 hd3 e3 he3
      exact h3 i (by omega) hocc
    · obtain ⟨i, hi, -, hocc⟩ := hcov d5 hd5 e5 he5
      exact h5 i (by omega) hocc
  set N := N1 + N3 + N5
  have hpieces : ∀ L, ∃ a b u v p q : ℕ, N ≤ a ∧ a ≤ b ∧ b ≤ u ∧ u ≤ v ∧ v ≤ N + L ∧
      (a - N) + (u - b) + (N + L - v) ≤ 7 ∧ 1 ≤ p ∧ p ≤ 3 ∧ 1 ≤ q ∧ q ≤ 3 ∧
      PeriodicOn x p a b ∧ PeriodicOn x q u v :=
    fun L => twoPieceExtraction_seven x N L (hnc L)
  choose a b u v p q hNa hab hbu huv hv hg hp1 hp3 hq1 hq3 hper hper' using hpieces
  have h21 : Irrational (21 * x) := by simpa using hx.natCast_mul (m := 21) (by norm_num)
  by_cases hbd : ∃ B, ∀ L, b L ≤ B
  · obtain ⟨B, hB⟩ := hbd
    apply no_dyadic_approx h21 (B + 7) 42
    intro M
    have g := hg (M + B + 20)
    have gB := hB (M + B + 20)
    have gq := hq3 (M + B + 20)
    obtain ⟨P, hP⟩ := periodicOn_approx_twentyone (hq1 _) gq (by omega) (hper' (M + B + 20))
    exact ⟨u (M + B + 20), by omega, v (M + B + 20), by omega, P, hP⟩
  · push Not at hbd
    apply no_dyadic_approx h21 (N + 7) 42
    intro M
    obtain ⟨L, hL⟩ := hbd (M + N + 10)
    have g := hg L
    have gN := hNa L
    have gp := hp3 L
    obtain ⟨P, hP⟩ := periodicOn_approx_twentyone (hp1 L) gp (by omega) (hper L)
    exact ⟨a L, by omega, b L, by omega, P, hP⟩

/-! ## Step 2: four recurrent pairs force five recurrent triples -/

/-- A `cc` followed later by `c'` contains `c c c'` in between. -/
theorem fwd_find {y : ℝ} {c c' : ℕ} (hc : c ≤ 1) (hc' : c' ≤ 1) (hne : c ≠ c') :
    ∀ d n, dg y n = c → dg y (n + 1) = c → dg y (n + 2 + d) = c' →
      ∃ k, n ≤ k ∧ dg y k = c ∧ dg y (k + 1) = c ∧ dg y (k + 2) = c' := by
  intro d
  induction d with
  | zero => intro n h0 h1 h2; exact ⟨n, le_rfl, h0, h1, by simpa using h2⟩
  | succ d ih =>
    intro n h0 h1 h2
    by_cases h : dg y (n + 2) = c'
    · exact ⟨n, le_rfl, h0, h1, h⟩
    · have h2' : dg y (n + 2) = c := by have := dg_le y (n + 2); omega
      obtain ⟨k, hk, hk'⟩ := ih (n + 1) h1 h2'
        (by rw [show n + 1 + 2 + d = n + 2 + (d + 1) by omega]; exact h2)
      exact ⟨k, by omega, hk'⟩

/-- A `c'` followed later by `cc` contains `c' c c` in between. -/
theorem bwd_find {y : ℝ} {c c' : ℕ} (hc : c ≤ 1) (hc' : c' ≤ 1) (hne : c ≠ c') :
    ∀ d m, dg y m = c' → dg y (m + 1 + d) = c → dg y (m + 2 + d) = c →
      ∃ k, m ≤ k ∧ dg y k = c' ∧ dg y (k + 1) = c ∧ dg y (k + 2) = c := by
  intro d
  induction d with
  | zero => intro m h0 h1 h2; exact ⟨m, le_rfl, h0, by simpa using h1, by simpa using h2⟩
  | succ d ih =>
    intro m h0 h1 h2
    by_cases h : dg y (m + 1 + d) = c'
    · refine ⟨m + 1 + d, by omega, h, ?_, ?_⟩
      · rw [show m + 1 + d + 1 = m + 1 + (d + 1) by omega]; exact h1
      · rw [show m + 1 + d + 2 = m + 2 + (d + 1) by omega]; exact h2
    · have h' : dg y (m + 1 + d) = c := by have := dg_le y (m + 1 + d); omega
      exact ih m h0 h' (by rw [show m + 2 + d = m + 1 + (d + 1) by omega]; exact h1)

theorem rec_fwd {y : ℝ} {c c' : ℕ} (hc : c ≤ 1) (hc' : c' ≤ 1) (hne : c ≠ c')
    (hcc : Recurs y [c, c]) (hc'c' : Recurs y [c', c']) : Recurs y [c, c, c'] := by
  intro N
  obtain ⟨n, hn, hocc⟩ := hcc N
  rw [TriplePin.occursAt_pair_iff] at hocc
  obtain ⟨m, hm, hocc'⟩ := hc'c' (n + 2)
  rw [TriplePin.occursAt_pair_iff] at hocc'
  obtain ⟨k, hk, h⟩ := fwd_find (y := y) hc hc' hne (m - (n + 2)) n hocc.1 hocc.2
    (by rw [show n + 2 + (m - (n + 2)) = m by omega]; exact hocc'.1)
  exact ⟨k, by omega, (occursAt_triple_iff y c c c' k).mpr h⟩

theorem rec_bwd {y : ℝ} {c c' : ℕ} (hc : c ≤ 1) (hc' : c' ≤ 1) (hne : c ≠ c')
    (hcc : Recurs y [c, c]) (hc'c' : Recurs y [c', c']) : Recurs y [c', c, c] := by
  intro N
  obtain ⟨m, hm, hocc'⟩ := hc'c' N
  rw [TriplePin.occursAt_pair_iff] at hocc'
  obtain ⟨n, hn, hocc⟩ := hcc (m + 1)
  rw [TriplePin.occursAt_pair_iff] at hocc
  obtain ⟨k, hk, h⟩ := bwd_find (y := y) hc hc' hne (n - (m + 1)) m hocc'.1
    (by rw [show m + 1 + (n - (m + 1)) = n by omega]; exact hocc.1)
    (by rw [show m + 2 + (n - (m + 1)) = n + 1 by omega]; exact hocc.2)
  exact ⟨k, by omega, (occursAt_triple_iff y c' c c k).mpr h⟩

open Classical in
theorem mem_recTriples {y : ℝ} {w : List ℕ} :
    w ∈ recTriples y ↔ w ∈ triples ∧ Recurs y w := by
  unfold recTriples Recurs
  exact Finset.mem_filter

/-- **An irrational `y` whose four two-bit words all recur has at least five recurrent
triples.** -/
theorem five_of_pairs {y : ℝ} (hy : Irrational y) (h : ∀ d < 2, ∀ e < 2, Recurs y [d, e]) :
    5 ≤ (recTriples y).card := by
  have h00 := h 0 (by norm_num) 0 (by norm_num)
  have h11 := h 1 (by norm_num) 1 (by norm_num)
  have r001 : Recurs y [0, 0, 1] := rec_fwd (by norm_num) (by norm_num) (by norm_num) h00 h11
  have r110 : Recurs y [1, 1, 0] := rec_fwd (by norm_num) (by norm_num) (by norm_num) h11 h00
  have r100 : Recurs y [1, 0, 0] := rec_bwd (by norm_num) (by norm_num) (by norm_num) h00 h11
  have r011 : Recurs y [0, 1, 1] := rec_bwd (by norm_num) (by norm_num) (by norm_num) h11 h00
  by_contra hlt
  set T4 : Finset (List ℕ) := {[0,0,1], [1,1,0], [1,0,0], [0,1,1]} with hT4def
  have hsub : T4 ⊆ recTriples y := by
    intro w hw
    simp only [hT4def, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_recTriples]
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨by simp [triples], r001⟩
    · exact ⟨by simp [triples], r110⟩
    · exact ⟨by simp [triples], r100⟩
    · exact ⟨by simp [triples], r011⟩
  have hT4 : T4.card = 4 := by rw [hT4def]; rfl
  have heq : T4 = recTriples y := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hnot : ∀ w ∈ triples, w ∉ T4 → ∃ N, ∀ n ≥ N, ¬ OccursAt 2 y w n := by
    intro w hw hwT
    rw [heq, mem_recTriples] at hwT
    by_contra hc
    exact hwT ⟨hw, fun N => by
      by_contra h'
      exact hc ⟨N, fun n hn hocc => h' ⟨n, hn, hocc⟩⟩⟩
  obtain ⟨N1, g1⟩ := hnot [0,0,0] (by simp [triples]) (by simp [hT4def])
  obtain ⟨N2, g2⟩ := hnot [0,1,0] (by simp [triples]) (by simp [hT4def])
  obtain ⟨N3, g3⟩ := hnot [1,0,1] (by simp [triples]) (by simp [hT4def])
  obtain ⟨N4, g4⟩ := hnot [1,1,1] (by simp [triples]) (by simp [hT4def])
  have alt : ∀ n ≥ N1 + N2 + N3 + N4, dg y (n + 2) + dg y n = 1 := by
    intro n hn
    have a1 := g1 n (by omega)
    have a2 := g2 n (by omega)
    have a3 := g3 n (by omega)
    have a4 := g4 n (by omega)
    rw [occursAt_triple_iff] at a1 a2 a3 a4
    have := dg_le y n
    have := dg_le y (n + 1)
    have := dg_le y (n + 2)
    omega
  set N := N1 + N2 + N3 + N4
  have hper : ∀ b, PeriodicOn y 4 N b := by
    intro b i hi _
    show dg y (i + 4) = dg y i
    have e1 := alt i hi
    have e2 := alt (i + 2) (by omega)
    rw [show i + 2 + 2 = i + 4 by omega] at e2
    omega
  have h15 : Irrational (((2 : ℝ) ^ 4 - 1) * y) := by
    have := hy.natCast_mul (m := 15) (by norm_num)
    norm_num at this ⊢
    exact this
  apply no_dyadic_approx h15 N 1
  intro M
  obtain ⟨P, hP⟩ := periodicOn_approx (show N + 4 ≤ M + N + 4 by omega) (hper (M + N + 4))
  exact ⟨N, le_rfl, M + N + 4 - 4, by omega, P, hP⟩

/-- **For every irrational `x`, one of `x, 3x, 5x` has at least five of the eight binary
triples recurring.** -/
theorem five_recurrent (x : ℝ) (hx : Irrational x) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 5 ≤ (recTriples ((m : ℝ) * x)).card := by
  obtain ⟨m, hm, h⟩ := four_pairs x hx
  have hm0 : m ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  exact ⟨m, hm, five_of_pairs (hx.natCast_mul hm0) h⟩

/-! ## Sharpness: a block real whose three multiples show at most five triples -/

/-- Blocks `00000` and `00100`, the latter exactly at the powers of two. -/
noncomputable def xSharp : ℝ := blockReal 5 (sel IsPow2 0 4)

theorem xSharp_irrational : Irrational xSharp :=
  sel_irrational_p (p := 5) (by norm_num) pow2_aperiodic (by norm_num) (by norm_num) (by norm_num)

theorem scaled_block (m : ℕ) (hm : m ≤ 5) :
    (m : ℝ) * xSharp = blockReal 5 (fun j => m * sel IsPow2 0 4 j) := by
  have hC : ∀ j, m * sel IsPow2 0 4 j + 2 ≤ 2 ^ 5 := fun j => by
    have h32 : (2 : ℕ) ^ 5 = 32 := rfl
    rcases sel_cases IsPow2 0 4 j with h | h <;> rw [h, h32] <;> omega
  have := mul_blockReal (B := sel IsPow2 0 4) (by norm_num : 1 ≤ 5) hC m 0 (fun j => by simp)
  simpa [xSharp] using this

/-- Digit `5k + s`, `s < 10`, of a 5-bit block real is bit `9 - s` of the 10-bit pair. -/
theorem dg_block10 {C : ℕ → ℕ} (hC : ∀ j, C j + 2 ≤ 2 ^ 5) (k s : ℕ) (hs : s < 10) :
    dg (blockReal 5 C) (5 * k + s) = (32 * C k + C (k + 1)) / 2 ^ (9 - s) % 2 := by
  have hk : C k + 2 ≤ 32 := hC k
  have hk1 : C (k + 1) + 2 ≤ 32 := hC (k + 1)
  rcases Nat.lt_or_ge s 5 with h | h
  · rw [dg_blockReal (by norm_num) hC k s h]
    interval_cases s <;> norm_num <;> omega
  · rw [show 5 * k + s = 5 * (k + 1) + (s - 5) by omega,
      dg_blockReal (by norm_num) hC (k + 1) (s - 5) (by omega)]
    interval_cases s <;> norm_num <;> omega

/-- The value of the triple at `5k + r`, `r < 5`, of a 5-bit block real. -/
theorem tv_block {C : ℕ → ℕ} (hC : ∀ j, C j + 2 ≤ 2 ^ 5) (k r : ℕ) (hr : r < 5) :
    4 * dg (blockReal 5 C) (5 * k + r) + 2 * dg (blockReal 5 C) (5 * k + r + 1) +
      dg (blockReal 5 C) (5 * k + r + 2) = (32 * C k + C (k + 1)) / 2 ^ (7 - r) % 8 := by
  rw [show 5 * k + r + 1 = 5 * k + (r + 1) by omega, show 5 * k + r + 2 = 5 * k + (r + 2) by omega,
    dg_block10 hC k r (by omega), dg_block10 hC k (r + 1) (by omega),
    dg_block10 hC k (r + 2) (by omega)]
  interval_cases r <;> norm_num <;> omega

/-- The allowed triple values of `m · xSharp`. -/
def sharpVals : ℕ → Finset ℕ
  | 1 => {0, 1, 2, 4}
  | 3 => {0, 1, 3, 4, 6}
  | _ => {0, 1, 2, 4, 5}

theorem sharp_check : ∀ m ∈ ({1, 3, 5} : Finset ℕ), ∀ r < 5, ∀ U ∈ ({0, 4} : Finset ℕ),
    ∀ V ∈ ({0, 4} : Finset ℕ), (32 * (m * U) + m * V) / 2 ^ (7 - r) % 8 ∈ sharpVals m := by
  decide

theorem tv_sharp {m : ℕ} (hm : m ∈ ({1, 3, 5} : Finset ℕ)) (n : ℕ) :
    4 * dg ((m : ℝ) * xSharp) n + 2 * dg ((m : ℝ) * xSharp) (n + 1) +
      dg ((m : ℝ) * xSharp) (n + 2) ∈ sharpVals m := by
  have hm5 : m ≤ 5 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  have hC : ∀ j, m * sel IsPow2 0 4 j + 2 ≤ 2 ^ 5 := fun j => by
    have h32 : (2 : ℕ) ^ 5 = 32 := rfl
    rcases sel_cases IsPow2 0 4 j with h | h <;> rw [h, h32] <;> omega
  have hmem : ∀ j, sel IsPow2 0 4 j ∈ ({0, 4} : Finset ℕ) := fun j => by
    rcases sel_cases IsPow2 0 4 j with h | h <;> rw [h] <;> simp
  rw [scaled_block m hm5, show n = 5 * (n / 5) + n % 5 from (Nat.div_add_mod n 5).symm,
    tv_block hC (n / 5) (n % 5) (Nat.mod_lt _ (by norm_num))]
  exact sharp_check m hm (n % 5) (Nat.mod_lt _ (by norm_num)) _ (hmem _) _ (hmem _)

/-- The value of a binary triple. -/
def val (w : List ℕ) : ℕ := 4 * w.getD 0 0 + 2 * w.getD 1 0 + w.getD 2 0

theorem tv_of_occurs {y : ℝ} {w : List ℕ} (hw : w ∈ triples) {n : ℕ} (h : OccursAt 2 y w n) :
    4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) = val w := by
  simp only [triples, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [occursAt_triple_iff] at h
      simp only [val, List.getD_cons_zero, List.getD_cons_succ]
      omega

theorem sharp_card : ∀ m ∈ ({1, 3, 5} : Finset ℕ),
    (triples.filter (fun w => val w ∈ sharpVals m)).card ≤ 5 := by
  decide

open Classical in
/-- **Five is sharp**: an irrational `x` such that each of `x, 3x, 5x` shows (anywhere) at most
five of the eight binary triples. -/
theorem five_sharp : ∃ x : ℝ, Irrational x ∧ ∀ m ∈ ({1, 3, 5} : Finset ℕ),
    (triples.filter (fun w => ∃ n, OccursAt 2 ((m : ℝ) * x) w n)).card ≤ 5 := by
  refine ⟨xSharp, xSharp_irrational, fun m hm => le_trans (Finset.card_le_card ?_)
    (sharp_card m hm)⟩
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  obtain ⟨hwt, n, hocc⟩ := hw
  refine ⟨hwt, ?_⟩
  rw [← tv_of_occurs hwt hocc]
  exact tv_sharp hm n

end NormalNumbers.SqrtTwoRoutes.TripleCountFive
