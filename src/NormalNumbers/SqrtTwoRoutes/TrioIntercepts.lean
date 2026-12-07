/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount

/-!
# Sharp finite intercepts for 3-, 4-, 5-bit words in the same trio `√2, 3√2, 5√2` 📏

The fixed-width question.  `Covers k C N`: one
`m ∈ {1, 3, 5}` shows every binary word of length `k` at a start in the strict window
`[N, 4N + C)` of `m √2`.  A scan of `N ≤ 65536` found the sharp intercepts
`C = 19, 41, 75` for `k = 3, 4, 5`; `experiments/trio_intercepts_check.py` reproduces them
independently (same worst `N`, same last-starts).  This file certifies them in the kernel.

* **`three_cover`**: `Covers 3 19 N` for every `N ≤ 65536`; **`three_sharp`**: `¬ Covers 3 18 5`.
* **`four_cover`**: `Covers 4 41 N` for every `N ≤ 65536`; **`four_sharp`**: `¬ Covers 4 40 0`.
* **`five_cover`**: `Covers 5 75 N` for every `N ≤ 65536`; **`five_sharp`**: `¬ Covers 5 74 0`.
* **`five_sixty_five_fails`**: the original intercept `65` fails at `k = 5` for
  `N = 0, 1, 2, 5, 12, 13`, each with its exact required intercept (`75, 71, 67, 66, 71, 67`:
  `¬ Covers 5 (C - 1) N`).  On the scanned range these are the only failures (numerics only).
* Finite control: **`single355_cover`**: `355 √2` ALONE shows all
  32 five-bit words in `[N, 4N + 54)` for every `N ≤ 65536`; **`single355_sharp`**: not with `53`
  at `N = 0`.  (The quartet `1, 3, 5, 137` at intercept `65` is not certified here.)
* `cover_teeth`: the checker is exact (`[0, 127]` passes and `[0, 126]` fails for `√2`, `k = 5`).
* OPEN, recorded as named Props: `TrioThreeAllN`, `TrioFourAllN`, `TrioFiveAllN`.

Method.  A block `(m, lo, hi)` in which every `k`-word of `m √2` starts in `[lo, hi]` certifies
`Covers k C N` for every `N ≤ lo` with `hi < 4N + C` (`covers_of_block`); a greedy interval cover
needs `8, 8, 9` blocks.  Digits come from exact integer square roots: `root m J` is a fuel-bounded
Newton iteration, and `rootOK` checks `r² ≤ 2 m² 4^J < (r + 1)²`, so `⌊2^J m √2⌋ = r`
(`floor_root`) whatever the iteration did.  Digit `p < J` is bit `J - 1 - p` of `r`
(`dg_root`); a block keeps only the low `J - lo` bits.  No digit strings are imported.

**Weight.**  Finite evidence on `N ≤ 65536` only.  Whether `Covers 3 19 N`, `Covers 4 41 N`,
`Covers 5 75 N` hold for ALL `N` is **OPEN** (no proof is claimed; the generic arguments cannot
reach it, since `SmallTripleFloors.six_floor` already blocks six triples for some irrational and
this trio).  The sharp values are properties of these three specific expansions.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioIntercepts

open NormalNumbers TriplePin

/-! ## Exact digits from integer square roots -/

/-- `X = 2 m² 4^J`, so `√X = 2^J m √2`. -/
def X (m J : ℕ) : ℕ := 2 * m ^ 2 * 4 ^ J

/-- Fuel-bounded Newton iteration from above. -/
def isqAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => bif (g + n / g) / 2 < g then isqAux f n ((g + n / g) / 2) else g

/-- Candidate `⌊2^J m √2⌋` (start `2 m 2^J ≥ √X`). -/
def root (m J : ℕ) : ℕ := isqAux 80 (X m J) (2 * m * 2 ^ J)

/-- The root check: `r² ≤ X < (r + 1)²`. -/
def rootOK (m J : ℕ) : Bool :=
  decide (root m J * root m J ≤ X m J) && decide (X m J < (root m J + 1) * (root m J + 1))

theorem floor_root {m J : ℕ} (h : rootOK m J = true) :
    ⌊(2 : ℝ) ^ J * ((m : ℝ) * Real.sqrt 2)⌋₊ = root m J := by
  unfold rootOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ J * ((m : ℝ) * Real.sqrt 2) := by positivity
  have h4 : (4 : ℝ) ^ J = ((2 : ℝ) ^ J) ^ 2 := by
    rw [← pow_mul, mul_comm J 2, pow_mul]; norm_num
  have ht : ((2 : ℝ) ^ J * ((m : ℝ) * Real.sqrt 2)) ^ 2 = ((X m J : ℕ) : ℝ) := by
    unfold X; push_cast
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), h4]; ring
  rw [← Real.sqrt_sq hnn, ht, Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact (Nat.eq_sqrt.2 ⟨h.1, h.2⟩).symm

/-- Digit `p < J` of `w ≥ 0` is bit `J - 1 - p` of `⌊2^J w⌋`. -/
theorem dg_of_floor {w : ℝ} (hw : 0 ≤ w) {J p : ℕ} (hp : p < J) :
    dg w p = ⌊(2 : ℝ) ^ J * w⌋₊ / 2 ^ (J - p - 1) % 2 := by
  set R := ⌊(2 : ℝ) ^ J * w⌋₊
  have hfl : ∀ a, a ≤ J → ⌊(2 : ℝ) ^ a * w⌋₊ = R / 2 ^ (J - a) := by
    intro a ha
    have e : (2 : ℝ) ^ a * w = (2 : ℝ) ^ J * w / ((2 ^ (J - a) : ℕ) : ℝ) := by
      push_cast
      rw [eq_div_iff (by positivity), mul_assoc, mul_comm w, ← mul_assoc, ← pow_add,
        show a + (J - a) = J by omega]
    rw [e, Nat.floor_div_natCast]
  have hA := hfl (p + 1) (by omega)
  have hB := hfl p hp.le
  set A := R / 2 ^ (J - (p + 1))
  have hBA : R / 2 ^ (J - p) = A / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, show J - (p + 1) + 1 = J - p by omega]
  have hd := PairSqrtCount.dg_eq_floor w p
  have hn0 : (0 : ℝ) ≤ (2 : ℝ) ^ p * w := by positivity
  have hfr : Int.fract ((2 : ℝ) ^ p * w) = (2 : ℝ) ^ p * w - ((⌊(2 : ℝ) ^ p * w⌋₊ : ℕ) : ℝ) := by
    rw [Int.fract, ← Int.natCast_floor_eq_floor hn0]; push_cast; ring
  have h2 : 2 * Int.fract ((2 : ℝ) ^ p * w) =
      (2 : ℝ) ^ (p + 1) * w - ((2 * ⌊(2 : ℝ) ^ p * w⌋₊ : ℕ) : ℤ) := by
    rw [hfr]; push_cast; ring
  rw [h2, Int.floor_sub_intCast, ← Int.natCast_floor_eq_floor (by positivity), hA, hB, hBA] at hd
  have hd' : (dg w p : ℤ) = ((A % 2 : ℕ) : ℤ) := by
    rw [hd]; push_cast; omega
  rw [show J - p - 1 = J - (p + 1) by omega]
  exact_mod_cast hd'

lemma bit_mod {r L t : ℕ} (ht : t < L) : r % 2 ^ L / 2 ^ t % 2 = r / 2 ^ t % 2 := by
  have h := Nat.testBit_mod_two_pow r L t
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at h
  simp only [ht, decide_true, Bool.true_and] at h
  have a := Nat.mod_lt (r % 2 ^ L / 2 ^ t) (show 0 < 2 by norm_num)
  have b := Nat.mod_lt (r / 2 ^ t) (show 0 < 2 by norm_num)
  by_cases hc : r / 2 ^ t % 2 = 1
  · simp [hc] at h; omega
  · simp [hc] at h; omega

/-- Local bit `q` of a block of length `Lb`. -/
def bitL (b Lb q : ℕ) : ℕ := b / 2 ^ (Lb - 1 - q) % 2

/-- The block of `m √2` at positions `[lo, J)`. -/
def blk (m lo J : ℕ) : ℕ := root m J % 2 ^ (J - lo)

/-- **Digit reader**: `dg (m √2) p` is local bit `p - lo` of the block, `lo ≤ p < J`. -/
theorem dg_root {m lo J p : ℕ} (h : rootOK m J = true) (hlo : lo ≤ p) (hp : p < J) :
    dg ((m : ℝ) * Real.sqrt 2) p = bitL (blk m lo J) (J - lo) (p - lo) := by
  rw [dg_of_floor (by positivity) hp, floor_root h, bitL, blk,
    show J - lo - 1 - (p - lo) = J - p - 1 by omega, bit_mod (by omega)]

/-! ## Word lists and block certificates -/

/-- All binary words of length `k`. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun w => [0 :: w, 1 :: w]

theorem mem_words : ∀ (W : List ℕ), (∀ d ∈ W, d < 2) → W ∈ words W.length
  | [], _ => by simp [words]
  | d :: W, h => by
    have hW := mem_words W fun e he => h e (List.mem_cons_of_mem _ he)
    have hd := h d (List.mem_cons_self ..)
    simp only [List.length_cons, words, List.mem_flatMap]
    refine ⟨W, hW, ?_⟩
    interval_cases d <;> simp

/-- `W` matches the block at local start `q`. -/
def matchL (b Lb : ℕ) (W : List ℕ) (q : ℕ) : Bool :=
  (List.range W.length).all fun j => bitL b Lb (q + j) == W.getD j 0

/-- Every `k`-word starts in `[lo, hi]` of `m √2` (precision `J = hi + k`). -/
def coverOK (m k lo hi : ℕ) : Bool :=
  rootOK m (hi + k) && decide (lo ≤ hi) && (words k).all fun W =>
    (List.range (hi + 1 - lo)).any fun q => matchL (blk m lo (hi + k)) (hi + k - lo) W q

/-- `W` (a binary `k`-word) has no start in `[lo, e)` of `m √2` (precision `J = e + k`). -/
def absentOK (m k lo e : ℕ) (W : List ℕ) : Bool :=
  rootOK m (e + k) && decide (lo ≤ e) && (W.length == k) && W.all (· < 2) &&
    (List.range (e - lo)).all fun q => !matchL (blk m lo (e + k)) (e + k - lo) W q

theorem occurs_iff_match {m lo J q : ℕ} (h : rootOK m J = true) (W : List ℕ)
    (hq : lo + q + W.length ≤ J) :
    OccursAt 2 ((m : ℝ) * Real.sqrt 2) W (lo + q) ↔ matchL (blk m lo J) (J - lo) W q = true := by
  unfold matchL OccursAt
  rw [List.all_eq_true]
  constructor
  · intro hocc j hj
    rw [List.mem_range] at hj
    have e := hocc j hj
    change dg _ _ = _ at e
    rw [dg_root (lo := lo) (J := J) (p := lo + q + j) h (by omega) (by omega), show lo + q + j - lo = q + j by omega] at e
    rw [beq_iff_eq, e, List.getD_eq_getElem _ _ hj]
  · intro hm j hj
    have e := hm j (List.mem_range.2 hj)
    rw [beq_iff_eq, List.getD_eq_getElem _ _ hj] at e
    change dg _ _ = _
    rw [dg_root (lo := lo) (J := J) (p := lo + q + j) h (by omega) (by omega), show lo + q + j - lo = q + j by omega]
    exact e

/-- The window property for a menu `M` of multipliers. -/
def CoversM (M : Finset ℕ) (k C N : ℕ) : Prop :=
  ∃ m ∈ M, ∀ W : List ℕ, W.length = k → (∀ d ∈ W, d < 2) →
    ∃ i, N ≤ i ∧ i < 4 * N + C ∧ OccursAt 2 ((m : ℝ) * Real.sqrt 2) W i

/-- The same-trio window property. -/
abbrev Covers (k C N : ℕ) : Prop := CoversM {1, 3, 5} k C N

theorem covers_mono {M : Finset ℕ} {k C C' N : ℕ} (hC : C ≤ C') (h : CoversM M k C N) :
    CoversM M k C' N := by
  obtain ⟨m, hm, H⟩ := h
  exact ⟨m, hm, fun W hW hd => by
    obtain ⟨i, h1, h2, h3⟩ := H W hW hd
    exact ⟨i, h1, by omega, h3⟩⟩

/-- **A block certifies a range of `N`**: `N ≤ lo` and `hi < 4N + C`. -/
theorem covers_of_block {M : Finset ℕ} {m k lo hi C N : ℕ} (h : coverOK m k lo hi = true)
    (hm : m ∈ M) (hN : N ≤ lo) (hC : hi < 4 * N + C) : CoversM M k C N := by
  unfold coverOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hr, hlh⟩, hw⟩ := h
  refine ⟨m, hm, fun W hW hd => ?_⟩
  have hmem := mem_words W hd
  rw [hW] at hmem
  obtain ⟨q, hq, hmatch⟩ := hw W hmem
  refine ⟨lo + q, by omega, by omega, ?_⟩
  exact (occurs_iff_match hr W (by omega)).2 hmatch

/-- An absence certificate refutes one multiplier. -/
theorem absent_key {k C N : ℕ} (m : ℕ) (W : List ℕ) (hA : absentOK m k N (4 * N + C) W = true) :
    ¬ ∀ W : List ℕ, W.length = k → (∀ d ∈ W, d < 2) →
        ∃ i, N ≤ i ∧ i < 4 * N + C ∧ OccursAt 2 ((m : ℝ) * Real.sqrt 2) W i := by
    intro HW
    unfold absentOK at hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range, Bool.not_eq_true'] at hA
    obtain ⟨⟨⟨⟨hr, hle⟩, hlen⟩, hdig⟩, habs⟩ := hA
    obtain ⟨i, hi1, hi2, hocc⟩ := HW W hlen fun d hd => by simpa using hdig d hd
    have hq := habs (i - N) (by omega)
    have := (occurs_iff_match hr W (q := i - N) (lo := N) (by omega)).1
      (by rwa [show N + (i - N) = i by omega])
    rw [this] at hq
    simp at hq

/-- **Three absences refute a trio window.** -/
theorem not_covers {k C N : ℕ} {W1 W3 W5 : List ℕ}
    (h1 : absentOK 1 k N (4 * N + C) W1 = true) (h3 : absentOK 3 k N (4 * N + C) W3 = true)
    (h5 : absentOK 5 k N (4 * N + C) W5 = true) : ¬ Covers k C N := by
  rintro ⟨m, hm, H⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · exact absent_key 1 W1 h1 H
  · exact absent_key 3 W3 h3 H
  · exact absent_key 5 W5 h5 H

/-- One absence refutes a single-multiplier window. -/
theorem not_covers_single {m k C N : ℕ} {W : List ℕ} (h : absentOK m k N (4 * N + C) W = true) :
    ¬ CoversM {m} k C N := by
  rintro ⟨m', hm, H⟩
  rw [Finset.mem_singleton] at hm
  subst hm
  exact absent_key m' W h H


/-- Teeth: the checker is exact.  In `√2` the last first-occurrence of a 5-bit word from `0` is
`127`, so `[0, 127]` passes and `[0, 126]` fails. -/
theorem cover_teeth : coverOK 1 5 0 127 = true ∧ coverOK 1 5 0 126 = false := by
  constructor <;> decide +kernel

/-! ## Certificates (generated by `experiments/trio_intercepts_gen.py`) -/

/-! ### `k = 3`: intercept `19` -/

theorem three_cover_b0 : coverOK 1 3 4 17 = true := by decide +kernel
theorem three_cover_b1 : coverOK 5 3 28 38 = true := by decide +kernel
theorem three_cover_b2 : coverOK 1 3 126 133 = true := by decide +kernel
theorem three_cover_b3 : coverOK 3 3 512 526 = true := by decide +kernel
theorem three_cover_b4 : coverOK 5 3 2057 2065 = true := by decide +kernel
theorem three_cover_b5 : coverOK 5 3 8241 8249 = true := by decide +kernel
theorem three_cover_b6 : coverOK 1 3 32975 32982 = true := by decide +kernel
theorem three_cover_b7 : coverOK 1 3 65536 65574 = true := by decide +kernel

theorem three_cover (N : ℕ) (hN : N ≤ 65536) : CoversM {1, 3, 5} 3 19 N := by
  by_cases h0 : N ≤ 4
  · exact covers_of_block three_cover_b0 (by decide) h0 (by omega)
  by_cases h1 : N ≤ 28
  · exact covers_of_block three_cover_b1 (by decide) h1 (by omega)
  by_cases h2 : N ≤ 126
  · exact covers_of_block three_cover_b2 (by decide) h2 (by omega)
  by_cases h3 : N ≤ 512
  · exact covers_of_block three_cover_b3 (by decide) h3 (by omega)
  by_cases h4 : N ≤ 2057
  · exact covers_of_block three_cover_b4 (by decide) h4 (by omega)
  by_cases h5 : N ≤ 8241
  · exact covers_of_block three_cover_b5 (by decide) h5 (by omega)
  by_cases h6 : N ≤ 32975
  · exact covers_of_block three_cover_b6 (by decide) h6 (by omega)
  exact covers_of_block three_cover_b7 (by decide) (by omega) (by omega)

/-- **Sharp**: `18` fails at `N = 5`. -/
theorem three_sharp : ¬ Covers 3 18 5 :=
  not_covers (W1 := [1, 0, 1]) (W3 := [0, 1, 0]) (W5 := [1, 0, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### `k = 4`: intercept `41` -/

theorem four_cover_b0 : coverOK 1 4 3 40 = true := by decide +kernel
theorem four_cover_b1 : coverOK 5 4 27 55 = true := by decide +kernel
theorem four_cover_b2 : coverOK 1 4 118 149 = true := by decide +kernel
theorem four_cover_b3 : coverOK 5 4 478 503 = true := by decide +kernel
theorem four_cover_b4 : coverOK 1 4 1909 1928 = true := by decide +kernel
theorem four_cover_b5 : coverOK 3 4 7643 7678 = true := by decide +kernel
theorem four_cover_b6 : coverOK 5 4 30595 30614 = true := by decide +kernel
theorem four_cover_b7 : coverOK 1 4 65536 65610 = true := by decide +kernel

theorem four_cover (N : ℕ) (hN : N ≤ 65536) : CoversM {1, 3, 5} 4 41 N := by
  by_cases h0 : N ≤ 3
  · exact covers_of_block four_cover_b0 (by decide) h0 (by omega)
  by_cases h1 : N ≤ 27
  · exact covers_of_block four_cover_b1 (by decide) h1 (by omega)
  by_cases h2 : N ≤ 118
  · exact covers_of_block four_cover_b2 (by decide) h2 (by omega)
  by_cases h3 : N ≤ 478
  · exact covers_of_block four_cover_b3 (by decide) h3 (by omega)
  by_cases h4 : N ≤ 1909
  · exact covers_of_block four_cover_b4 (by decide) h4 (by omega)
  by_cases h5 : N ≤ 7643
  · exact covers_of_block four_cover_b5 (by decide) h5 (by omega)
  by_cases h6 : N ≤ 30595
  · exact covers_of_block four_cover_b6 (by decide) h6 (by omega)
  exact covers_of_block four_cover_b7 (by decide) (by omega) (by omega)

/-- **Sharp**: `40` fails at `N = 0`. -/
theorem four_sharp : ¬ Covers 4 40 0 :=
  not_covers (W1 := [1, 0, 1, 1]) (W3 := [0, 0, 1, 0]) (W5 := [1, 0, 1, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### `k = 5`: intercept `75` -/

theorem five_cover_b0 : coverOK 5 5 4 74 = true := by decide +kernel
theorem five_cover_b1 : coverOK 5 5 11 86 = true := by decide +kernel
theorem five_cover_b2 : coverOK 5 5 64 120 = true := by decide +kernel
theorem five_cover_b3 : coverOK 5 5 226 296 = true := by decide +kernel
theorem five_cover_b4 : coverOK 1 5 888 945 = true := by decide +kernel
theorem five_cover_b5 : coverOK 5 5 3543 3616 = true := by decide +kernel
theorem five_cover_b6 : coverOK 3 5 14135 14235 = true := by decide +kernel
theorem five_cover_b7 : coverOK 1 5 56531 56611 = true := by decide +kernel
theorem five_cover_b8 : coverOK 1 5 65536 65720 = true := by decide +kernel

theorem five_cover (N : ℕ) (hN : N ≤ 65536) : CoversM {1, 3, 5} 5 75 N := by
  by_cases h0 : N ≤ 4
  · exact covers_of_block five_cover_b0 (by decide) h0 (by omega)
  by_cases h1 : N ≤ 11
  · exact covers_of_block five_cover_b1 (by decide) h1 (by omega)
  by_cases h2 : N ≤ 64
  · exact covers_of_block five_cover_b2 (by decide) h2 (by omega)
  by_cases h3 : N ≤ 226
  · exact covers_of_block five_cover_b3 (by decide) h3 (by omega)
  by_cases h4 : N ≤ 888
  · exact covers_of_block five_cover_b4 (by decide) h4 (by omega)
  by_cases h5 : N ≤ 3543
  · exact covers_of_block five_cover_b5 (by decide) h5 (by omega)
  by_cases h6 : N ≤ 14135
  · exact covers_of_block five_cover_b6 (by decide) h6 (by omega)
  by_cases h7 : N ≤ 56531
  · exact covers_of_block five_cover_b7 (by decide) h7 (by omega)
  exact covers_of_block five_cover_b8 (by decide) (by omega) (by omega)

/-- **Sharp**: `74` fails at `N = 0`. -/
theorem five_sharp : ¬ Covers 5 74 0 :=
  not_covers (W1 := [0, 0, 0, 1, 1]) (W3 := [0, 0, 0, 0, 0]) (W5 := [1, 0, 0, 1, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ### The original intercept `65` at `k = 5`: the six failures -/

/-- At `N = 0` the trio needs intercept `75`. -/
theorem five_req_0 : ¬ Covers 5 74 0 :=
  not_covers (W1 := [0, 0, 0, 1, 1]) (W3 := [0, 0, 0, 0, 0]) (W5 := [1, 0, 0, 1, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At `N = 1` the trio needs intercept `71`. -/
theorem five_req_1 : ¬ Covers 5 70 1 :=
  not_covers (W1 := [0, 0, 0, 1, 1]) (W3 := [0, 0, 0, 0, 0]) (W5 := [1, 0, 0, 1, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At `N = 2` the trio needs intercept `67`. -/
theorem five_req_2 : ¬ Covers 5 66 2 :=
  not_covers (W1 := [0, 0, 0, 1, 1]) (W3 := [0, 0, 0, 0, 0]) (W5 := [1, 0, 0, 1, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At `N = 5` the trio needs intercept `66`. -/
theorem five_req_5 : ¬ Covers 5 65 5 :=
  not_covers (W1 := [0, 0, 0, 1, 1]) (W3 := [0, 0, 0, 0, 0]) (W5 := [0, 0, 1, 0, 0])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At `N = 12` the trio needs intercept `71`. -/
theorem five_req_12 : ¬ Covers 5 70 12 :=
  not_covers (W1 := [0, 0, 0, 0, 0]) (W3 := [0, 1, 0, 1, 0]) (W5 := [1, 0, 0, 0, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At `N = 13` the trio needs intercept `67`. -/
theorem five_req_13 : ¬ Covers 5 66 13 :=
  not_covers (W1 := [0, 0, 0, 0, 0]) (W3 := [0, 1, 0, 1, 0]) (W5 := [1, 0, 0, 0, 1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **`65` fails at `N = 0, 1, 2, 5, 12, 13`.** -/
theorem five_sixty_five_fails : ¬ Covers 5 65 0 ∧ ¬ Covers 5 65 1 ∧ ¬ Covers 5 65 2 ∧ ¬ Covers 5 65 5 ∧ ¬ Covers 5 65 12 ∧ ¬ Covers 5 65 13 := by
  exact ⟨fun h => five_req_0 (covers_mono (by norm_num) h),
    fun h => five_req_1 (covers_mono (by norm_num) h),
    fun h => five_req_2 (covers_mono (by norm_num) h),
    fun h => five_req_5 (covers_mono (by norm_num) h),
    fun h => five_req_12 (covers_mono (by norm_num) h),
    fun h => five_req_13 (covers_mono (by norm_num) h)⟩

/-! ### Control: `355 √2` alone, intercept `54` (finite control) -/

theorem single355_cover_b0 : coverOK 355 5 11 53 = true := by decide +kernel
theorem single355_cover_b1 : coverOK 355 5 54 96 = true := by decide +kernel
theorem single355_cover_b2 : coverOK 355 5 61 204 = true := by decide +kernel
theorem single355_cover_b3 : coverOK 355 5 187 294 = true := by decide +kernel
theorem single355_cover_b4 : coverOK 355 5 639 736 = true := by decide +kernel
theorem single355_cover_b5 : coverOK 355 5 2488 2559 = true := by decide +kernel
theorem single355_cover_b6 : coverOK 355 5 9870 9982 = true := by decide +kernel
theorem single355_cover_b7 : coverOK 355 5 39453 39526 = true := by decide +kernel
theorem single355_cover_b8 : coverOK 355 5 65536 65642 = true := by decide +kernel

theorem single355_cover (N : ℕ) (hN : N ≤ 65536) : CoversM {355} 5 54 N := by
  by_cases h0 : N ≤ 11
  · exact covers_of_block single355_cover_b0 (by decide) h0 (by omega)
  by_cases h1 : N ≤ 54
  · exact covers_of_block single355_cover_b1 (by decide) h1 (by omega)
  by_cases h2 : N ≤ 61
  · exact covers_of_block single355_cover_b2 (by decide) h2 (by omega)
  by_cases h3 : N ≤ 187
  · exact covers_of_block single355_cover_b3 (by decide) h3 (by omega)
  by_cases h4 : N ≤ 639
  · exact covers_of_block single355_cover_b4 (by decide) h4 (by omega)
  by_cases h5 : N ≤ 2488
  · exact covers_of_block single355_cover_b5 (by decide) h5 (by omega)
  by_cases h6 : N ≤ 9870
  · exact covers_of_block single355_cover_b6 (by decide) h6 (by omega)
  by_cases h7 : N ≤ 39453
  · exact covers_of_block single355_cover_b7 (by decide) h7 (by omega)
  exact covers_of_block single355_cover_b8 (by decide) (by omega) (by omega)

/-- **Sharp**: `355 √2` alone fails with intercept `53` at `N = 0`. -/
theorem single355_sharp : ¬ CoversM {355} 5 53 0 :=
  not_covers_single (W := [1, 1, 1, 0, 0]) (by decide +kernel)

/-! ## The all-`N` statements (OPEN) -/

/-- **OPEN**: one of `√2, 3√2, 5√2` shows all eight triples in `[N, 4N + 19)`, every `N`. -/
def TrioThreeAllN : Prop := ∀ N, Covers 3 19 N

/-- **OPEN**: all sixteen 4-bit words in `[N, 4N + 41)`, every `N`. -/
def TrioFourAllN : Prop := ∀ N, Covers 4 41 N

/-- **OPEN**: all thirty-two 5-bit words in `[N, 4N + 75)`, every `N`. -/
def TrioFiveAllN : Prop := ∀ N, Covers 5 75 N

end NormalNumbers.SqrtTwoRoutes.TrioIntercepts
