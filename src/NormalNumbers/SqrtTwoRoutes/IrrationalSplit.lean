/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.IrrationalKeys
import NormalNumbers.SqrtTwoRoutes.FiveBitEscape

/-!
# The sharp irrational split of the 512 trio keys ⚖️

The converse half to `IrrationalKeys`.
**`sharp_split`**: a key `(w₁, w₃, w₅)` recurs in `x, 3x, 5x` (one of `w₁` in `x`, `w₃` in `3x`,
`w₅` in `5x` at arbitrarily late positions) for EVERY irrational `x` **iff** it is one of the 208
cycles-only keys (`NinePhaseKeys.keys208`).

* `escape_304`: each of the other 304 keys has an irrational avoider.  Data (`loops304`,
  search `experiments/loop_pair_gen.py`, widths `7`–`11`): a cell `c` and two closed walks of the
  same length `L` through allowed cells whose edge-bit words have opposite first bits (`loopOK`).
  `escape_of_loops` (the 120-cell, length-`L` version of `FiveBitEscape.escape_of_walks`): blocks
  `high` at the powers of two and `low` elsewhere give `t = blockReal L B`, irrational because the
  powers of two are not eventually periodic, and `x = (c + t)/120` has cell path = the block walk
  (`orb_eq_path`, `cell_eq_path`); allowed cells show none of the three triples
  (`not_occurs_of_allowed`).
* `cover512`: every key is among the 208 or the 304 (`decide +kernel`).

**Weight.**  A complete classification of which trio keys irrationality alone forces, with both
directions kernel-checked; nothing about `√2` or algebraic numbers.  For the 304 it says the
obstruction (if any) for `√2` must use structure beyond irrationality: their avoiders here are
explicit irrationals (`(c + t)/120`, `t` lacunary-block, not claimed algebraic or not).  No novelty
claimed.
-/

namespace NormalNumbers.SqrtTwoRoutes.IrrationalSplit

open NormalNumbers TriplePin TwoFrequency PeriodicSound DepthOneKeys NinePhaseKeys IrrationalKeys

/-! ## Loop blocks on the 120-cell graph -/

/-- Bit `r` (from the most significant) of an `L`-bit block. -/
def bitL (L U r : ℕ) : ℕ := U / 2 ^ (L - 1 - r) % 2

/-- The cell walk from `c` driven by the bits of the block `U`. -/
def walkL (c U L : ℕ) : ℕ → ℕ
  | 0 => c
  | r + 1 => (2 * walkL c U L r + bitL L U r) % 120

/-- `U` is a closed walk at `c` of `L` edges through allowed cells. -/
def loopOK (w : ℕ × ℕ × ℕ) (c U L : ℕ) : Bool :=
  walkL c U L L == c && (List.range L).all fun r => allowed w (walkL c U L r)

theorem loopOK_spec {w : ℕ × ℕ × ℕ} {c U L : ℕ} (h : loopOK w c U L = true) :
    walkL c U L L = c ∧ ∀ r < L, allowed w (walkL c U L r) = true := by
  unfold loopOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun r hr => h.2 r hr⟩

/-! ## The lift `x = (c + t)/120` -/

/-- The cell path driven by the binary digits of `t`. -/
noncomputable def path (c : ℕ) (t : ℝ) : ℕ → ℕ
  | 0 => c
  | n + 1 => (2 * path c t n + dg t n) % 120

theorem path_lt {c : ℕ} (hc : c < 120) (t : ℝ) : ∀ n, path c t n < 120
  | 0 => hc
  | n + 1 => Nat.mod_lt _ (by norm_num)

/-- **The orbit of `(c + t)/120` follows the digit path of `t`.** -/
theorem orb_eq_path {c : ℕ} (hc : c < 120) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∀ n, 120 * orb ((c + t) / 120) n = path c t n + orb t n := by
  intro n
  induction n with
  | zero =>
    have hc1 : c + 1 ≤ 120 := hc
    have hc' : (c : ℝ) + 1 ≤ 120 := by exact_mod_cast hc1
    have hx : orb ((c + t) / 120) 0 = (c + t) / 120 := by
      unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]
      constructor <;> [positivity; (rw [div_lt_one (by norm_num)]; linarith)]
    have ht : orb t 0 = t := by unfold orb; rw [pow_zero, one_mul, Int.fract_eq_self]; exact ⟨ht0, ht1⟩
    rw [hx, ht]; simp [path]; ring
  | succ n ih =>
    set P := path c t n
    set τ := orb t n
    have hP := path_lt hc t n
    have hd := dg_le t n
    have hτ' : orb t (n + 1) = 2 * τ - (dg t n : ℝ) := by
      rw [orb_succ, Int.fract, ← WindowedBlock.dg_int]; push_cast; ring
    have hτ0 := WindowedBlock.orb_nonneg t (n + 1)
    have hx : orb ((c + t) / 120) (n + 1) = Int.fract (2 * orb ((c + t) / 120) n) :=
      orb_succ _ n
    have h2 : 2 * orb ((c + t) / 120) n
        = ((2 * P + dg t n : ℕ) + orb t (n + 1)) / 120 := by
      rw [hτ']; push_cast; linarith
    show 120 * orb ((c + t) / 120) (n + 1) = (((2 * P + dg t n) % 120 : ℕ) : ℝ) + orb t (n + 1)
    rw [hx, h2]
    have hτ1 := WindowedBlock.orb_lt_one t (n + 1)
    rcases Nat.lt_or_ge (2 * P + dg t n) 120 with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Int.fract_eq_self.mpr]
      · ring
      · have hlt1 : 2 * P + dg t n + 1 ≤ 120 := hlt
        have : ((2 * P + dg t n : ℕ) : ℝ) + 1 ≤ 120 := by exact_mod_cast hlt1
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) (by norm_num),
          by rw [div_lt_one (by norm_num)]; linarith⟩
    · have hlt2 : 2 * P + dg t n - 120 < 120 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      have e : (((2 * P + dg t n : ℕ) : ℝ) + orb t (n + 1)) / 120
          = (((2 * P + dg t n - 120 : ℕ) : ℝ) + orb t (n + 1)) / 120 + ((1 : ℤ) : ℝ) := by
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [e, Int.fract_add_intCast, Int.fract_eq_self.mpr]
      · ring
      · have hlt3 : 2 * P + dg t n - 120 + 1 ≤ 120 := hlt2
        have : ((2 * P + dg t n - 120 : ℕ) : ℝ) + 1 ≤ 120 := by exact_mod_cast hlt3
        exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ0) (by norm_num),
          by rw [div_lt_one (by norm_num)]; linarith⟩

/-- The cell of the lift is the path. -/
theorem cell_eq_path {c : ℕ} (hc : c < 120) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    cell ((c + t) / 120) n = path c t n := by
  have h := orb_eq_path hc ht0 ht1 n
  unfold cell
  rw [show Int.fract (2 ^ n * ((c + t) / 120)) = orb ((c + t) / 120) n from rfl, h,
    Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) (WindowedBlock.orb_nonneg t n))]
  have := WindowedBlock.orb_nonneg t n
  have := WindowedBlock.orb_lt_one t n
  constructor <;> linarith

/-- **Escape from two loop blocks**: blocks `U'` at the powers of two and `U` elsewhere give an
irrational `x` whose every cell is allowed. -/
theorem escape_of_loops {w : ℕ × ℕ × ℕ} {c L U U' : ℕ} (hc : c < 120) (hL : 1 ≤ L)
    (hne : U ≠ U') (hU : U + 2 ≤ 2 ^ L) (hU' : U' + 2 ≤ 2 ^ L)
    (cU : loopOK w c U L = true) (cU' : loopOK w c U' L = true) :
    ∃ x : ℝ, Irrational x ∧ ∀ n, allowed w (cell x n) = true := by
  set B : ℕ → ℕ := FiveBitEscape.blk U U' with hBdef
  have hB : ∀ k, B k + 2 ≤ 2 ^ L := fun k => by
    rcases FiveBitEscape.blk_cases U U' k with h | h <;> rw [hBdef, h] <;> omega
  have hcB : ∀ k, loopOK w c (B k) L = true := fun k => by
    rcases FiveBitEscape.blk_cases U U' k with h | h <;> rw [hBdef, h] <;> assumption
  set t := blockReal L B
  have ht0 : 0 ≤ t := blockReal_nonneg
  have ht1 : t < 1 := blockReal_lt_one hL hB
  have hirr : Irrational t := by
    by_contra hx
    obtain ⟨n₀, q, hq, hper⟩ := digit_period_of_rational hx
    obtain ⟨j, hj', hj1, hj2⟩ := pow2_not_periodic n₀ q hq
    have hblk : B (j + q) = B j := by
      apply word_eq_of_bits (p := L) (by have := hB (j + q); omega) (by have := hB j; omega)
      intro r hr
      rw [← dg_blockReal hL hB _ r hr, ← dg_blockReal hL hB _ r hr]
      have := digit_period_iter hper L (L * j + r - n₀)
      have hpj : n₀ ≤ L * j + r := by nlinarith
      rw [show L * j + r - n₀ + n₀ = L * j + r by omega,
        show L * j + r + q * L = L * (j + q) + r by ring] at this
      exact this
    simp only [hBdef, FiveBitEscape.blk, if_pos hj1, if_neg hj2] at hblk
    exact hne hblk
  have hdig : ∀ k r, r < L → dg t (L * k + r) = bitL L (B k) r := by
    intro k r hr
    rw [dg_blockReal hL hB k r hr]; rfl
  have hwalk : ∀ k, (∀ r, r ≤ L → path c t (L * k + r) = walkL c (B k) L r) ∧
      path c t (L * k) = c := by
    intro k
    induction k with
    | zero =>
      have h0 : path c t 0 = c := rfl
      refine ⟨fun r hr => ?_, by simpa using h0⟩
      induction r with
      | zero => show path c t (L * 0 + 0) = c; simpa using h0
      | succ r ihr =>
        show (2 * path c t (L * 0 + r) + dg t (L * 0 + r)) % 120 =
          (2 * walkL c (B 0) L r + bitL L (B 0) r) % 120
        rw [ihr (by omega), hdig 0 r (by omega)]
    | succ k ih =>
      have hstart : path c t (L * (k + 1)) = c := by
        have := ih.1 L le_rfl
        rw [show L * k + L = L * (k + 1) by ring] at this
        rw [this]
        exact (loopOK_spec (hcB k)).1
      refine ⟨fun r hr => ?_, hstart⟩
      induction r with
      | zero => show path c t (L * (k + 1) + 0) = c; simpa using hstart
      | succ r ihr =>
        show (2 * path c t (L * (k + 1) + r) + dg t (L * (k + 1) + r)) % 120 =
          (2 * walkL c (B (k + 1)) L r + bitL L (B (k + 1)) r) % 120
        rw [ihr (by omega), hdig (k + 1) r (by omega)]
  refine ⟨(c + t) / 120, ?_, fun n => ?_⟩
  · have h1 : Irrational ((c : ℝ) + t) := by
      simpa [add_comm] using hirr.add_natCast c
    simpa using h1.div_natCast (m := 120) (by norm_num)
  · rw [cell_eq_path hc ht0 ht1 n]
    have hn : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
    rw [hn, (hwalk (n / L)).1 (n % L) (by have := Nat.mod_lt n (by omega : 0 < L); omega)]
    exact (loopOK_spec (hcB (n / L))).2 (n % L) (Nat.mod_lt _ (by omega))

/-- `code m c < 8`. -/
-- v4.36 port: `unfold` qualified (`_root_.code` now also resolves).
theorem code_lt (m c : ℕ) : code m c < 8 := by unfold DepthOneKeys.code; omega

/-- An allowed cell shows none of the three assigned triples. -/
theorem not_occurs_of_allowed {x : ℝ} {n : ℕ} {w : ℕ × ℕ × ℕ}
    (hw : w.1 < 8 ∧ w.2.1 < 8 ∧ w.2.2 < 8) (h : allowed w (cell x n) = true) :
    ¬ OccursAt 2 x (word3 w.1) n ∧ ¬ OccursAt 2 (3 * x) (word3 w.2.1) n ∧
      ¬ OccursAt 2 (5 * x) (word3 w.2.2) n := by
  unfold allowed at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have o1 := occurs_code (m := 1) (Or.inl rfl) x n
  have o3 := occurs_code (m := 3) (Or.inr (Or.inl rfl)) x n
  have o5 := occurs_code (m := 5) (Or.inr (Or.inr rfl)) x n
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at o1 o3 o5
  refine ⟨fun h1 => h.1.1 ?_, fun h3 => h.1.2 ?_, fun h5 => h.2 ?_⟩
  · exact word3_unique (code_lt _ _) hw.1 o1 h1
  · exact word3_unique (code_lt _ _) hw.2.1 o3 h3
  · exact word3_unique (code_lt _ _) hw.2.2 o5 h5

/-! ## The 304 other keys (data from `experiments/loop_pair_gen.py --lean`) -/

/-- Loop pairs `(key, c, L, low, high)`, part A. -/
def loopsA : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := [
  ((0, 0, 0), 34, 8, 90, 210),
  ((0, 0, 1), 104, 8, 0, 240),
  ((0, 0, 2), 34, 8, 90, 210),
  ((0, 0, 3), 24, 8, 0, 240),
  ((0, 0, 4), 104, 8, 0, 240),
  ((0, 0, 5), 74, 8, 90, 210),
  ((0, 0, 6), 24, 8, 0, 240),
  ((0, 0, 7), 24, 8, 0, 240),
  ((0, 1, 0), 34, 8, 90, 210),
  ((0, 1, 2), 34, 8, 90, 210),
  ((0, 1, 3), 39, 11, 447, 1647),
  ((0, 1, 5), 74, 8, 90, 210),
  ((0, 1, 6), 39, 11, 447, 1647),
  ((0, 1, 7), 39, 11, 447, 1647),
  ((0, 2, 0), 34, 8, 90, 210),
  ((0, 2, 1), 56, 8, 0, 240),
  ((0, 2, 2), 34, 8, 90, 210),
  ((0, 2, 3), 24, 8, 0, 240),
  ((0, 2, 4), 56, 8, 0, 240),
  ((0, 2, 5), 74, 8, 90, 210),
  ((0, 2, 6), 24, 8, 0, 240),
  ((0, 2, 7), 24, 8, 0, 240),
  ((0, 3, 5), 85, 8, 45, 165),
  ((0, 3, 7), 85, 8, 45, 165),
  ((0, 4, 0), 34, 8, 90, 210),
  ((0, 4, 2), 34, 8, 90, 210),
  ((0, 4, 3), 39, 11, 447, 1647),
  ((0, 4, 5), 74, 8, 90, 210),
  ((0, 4, 6), 39, 11, 447, 1647),
  ((0, 4, 7), 39, 11, 447, 1647),
  ((0, 5, 0), 40, 8, 0, 240),
  ((0, 5, 1), 80, 8, 0, 240),
  ((0, 5, 2), 101, 9, 109, 469),
  ((0, 5, 3), 24, 8, 0, 240),
  ((0, 5, 4), 80, 8, 0, 240),
  ((0, 5, 5), 42, 8, 90, 210),
  ((0, 5, 6), 24, 8, 0, 240),
  ((0, 5, 7), 85, 7, 5, 125),
  ((0, 6, 5), 85, 8, 45, 165),
  ((0, 6, 7), 85, 8, 45, 165),
  ((0, 7, 0), 40, 8, 0, 240),
  ((0, 7, 1), 56, 8, 0, 240),
  ((0, 7, 2), 42, 9, 18, 378),
  ((0, 7, 3), 51, 7, 3, 123),
  ((0, 7, 4), 56, 8, 0, 240),
  ((0, 7, 5), 85, 8, 45, 165),
  ((0, 7, 6), 51, 7, 3, 123),
  ((0, 7, 7), 51, 7, 3, 123),
  ((1, 0, 0), 88, 8, 0, 240),
  ((1, 0, 1), 104, 8, 0, 240),
  ((1, 0, 3), 51, 10, 507, 987),
  ((1, 0, 4), 104, 8, 0, 240),
  ((1, 0, 6), 51, 10, 507, 987),
  ((1, 0, 7), 88, 8, 0, 240),
  ((1, 2, 0), 40, 8, 0, 240),
  ((1, 2, 1), 104, 8, 0, 240),
  ((1, 2, 2), 119, 11, 847, 1447),
  ((1, 2, 4), 104, 8, 0, 240),
  ((1, 2, 7), 40, 8, 0, 240),
  ((1, 3, 5), 85, 8, 45, 165),
  ((1, 3, 7), 85, 8, 45, 165),
  ((1, 5, 0), 40, 8, 0, 240),
  ((1, 5, 1), 104, 8, 0, 240),
  ((1, 5, 2), 119, 11, 847, 1447),
  ((1, 5, 3), 51, 10, 507, 987),
  ((1, 5, 4), 104, 8, 0, 240),
  ((1, 5, 5), 85, 8, 45, 165),
  ((1, 5, 6), 51, 10, 507, 987),
  ((1, 5, 7), 85, 7, 5, 125),
  ((1, 6, 5), 85, 8, 45, 165),
  ((1, 6, 7), 85, 8, 45, 165),
  ((1, 7, 0), 40, 8, 0, 240),
  ((1, 7, 3), 51, 10, 507, 987),
  ((1, 7, 5), 85, 8, 45, 165),
  ((1, 7, 6), 51, 10, 507, 987),
  ((1, 7, 7), 85, 7, 5, 125)]

/-- Loop pairs `(key, c, L, low, high)`, part B. -/
def loopsB : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := [
  ((2, 0, 0), 14, 8, 30, 150),
  ((2, 0, 1), 104, 8, 0, 240),
  ((2, 0, 2), 29, 8, 45, 165),
  ((2, 0, 3), 72, 8, 0, 240),
  ((2, 0, 4), 104, 8, 0, 240),
  ((2, 0, 5), 51, 9, 219, 339),
  ((2, 0, 6), 72, 8, 0, 240),
  ((2, 0, 7), 72, 8, 0, 240),
  ((2, 1, 0), 119, 11, 367, 1207),
  ((2, 1, 2), 29, 8, 45, 165),
  ((2, 1, 5), 108, 10, 396, 756),
  ((2, 1, 7), 108, 11, 804, 1164),
  ((2, 2, 0), 104, 8, 0, 240),
  ((2, 2, 1), 104, 8, 0, 240),
  ((2, 2, 2), 74, 10, 258, 978),
  ((2, 2, 3), 96, 8, 0, 240),
  ((2, 2, 4), 104, 8, 0, 240),
  ((2, 2, 5), 74, 10, 258, 978),
  ((2, 2, 6), 96, 8, 0, 240),
  ((2, 2, 7), 96, 8, 0, 240),
  ((2, 3, 0), 11, 11, 883, 1243),
  ((2, 3, 2), 0, 9, 0, 360),
  ((2, 3, 5), 90, 8, 90, 210),
  ((2, 3, 7), 0, 10, 0, 840),
  ((2, 4, 0), 119, 11, 367, 1207),
  ((2, 4, 2), 29, 8, 45, 165),
  ((2, 4, 5), 108, 10, 396, 756),
  ((2, 4, 7), 108, 11, 804, 1164),
  ((2, 5, 0), 88, 8, 0, 240),
  ((2, 5, 1), 104, 8, 0, 240),
  ((2, 5, 2), 0, 9, 0, 360),
  ((2, 5, 3), 51, 10, 507, 987),
  ((2, 5, 4), 104, 8, 0, 240),
  ((2, 5, 5), 0, 9, 0, 360),
  ((2, 5, 6), 51, 10, 507, 987),
  ((2, 5, 7), 88, 8, 0, 240),
  ((2, 6, 0), 11, 11, 883, 1243),
  ((2, 6, 2), 0, 9, 0, 360),
  ((2, 6, 5), 90, 8, 90, 210),
  ((2, 6, 7), 0, 10, 0, 840),
  ((2, 7, 0), 112, 8, 0, 240),
  ((2, 7, 1), 23, 9, 127, 487),
  ((2, 7, 2), 0, 9, 0, 360),
  ((2, 7, 3), 51, 7, 3, 123),
  ((2, 7, 4), 23, 9, 127, 487),
  ((2, 7, 5), 90, 8, 90, 210),
  ((2, 7, 6), 51, 7, 3, 123),
  ((2, 7, 7), 51, 7, 3, 123),
  ((3, 0, 0), 34, 7, 2, 122),
  ((3, 0, 1), 68, 10, 36, 516),
  ((3, 0, 2), 34, 8, 90, 210),
  ((3, 0, 4), 68, 10, 36, 516),
  ((3, 0, 7), 64, 8, 0, 240),
  ((3, 1, 0), 34, 8, 90, 210),
  ((3, 1, 2), 34, 8, 90, 210),
  ((3, 2, 0), 34, 7, 2, 122),
  ((3, 2, 1), 68, 10, 36, 516),
  ((3, 2, 2), 34, 8, 90, 210),
  ((3, 2, 3), 0, 7, 0, 120),
  ((3, 2, 4), 68, 10, 36, 516),
  ((3, 2, 5), 0, 10, 0, 600),
  ((3, 2, 6), 0, 7, 0, 120),
  ((3, 2, 7), 0, 7, 0, 120),
  ((3, 4, 0), 34, 8, 90, 210),
  ((3, 4, 2), 34, 8, 90, 210),
  ((3, 5, 0), 64, 8, 0, 240),
  ((3, 5, 3), 0, 7, 0, 120),
  ((3, 5, 5), 0, 10, 0, 600),
  ((3, 5, 6), 0, 7, 0, 120),
  ((3, 5, 7), 0, 7, 0, 120),
  ((3, 7, 0), 16, 8, 0, 240),
  ((3, 7, 1), 68, 10, 36, 516),
  ((3, 7, 3), 0, 7, 0, 120),
  ((3, 7, 4), 68, 10, 36, 516),
  ((3, 7, 6), 0, 7, 0, 120),
  ((3, 7, 7), 0, 7, 0, 120)]

/-- Loop pairs `(key, c, L, low, high)`, part C. -/
def loopsC : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := [
  ((4, 0, 0), 88, 8, 0, 240),
  ((4, 0, 1), 104, 8, 0, 240),
  ((4, 0, 3), 51, 10, 507, 987),
  ((4, 0, 4), 104, 8, 0, 240),
  ((4, 0, 6), 51, 10, 507, 987),
  ((4, 0, 7), 88, 8, 0, 240),
  ((4, 2, 0), 40, 8, 0, 240),
  ((4, 2, 1), 104, 8, 0, 240),
  ((4, 2, 2), 119, 11, 847, 1447),
  ((4, 2, 4), 104, 8, 0, 240),
  ((4, 2, 7), 40, 8, 0, 240),
  ((4, 3, 5), 85, 8, 45, 165),
  ((4, 3, 7), 85, 8, 45, 165),
  ((4, 5, 0), 40, 8, 0, 240),
  ((4, 5, 1), 104, 8, 0, 240),
  ((4, 5, 2), 119, 11, 847, 1447),
  ((4, 5, 3), 51, 10, 507, 987),
  ((4, 5, 4), 104, 8, 0, 240),
  ((4, 5, 5), 85, 8, 45, 165),
  ((4, 5, 6), 51, 10, 507, 987),
  ((4, 5, 7), 85, 7, 5, 125),
  ((4, 6, 5), 85, 8, 45, 165),
  ((4, 6, 7), 85, 8, 45, 165),
  ((4, 7, 0), 40, 8, 0, 240),
  ((4, 7, 3), 51, 10, 507, 987),
  ((4, 7, 5), 85, 8, 45, 165),
  ((4, 7, 6), 51, 10, 507, 987),
  ((4, 7, 7), 85, 7, 5, 125),
  ((5, 0, 0), 17, 7, 1, 121),
  ((5, 0, 1), 17, 7, 1, 121),
  ((5, 0, 2), 29, 8, 45, 165),
  ((5, 0, 3), 96, 9, 24, 384),
  ((5, 0, 4), 17, 7, 1, 121),
  ((5, 0, 5), 96, 9, 24, 384),
  ((5, 0, 6), 96, 9, 24, 384),
  ((5, 0, 7), 73, 9, 137, 257),
  ((5, 1, 0), 14, 10, 198, 918),
  ((5, 1, 2), 29, 8, 45, 165),
  ((5, 1, 5), 108, 10, 396, 756),
  ((5, 1, 7), 108, 11, 804, 1164),
  ((5, 2, 0), 16, 8, 0, 240),
  ((5, 2, 1), 68, 10, 36, 516),
  ((5, 2, 2), 74, 10, 258, 978),
  ((5, 2, 3), 0, 7, 0, 120),
  ((5, 2, 4), 68, 10, 36, 516),
  ((5, 2, 5), 74, 10, 258, 978),
  ((5, 2, 6), 0, 7, 0, 120),
  ((5, 2, 7), 0, 7, 0, 120),
  ((5, 3, 0), 11, 11, 883, 1243),
  ((5, 3, 2), 0, 9, 0, 360),
  ((5, 3, 5), 90, 8, 90, 210),
  ((5, 3, 7), 0, 10, 0, 840),
  ((5, 4, 0), 14, 10, 198, 918),
  ((5, 4, 2), 29, 8, 45, 165),
  ((5, 4, 5), 108, 10, 396, 756),
  ((5, 4, 7), 108, 11, 804, 1164),
  ((5, 5, 0), 8, 8, 0, 240),
  ((5, 5, 1), 8, 8, 0, 240),
  ((5, 5, 2), 0, 9, 0, 360),
  ((5, 5, 3), 0, 7, 0, 120),
  ((5, 5, 4), 8, 8, 0, 240),
  ((5, 5, 5), 0, 9, 0, 360),
  ((5, 5, 6), 0, 7, 0, 120),
  ((5, 5, 7), 0, 7, 0, 120),
  ((5, 6, 0), 11, 11, 883, 1243),
  ((5, 6, 2), 0, 9, 0, 360),
  ((5, 6, 5), 90, 8, 90, 210),
  ((5, 6, 7), 0, 10, 0, 840),
  ((5, 7, 0), 16, 8, 0, 240),
  ((5, 7, 1), 32, 8, 0, 240),
  ((5, 7, 2), 0, 9, 0, 360),
  ((5, 7, 3), 0, 7, 0, 120),
  ((5, 7, 4), 32, 8, 0, 240),
  ((5, 7, 5), 90, 8, 90, 210),
  ((5, 7, 6), 0, 7, 0, 120),
  ((5, 7, 7), 0, 7, 0, 120)]

/-- Loop pairs `(key, c, L, low, high)`, part D. -/
def loopsD : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := [
  ((6, 0, 0), 34, 7, 2, 122),
  ((6, 0, 1), 68, 10, 36, 516),
  ((6, 0, 2), 34, 8, 90, 210),
  ((6, 0, 4), 68, 10, 36, 516),
  ((6, 0, 7), 64, 8, 0, 240),
  ((6, 1, 0), 34, 8, 90, 210),
  ((6, 1, 2), 34, 8, 90, 210),
  ((6, 2, 0), 34, 7, 2, 122),
  ((6, 2, 1), 68, 10, 36, 516),
  ((6, 2, 2), 34, 8, 90, 210),
  ((6, 2, 3), 0, 7, 0, 120),
  ((6, 2, 4), 68, 10, 36, 516),
  ((6, 2, 5), 0, 10, 0, 600),
  ((6, 2, 6), 0, 7, 0, 120),
  ((6, 2, 7), 0, 7, 0, 120),
  ((6, 4, 0), 34, 8, 90, 210),
  ((6, 4, 2), 34, 8, 90, 210),
  ((6, 5, 0), 64, 8, 0, 240),
  ((6, 5, 3), 0, 7, 0, 120),
  ((6, 5, 5), 0, 10, 0, 600),
  ((6, 5, 6), 0, 7, 0, 120),
  ((6, 5, 7), 0, 7, 0, 120),
  ((6, 7, 0), 16, 8, 0, 240),
  ((6, 7, 1), 68, 10, 36, 516),
  ((6, 7, 3), 0, 7, 0, 120),
  ((6, 7, 4), 68, 10, 36, 516),
  ((6, 7, 6), 0, 7, 0, 120),
  ((6, 7, 7), 0, 7, 0, 120),
  ((7, 0, 0), 17, 7, 1, 121),
  ((7, 0, 1), 17, 7, 1, 121),
  ((7, 0, 2), 34, 8, 90, 210),
  ((7, 0, 3), 24, 8, 0, 240),
  ((7, 0, 4), 17, 7, 1, 121),
  ((7, 0, 5), 38, 9, 142, 502),
  ((7, 0, 6), 24, 8, 0, 240),
  ((7, 0, 7), 24, 8, 0, 240),
  ((7, 1, 0), 34, 8, 90, 210),
  ((7, 1, 2), 34, 8, 90, 210),
  ((7, 2, 0), 34, 7, 2, 122),
  ((7, 2, 1), 80, 8, 0, 240),
  ((7, 2, 2), 34, 8, 90, 210),
  ((7, 2, 3), 0, 7, 0, 120),
  ((7, 2, 4), 80, 8, 0, 240),
  ((7, 2, 5), 18, 9, 42, 402),
  ((7, 2, 6), 0, 7, 0, 120),
  ((7, 2, 7), 0, 7, 0, 120),
  ((7, 3, 0), 80, 10, 0, 720),
  ((7, 3, 1), 80, 11, 400, 1600),
  ((7, 3, 2), 5, 8, 45, 165),
  ((7, 3, 4), 80, 11, 400, 1600),
  ((7, 3, 5), 50, 8, 90, 210),
  ((7, 3, 7), 85, 8, 45, 165),
  ((7, 4, 0), 34, 8, 90, 210),
  ((7, 4, 2), 34, 8, 90, 210),
  ((7, 5, 0), 8, 8, 0, 240),
  ((7, 5, 1), 8, 8, 0, 240),
  ((7, 5, 2), 5, 8, 45, 165),
  ((7, 5, 3), 0, 7, 0, 120),
  ((7, 5, 4), 8, 8, 0, 240),
  ((7, 5, 5), 2, 8, 90, 210),
  ((7, 5, 6), 0, 7, 0, 120),
  ((7, 5, 7), 0, 7, 0, 120),
  ((7, 6, 0), 80, 10, 0, 720),
  ((7, 6, 1), 80, 11, 400, 1600),
  ((7, 6, 2), 5, 8, 45, 165),
  ((7, 6, 4), 80, 11, 400, 1600),
  ((7, 6, 5), 50, 8, 90, 210),
  ((7, 6, 7), 85, 8, 45, 165),
  ((7, 7, 0), 16, 8, 0, 240),
  ((7, 7, 1), 32, 8, 0, 240),
  ((7, 7, 2), 5, 8, 45, 165),
  ((7, 7, 3), 0, 7, 0, 120),
  ((7, 7, 4), 32, 8, 0, 240),
  ((7, 7, 5), 50, 8, 90, 210),
  ((7, 7, 6), 0, 7, 0, 120),
  ((7, 7, 7), 0, 7, 0, 120)]

/-- One loop-pair entry checks. -/
def entryOK (e : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (e.1.1 < 8 ∧ e.1.2.1 < 8 ∧ e.1.2.2 < 8 ∧ e.2.1 < 120 ∧ 1 ≤ e.2.2.1 ∧
    e.2.2.2.1 < 2 ^ (e.2.2.1 - 1) ∧ 2 ^ (e.2.2.1 - 1) ≤ e.2.2.2.2 ∧ e.2.2.2.2 + 2 ≤ 2 ^ e.2.2.1) &&
    loopOK e.1 e.2.1 e.2.2.2.1 e.2.2.1 && loopOK e.1 e.2.1 e.2.2.2.2 e.2.2.1

/-- All 304 loop-pair entries. -/
def loops304 : List ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) := loopsA ++ loopsB ++ loopsC ++ loopsD

theorem loops304_length : loops304.length = 304 := by decide +kernel

theorem okA : loopsA.all entryOK = true := by decide +kernel
theorem okB : loopsB.all entryOK = true := by decide +kernel
theorem okC : loopsC.all entryOK = true := by decide +kernel
theorem okD : loopsD.all entryOK = true := by decide +kernel

theorem all_ok : loops304.all entryOK = true := by
  simp only [loops304, List.all_append, okA, okB, okC, okD, Bool.and_self]

/-- The 304 keys. -/
def keys304 : List (ℕ × ℕ × ℕ) := loops304.map Prod.fst

/-- **Every one of the 512 keys is among the 208 or the 304.** -/
theorem cover512_bool : ((List.range 8).all fun a => (List.range 8).all fun b =>
    (List.range 8).all fun c => keys208.contains (a, b, c) || keys304.contains (a, b, c)) = true := by
  decide +kernel

theorem cover512 : ∀ a < 8, ∀ b < 8, ∀ c < 8, (a, b, c) ∈ keys208 ∨ (a, b, c) ∈ keys304 := by
  intro a ha b hb c hc
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 cover512_bool a
    (List.mem_range.2 ha)) b (List.mem_range.2 hb)) c (List.mem_range.2 hc)
  simpa only [Bool.or_eq_true, List.contains_iff_mem] using h

/-- **Each of the 304 keys has an irrational avoider**: some irrational `x` such that no position
shows `w₁` in `x`, `w₃` in `3x` or `w₅` in `5x`. -/
theorem escape_304 : ∀ w ∈ keys304, ∃ x : ℝ, Irrational x ∧ ∀ n,
    ¬ OccursAt 2 x (word3 w.1) n ∧ ¬ OccursAt 2 (3 * x) (word3 w.2.1) n ∧
      ¬ OccursAt 2 (5 * x) (word3 w.2.2) n := by
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
  have h := List.all_eq_true.1 all_ok e he
  unfold entryOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2, h3, hc, hL, hlo, hhi, hhi2⟩, cU⟩, cU'⟩ := h
  obtain ⟨x, hx, hall⟩ := escape_of_loops hc hL (by omega) (by omega) hhi2 cU cU'
  exact ⟨x, hx, fun n => not_occurs_of_allowed ⟨h1, h2, h3⟩ (hall n)⟩

/-- **The sharp split**: a key recurs (one of `w₁` in `x`, `w₃` in `3x`, `w₅` in `5x` at arbitrarily
late positions) for EVERY irrational `x` iff it is one of the 208 cycles-only keys. -/
theorem sharp_split (w : ℕ × ℕ × ℕ) (hw : w.1 < 8 ∧ w.2.1 < 8 ∧ w.2.2 < 8) :
    (∀ x : ℝ, Irrational x → ∀ N : ℕ, ∃ n, N ≤ n ∧
      (OccursAt 2 x (word3 w.1) n ∨ OccursAt 2 (3 * x) (word3 w.2.1) n ∨
        OccursAt 2 (5 * x) (word3 w.2.2) n)) ↔ w ∈ keys208 := by
  constructor
  · intro H
    obtain ⟨a, b, c⟩ := w
    rcases cover512 a hw.1 b hw.2.1 c hw.2.2 with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx, hno⟩ := escape_304 _ h
      obtain ⟨n, -, hn⟩ := H x hx 0
      rcases hn with h1 | h1 | h1
      · exact (hno n).1 h1
      · exact (hno n).2.1 h1
      · exact (hno n).2.2 h1
  · exact fun hk => irrational_trio_208 w hk

end NormalNumbers.SqrtTwoRoutes.IrrationalSplit
