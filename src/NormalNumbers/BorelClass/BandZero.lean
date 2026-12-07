/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LacunarySharp
import NormalNumbers.BorelClass.TopSquare

/-!
# The band `2^(L/2) ≲ c ≲ 2^(2L/3)` of the pencil `x² - 2^L x + c`

Lane E, lap 12.

The pencil `x² - 2^L x + c` has no `11`-free root for `15c⁴ + 5c < 4^L`
(`CubeBlock.cubePencil_no_exception`): there the root displays `c`, `c²` and `2c³` exactly, and
the cube lemma (`CubeBlock.odd_cube_pair`) puts a pair in `c` or in the lowest bits of `c³`.
Past `c ≈ 2^(L/2)` the next block `5c⁴` overlaps the low bits of `2c³`.

* `floor_window`: in the overlap regime the floor of `2^((2k+1)L) x` is the displayed integer
  `blockY` plus a remainder `T < 2^m`, under `2 B_(k+1) + 8·2^m ac < 2^m 4^L`.  (For `m = 0` this
  is `LacunarySharp.floor_blockY_sharp` with a slightly different constant.)
* `BandZero` (**open node**): for odd `c > 1` with `c` and `c²` both `11`-free, `2c³` with its
  lowest `⌊log₂ c⌋` bits cut off has a pair, and so does its successor.
* `band_hit_of_ok`, `band_hit`: `BandZero` gives an `11` in every root of the pencil for odd
  `c > 1` with `20c³ + 8c < 4^L`, i.e. the zero range goes from exponent `1/2` to `2/3`.
* `bandAll_cert` (`native_decide`), `bandOK_lt`: `BandZero` holds for `c < 2^24`, so
  `band_hit_small`: for `L ≤ 37` the band is exception-free with no hypothesis.
  (`BandDfs.lean` replaces the one-by-one check by a search of the 2-adic tree and reaches
  `c < 2^56`, `L ≤ 86`; `BandAll.lean` removes the parity hypothesis; `BandCarry.lean` proves
  the node off the carry class.)

What the remaining statement needs.  On the band the 2-adic data alone stops forcing a pair:
odd residues `r mod 2^k` with `r`, `r² mod 2^k` free and `(2r³ >> m) + ε` free mod `2^(k-m)` are
the three trivial ones `1, 1 + 2^(k-2), 1 + 2^(k-1)` for `m ≤ 4` but grow from `m = 5` on
(`experiments/ruler_zero/probe12_corrupt.js`: `m = 8`, `k = 12 … 28`: `25, 29, 36, 38, 56`;
`probe14_corrupt.js`: at `m = 5` the new residues all have `c ≡ 9 (mod 16)`, `7` of them at
`k = 32` and `16` at `k = 40`).  Read from the top, `c`, `c²` and the top of `c³` give about
`2·(φ/2)³ ≈ 1.06 > 1` choices per bit (measured: `1.08`, `probe13_toptree.js`), so a top-down
tree does not close either.  `BandZero` couples the top and the bottom of the digits of
`c, c², c³`, which is the difficulty of Erdős's question on the ternary digits of `2^n`
(Lagarias, *Ternary expansions of powers of 2*, J. London Math. Soc. 79 (2009)); an analogy, not a
reduction.
-/

namespace NormalNumbers.BorelClass.BandZero

open NormalNumbers Finset
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.LacunaryQuadratic (blockY blockY_real small_root_lt)
open NormalNumbers.BorelClass.LacunarySharp
open NormalNumbers.SqrtTwoRoutes.QuadCatalanWords (cs cs_nonneg)

/-! ## The displayed integer plus a short remainder -/

/-- **The window.**  If `2 B_(k+1) + 8·2^m ac < 2^m 4^L` (and `2^m ≤ c 4^(Lk)`), then
`blockY ≤ 2^((2k+1)L) x < blockY + 2^m`. -/
theorem floor_window (a c L k m : ℕ) (ha : 0 < a) (hc : 0 < c) (h2a : 2 * a ≤ 2 ^ L)
    (hm : 2 ^ m ≤ c * 4 ^ (L * k))
    (hS : 2 * block a c (k + 1) + 8 * 2 ^ m * (a * c) < 2 ^ m * 4 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    (blockY a c L k : ℝ) ≤ (2 : ℝ) ^ ((2 * k + 1) * L) * x ∧
      (2 : ℝ) ^ ((2 * k + 1) * L) * x < blockY a c L k + 2 ^ m := by
  have h8 : 8 * (a * c) ≤ 4 ^ L := by
    have h1 : 2 ^ m * (8 * (a * c)) < 2 ^ m * 4 ^ L := by
      calc 2 ^ m * (8 * (a * c)) = 8 * 2 ^ m * (a * c) := by ring
        _ < 2 ^ m * 4 ^ L := by omega
    exact (Nat.lt_of_mul_lt_mul_left h1).le
  have hlow := root_ge_trunc a c L k ha hc h2a h8 x hx1 hroot
  have hY := blockY_real a c L k
  have e4 := four_pow_real L
  set q : ℝ := 2 ^ L with hq
  set z : ℝ := a * c / q ^ 2 with hz
  set s := cs k z with hs
  have hq0 : 0 < q := by positivity
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h2a' : 2 * (a : ℝ) ≤ q := by rw [hq]; exact_mod_cast h2a
  have h8' : 8 * ((a : ℝ) * c) ≤ q ^ 2 := by rw [e4]; exact_mod_cast h8
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz8 : 8 * z ≤ 1 := by
    rw [hz, ← mul_div_assoc, div_le_one hq2]; exact h8'
  have hs2 : s ≤ 2 := cs_le_two k z hz0 hz8
  have hD : (2 : ℝ) ^ ((2 * k + 1) * L) = q * q ^ (2 * k) := by
    rw [hq, ← pow_mul, ← pow_add]; congr 1; ring
  have hqq : 0 < q * q ^ (2 * k) := by positivity
  rw [hD, hY]
  constructor
  · calc (c : ℝ) * q ^ (2 * k) * s = q * q ^ (2 * k) * (c * s / q) := by field_simp
      _ ≤ q * q ^ (2 * k) * x := mul_le_mul_of_nonneg_left hlow hqq.le
  · set M : ℝ := 2 ^ m with hM
    have hcq0 : 0 < (c : ℝ) * q ^ (2 * k) := by positivity
    set E : ℝ := M / (c * q ^ (2 * k)) with hE
    have hE0 : 0 < E := by rw [hE, hM]; positivity
    have hE1 : E ≤ 1 := by
      rw [hE, div_le_one hcq0]
      have h1 : (2 : ℝ) ^ m ≤ (c : ℝ) * 4 ^ (L * k) := by exact_mod_cast hm
      have e : (4 : ℝ) ^ (L * k) = q ^ (2 * k) := by
        rw [hq, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      rw [← e, hM]; exact h1
    have hG := G_le_sharp k z hz0 hz8
    rw [← hs] at hG
    have key : 2 * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) + 5 * z * E < E := by
      have hW : 0 < (c : ℝ) * q ^ (2 * k) * q ^ 2 := by positivity
      have hzq : z * q ^ 2 = a * c := by rw [hz]; field_simp
      have hEk : E * (c * q ^ (2 * k)) = M := by rw [hE]; field_simp
      have eqL : (2 * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) + 5 * z * E)
            * (c * q ^ (2 * k) * q ^ 2)
          = 2 * ((catalan (k + 1) : ℝ) * (z * q ^ 2) ^ (k + 1) * c)
            + 5 * (z * q ^ 2) * (E * (c * q ^ (2 * k))) := by ring
      have eqR : E * (c * q ^ (2 * k) * q ^ 2) = M * q ^ 2 := by
        rw [show E * (c * q ^ (2 * k) * q ^ 2) = (E * (c * q ^ (2 * k))) * q ^ 2 by ring, hEk]
      rw [hzq, hEk] at eqL
      refine lt_of_mul_lt_mul_right ?_ hW.le
      rw [eqL, eqR]
      have eB : (catalan (k + 1) : ℝ) * ((a : ℝ) * c) ^ (k + 1) * c
          = catalan (k + 1) * a ^ (k + 1) * c ^ (k + 1 + 1) := by ring
      have hSR : 2 * ((catalan (k + 1) : ℝ) * a ^ (k + 1) * c ^ (k + 1 + 1))
          + 8 * M * (a * c) < M * q ^ 2 := by
        rw [e4, hM]; unfold block at hS; exact_mod_cast hS
      have hac : (0 : ℝ) ≤ M * (a * c) := by rw [hM]; positivity
      rw [eB]
      nlinarith
    have i1 : z * s * E ≤ z * 2 * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hz0) hE0.le
    have i2 : z * E ^ 2 ≤ z * E := by
      have : E ^ 2 ≤ E := by nlinarith
      exact mul_le_mul_of_nonneg_left this hz0
    have hneg : z * (s + E) ^ 2 - (s + E) + 1 < 0 := by
      have e1 : z * (s + E) ^ 2 - (s + E) + 1 = (z * s ^ 2 - s + 1) + 2 * (z * s * E) - E
          + z * E ^ 2 := by ring
      rw [e1]; linarith
    have hp2 : a * (c * (s + E) / q) ^ 2 - q * (c * (s + E) / q) + c < 0 := by
      have : (a : ℝ) * (c * (s + E) / q) ^ 2 - q * (c * (s + E) / q) + c
          = c * (z * (s + E) ^ 2 - (s + E) + 1) := by
        rw [hz]; field_simp
      rw [this]; exact mul_neg_of_pos_of_neg hc' hneg
    have hsum2 : 2 * a * x < q := by
      have : (2 * a : ℝ) * x < 2 * a * 1 := mul_lt_mul_of_pos_left hx1 (by positivity)
      linarith
    have hlt := small_root_lt _ _ _ _ _ hroot ha'.le hsum2 hp2
    calc q * q ^ (2 * k) * x < q * q ^ (2 * k) * (c * (s + E) / q) :=
          mul_lt_mul_of_pos_left hlt hqq
      _ = c * q ^ (2 * k) * s + M := by rw [hE]; field_simp

/-- The displayed integer of the pencil at block `2`: `c`, `c²`, `2c³` side by side. -/
theorem blockY_two (c L : ℕ) :
    blockY 1 c L 2 = c * 4 ^ L * 4 ^ L + c ^ 2 * 4 ^ L + 2 * c ^ 3 := by
  simp [blockY, Finset.sum_range_succ, catalan_zero, catalan_one, catalan_two]
  ring

/-! ## The node -/

/-- One integer `c` passes the band test: if `c` is odd, `c > 1`, and `c`, `c²` have no two
adjacent ones, then `2c³` with its lowest `⌊log₂ c⌋` bits cut off has two adjacent ones, and so
does its successor (the carry from the cut-off bits is at most one). -/
def BandOK (c : ℕ) : Prop :=
  c % 2 = 1 → 1 < c → Free c → Free (c ^ 2) →
    ∀ ε ≤ 1, ¬ Free (2 * c ^ 3 / 2 ^ Nat.log 2 c + ε)

/-- **Open node: the band statement.**  Every `c` passes `BandOK`.

What it gives: `band_hit`, no `11`-free root of `x² - 2^L x + c` for odd `c > 1` with
`20c³ + 8c < 4^L` (exponent `2/3` of the zero range, against `1/2` proved by `cubePencil_hit`).

Evidence (`experiments/ruler_zero/probe12_band.js`, exact integers): among odd `c < 2^24` exactly
`663` have `c` and `c²` free; for each of them the smallest `m` at which `(2c³ >> m) + ε` is free
for some `ε ≤ 1` is at least `1.30 log₂ c` (minimum at `c = 553`, `m = 13`; next `141569`,
`ratio 1.56`), so the statement holds below `2^24` with room (`bandOK_lt` checks it).  Control:
at `m = 0` there is no survivor at all (the cube lemma); `probe12_smallc.js`: the first `c` that
survives some `m` are `9` (`m = 8`) and `17` (`m = 9`), both with ratio about `2`.
`probe14_dfs.js` (the 2-adic tree, exact): all `1141749` odd `c < 2^64` with `c`, `c²` free pass
(control: with the cut at `3m/2 + 3` the test fails at `c = 553`); in Lean, `bandOK_lt_dfs`
(`c < 2^56`).  Heuristic
count of survivors with `c ≈ 2^K`: `2^K (φ/2)^(6K - m)`, which decays for `m < 2.7 K`.

Why it is open: the 2-adic data stops forcing a pair once five or more low bits of `2c³` are
hidden (module docstring), and a top-down tree has more than one choice per bit; a proof has to
couple the top and the bottom digits of `c, c², c³` (Erdős-ternary type).  The general
statement is out of reach of these methods; it marks the frontier (lane E, lap 12). -/
def BandZero : Prop := ∀ c, BandOK c

/-! ## The reduction -/

/-- **The band, from one integer.**  If `c` passes `BandOK`, `c` is odd, `c > 1` and
`20c³ + 8c < 4^L`, then every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
theorem band_hit_of_ok {L c : ℕ} (hok : BandOK c) (hc : c % 2 = 1) (h1 : 1 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  push Not at hno
  have hfree := TopSquare.free_floor hx0.le hx1 hno (5 * L)
  set m := Nat.log 2 c with hm
  have hc0 : c ≠ 0 := by omega
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0
  have hm2 : c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have hc2m : c ≤ 2 * 2 ^ m := by rw [pow_succ] at hm2; omega
  have hc3 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp at hS; omega
    · exact hL
  have h2a : 2 * 1 ≤ 2 ^ L := by
    calc 2 * 1 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  have hmk : 2 ^ m ≤ c * 4 ^ (L * 2) :=
    le_trans hm1 (Nat.le_mul_of_pos_right c (by positivity))
  have hSw : 2 * block 1 c (2 + 1) + 8 * 2 ^ m * (1 * c) < 2 ^ m * 4 ^ L := by
    have hb : block 1 c (2 + 1) = 5 * c ^ 4 := by
      simp [block, catalan_three]
    have e1 : 10 * c ^ 4 ≤ 20 * c ^ 3 * 2 ^ m := by
      calc 10 * c ^ 4 = 10 * c ^ 3 * c := by ring
        _ ≤ 10 * c ^ 3 * (2 * 2 ^ m) := Nat.mul_le_mul_left _ hc2m
        _ = 20 * c ^ 3 * 2 ^ m := by ring
    have e2 : 2 ^ m * (20 * c ^ 3 + 8 * c) < 2 ^ m * 4 ^ L :=
      Nat.mul_lt_mul_of_pos_left hS (by positivity)
    rw [hb]
    calc 2 * (5 * c ^ 4) + 8 * 2 ^ m * (1 * c) = 10 * c ^ 4 + 2 ^ m * (8 * c) := by ring
      _ ≤ 20 * c ^ 3 * 2 ^ m + 2 ^ m * (8 * c) := Nat.add_le_add_right e1 _
      _ = 2 ^ m * (20 * c ^ 3 + 8 * c) := by ring
      _ < 2 ^ m * 4 ^ L := e2
  have hroot1 : ((1 : ℕ) : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
    rw [Nat.cast_one, one_mul]; exact hroot
  obtain ⟨wlo, whi⟩ := floor_window 1 c L 2 m one_pos (by omega) h2a hmk hSw x hx1 hroot1
  have h5 : (2 * 2 + 1) * L = 5 * L := by ring
  rw [h5] at wlo whi
  set N := ⌊(2 : ℝ) ^ (5 * L) * x⌋₊ with hN
  have hN1 : blockY 1 c L 2 ≤ N := Nat.le_floor (by exact_mod_cast wlo)
  have hN2 : N < blockY 1 c L 2 + 2 ^ m :=
    (Nat.floor_lt (by positivity)).2 (by exact_mod_cast whi)
  obtain ⟨T, hT⟩ : ∃ T, N = blockY 1 c L 2 + T := ⟨N - blockY 1 c L 2, by omega⟩
  have hTm : T < 2 ^ m := by omega
  rw [blockY_two] at hT
  -- the three displayed pieces
  have hlow : 2 * c ^ 3 + T < 4 ^ L := by omega
  have hc2 : c ^ 2 < 4 ^ L := by omega
  have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  have h4p : 0 < 4 ^ L := by positivity
  have hNe : N = 4 ^ L * (c * 4 ^ L + c ^ 2) + (2 * c ^ 3 + T) := by rw [hT]; ring
  have hmod1 : N % 4 ^ L = 2 * c ^ 3 + T := by
    rw [hNe, Nat.mul_add_mod, Nat.mod_eq_of_lt hlow]
  have hdiv1 : N / 4 ^ L = c * 4 ^ L + c ^ 2 := by
    rw [hNe, Nat.mul_add_div h4p, Nat.div_eq_of_lt hlow, add_zero]
  have hmod2 : (N / 4 ^ L) % 4 ^ L = c ^ 2 := by
    rw [hdiv1, show c * 4 ^ L + c ^ 2 = 4 ^ L * c + c ^ 2 by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hc2]
  have hdiv2 : N / 4 ^ L / 4 ^ L = c := by
    rw [hdiv1, show c * 4 ^ L + c ^ 2 = 4 ^ L * c + c ^ 2 by ring, Nat.mul_add_div h4p,
      Nat.div_eq_of_lt hc2, add_zero]
  have fC : Free c := by
    have := (hfree.div (2 * L)).div (2 * L)
    rwa [← h4, hdiv2] at this
  have fC2 : Free (c ^ 2) := by
    have := (hfree.div (2 * L)).mod (2 * L)
    rwa [← h4, hmod2] at this
  have fLow : Free (2 * c ^ 3 + T) := by
    have := hfree.mod (2 * L)
    rwa [← h4, hmod1] at this
  -- cut off the lowest `m` bits
  have hpm : 0 < 2 ^ m := by positivity
  set A := 2 * c ^ 3 with hA
  have hsplit : A + T = 2 ^ m * (A / 2 ^ m) + (A % 2 ^ m + T) := by
    have := Nat.div_add_mod A (2 ^ m); omega
  have hcut : (A + T) / 2 ^ m = A / 2 ^ m + (A % 2 ^ m + T) / 2 ^ m := by
    rw [hsplit, Nat.mul_add_div hpm]
  have hε : (A % 2 ^ m + T) / 2 ^ m ≤ 1 := by
    have h1' : A % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpm
    have : (A % 2 ^ m + T) / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpm]; omega
    omega
  have fCut : Free (A / 2 ^ m + (A % 2 ^ m + T) / 2 ^ m) := by
    rw [← hcut]; exact fLow.div m
  exact hok hc h1 fC fC2 _ hε fCut

/-- **Conditional band theorem.**  Under `BandZero`, the pencil `x² - 2^L x + c` has no
`11`-free root in `(0,1)` for odd `c > 1` with `20c³ + 8c < 4^L`. -/
@[blueprint (title := "BandZero gives zero exceptions on x^2 - 2^L x + c for odd c, 20c^3 + 8c < 4^L")]
theorem band_hit (h : BandZero) {L c : ℕ} (hc : c % 2 = 1) (h1 : 1 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 :=
  band_hit_of_ok (h c) hc h1 hS x hx0 hx1 hroot

/-! ## The node below `2^24`: a finite check -/

/-- The band test for one `c`, as a decision (the conclusion is only evaluated when the
hypotheses hold, so almost every `c` fails fast at `Free c`). -/
def bandB (c : ℕ) : Bool :=
  decide (c % 2 = 1 ∧ 1 < c ∧ Free c ∧ Free (c ^ 2) →
    ¬ Free (2 * c ^ 3 / 2 ^ Nat.log 2 c) ∧ ¬ Free (2 * c ^ 3 / 2 ^ Nat.log 2 c + 1))

theorem bandOK_of_bandB {c : ℕ} (h : bandB c = true) : BandOK c := by
  have h' := of_decide_eq_true h
  intro hc h1 hf hf2 ε hε
  obtain ⟨h0, h1'⟩ := h' ⟨hc, h1, hf, hf2⟩
  interval_cases ε
  · simpa using h0
  · exact h1'

/-- All `c < B` pass. -/
def bandAll : ℕ → Bool
  | 0 => true
  | n + 1 => bandB n && bandAll n

theorem bandAll_sound : ∀ B, bandAll B = true → ∀ c < B, bandB c = true
  | 0, _, c, hc => absurd hc (Nat.not_lt_zero c)
  | B + 1, h, c, hc => by
    simp only [bandAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
    · exact bandAll_sound B h.2 c hc
    · exact h.1

/-- **The certificate**: every `c < 2^24` passes the band test. -/
theorem bandAll_cert : bandAll (2 ^ 24) = true := by
  native_decide

theorem bandOK_lt {c : ℕ} (hc : c < 2 ^ 24) : BandOK c :=
  bandOK_of_bandB (bandAll_sound _ bandAll_cert c hc)

/-- **The band for `L ≤ 37`, unconditionally.**  For `L ≤ 37`, odd `c > 1` and
`20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for odd c, 20c^3 + 8c < 4^L, L <= 37")]
theorem band_hit_small {L c : ℕ} (hL : L ≤ 37) (hc : c % 2 = 1) (h1 : 1 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  have hcB : c < 2 ^ 24 := by
    by_contra hge
    push Not at hge
    have h3 : (2 ^ 24) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hge 3
    have h4 : 4 ^ L ≤ 4 ^ 37 := Nat.pow_le_pow_right (by norm_num) hL
    have : (20 : ℕ) * (2 ^ 24) ^ 3 > 4 ^ 37 := by norm_num
    omega
  exact band_hit_of_ok (bandOK_lt hcB) hc h1 hS x hx0 hx1 hroot

end NormalNumbers.BorelClass.BandZero
