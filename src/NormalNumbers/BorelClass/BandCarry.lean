/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.BandZero
import NormalNumbers.BorelClass.BandTop

/-!
# The band `2^(L/2) ≲ c ≲ 2^(2L/3)`: what the top of the blocks decides

Lane E, lap 13.

`BandZero.BandZero` asks, for odd `c > 1` with `c`, `c²` both `11`-free, for a pair in `2c³` above
its lowest `⌊log₂ c⌋` bits.  This file splits that node by the top of `c`
(`BandTop.NoCarry`: no carry at the top of the cube).

* `bandOK_of_noCarry`: without a carry the band test holds, for every `c`.
* `BandCarry` (**open node**): the band test on the carry class.  `bandZero_iff_carry`:
  `BandZero ↔ BandCarry`, so the open core of the band is the carry class.
* `band_hit_sparse` (unconditional, every `L`): odd `c = 2^m + r` with `5r² ≤ 2^m` and
  `20c³ + 8c < 4^L` has no `11`-free root.  These `c` reach `2^(2L/3)`, past the cube lemma's
  `2^(L/2)`.
* `band_hit_gap` (unconditional, every `L`): odd `c > 1` with `20c³ + 8c < 4^L` whose two highest
  ones are at positions `m > b` with `b + 5 ≤ m` and `3m + b + 5 ≤ 2L` has no `11`-free root.
  Without a carry the pair is at the top of `2c³`; with a carry it is at the top of `5c⁴`, which
  the root still displays below bit `2L` (`BandTop.carry_pair_four`, `floor_window` at `k = 3`).

Why these families are not trivial: the first `11` sits near bit `5L - 3m` or `7L - 4m` of the
root, which is unbounded over the family, and the hypotheses are on the two highest ones of `c`
only (the other bits of `c` are free in `band_hit_gap`).  They are not closed under the shift.

What is not here: the carry class with `3m + b + 5 > 2L`, where the top of `5c⁴` is covered by
the low bits of `2c³`.  There the three constraints `c`, `c²`, top of `c³` do not close from the
top (`experiments/ruler_zero/probe13_toptree.js`: the tree grows by about `1.08` per bit).
-/

namespace NormalNumbers.BorelClass.BandZero

open NormalNumbers Finset
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.BandTop
open NormalNumbers.BorelClass.LacunaryQuadratic (blockY)
open NormalNumbers.BorelClass.LacunarySharp

/-! ## The node, split by the top of `c` -/

/-- Without a carry at the top of the cube, `c` passes the band test (no hypothesis on `c`). -/
theorem bandOK_of_noCarry {c : ℕ} (h : NoCarry c) : BandOK c :=
  fun _ _ _ _ ε hε => noCarry_pair h ε hε

/-- **Open node: the band statement on the carry class.**  Every `c` with a carry at the top of
its cube passes `BandOK`.

Equivalent to `BandZero` (`bandZero_iff_carry`).  The carry class is thin: with
`c = 2^m + 2^b + r'` it forces `r' ≥ 2^b/3 - O(4^b/2^m)`, so `c` starts `1 0^g 1 0 1 0 1 …` with
an alternating run about as long as the gap `g`, or `g ≤ 3`.

Evidence (`experiments/ruler_zero/probe13_cover.js`, `probe13_dfs.js`, exact integers): of the
`8764` odd `c < 2^36` with `c`, `c²` both `11`-free, `8681` have no carry; all `c < 2^40` with
`c`, `c²` free (2-adic tree search, `947606` nodes) pass the band test, the smallest cut ratio
staying `1.44` (`c = 553`).  Control: with three constraints the top-down tree of real `ξ` grows
(`probe13_toptree.js`), so the carry class is not empty as a set of real numbers.
Believed true (as is `BandZero`).

Why it is open: on the carry class the top of `c³` reads `1 0…0 1 0 0 …` and the next pair has to
come from the second-order terms `3ρ² - (2^b - 3r')`, where the top-down tree branches; the fourth
block `5c⁴` settles it (`BandTop.carry_pair_four`) only where its top is displayed
(`band_hit_gap`).  The general statement is out of reach of these methods (lane E, lap 12). -/
def BandCarry : Prop := ∀ c, ¬ NoCarry c → BandOK c

theorem bandZero_of_carry (h : BandCarry) : BandZero := fun c => by
  by_cases hn : NoCarry c
  · exact bandOK_of_noCarry hn
  · exact h c hn

/-- **The open core of the band is the carry class.** -/
@[blueprint (title := "BandZero is equivalent to its restriction to the carry class")]
theorem bandZero_iff_carry : BandZero ↔ BandCarry :=
  ⟨fun h c _ => h c, bandZero_of_carry⟩

/-- An odd `c > 1` is not a power of two. -/
theorem pos_sub_of_odd {c : ℕ} (hc : c % 2 = 1) (h1 : 1 < c) : 0 < c - 2 ^ Nat.log 2 c := by
  by_contra h0
  have hge := Nat.pow_log_le_self 2 (by omega : c ≠ 0)
  have heq : c = 2 ^ Nat.log 2 c := by omega
  have hl : 0 < Nat.log 2 c := Nat.log_pos (by norm_num) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 c = k + 1 := ⟨Nat.log 2 c - 1, by omega⟩
  rw [hk, pow_succ] at heq
  omega

/-- An odd `c = 2^m + r` with `5r² ≤ 2^m` passes the band test. -/
theorem bandOK_of_sparse {c : ℕ} (h5 : 5 * (c - 2 ^ Nat.log 2 c) ^ 2 ≤ 2 ^ Nat.log 2 c) :
    BandOK c := by
  intro hc h1 hf _ ε hε
  exact noCarry_pair (noCarry_of_free_small hf (pos_sub_of_odd hc h1) h5) ε hε

/-- **The band along sparse tops, unconditionally.**  For odd `c = 2^m + r > 1` with `5r² ≤ 2^m`
and `20c³ + 8c < 4^L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for odd c = 2^m + r, 5r^2 <= 2^m, 20c^3 + 8c < 4^L")]
theorem band_hit_sparse {L c : ℕ} (hc : c % 2 = 1) (h1 : 1 < c)
    (h5 : 5 * (c - 2 ^ Nat.log 2 c) ^ 2 ≤ 2 ^ Nat.log 2 c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 :=
  band_hit_of_ok (bandOK_of_sparse h5) hc h1 hS x hx0 hx1 hroot

/-! ## The carry class where the top of `5c⁴` is displayed -/

theorem catalan_four' : catalan 4 = 14 := by
  rw [catalan_eq_centralBinom_div]; decide

/-- The displayed integer of the pencil at block `3`: `c`, `c²`, `2c³`, `5c⁴` side by side. -/
theorem blockY_three (c L : ℕ) :
    blockY 1 c L 3
      = c * 4 ^ L * 4 ^ L * 4 ^ L + c ^ 2 * 4 ^ L * 4 ^ L + 2 * c ^ 3 * 4 ^ L + 5 * c ^ 4 := by
  simp [blockY, Finset.sum_range_succ, catalan_zero, catalan_one, catalan_two, catalan_three]
  ring

/-- **The band where the gap is long enough, unconditionally.**  Let `c > 1` be odd with
`20c³ + 8c < 4^L`, and let `m > b` be the positions of its two highest ones.  If `b + 5 ≤ m` and
`3m + b + 5 ≤ 2L`, every root `x ∈ (0,1)` of `x² - 2^L x + c` has two adjacent ones. -/
@[blueprint (title := "No 11-free root of x^2 - 2^L x + c for odd c with top gap >= 4 and 3m + b + 5 <= 2L")]
theorem band_hit_gap {L c : ℕ} (hc : c % 2 = 1) (h1 : 1 < c)
    (hS : 20 * c ^ 3 + 8 * c < 4 ^ L)
    (hgap : Nat.log 2 (c - 2 ^ Nat.log 2 c) + 5 ≤ Nat.log 2 c)
    (hvis : 3 * Nat.log 2 c + Nat.log 2 (c - 2 ^ Nat.log 2 c) + 5 ≤ 2 * L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hroot : x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_cases hn : NoCarry c
  · exact band_hit_of_ok (bandOK_of_noCarry hn) hc h1 hS x hx0 hx1 hroot
  by_contra hno
  push Not at hno
  -- `c` is free (the band displays it)
  have hFc : Free c := by
    by_contra hnf
    obtain ⟨n, hn'⟩ := band_hit_of_ok (c := c) (fun _ _ hf => absurd hf hnf) hc h1 hS x hx0 hx1
      hroot
    exact hno n hn'
  obtain ⟨r', hcr, h3, hC⟩ := carry_form hFc (pos_sub_of_odd hc h1) hn
  set m := Nat.log 2 c with hm
  set b := Nat.log 2 (c - 2 ^ m) with hb
  have hc0 : c ≠ 0 := by omega
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0
  have hm2 : c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have hfree := TopSquare.free_floor hx0.le hx1 hno (7 * L)
  -- sizes: `M = 2^m ≥ 32`, `Q = 4^L ≥ 32·2^b·M³`
  have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  obtain ⟨e, he⟩ : ∃ e, 2 * L = 3 * m + b + 3 + 2 + e := ⟨2 * L - (3 * m + b + 5), by omega⟩
  have hQ : (4 : ℕ) ^ L = 2 ^ (3 * m + b + 3) * (4 * 2 ^ e) := by
    rw [h4, he, pow_add, pow_add]; ring
  have hp : (2 : ℕ) ^ (3 * m + b + 3) = 8 * 2 ^ b * (2 ^ m * 2 ^ m * 2 ^ m) := by
    have : 3 * m + b + 3 = m + m + m + b + 3 := by ring
    rw [this, pow_add, pow_add, pow_add, pow_add]; ring
  have hμ : (2 : ℕ) ^ (3 * m + b + 1) = 2 * 2 ^ b * 8 ^ m := by
    have : 3 * m + b + 1 = m + m + m + b + 1 := by ring
    rw [this, pow_add, pow_add, pow_add, pow_add, eight_pow_eq]; ring
  have hM32 : 32 ≤ 2 ^ m := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : 0 < 2 ^ b := by positivity
  have hE : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hc2M : c ≤ 2 * 2 ^ m := by rw [pow_succ] at hm2; omega
  -- the window at block `3`
  have hL1 : 1 ≤ L := by omega
  have h2a : 2 * 1 ≤ 2 ^ L := by
    calc 2 * 1 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  have hmk : 2 ^ (3 * m + b + 1) ≤ c * 4 ^ (L * 3) := by
    have h1' : (2 : ℕ) ^ (3 * m + b + 1) ≤ 2 ^ (2 * (L * 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2' : (4 : ℕ) ^ (L * 3) = 2 ^ (2 * (L * 3)) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h2']
    exact le_trans h1' (Nat.le_mul_of_pos_left _ (by omega))
  have hSw : 2 * block 1 c (3 + 1) + 8 * 2 ^ (3 * m + b + 1) * (1 * c)
      < 2 ^ (3 * m + b + 1) * 4 ^ L := by
    have hb4 : block 1 c (3 + 1) = 14 * c ^ 5 := by
      simp [block, catalan_four']
    have hS' := hS
    rw [hQ, hp] at hS'
    rw [hb4, hμ, eight_pow_eq, hQ, hp]
    generalize 2 ^ m = M at *
    generalize 2 ^ b = B at *
    generalize 2 ^ e = E at *
    have hc5 : c ^ 5 ≤ (2 * M) ^ 5 := Nat.pow_le_pow_left hc2M 5
    have hM6 : 32 * (M * M * M * M * M) ≤ M * (M * M * M * M * M) :=
      Nat.mul_le_mul_right _ hM32
    have hBB : M * M * M * M * M * M * 1 ≤ M * M * M * M * M * M * (B * B * E) :=
      Nat.mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos hB hB) hE)
    have h16 : 16 * c ≤ 8 * B * (M * M * M) * (4 * E) := by
      have : 20 * c ^ 3 + 8 * c < 8 * B * (M * M * M) * (4 * E) := hS'
      have hc3 : c ≤ c ^ 3 := by
        calc c = c ^ 1 := (pow_one c).symm
          _ ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h16' : B * (M * M * M) * (16 * c)
        ≤ B * (M * M * M) * (8 * B * (M * M * M) * (4 * E)) := Nat.mul_le_mul_left _ h16
    have hpos : 0 < M * M * M * M * M * M := by positivity
    have e5 : (2 * M) ^ 5 = 32 * (M * M * M * M * M) := by ring
    rw [e5] at hc5
    nlinarith
  have hroot1 : ((1 : ℕ) : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
    rw [Nat.cast_one, one_mul]; exact hroot
  obtain ⟨wlo, whi⟩ := floor_window 1 c L 3 (3 * m + b + 1) one_pos (by omega) h2a hmk hSw x hx1
    hroot1
  have h7 : (2 * 3 + 1) * L = 7 * L := by ring
  rw [h7] at wlo whi
  set N := ⌊(2 : ℝ) ^ (7 * L) * x⌋₊ with hN
  have hN1 : blockY 1 c L 3 ≤ N := Nat.le_floor (by exact_mod_cast wlo)
  have hN2 : N < blockY 1 c L 3 + 2 ^ (3 * m + b + 1) :=
    (Nat.floor_lt (by positivity)).2 (by exact_mod_cast whi)
  obtain ⟨T, hT⟩ : ∃ T, N = blockY 1 c L 3 + T := ⟨N - blockY 1 c L 3, by omega⟩
  have hTm : T ≤ 2 * 2 ^ b * 8 ^ m := by rw [← hμ]; omega
  rw [blockY_three] at hT
  -- the pair at bits `3m+b+3`, `3m+b+4` of `5c⁴ + T`
  have hpair := carry_pair_four m b r' T (by omega) h3 hC hTm
  rw [← hcr] at hpair
  have hNe : N = 2 ^ (3 * m + b + 3)
      * (4 * (2 ^ e * (c * 4 ^ L * 4 ^ L + c ^ 2 * 4 ^ L + 2 * c ^ 3))) + (5 * c ^ 4 + T) := by
    rw [hT]
    have key : ∀ X : ℕ, 4 ^ L * X = 2 ^ (3 * m + b + 3) * (4 * (2 ^ e * X)) := fun X => by
      rw [hQ]; ring
    rw [← key]
    ring
  have hdiv : N / 2 ^ (3 * m + b + 3) % 4 = 3 := by
    rw [hNe, Nat.mul_add_div (by positivity), Nat.mul_add_mod]
    exact hpair
  exact (hfree.div (3 * m + b + 3)).mod_four_ne hdiv

end NormalNumbers.BorelClass.BandZero
