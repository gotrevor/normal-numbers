/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrinomialCoeff
import NormalNumbers.SqrtTwoRoutes.TrinomialFloor
import NormalNumbers.SqrtTwoRoutes.TrinomialDegreeDigits
import NormalNumbers.SqrtTwoRoutes.TrinomialRoot

/-!
# Every binary word in the small root of `X^(2^j) - 4X + 2`, for all large `j`

Read `../../../MAZE.md` (row "Trinomial family: every word in the small root").

Fix a word `w`, `k = |w|`, and take `q = 3^(k+3)`.  The block of the
small root `x_j` read by the coefficient `r = q + 1` is, modulo `D = 2^(2^j + 1)`, the Fuss–Catalan
number `C_(q+1)` (`TrinomialFloor.block_residue`, with `R_mul_C`).  That number is
`2^j c` with `3^a c ≡ 1 (mod 2^L)` (`TrinomialCoeff.coeff_inv`), and the low bits of the `2`-adic
inverse of `3^a` hold every `k`-bit word (`InvWords.inv_words`).

**POSITIVE (one fixed family of bounded height, every word eventually)** (`trinomial_words`,
`root_words` for the canonical root): for
every binary word `w` there is `j₀` such that for every `j ≥ j₀` the polynomial
`X^(2^j) - 4X + 2` has a root `x ∈ [1/2, 1)` whose binary expansion contains `w`.  The coefficients
`1, -4, 2` are fixed; only the degree grows.  Not disjunctivity of any single root: the occurrence
sits near position `(2^j + 1)(q + 1)`, and the word depends on `j` only through `j ≥ j₀`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrinomialWords

open NormalNumbers.SqrtTwoRoutes.TrinomialCoeff

/-- `R C_R = binom(d R, R - 1)`: the quotient form of the Fuss–Catalan number. -/
theorem R_mul_C (d R : ℕ) (hd : 1 ≤ d) (hR : 1 ≤ R) :
    (R : ℤ) * C d R = Nat.choose (d * R) (R - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  unfold C
  rw [Nat.add_sub_cancel]
  have hk : k ≤ d * (k + 1) := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_left _ (by omega))
  have h := Nat.choose_succ_right_eq (d * (k + 1)) k
  have h' : ((d * (k + 1)).choose (k + 1) : ℤ) * ((k : ℤ) + 1)
      = (d * (k + 1)).choose k * ((d : ℤ) * (k + 1) - k) := by
    rw [show (d : ℤ) * (k + 1) - k = ((d * (k + 1) - k : ℕ) : ℤ) by
      push_cast [Nat.cast_sub hk]; ring]
    exact_mod_cast h
  push_cast
  linear_combination h'

theorem two_mul_le_two_pow (j : ℕ) (hj : 1 ≤ j) : 2 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

/-- Digit `i` of `x ∈ [0, 1)` is bit `M - 1 - i` of `⌊x 2^M⌋`. -/
theorem digit_of_floor (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (M i : ℕ) (hi : i + 1 ≤ M) :
    digitOf 2 (Int.fract x) i = ⌊x * 2 ^ M⌋₊ / 2 ^ (M - 1 - i) % 2 := by
  have hfx : Int.fract x = x := Int.fract_eq_self.2 ⟨hx0, hx1⟩
  unfold digitOf
  rw [hfx]
  simp only [Nat.cast_ofNat]
  rw [Int.floor_toNat, ← Nat.floor_div_natCast (x * 2 ^ M) (2 ^ (M - 1 - i))]
  congr 2
  have : (2 : ℝ) ^ M = 2 ^ (i + 1) * 2 ^ (M - 1 - i) := by
    rw [← pow_add]; congr 1; omega
  rw [this]; push_cast
  field_simp

/-- **The explicit core.**  For any `a, J, L` with `3 · 2^|w| < 3^(a-1)`, `3^a - 1 < 2^(J+1)`,
`L > 2 · 3^(a-1) + |w|`, and any `j` with `J + L ≤ j`, `j + L ≤ 2^j + 1`, `8 ≤ 2^j` and the size
inequality of `block_residue` at `r = 3^a`, there is a root `x ∈ [1/2, 1)` of `X^(2^j) - 4X + 2`
in which `w` starts at `M - j - L + p`, `p + |w| < L`, `M = (2^j + 1)(3^a + 1) + 1`. -/
theorem words_core (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (a j J L : ℕ)
    (hq : 3 * 2 ^ w.length < 3 ^ (a - 1)) (hJ : 3 ^ a - 1 < 2 ^ (J + 1)) (hjJL : J + L ≤ j)
    (hL : 2 * 3 ^ (a - 1) + w.length < L) (hjLd : j + L ≤ 2 ^ j + 1) (hd8 : 8 ≤ 2 ^ j)
    (hsize : (1 + (3 ^ a + 2) * 2 ^ j) ^ (3 ^ a + 2) * 2 ^ (3 ^ a + 3) < 2 ^ (2 ^ j + 1)) :
    ∃ x : ℝ, x ^ (2 ^ j) - 4 * x + 2 = 0 ∧ 1 / 2 ≤ x ∧ x < 1 ∧
      ∃ p, p + w.length < L ∧ OccursAt 2 x w ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + p) := by
  set q := 3 ^ a
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
  set d := 2 ^ j
  obtain ⟨z, hz1, hz2, hzd, hz⟩ := TrinomialDegreeDigits.small_branch d hd8
  have hz' : z ^ d = ((2 ^ (d + 1) : ℕ) : ℝ) * (z - 1) := by push_cast; exact hz
  have hres := TrinomialFloor.block_residue d q (by omega) hz' hz1 hz2 hzd hsize
  obtain ⟨c, hc, p, hp, hbits⟩ := coeff_words a j J L w hw hq hJ hjJL hL
  -- the numerator of `block_residue` is `2^j c`
  have hnum : (d * (q + 1)).choose q / (q + 1) = 2 ^ j * c := by
    have h := R_mul_C d (q + 1) (by omega) (by omega)
    rw [hc, Nat.add_sub_cancel] at h
    have h' : (d * (q + 1)).choose q = (q + 1) * (2 ^ j * c) := by exact_mod_cast h.symm
    rw [h', Nat.mul_div_cancel_left _ (by omega)]
  rw [hnum] at hres
  -- the root
  have hzlt : z < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ^ d ≤ z ^ d := pow_le_pow_left₀ (by norm_num) h d
    have : (2 : ℝ) ^ 2 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨z / 2, ?_, by linarith, by linarith, ?_⟩
  · have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    have e : (z / 2) ^ d = z ^ d / 2 ^ d := div_pow z 2 d
    rw [e, hz, pow_succ]
    field_simp
    ring
  -- the occurrence
  set M := (d + 1) * (q + 1) + 1
  have hF : ((2 : ℝ) ^ (d + 1)) ^ (q + 1) * z = z / 2 * 2 ^ M := by
    simp only [M]; rw [← pow_mul, pow_succ]; field_simp
  rw [hF] at hres
  set F := ⌊z / 2 * 2 ^ M⌋₊
  have hML : j + L ≤ M := by
    have : d + 1 ≤ (d + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine ⟨p, hp, fun i hi => ?_⟩
  rw [digit_of_floor (z / 2) (by linarith) (by linarith) M _ (by omega)]
  have he : M - 1 - (M - j - L + p + i) = j + (L - 1 - (p + i)) := by omega
  rw [he, ← bit_mod' F _ (d + 1) (by omega), hres, bit_mod' _ _ (d + 1) (by omega), pow_add,
    Nat.mul_div_mul_left _ _ (by positivity)]
  exact hbits i hi

/-- **POSITIVE (every word in the small root, for all large `j`).** -/
theorem trinomial_words (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∃ x : ℝ, x ^ (2 ^ j) - 4 * x + 2 = 0 ∧ 1 / 2 ≤ x ∧ x < 1 ∧
      ∃ P, OccursAt 2 x w P := by
  set k := w.length
  set a := k + 3
  set q := 3 ^ a
  set J := 2 * a
  set L := 2 * 3 ^ (a - 1) + k + 1
  have hq : 3 * 2 ^ k < 3 ^ (a - 1) := by
    have h1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have h2 : 3 ^ (a - 1) = 9 * 3 ^ k := by
      rw [show a - 1 = 2 + k by omega, pow_add]; norm_num
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hJ : 3 ^ a - 1 < 2 ^ (J + 1) := by
    have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
    have h2 : 2 ^ (J + 1) = 2 * 4 ^ a := by
      rw [pow_succ, show J = 2 * a from rfl, pow_mul]; norm_num; ring
    have : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hLdef : L = 2 * 3 ^ (a - 1) + k + 1 := rfl
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1 (TrinomialFloor.eventually_size (q + 1))
  refine ⟨max (J + L) (max 3 d₀), fun j hj => ?_⟩
  have hjJL : J + L ≤ j := le_trans (le_max_left _ _) hj
  have hj3 : 3 ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hj
  have hjd : d₀ ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hj
  have hd8 : 8 ≤ 2 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj3)
  have hdj : j < 2 ^ j := Nat.lt_two_pow_self
  have hjLd : j + L ≤ 2 ^ j + 1 := by
    have := two_mul_le_two_pow j (by omega); omega
  have hsize := hd₀ (2 ^ j) (le_trans hjd hdj.le)
  obtain ⟨x, hx, hx0, hx1, p, -, hocc⟩ :=
    words_core w hw a j J L hq hJ hjJL (by omega) hjLd hd8 hsize
  exact ⟨x, hx, hx0, hx1, _, hocc⟩

/-- **POSITIVE (the canonical root).**  For every binary word `w`, for all large `j`, the unique
real root in `[0, 1]` of `X^(2^j) - 4X + 2` (`TrinomialRoot.root`, irrational of exact
degree `2^j`) contains `w` in its binary expansion. -/
theorem root_words (w : List ℕ) (hw : ∀ d ∈ w, d < 2) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ hd : 8 ≤ 2 ^ j,
      ∃ P, OccursAt 2 (TrinomialRoot.root (2 ^ j) hd) w P := by
  obtain ⟨j₀, H⟩ := trinomial_words w hw
  refine ⟨j₀, fun j hj hd => ?_⟩
  obtain ⟨x, hx, hx0, hx1, hocc⟩ := H j hj
  rw [← TrinomialRoot.root_unique (2 ^ j) hd ⟨by linarith, by linarith⟩ hx]
  exact hocc

/-- **POSITIVE (effective, the canonical root).**  Explicit
hypotheses, no threshold: for `a, J, L, j` as in `words_core`, every binary word `w` with
`3 · 2^|w| < 3^(a-1)` and `L > 2 · 3^(a-1) + |w|` starts in `TrinomialRoot.root (2^j)` at
`(2^j + 1)(3^a + 1) + 1 - j - L + p` for some `p + |w| < L`. -/
theorem root_words_effective (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (a j J L : ℕ)
    (hq : 3 * 2 ^ w.length < 3 ^ (a - 1)) (hJ : 3 ^ a - 1 < 2 ^ (J + 1)) (hjJL : J + L ≤ j)
    (hL : 2 * 3 ^ (a - 1) + w.length < L) (hjLd : j + L ≤ 2 ^ j + 1) (hd8 : 8 ≤ 2 ^ j)
    (hsize : (1 + (3 ^ a + 2) * 2 ^ j) ^ (3 ^ a + 2) * 2 ^ (3 ^ a + 3) < 2 ^ (2 ^ j + 1)) :
    ∃ p, p + w.length < L ∧
      OccursAt 2 (TrinomialRoot.root (2 ^ j) hd8) w
        ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + p) := by
  obtain ⟨x, hx, hx0, hx1, p, hp, hocc⟩ := words_core w hw a j J L hq hJ hjJL hL hjLd hd8 hsize
  rw [← TrinomialRoot.root_unique (2 ^ j) hd8 ⟨by linarith, by linarith⟩ hx]
  exact ⟨p, hp, hocc⟩

/-! ## Frequencies -/

/-- **The digit core.**  Under the hypotheses of `words_core` (with `1 ≤ a`, `1 ≤ L`), there are
a root `x ∈ [1/2, 1)` and `t < 3^a` prime to `3` such that digit `B + i` of `x` is digit `i` of
`t / 3^a` for every `i < L - 1`, `B = (2^j + 1)(3^a + 1) + 1 - j - L`. -/
theorem digits_core (a j J L : ℕ) (ha : 1 ≤ a) (hL1 : 1 ≤ L) (hJ : 3 ^ a - 1 < 2 ^ (J + 1))
    (hjJL : J + L ≤ j) (hjLd : j + L ≤ 2 ^ j + 1) (hd8 : 8 ≤ 2 ^ j)
    (hsize : (1 + (3 ^ a + 2) * 2 ^ j) ^ (3 ^ a + 2) * 2 ^ (3 ^ a + 3) < 2 ^ (2 ^ j + 1)) :
    ∃ x : ℝ, x ^ (2 ^ j) - 4 * x + 2 = 0 ∧ 1 / 2 ≤ x ∧ x < 1 ∧
      ∃ t, t < 3 ^ a ∧ Nat.Coprime t 3 ∧ ∀ i, i + 1 < L →
        digitOf 2 (Int.fract x) ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + i)
          = digitOf 2 (Int.fract ((t : ℝ) / 3 ^ a)) i := by
  set q := 3 ^ a
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
  set d := 2 ^ j
  obtain ⟨z, hz1, hz2, hzd, hz⟩ := TrinomialDegreeDigits.small_branch d hd8
  have hz' : z ^ d = ((2 ^ (d + 1) : ℕ) : ℝ) * (z - 1) := by push_cast; exact hz
  have hres := TrinomialFloor.block_residue d q (by omega) hz' hz1 hz2 hzd hsize
  obtain ⟨c, hc, hinv⟩ := coeff_inv a j J L hJ hjJL
  have h1 : 1 % 2 ^ L = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  have hN : 3 ^ a * (c % 2 ^ L) % 2 ^ L = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hinv, h1]
  obtain ⟨t, htq, ht3, hdig⟩ := InvWords.inv_digits a L (c % 2 ^ L) ha hL1
    (Nat.mod_lt _ (by positivity)) hN
  have hnum : (d * (q + 1)).choose q / (q + 1) = 2 ^ j * c := by
    have h := R_mul_C d (q + 1) (by omega) (by omega)
    rw [hc, Nat.add_sub_cancel] at h
    have h' : (d * (q + 1)).choose q = (q + 1) * (2 ^ j * c) := by exact_mod_cast h.symm
    rw [h', Nat.mul_div_cancel_left _ (by omega)]
  rw [hnum] at hres
  have hzlt : z < 2 := by
    by_contra h; push Not at h
    have : (2 : ℝ) ^ d ≤ z ^ d := pow_le_pow_left₀ (by norm_num) h d
    have : (2 : ℝ) ^ 2 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨z / 2, ?_, by linarith, by linarith, t, htq, ht3, fun i hi => ?_⟩
  · have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    have e : (z / 2) ^ d = z ^ d / 2 ^ d := div_pow z 2 d
    rw [e, hz, pow_succ]
    field_simp
    ring
  set M := (d + 1) * (q + 1) + 1
  have hF : ((2 : ℝ) ^ (d + 1)) ^ (q + 1) * z = z / 2 * 2 ^ M := by
    simp only [M]; rw [← pow_mul, pow_succ]; field_simp
  rw [hF] at hres
  set F := ⌊z / 2 * 2 ^ M⌋₊
  have hML : j + L ≤ M := by
    have : d + 1 ≤ (d + 1) * (q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [digit_of_floor (z / 2) (by linarith) (by linarith) M _ (by omega), hdig i hi]
  have he : M - 1 - (M - j - L + i) = j + (L - 1 - i) := by omega
  rw [he, ← bit_mod' F _ (d + 1) (by omega), hres, bit_mod' _ _ (d + 1) (by omega), pow_add,
    Nat.mul_div_mul_left _ _ (by positivity), bit_mod' c _ L (by omega)]

open Classical in
/-- **POSITIVE (frequencies in one window of the canonical root, effective).**  Under the explicit
hypotheses (now with `L > 2 · 3^(a-1) + |w|`), the number `k` of starts `v < 2 · 3^(a-1)` at which
`w` occurs in `TrinomialRoot.root (2^j)` at `B + v`, `B = (2^j + 1)(3^a + 1) + 1 - j - L`,
satisfies `2 · 3^(a-1) ≤ 2^|w| (k + 6)` and `2^|w| k ≤ 2 (3^(a-1) + 4 · 2^|w|)`: every word of
length `|w|` has count `2 · 3^(a-1) / 2^|w| ± 8` in the same window. -/
theorem root_freq_effective (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (a j J L : ℕ) (ha : 1 ≤ a)
    (hJ : 3 ^ a - 1 < 2 ^ (J + 1)) (hjJL : J + L ≤ j) (hL : 2 * 3 ^ (a - 1) + w.length < L)
    (hjLd : j + L ≤ 2 ^ j + 1) (hd8 : 8 ≤ 2 ^ j)
    (hsize : (1 + (3 ^ a + 2) * 2 ^ j) ^ (3 ^ a + 2) * 2 ^ (3 ^ a + 3) < 2 ^ (2 ^ j + 1)) :
    2 * 3 ^ (a - 1) ≤ 2 ^ w.length * (((Finset.range (2 * 3 ^ (a - 1))).filter fun v =>
        OccursAt 2 (TrinomialRoot.root (2 ^ j) hd8) w
          ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + v)).card + 6) ∧
    2 ^ w.length * ((Finset.range (2 * 3 ^ (a - 1))).filter fun v =>
        OccursAt 2 (TrinomialRoot.root (2 ^ j) hd8) w
          ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + v)).card
      ≤ 2 * (3 ^ (a - 1) + 4 * 2 ^ w.length) := by
  obtain ⟨x, hx, hx0, hx1, t, -, ht3, hdig⟩ :=
    digits_core a j J L ha (by omega) hJ hjJL hjLd hd8 hsize
  rw [← TrinomialRoot.root_unique (2 ^ j) hd8 ⟨by linarith, by linarith⟩ hx]
  have hcongr : ((Finset.range (2 * 3 ^ (a - 1))).filter fun v =>
        OccursAt 2 x w ((2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + v))
      = (Finset.range (2 * 3 ^ (a - 1))).filter fun v => OccursAt 2 ((t : ℝ) / 3 ^ a) w v := by
    refine Finset.filter_congr fun v hv => ?_
    have hv := Finset.mem_range.1 hv
    simp only [OccursAt]
    refine forall_congr' fun i => forall_congr' fun hi => ?_
    rw [show (2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + v + i
        = (2 ^ j + 1) * (3 ^ a + 1) + 1 - j - L + (v + i) by omega, hdig (v + i) (by omega)]
  rw [hcongr]
  exact InvWords.counts_in_period a t ha ht3 w hw

/-! ## Every short word, at logarithmic scale -/

theorem quad_le_two_pow (j : ℕ) (hj : 8 ≤ j) : 2 * j * j + 5 * j + 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; nlinarith

/-- `block_residue`'s size inequality holds at `r = q` whenever `q ≤ j` and `j ≥ 8`. -/
theorem hsize_of (q j : ℕ) (hj : 8 ≤ j) (hq : q ≤ j) :
    (1 + (q + 2) * 2 ^ j) ^ (q + 2) * 2 ^ (q + 3) < 2 ^ (2 ^ j + 1) := by
  have hq2 : q + 2 < 2 ^ j := by
    have := quad_le_two_pow j hj; nlinarith
  have hbase : 1 + (q + 2) * 2 ^ j ≤ 2 ^ (2 * j) := by
    rw [mul_comm 2 j, pow_mul, sq]
    nlinarith [Nat.one_le_two_pow (n := j)]
  have hexp : 2 * j * (q + 2) + (q + 3) < 2 ^ j + 1 := by
    have := quad_le_two_pow j hj
    have : 2 * j * (q + 2) ≤ 2 * j * (j + 2) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  calc (1 + (q + 2) * 2 ^ j) ^ (q + 2) * 2 ^ (q + 3)
      ≤ (2 ^ (2 * j)) ^ (q + 2) * 2 ^ (q + 3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
    _ = 2 ^ (2 * j * (q + 2) + (q + 3)) := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ (2 ^ j + 1) := Nat.pow_lt_pow_right (by norm_num) hexp

/-- **POSITIVE (full subword complexity at scale `log j`).**  For every `j` and every binary word
`w` with `64 · 2^|w| ≤ j`, the canonical root of `X^(2^j) - 4X + 2` contains `w`: one root holds
every binary word of length `≤ log₂ j - 6`. -/
theorem root_words_log (w : List ℕ) (hw : ∀ d ∈ w, d < 2) (j : ℕ) (hj : 64 * 2 ^ w.length ≤ j)
    (hd8 : 8 ≤ 2 ^ j) : ∃ P, OccursAt 2 (TrinomialRoot.root (2 ^ j) hd8) w P := by
  classical
  set k := w.length
  have hex : ∃ b, 3 * 2 ^ k < 3 ^ b := ⟨k + 2, by
    have h1 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_add]; omega⟩
  set b := Nat.find hex
  have hb : 3 * 2 ^ k < 3 ^ b := Nat.find_spec hex
  have hb1 : 1 ≤ b := by
    by_contra h
    have : b = 0 := by omega
    rw [this] at hb
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp at hb
  have hbmin : 3 ^ (b - 1) ≤ 3 * 2 ^ k := by
    have := Nat.find_min hex (show b - 1 < b by omega)
    omega
  have hb9 : 3 ^ b ≤ 9 * 2 ^ k := by
    have : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hbb : b < 3 ^ b := Nat.lt_pow_self (by norm_num)
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hkk : k < 2 ^ k := Nat.lt_two_pow_self
  set a := b + 1
  have hq : 3 * 2 ^ k < 3 ^ (a - 1) := by simpa [a] using hb
  have hqj : 3 ^ a ≤ j := by
    have : 3 ^ a = 3 * 3 ^ b := by rw [pow_succ']
    omega
  have hJ : 3 ^ a - 1 < 2 ^ (2 * a + 1) := by
    have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by norm_num) a
    have h2 : 4 ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
    have h3 : 2 ^ (2 * a) < 2 ^ (2 * a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  set L := 2 * 3 ^ (a - 1) + k + 1
  have hLdef : L = 2 * 3 ^ b + k + 1 := by simp [L, a]
  have hjJL : 2 * a + L ≤ j := by omega
  have hj8 : 8 ≤ j := by omega
  have hjLd : j + L ≤ 2 ^ j + 1 := by
    have := two_mul_le_two_pow j (by omega); omega
  obtain ⟨p, -, hocc⟩ := root_words_effective w hw a j (2 * a) L hq hJ hjJL (by omega) hjLd hd8
    (hsize_of (3 ^ a) j hj8 hqj)
  exact ⟨_, hocc⟩

end NormalNumbers.SqrtTwoRoutes.TrinomialWords
