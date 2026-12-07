/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopQueue

/-!
# The top face of the cube lemma: pairs at the top of `c³` and of `5c⁴`

Lane E, lap 13.  Pure `ℕ` arithmetic; the link to the
pencil `x² - 2^L x + c` is in `BandCarry.lean`.

Write `c = 2^m + r` with `r = 2^b + r'`, `r' < 2^b` (so `m`, `b` are the positions of the two
highest ones of `c`).  Then

`c³ = 8^m + 3·2^b·4^m + R`,  `R = 3r'·4^m + 3·2^m r² + r³`.

* `top_pair` (**no carry**): if `R + 2^m ≤ 2^b 4^m`, the bits `2m+b`, `2m+b+1` of `c³` are both
  one, and they stay so when one is added at bit `m - 1` (the carry `ε` of the band).  This is the
  `11` of the factor `3`, read from the top instead of from the bottom (`CubeBlock.odd_cube_pair`
  reads it at the lowest one of `c - 1`).
* `NoCarry c`, `noCarry_pair`: the same in terms of `c` alone (`m = Nat.log 2 c`, …).
* `noCarry_of_free_small`: an `11`-free `c = 2^m + r` with `5r² ≤ 2^m` has no carry.
* `carry_pair_four` (**carry**): if `R + 2^m > 2^b 4^m`, `3r' < 2^b` (which holds when `c` is
  `11`-free) and `b + 5 ≤ m`, then the bits `3m+b+3`, `3m+b+4` of `5c⁴` are both one, and they stay
  so when any `T ≤ 2·2^b·8^m` is added.  Reason: a carry forces `r ≥ (6/5) 2^b`, and
  `20 r ∈ [24, 32)·2^b` reads `11` at its top.

So for a `c` that is not a power of two and whose two highest ones are at least five apart, one
of `c`, `2c³`, `5c⁴` has two adjacent ones **in its top bits**, with no parity hypothesis and no
2-adic information: the first four Catalan blocks of the pencil are over-determined from the top
as well.  For three blocks this fails: the top-down tree of real `ξ ∈ [1, 2)` with `ξ, ξ², ξ³`
all `11`-free grows by about `1.08` per bit (`experiments/ruler_zero/probe13_toptree.js`, exact
interval arithmetic, depth 80; controls: two constraints grow by `1.33`, four die for every gap
`g ≤ 14` by depth 40, and with the multipliers `1, 1, 2, 5` at depth `g + 7`,
`probe13_cattree.js`).
-/

namespace NormalNumbers.BorelClass.BandTop

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopQueue (three_mul_lt_of_free)

theorem four_pow_eq (k : ℕ) : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num

theorem eight_pow_eq (k : ℕ) : (8 : ℕ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := by
  rw [← mul_pow, ← mul_pow]; norm_num

/-! ## No carry: a pair at the top of `c³` -/

/-- **The first-order top lemma.**  For `c = 2^m + 2^b + r'` with `b + 2 ≤ m` and no carry
(`R + 2^m ≤ 2^b 4^m`), the number `2c³ >> m`, with or without a carry `ε ≤ 1` added, has ones at
its bits `m + b + 1` and `m + b + 2`. -/
theorem top_pair (m b r' ε : ℕ) (hb : b + 2 ≤ m)
    (hR : 3 * r' * 4 ^ m + 3 * 2 ^ m * (2 ^ b + r') ^ 2 + (2 ^ b + r') ^ 3 + 2 ^ m
      ≤ 2 ^ b * 4 ^ m)
    (hε : ε ≤ 1) :
    (2 * (2 ^ m + 2 ^ b + r') ^ 3 / 2 ^ m + ε) / 2 ^ (m + b + 1) % 4 = 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = b + 2 + d := ⟨m - (b + 2), by omega⟩
  rw [four_pow_eq] at hR
  have e1 : (2 : ℕ) ^ (b + 2 + d) = 4 * 2 ^ b * 2 ^ d := by rw [pow_add, pow_add]; ring
  have e2 : (2 : ℕ) ^ (b + 2 + d + b + 1) = 8 * 2 ^ b * 2 ^ b * 2 ^ d := by
    rw [pow_add, pow_add, pow_add, pow_add]; ring
  rw [e2]
  rw [e1] at hR ⊢
  have hB : 0 < 2 ^ b := by positivity
  have hE : 0 < 2 ^ d := by positivity
  generalize 2 ^ b = B at *
  generalize 2 ^ d = E at *
  have hBE : 0 < B * E := Nat.mul_pos hB hE
  have hM : 0 < 4 * B * E := by nlinarith
  have hBBE : 0 < B * B * E := Nat.mul_pos (Nat.mul_pos hB hB) hE
  have hD : 0 < 8 * B * B * E := by nlinarith
  rw [← Nat.add_mul_div_right _ _ hM, Nat.div_div_eq_div_mul]
  set S := 2 * (3 * r' * (4 * B * E * (4 * B * E)) + 3 * (4 * B * E) * (B + r') ^ 2
    + (B + r') ^ 3) + ε * (4 * B * E) with hSdef
  have hε' : ε * (4 * B * E) ≤ 1 * (4 * B * E) := Nat.mul_le_mul_right _ hε
  have hS : S < 4 * B * E * (8 * B * B * E) := by
    have e : 4 * B * E * (8 * B * B * E) = 2 * (B * (4 * B * E * (4 * B * E))) := by ring
    rw [e, hSdef]
    linarith
  have hQ : 2 * (4 * B * E + B + r') ^ 3 + ε * (4 * B * E)
      = 4 * B * E * (8 * B * B * E) * (4 * E + 3) + S := by
    rw [hSdef]; ring
  rw [hQ, Nat.mul_add_div (Nat.mul_pos hM hD), Nat.div_eq_of_lt hS]
  omega

/-- `c` has no carry at the top of its cube: with `m = ⌊log₂ c⌋`, `r = c - 2^m > 0`,
`b = ⌊log₂ r⌋`, `r' = r - 2^b`, the remainder `R = 3r'·4^m + 3·2^m r² + r³` of
`c³ = 8^m + 3·2^b·4^m + R` satisfies `R + 2^m ≤ 2^b 4^m`. -/
def NoCarry (c : ℕ) : Prop :=
  0 < c - 2 ^ Nat.log 2 c ∧
    3 * (c - 2 ^ Nat.log 2 c - 2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c)) * 4 ^ Nat.log 2 c
      + 3 * 2 ^ Nat.log 2 c * (c - 2 ^ Nat.log 2 c) ^ 2 + (c - 2 ^ Nat.log 2 c) ^ 3
      + 2 ^ Nat.log 2 c
      ≤ 2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) * 4 ^ Nat.log 2 c

instance : DecidablePred NoCarry := fun c => by unfold NoCarry; infer_instance

/-- **No carry gives the pair of the band**, for both values of the carry `ε`.  No parity and no
`11`-freeness of `c` or `c²` is used. -/
theorem noCarry_pair {c : ℕ} (h : NoCarry c) (ε : ℕ) (hε : ε ≤ 1) :
    ¬ Free (2 * c ^ 3 / 2 ^ Nat.log 2 c + ε) := by
  obtain ⟨hr, hR⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hr
  set m := Nat.log 2 c with hm
  set r := c - 2 ^ m with hrdef
  set b := Nat.log 2 r with hbdef
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0
  have hb1 : 2 ^ b ≤ r := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨r', hr'⟩ : ∃ r', r = 2 ^ b + r' := ⟨r - 2 ^ b, by omega⟩
  have hcr : c = 2 ^ m + 2 ^ b + r' := by omega
  have hr'' : r - 2 ^ b = r' := by omega
  rw [hr'', hr'] at hR
  -- `b + 2 ≤ m` follows from the inequality itself
  have hbm : b + 2 ≤ m := by
    by_contra hlt
    have hmb : m ≤ b + 1 := by omega
    have h2 : (2 : ℕ) ^ m ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) hmb
    have hB : 0 < 2 ^ b := by positivity
    have hM : 0 < 2 ^ m := by positivity
    rw [four_pow_eq] at hR
    have e : (2 : ℕ) ^ (b + 1) = 2 * 2 ^ b := by ring
    rw [e] at h2
    have h3 : 2 ^ b * 2 ^ b ≤ (2 ^ b + r') ^ 2 := by nlinarith
    have h4 : 2 ^ b * (2 ^ m * 2 ^ m) ≤ 2 ^ m * (2 * (2 ^ b * 2 ^ b)) := by
      calc 2 ^ b * (2 ^ m * 2 ^ m) = 2 ^ m * (2 ^ b * 2 ^ m) := by ring
        _ ≤ 2 ^ m * (2 ^ b * (2 * 2 ^ b)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
        _ = 2 ^ m * (2 * (2 ^ b * 2 ^ b)) := by ring
    have h5 : 2 ^ m * (2 ^ b * 2 ^ b) ≤ 2 ^ m * (2 ^ b + r') ^ 2 :=
      Nat.mul_le_mul_left _ h3
    have h6 : 0 < 2 ^ m * (2 ^ b * 2 ^ b) := by positivity
    nlinarith
  intro hf
  have hpair := top_pair m b r' ε hbm hR hε
  rw [← hcr] at hpair
  exact (hf.div (m + b + 1)).mod_four_ne hpair

/-- An `11`-free `c = 2^m + r` with `0 < r` and `5r² ≤ 2^m` has no carry. -/
theorem noCarry_of_free_small {c : ℕ} (hf : Free c) (hr : 0 < c - 2 ^ Nat.log 2 c)
    (h5 : 5 * (c - 2 ^ Nat.log 2 c) ^ 2 ≤ 2 ^ Nat.log 2 c) : NoCarry c := by
  refine ⟨hr, ?_⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hr
  set m := Nat.log 2 c with hm
  set r := c - 2 ^ m with hrdef
  set b := Nat.log 2 r with hbdef
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0
  have hm2 : c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have hb1 : 2 ^ b ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hb2 : r < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  -- `r = c mod 2^m` is free, so `3r < 4·2^b`
  have hrmod : r = c % 2 ^ m := by
    have e : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e] at hm2
    have hlt : r < 2 ^ m := by omega
    rw [Nat.mod_eq_sub_mod hm1, Nat.mod_eq_of_lt hlt]
  have hfr : Free r := by rw [hrmod]; exact hf.mod m
  have h3r : 3 * r < 2 ^ (b + 1 + 1) := three_mul_lt_of_free (b + 1) r hfr hb2
  have e4 : (2 : ℕ) ^ (b + 1 + 1) = 4 * 2 ^ b := by ring
  rw [e4] at h3r
  obtain ⟨r', hr'⟩ : ∃ r', r = 2 ^ b + r' := ⟨r - 2 ^ b, by omega⟩
  have hr'' : r - 2 ^ b = r' := by omega
  rw [hr'']
  have h3r' : 3 * r' + 1 ≤ 2 ^ b := by omega
  rw [four_pow_eq]
  have hM : 0 < 2 ^ m := by positivity
  have hrM : r ≤ 2 ^ m := by
    have : r ≤ r ^ 2 := by nlinarith
    nlinarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith
  -- the three small terms are at most `5·2^m r² ≤ 4^m`
  have t1 : r ^ 3 ≤ 2 ^ m * r ^ 2 := by
    calc r ^ 3 = r * r ^ 2 := by ring
      _ ≤ 2 ^ m * r ^ 2 := Nat.mul_le_mul_right _ hrM
  have t2 : 2 ^ m ≤ 2 ^ m * r ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have t3 : 2 ^ m * (5 * r ^ 2) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ h5
  have t4 : (3 * r' + 1) * (2 ^ m * 2 ^ m) ≤ 2 ^ b * (2 ^ m * 2 ^ m) :=
    Nat.mul_le_mul_right _ h3r'
  nlinarith

/-! ## Carry: a pair at the top of `5c⁴` -/

/-- The carry class in explicit form: an `11`-free `c` that is not a power of two and has a
carry is `2^m + 2^b + r'` with `3r' < 2^b` and `2^b 4^m < R + 2^m`. -/
theorem carry_form {c : ℕ} (hf : Free c) (hr : 0 < c - 2 ^ Nat.log 2 c) (hn : ¬ NoCarry c) :
    ∃ r', c = 2 ^ Nat.log 2 c + 2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) + r' ∧
      3 * r' < 2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) ∧
      2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) * 4 ^ Nat.log 2 c
        < 3 * r' * 4 ^ Nat.log 2 c
          + 3 * 2 ^ Nat.log 2 c * (2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) + r') ^ 2
          + (2 ^ Nat.log 2 (c - 2 ^ Nat.log 2 c) + r') ^ 3 + 2 ^ Nat.log 2 c := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hr
  have hn' := fun h => hn ⟨hr, h⟩
  clear hn
  set m := Nat.log 2 c with hm
  set r := c - 2 ^ m with hrdef
  set b := Nat.log 2 r with hbdef
  have hm1 : 2 ^ m ≤ c := Nat.pow_log_le_self 2 hc0
  have hm2 : c < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) c
  have hb1 : 2 ^ b ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hb2 : r < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
  have hrmod : r = c % 2 ^ m := by
    have e : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e] at hm2
    have hlt : r < 2 ^ m := by omega
    rw [Nat.mod_eq_sub_mod hm1, Nat.mod_eq_of_lt hlt]
  have hfr : Free r := by rw [hrmod]; exact hf.mod m
  have h3r : 3 * r < 2 ^ (b + 1 + 1) := three_mul_lt_of_free (b + 1) r hfr hb2
  have e4 : (2 : ℕ) ^ (b + 1 + 1) = 4 * 2 ^ b := by ring
  rw [e4] at h3r
  obtain ⟨r', hr'⟩ : ∃ r', r = 2 ^ b + r' := ⟨r - 2 ^ b, by omega⟩
  have hr'' : r - 2 ^ b = r' := by omega
  rw [hr'', hr'] at hn'
  exact ⟨r', by omega, by omega, not_le.1 hn'⟩


/-- **The carry case.**  For `c = 2^m + 2^b + r'` with `b + 5 ≤ m`, `3r' < 2^b` and a carry at
the top of the cube (`2^b 4^m < R + 2^m`), the number `5c⁴ + T` has ones at its bits `3m+b+3`
and `3m+b+4`, for every `T ≤ 2·2^b·8^m`. -/
theorem carry_pair_four (m b r' T : ℕ) (hb : b + 5 ≤ m) (h3 : 3 * r' < 2 ^ b)
    (hC : 2 ^ b * 4 ^ m
      < 3 * r' * 4 ^ m + 3 * 2 ^ m * (2 ^ b + r') ^ 2 + (2 ^ b + r') ^ 3 + 2 ^ m)
    (hT : T ≤ 2 * 2 ^ b * 8 ^ m) :
    (5 * (2 ^ m + 2 ^ b + r') ^ 4 + T) / 2 ^ (3 * m + b + 3) % 4 = 3 := by
  have hpow : (2 : ℕ) ^ (3 * m + b + 3) = 8 * 2 ^ b * (2 ^ m * 2 ^ m * 2 ^ m) := by
    have : 3 * m + b + 3 = m + m + m + b + 3 := by ring
    rw [this, pow_add, pow_add, pow_add, pow_add]; ring
  obtain ⟨d, hd⟩ : ∃ d, m = b + 5 + d := ⟨m - (b + 5), by omega⟩
  have hMd : (2 : ℕ) ^ m = 32 * 2 ^ b * 2 ^ d := by rw [hd, pow_add, pow_add]; ring
  rw [four_pow_eq] at hC
  rw [eight_pow_eq] at hT
  rw [hpow]
  have hB : 0 < 2 ^ b := by positivity
  have hE : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  clear hpow hd hb
  generalize 2 ^ m = M at *
  generalize 2 ^ b = B at *
  generalize 2 ^ d = E at *
  have hMB : 32 * B ≤ M := by
    rw [hMd]
    calc 32 * B = 32 * B * 1 := by ring
      _ ≤ 32 * B * E := Nat.mul_le_mul_left _ hE
  have hM : 0 < M := by omega
  obtain ⟨r, hrdef⟩ : ∃ r, r = B + r' := ⟨_, rfl⟩
  have hr43 : 3 * r + 1 ≤ 4 * B := by omega
  have hrM : 24 * r ≤ M := by omega
  have hMM : 0 < M * M := Nat.mul_pos hM hM
  have hMMM : 0 < M * M * M := Nat.mul_pos hMM hM
  have hP : 0 < 8 * B * (M * M * M) := by positivity
  have hBMMM : 0 < B * (M * M * M) := Nat.mul_pos hB hMMM
  have hC' : B * (M * M) < 3 * r' * (M * M) + 3 * M * (r * r) + r * r * r + M := by
    have : 3 * r' * (M * M) + 3 * M * (B + r') ^ 2 + (B + r') ^ 3 + M
        = 3 * r' * (M * M) + 3 * M * (r * r) + r * r * r + M := by rw [hrdef]; ring
    rw [← this]; exact hC
  have c1 : 24 * (r * r) ≤ M * r := by
    calc 24 * (r * r) = (24 * r) * r := by ring
      _ ≤ M * r := Nat.mul_le_mul_right _ hrM
  have c2 : 24 * 24 * (r * r * r) ≤ M * (M * r) := by
    calc 24 * 24 * (r * r * r) = (24 * r) * ((24 * r) * r) := by ring
      _ ≤ M * (M * r) := Nat.mul_le_mul hrM (Nat.mul_le_mul_right _ hrM)
  -- a carry forces `5r ≥ 6B`
  have hlow : 6 * B ≤ 5 * r := by
    by_contra hlt
    have h5 : 5 * r' + 1 ≤ B := by omega
    have hr65 : 5 * r ≤ 6 * B := by omega
    have a2 : M * (24 * (r * r)) ≤ M * (M * r) := Nat.mul_le_mul_left _ c1
    have a4 : M * (M * (5 * r)) ≤ M * (M * (6 * B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr65)
    have a5 : 32 * M ≤ M * M := Nat.mul_le_mul_right _ (by omega)
    have a6 : M * M * 1 ≤ M * M * B := Nat.mul_le_mul_left _ hB
    have a7 : M * M * (5 * r' + 1) ≤ M * M * B := Nat.mul_le_mul_left _ h5
    linarith
  -- the top of `5c⁴`
  have b2 : M * M * (24 * (r * r)) ≤ M * M * (M * r) := Nat.mul_le_mul_left _ c1
  have b3 : M * (24 * 24 * (r * r * r)) ≤ M * (M * (M * r)) := Nat.mul_le_mul_left _ c2
  have b4 : 24 * 24 * 24 * (r * r * r * r) ≤ M * (M * (M * r)) := by
    calc 24 * 24 * 24 * (r * r * r * r) = (24 * r) * ((24 * r) * ((24 * r) * r)) := by ring
      _ ≤ M * (M * (M * r)) :=
          Nat.mul_le_mul hrM (Nat.mul_le_mul hrM (Nat.mul_le_mul_right _ hrM))
  have b5 : M * (M * (M * (3 * r + 1))) ≤ M * (M * (M * (4 * B))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr43))
  have b6 : M * (M * (M * (6 * B))) ≤ M * (M * (M * (5 * r))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlow))
  obtain ⟨S, hS⟩ : ∃ S, 20 * (M * M * M) * r + 30 * (M * M) * (r * r) + 20 * M * (r * r * r)
      + 5 * (r * r * r * r) + T = 8 * B * (M * M * M) * 3 + S :=
    ⟨20 * (M * M * M) * r + 30 * (M * M) * (r * r) + 20 * M * (r * r * r)
      + 5 * (r * r * r * r) + T - 8 * B * (M * M * M) * 3, by
        have : 8 * B * (M * M * M) * 3 ≤ 20 * (M * M * M) * r := by linarith
        omega⟩
  have hSlt : S < 8 * B * (M * M * M) := by linarith
  have hQ : 5 * (M + B + r') ^ 4 + T
      = 8 * B * (M * M * M) * (4 * (5 * E) + 3) + S := by
    have hMr : M + B + r' = M + r := by omega
    have e5 : 5 * (M + r) ^ 4 + T = 5 * (M * M * M * M) + (20 * (M * M * M) * r
        + 30 * (M * M) * (r * r) + 20 * M * (r * r * r) + 5 * (r * r * r * r) + T) := by ring
    have e6 : 5 * (M * M * M * M) = 8 * B * (M * M * M) * (4 * (5 * E)) := by
      have : 5 * (M * M * M * M) = 5 * M * (M * M * M) := by ring
      rw [this]
      conv_lhs => rw [show 5 * M = 5 * (32 * B * E) by rw [hMd]]
      ring
    rw [hMr, e5, hS, e6]; ring
  rw [hQ, Nat.mul_add_div hP, Nat.div_eq_of_lt hSlt]
  omega

end NormalNumbers.BorelClass.BandTop
