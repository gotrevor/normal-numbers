/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopSquare

/-!
# Rows of the top-half square: the mirror of `SquareRate.master`

Lane E, lap 6; see `TopSquare.lean` (the node
`TopJointRate`).

For `X = 2^(n-1) + μ` the top half of `X²` is `2^(n-2) + μ + ⌊μ²/2^n⌋` (`top_split`), so the
real joint tree is `{μ free : μ + ⌊μ²/2^n⌋ free}`: a number plus its own square shifted down.
Read `μ` from the top in rows of `s` bits; row `j` sits at bits `[e, e + s)`, everything above it is
`A = H · 2^(e+s)` (already chosen), the new row is `h`, and `R < 2^e` is what comes below.

* `row_out` (**output row**): row `j` of `W = μ + ⌊μ²/2^n⌋` is `(L + h + κ) mod 2^s`, `κ ≤ 2`, where
  `L` is row `j` of `⌊A²/2^n⌋` (the look-ahead, known from the rows above).  The carry `κ` comes
  from **below** (from `R` and from the part of `μ²` that `h` and `R` add), the mirror of the
  2-adic `out_row`, where it comes from the rows already chosen.
* `row_look` (**next look-ahead**): row `j + 1` of `⌊(A + h 2^e)²/2^n⌋` is
  `(D + ⌊2^(s+1) A h / 2^n⌋ + t) mod 2^s`, `t ≤ 2`, where `D` is row `j + 1` of `⌊A²/2^n⌋`.  The
  multiplier `u = 2^(s+1) A / 2^n` is real (in `[1/2, 2/3]` on the stratum `s = a + 2`,
  `μ < 2^(n-3-a)`), the mirror of the odd `v` of `SquareRate.look_row`.

Exact checks (`experiments/ruler_zero/probe7_rowcheck.py`, 7800 instances, strata `a = 2 … 8`):
`κ ≤ 2` always (`κ = 2` in 4 cases), `t ≤ 1` always; control with `u/2` fails in 40–97% of cases.
-/

namespace NormalNumbers.BorelClass.TopRow

/-- **Top split.** `(2^(n-1) + μ)² / 2^n = 2^(n-2) + μ + μ²/2^n` for `n ≥ 2`. -/
theorem top_split (n μ : ℕ) (hn : 2 ≤ n) :
    (2 ^ (n - 1) + μ) * (2 ^ (n - 1) + μ) / 2 ^ n = 2 ^ (n - 2) + μ + μ * μ / 2 ^ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have e : (2 ^ (k + 2 - 1) + μ) * (2 ^ (k + 2 - 1) + μ)
      = μ * μ + 2 ^ (k + 2) * (2 ^ (k + 2 - 2) + μ) := by
    rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, pow_succ, pow_succ, pow_succ]
    ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity)]
  ring

/-- **Output row.**  With `μ = A + h 2^e + R`, `A = H 2^(e+s)`, `h < 2^s`, `R < 2^e`, and the
smallness `2AB + B² + 2^n ≤ 2^(n+e)` for `B = h 2^e + R`: row `[e, e+s)` of `μ + ⌊μ²/2^n⌋` is
`(L + h + κ) mod 2^s` with `κ ≤ 2` and `L` row `[e, e+s)` of `⌊A²/2^n⌋`. -/
theorem row_out (n e s H h R : ℕ) (hR : R < 2 ^ e)
    (hsmall : 2 * (H * 2 ^ (e + s)) * (h * 2 ^ e + R) + (h * 2 ^ e + R) * (h * 2 ^ e + R) + 2 ^ n
      ≤ 2 ^ (n + e)) :
    ∃ κ ≤ 2,
      ((H * 2 ^ (e + s) + h * 2 ^ e + R) +
          (H * 2 ^ (e + s) + h * 2 ^ e + R) * (H * 2 ^ (e + s) + h * 2 ^ e + R) / 2 ^ n)
        / 2 ^ e % 2 ^ s
      = ((H * 2 ^ (e + s)) * (H * 2 ^ (e + s)) / 2 ^ n / 2 ^ e % 2 ^ s + h + κ) % 2 ^ s := by
  set A := H * 2 ^ (e + s) with hA
  set B := h * 2 ^ e + R with hB
  set PA := A * A / 2 ^ n with hPA
  set PM := (A + B) * (A + B) / 2 ^ n with hPM
  have hn : 0 < 2 ^ n := by positivity
  have he : 0 < 2 ^ e := by positivity
  -- `PM = PA + δ` with `δ < 2^e`
  have hmono : PA ≤ PM := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have hPA1 : A * A < 2 ^ n * (PA + 1) := by
    have := Nat.lt_div_mul_add (a := A * A) hn
    rw [← hPA] at this; linarith [mul_comm (PA) (2 ^ n)]
  have hPM1 : 2 ^ n * PM ≤ (A + B) * (A + B) := by
    have := Nat.div_mul_le_self ((A + B) * (A + B)) (2 ^ n)
    rw [← hPM] at this; linarith [mul_comm PM (2 ^ n)]
  have hsq : (A + B) * (A + B) = A * A + (2 * A * B + B * B) := by ring
  have hδ : 2 ^ n * (PM - PA) < 2 ^ n * 2 ^ e := by
    rw [Nat.mul_sub]
    have h2 : 2 ^ n * 2 ^ e = 2 ^ (n + e) := by rw [pow_add]
    rw [h2]
    have : 2 ^ n * PM < 2 ^ n * PA + 2 ^ (n + e) := by
      rw [hsq] at hPM1
      nlinarith
    omega
  have hδ' : PM - PA < 2 ^ e := Nat.lt_of_mul_lt_mul_left hδ
  -- split `PA = q 2^e + r`
  set δ := PM - PA with hδdef
  set q := PA / 2 ^ e with hq
  set r := PA % 2 ^ e with hr
  have hqr : 2 ^ e * q + r = PA := Nat.div_add_mod PA (2 ^ e)
  have hrlt : r < 2 ^ e := Nat.mod_lt _ he
  have hPMe : PM = PA + δ := by omega
  -- `A / 2^e = H 2^s`
  have hAe : A = (H * 2 ^ s) * 2 ^ e := by rw [hA, pow_add]; ring
  refine ⟨(R + r + δ) / 2 ^ e, ?_, ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred he]
    omega
  · have h1 := Nat.div_add_mod (R + r + δ) (2 ^ e)
    have hW : A + B + PM = (H * 2 ^ s + h + q + (R + r + δ) / 2 ^ e) * 2 ^ e
        + (R + r + δ) % 2 ^ e := by
      have e1 : A + B + PM = H * 2 ^ s * 2 ^ e + h * 2 ^ e + q * 2 ^ e + (R + r + δ) := by
        rw [hAe, hB, hPMe, ← hqr]; ring
      rw [e1]
      conv_lhs => rw [← h1]
      ring
    have hW' : (A + B + PM) / 2 ^ e = H * 2 ^ s + h + q + (R + r + δ) / 2 ^ e := by
      rw [hW, add_comm, Nat.add_mul_div_right _ _ he, Nat.div_eq_of_lt (Nat.mod_lt _ he),
        zero_add]
    have hassoc : A + h * 2 ^ e + R = A + B := by rw [hB]; ring
    rw [hassoc, hW']
    generalize (R + r + δ) / 2 ^ e = κ
    rw [show H * 2 ^ s + h + q + κ = (q + h + κ) + 2 ^ s * H by ring, Nat.add_mul_mod_self_left,
      Nat.add_assoc q, Nat.add_assoc (q % 2 ^ s), Nat.mod_add_mod]

/-- **Next look-ahead.**  With `A = H 2^(e+s)`, `s ≤ e`, and `(h 2^e)² < 2^(n + e - s)`: row
`[e - s, e)` of `⌊(A + h 2^e)²/2^n⌋` is `(D + ⌊2^(s+1) A h / 2^n⌋ + t) mod 2^s` with `t ≤ 2` and `D`
row `[e - s, e)` of `⌊A²/2^n⌋`. -/
theorem row_look (n e s H h : ℕ) (hse : s ≤ e)
    (hX3 : h * 2 ^ e * (h * 2 ^ e) < 2 ^ (n + (e - s))) :
    ∃ t ≤ 2,
      (H * 2 ^ (e + s) + h * 2 ^ e) * (H * 2 ^ (e + s) + h * 2 ^ e) / 2 ^ n / 2 ^ (e - s) % 2 ^ s
      = ((H * 2 ^ (e + s)) * (H * 2 ^ (e + s)) / 2 ^ n / 2 ^ (e - s) % 2 ^ s
          + 2 ^ (s + 1) * (H * 2 ^ (e + s)) * h / 2 ^ n + t) % 2 ^ s := by
  set A := H * 2 ^ (e + s) with hA
  obtain ⟨U, rfl⟩ : ∃ U, e = U + s := ⟨e - s, by omega⟩
  rw [show U + s - s = U by omega] at hX3 ⊢
  set M := 2 ^ (n + U) with hM
  have hMpos : 0 < M := by positivity
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]
  set X1 := A * A
  set X2 := 2 * A * (h * 2 ^ (U + s))
  set X3 := h * 2 ^ (U + s) * (h * 2 ^ (U + s))
  have hsq : (A + h * 2 ^ (U + s)) * (A + h * 2 ^ (U + s)) = X1 + X2 + X3 := by ring
  have hX2 : X2 / M = 2 ^ (s + 1) * A * h / 2 ^ n := by
    have : X2 = (2 ^ (s + 1) * A * h) * 2 ^ U := by
      simp only [X2]; rw [pow_add, pow_succ]; ring
    rw [this, hM, show (2 : ℕ) ^ (n + U) = 2 ^ n * 2 ^ U from pow_add 2 n U,
      Nat.mul_div_mul_right _ _ (show 0 < 2 ^ U by positivity)]
  have d1 := Nat.div_add_mod X1 M
  have d2 := Nat.div_add_mod X2 M
  have m1 := Nat.mod_lt X1 hMpos
  have m2 := Nat.mod_lt X2 hMpos
  refine ⟨(X1 % M + X2 % M + X3) / M, ?_, ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred hMpos]
    omega
  · have key : (X1 + X2 + X3) / M = X1 / M + X2 / M + (X1 % M + X2 % M + X3) / M := by
      have e1 : X1 + X2 + X3 = (X1 % M + X2 % M + X3) + M * (X1 / M + X2 / M) := by
        rw [Nat.mul_add]; omega
      rw [e1, Nat.add_mul_div_left _ _ hMpos]
      ring
    rw [hsq, key, hX2]
    generalize (X1 % M + X2 % M + X3) / M = t
    rw [Nat.add_assoc (X1 / M), Nat.add_assoc (X1 / M % 2 ^ s), Nat.mod_add_mod]

end NormalNumbers.BorelClass.TopRow
