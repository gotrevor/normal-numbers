/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TangentCrowd

/-!
# Tangent crowding is counted: `TangentCrowd.TangentCrowding` holds

Lane E, laps 26–27; see `TangentCrowd.lean`.

Review lap 26 asked for the decisive count of the tangent-crowded roots: does
it close with the separation count of rationals near the golden-mean set, or does it need a
finer count of rationals near that set?  It needs **neither**: the count closes with no
information about the rational point `p/r` at all.

* `tangent_cross_dvd`, `tangent_cross_ne`, `tangent_sep`: two distinct centres `(p₁, p₂, q)`,
  `(p₁', p₂', q')` on the tangent line at `p/r` have `r² ∣ p₂ q' − p₂' q ≠ 0` (the cross product
  of the two normals is a multiple of the primitive vector `(r², −2pr, p²)`), so
  `|p₂/q − p₂'/q'| ≥ r² / (q q')`: in block `j` the centres of one tangent line are
  `r² / 4^(j+1)` apart.
* `tangent_box_small`: two of them in one sub-box (width `2^h / (16 · 4^j)`) force `4 r² < 2^h`.
  So tangent crowding lives on the rational points of height `r < 2^(h/2 − 1)` only, and a
  sub-box holds at most `2^h / (4 r²) + 1` centres of one tangent line.
* `tangent_dist`: a centre on the tangent line at `p/r` is within `6 · 2^E` sub-boxes of `p/r`,
  `E = ⌈3 (j − h) / 2⌉` (from `D' = s²`, `64 · 2^h s² ≤ 9 q`), so the sub-boxes of the block that
  can carry such a centre and are near the free set number at most `10 fib (E + 6)`
  (`NearZeroCount.card_free_le_of_diam`).
* The count: `(3r + 1)` values of `p`, `(2^h / (4 r²) + 1)` centres per sub-box, `10 fib (E + 6)`
  sub-boxes, `4 + 24 · 4^h / 2^j` roots per centre (`PlaneCentre.centreRoots_ncard_le`).  The sum
  over `r` is harmonic (`sum_div_le`), the sum over the blocks is bounded by `h` times its top
  term (`pow_fib_le`), and `h² 2^h fib (3h/2 + 8) ≤ C fib (3h + 8)` because `φ^(3/2) > 2`
  (`sq_pow_le_fib`: `fib (m + 3) ≥ (21/5) fib m` against `4 (1 + 2/h)²`).
* The three counts of one fibre (fixed `p/r` and block): `centre_fibre_card` (roots per centre),
  `tangent_box_centres` (centres per sub-box, through `card_le_of_sep`), `tangent_boxes_card`
  (sub-boxes), assembled in `tangent_fibre_card` and `tangentCrowded_ncard_le`.
* **`tangentCrowding : TangentCrowd.TangentCrowding`**, and the reductions
  `collinearCrowding_of_transversal`, `sharedCellCount_of_transversal`,
  `equidistributionMark_of_transversal`.

**Margin.**  The exponent of the tangent count is `1 + (3/2) log₂ φ ≈ 2.041` (times `log² H`),
against the target `3 log₂ φ ≈ 2.083`: the argument closes because `log₂ φ > 2/3`, and by nothing
else.  The constant is astronomically large (`640 · 84² · 2^84`, from `sq_pow_le_fib`); only the
exponent is claimed.

**Weight.**  Calibration only (no carry; cannot pass the sibling exponent `3/2`).  After this
module the shared-cell count, hence the ruler's mark `3 log₂ φ`, rests on one node,
`TangentCrowd.TransversalCrowding`.
-/

namespace NormalNumbers.BorelClass.TangentCount

open NormalNumbers
open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.CubicCell
open NormalNumbers.BorelClass.PlaneCentre
open NormalNumbers.BorelClass.TangentCrowd

/-! ## Two centres on one tangent line -/

/-- **The cross product of two centres of one tangent line.**  If `(p₁, p₂, q)` and
`(p₁', p₂', q')` are orthogonal to `(r², −2pr, p²)` with `gcd (p, r) = 1`, then
`r² ∣ p₂ q' − p₂' q`. -/
theorem tangent_cross_dvd {p r p₁ p₂ q p₁' p₂' q' : ℤ} (hpr : Int.gcd p r = 1)
    (h : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * q = 0)
    (h' : r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * q' = 0) :
    r ^ 2 ∣ p₂ * q' - p₂' * q := by
  have hdvd : r ^ 2 ∣ p ^ 2 * (p₂ * q' - p₂' * q) :=
    ⟨p₁ * p₂' - p₂ * p₁', by linear_combination p₂ * h' - p₂' * h⟩
  have hcop : IsCoprime (r ^ 2) (p ^ 2) :=
    ((Int.isCoprime_iff_gcd_eq_one.mpr hpr).symm.pow_left).pow_right
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- **Distinct centres of one tangent line have distinct abscissae.** -/
theorem tangent_cross_ne {p r p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ} (hr : r ≠ 0)
    (hq : 0 < q) (hq' : 0 < q')
    (hprim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) (hprim' : Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) = 1)
    (h : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0)
    (h' : r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * (q' : ℤ) = 0)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) : p₂ * (q' : ℤ) - p₂' * (q : ℤ) ≠ 0 := by
  intro h0
  apply hne
  have hB : p₂ * (q' : ℤ) = p₂' * (q : ℤ) := by linarith
  have hA : p₁ * (q' : ℤ) = p₁' * (q : ℤ) := by
    have h1 : r ^ 2 * (p₁ * (q' : ℤ) - p₁' * (q : ℤ)) = 0 := by
      linear_combination (q' : ℤ) * h - (q : ℤ) * h' + 2 * p * r * h0
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hr)
    linarith
  -- `q ∣ q'` and `q' ∣ q` from primitivity
  have d1 : (q : ℤ) ∣ (q' : ℤ) := by
    have hg : ((Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) : ℕ) : ℤ) = 1 := by rw [hprim]; rfl
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (Int.gcd p₂ (q : ℤ) : ℤ) = p₂ * u + (q : ℤ) * v :=
      ⟨_, _, Int.gcd_eq_gcd_ab p₂ q⟩
    obtain ⟨u', v', huv'⟩ : ∃ u' v' : ℤ,
        ((Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) : ℕ) : ℤ) = p₁ * u' + (Int.gcd p₂ (q : ℤ) : ℤ) * v' :=
      ⟨_, _, Int.gcd_eq_gcd_ab p₁ _⟩
    rw [hg, huv] at huv'
    refine ⟨p₁' * u' + p₂' * u * v' + (q' : ℤ) * v * v', ?_⟩
    linear_combination (q' : ℤ) * huv' + u' * hA + u * v' * hB
  have d2 : (q' : ℤ) ∣ (q : ℤ) := by
    have hg : ((Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) : ℕ) : ℤ) = 1 := by rw [hprim']; rfl
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (Int.gcd p₂' (q' : ℤ) : ℤ) = p₂' * u + (q' : ℤ) * v :=
      ⟨_, _, Int.gcd_eq_gcd_ab p₂' q'⟩
    obtain ⟨u', v', huv'⟩ : ∃ u' v' : ℤ,
        ((Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) : ℕ) : ℤ) =
          p₁' * u' + (Int.gcd p₂' (q' : ℤ) : ℤ) * v' :=
      ⟨_, _, Int.gcd_eq_gcd_ab p₁' _⟩
    rw [hg, huv] at huv'
    refine ⟨p₁ * u' + p₂ * u * v' + (q : ℤ) * v * v', ?_⟩
    linear_combination (q : ℤ) * huv' - u' * hA - u * v' * hB
  have hqq : q = q' := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp d1)
    (Int.natCast_dvd_natCast.mp d2)
  subst hqq
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : p₁ = p₁' := by
    have : (q : ℤ) * (p₁ - p₁') = 0 := by linear_combination hA
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  have e2 : p₂ = p₂' := by
    have : (q : ℤ) * (p₂ - p₂') = 0 := by linear_combination hB
    have := (mul_eq_zero.mp this).resolve_left hqZ
    linarith
  rw [e1, e2]

/-- **Centres of one tangent line are separated.**  Two distinct centres on the tangent line
at `p/r` have abscissae at least `r² / (q q')` apart. -/
@[blueprint (title := "Two centres on the tangent line at p/r are at least r^2/(q q') apart")]
theorem tangent_sep {p r p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ} (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (hq : 0 < q) (hq' : 0 < q')
    (hprim : Int.gcd p₁ (Int.gcd p₂ (q : ℤ)) = 1) (hprim' : Int.gcd p₁' (Int.gcd p₂' (q' : ℤ)) = 1)
    (h : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0)
    (h' : r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * (q' : ℤ) = 0)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) :
    (r : ℝ) ^ 2 / ((q : ℝ) * q') ≤ |(p₂ : ℝ) / q - (p₂' : ℝ) / q'| := by
  have hdvd := tangent_cross_dvd hpr h h'
  have hnz := tangent_cross_ne hr hq hq' hprim hprim' h h' hne
  have habs : r ^ 2 ≤ |p₂ * (q' : ℤ) - p₂' * (q : ℤ)| :=
    Int.le_of_dvd (abs_pos.mpr hnz) ((dvd_abs _ _).mpr hdvd)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have e : (p₂ : ℝ) / q - (p₂' : ℝ) / q' = ((p₂ * (q' : ℤ) - p₂' * (q : ℤ) : ℤ) : ℝ) / ((q : ℝ) * q') := by
    push_cast
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hqR hq'R)]
  have habsR : (r : ℝ) ^ 2 ≤ |((p₂ * (q' : ℤ) - p₂' * (q : ℤ) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast habs
  gcongr

/-- **The shift of a tangent centre.**  A centre on the tangent line at `p/r` is `p/r + s/q` with
`64 H s² ≤ 9 q` (`tangent_centre`: `D' = s²`). -/
theorem tangent_shift {H : ℕ} {x : ℝ} {p r p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre H x p₁ p₂ q)
    (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (ht : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0) :
    ∃ s : ℤ, (p₂ : ℝ) / q - (p : ℝ) / r = (s : ℝ) / q ∧ 64 * (H : ℝ) * (s : ℝ) ^ 2 ≤ 9 * q := by
  obtain ⟨m, hm, hD⟩ := tangent_centre hr hpr ht
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  refine ⟨p₂ - p * m, ?_, ?_⟩
  · have hmR : (q : ℝ) = r * m := by exact_mod_cast hm
    rw [div_sub_div _ _ hqR.ne' hrR, div_eq_div_iff (mul_ne_zero hqR.ne' hrR) hqR.ne']
    push_cast
    rw [hmR]
    ring
  · have := hc.disc_le
    rw [hD, abs_of_nonneg (sq_nonneg _)] at this
    exact_mod_cast this

/-- **A tangent centre is within `6 · 2^E` sub-boxes of its rational point**, `2E ≥ 3 (j − h)`,
`j` the block of the centre. -/
theorem tangent_dist {h j E : ℕ} {x : ℝ} {p r p₁ p₂ : ℤ} {q : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (ht : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0)
    (hj : Nat.log 2 q = j) (hE : 3 * (j - h) ≤ 2 * E) :
    |(2 : ℝ) ^ (2 * j + 4 - h) * ((p₂ : ℝ) / q) - (2 : ℝ) ^ (2 * j + 4 - h) * ((p : ℝ) / r)| ≤
      6 * 2 ^ E := by
  obtain ⟨s, hs, hs2⟩ := tangent_shift hc hr hpr ht
  obtain ⟨hj1, hj2⟩ := centre_block hc
  rw [hj] at hj1 hj2
  have hq0 : q ≠ 0 := by have := hc.q_large; omega
  have hqj : 2 ^ j ≤ q := by rw [← hj]; exact Nat.pow_log_le_self 2 hq0
  rw [← mul_sub, hs]
  push_cast at hs2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * j + 4 - h) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ h := ⟨_, rfl⟩
  rw [← hK]
  rw [← hb] at hs2
  have hKb : K * b = 16 * a ^ 2 := by
    rw [hK, ha, hb, ← pow_add, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have hab : a ^ 3 ≤ 4 ^ E * b ^ 3 := by
    rw [ha, hb, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb0 : 0 < b := by rw [hb]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have haq : a ≤ q := by rw [ha]; exact_mod_cast hqj
  have hqR : (0 : ℝ) < q := lt_of_lt_of_le ha0 haq
  have key : (K * ((s : ℝ) / q)) ^ 2 ≤ (6 * 2 ^ E) ^ 2 := by
    rw [mul_pow, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1 : K ^ 2 * (s : ℝ) ^ 2 * b ^ 3 ≤ (6 * 2 ^ E) ^ 2 * (q : ℝ) ^ 2 * b ^ 3 := by
      calc K ^ 2 * (s : ℝ) ^ 2 * b ^ 3 = (K * b) ^ 2 * (b * (s : ℝ) ^ 2) := by ring
        _ = 4 * a ^ 4 * (64 * b * (s : ℝ) ^ 2) := by rw [hKb]; ring
        _ ≤ 4 * a ^ 4 * (9 * q) := by gcongr
        _ = 36 * a ^ 3 * (a * q) := by ring
        _ ≤ 36 * (4 ^ E * b ^ 3) * ((q : ℝ) * q) := by gcongr
        _ = (6 * 2 ^ E) ^ 2 * (q : ℝ) ^ 2 * b ^ 3 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    exact le_of_mul_le_mul_right h1 (by positivity)
  exact abs_le_of_sq_le_sq key (by positivity)

/-- **Centres of one tangent line, in sub-box units.**  Two distinct centres of the tangent line
at `p/r` in block `j` are more than `4 r² / 2^h` sub-boxes apart. -/
theorem tangent_sep_scaled {h j : ℕ} {x x' : ℝ} {p r p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hc' : IsCentre (2 ^ h) x' p₁' p₂' q')
    (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (ht : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0)
    (ht' : r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * (q' : ℤ) = 0)
    (hj : Nat.log 2 q = j) (hj' : Nat.log 2 q' = j) (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) :
    4 * (r : ℝ) ^ 2 < 2 ^ h * |(2 : ℝ) ^ (2 * j + 4 - h) * ((p₂ : ℝ) / q) -
      (2 : ℝ) ^ (2 * j + 4 - h) * ((p₂' : ℝ) / q')| := by
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hq0' : 0 < q' := by have := hc'.q_large; omega
  have hsep := tangent_sep hr hpr hq0 hq0' hc.prim hc'.prim ht ht' hne
  obtain ⟨hj1, -⟩ := centre_block hc
  rw [hj] at hj1
  have hlt : q < 2 ^ (j + 1) := by rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) q
  have hlt' : q' < 2 ^ (j + 1) := by rw [← hj']; exact Nat.lt_pow_succ_log_self (by norm_num) q'
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (2 * j + 4 - h) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ h := ⟨_, rfl⟩
  rw [← hK, ← hb, ← mul_sub, abs_mul]
  have hKb : b * K = 16 * a ^ 2 := by
    rw [hK, ha, hb, ← pow_add, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have ha0 : 0 < a := by rw [ha]; positivity
  have hK0 : 0 < K := by rw [hK]; positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq0'
  have hq2 : (q : ℝ) < 2 * a := by
    have : (q : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [ha]; push_cast at this; rw [pow_succ] at this; linarith
  have hq2' : (q' : ℝ) < 2 * a := by
    have : (q' : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt'
    rw [ha]; push_cast at this; rw [pow_succ] at this; linarith
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by
    have : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    positivity
  have hprod : (q : ℝ) * q' < 4 * a ^ 2 := by nlinarith
  have h1 : 4 * (r : ℝ) ^ 2 < 16 * a ^ 2 * ((r : ℝ) ^ 2 / ((q : ℝ) * q')) := by
    rw [mul_div_assoc', lt_div_iff₀ (mul_pos hqR hqR')]
    nlinarith
  calc 4 * (r : ℝ) ^ 2 < 16 * a ^ 2 * ((r : ℝ) ^ 2 / ((q : ℝ) * q')) := h1
    _ ≤ 16 * a ^ 2 * |(p₂ : ℝ) / q - (p₂' : ℝ) / q'| := by gcongr
    _ = b * (|K| * |(p₂ : ℝ) / q - (p₂' : ℝ) / q'|) := by
        rw [abs_of_pos hK0, ← mul_assoc, hKb]

/-- **Two centres of one tangent line in one sub-box force a small denominator**: `4 r² < 2^h`.
So tangent crowding lives on rational points `p/r` with `r < 2^(h/2 − 1)`. -/
@[blueprint (title := "Two centres of the tangent line at p/r in one sub-box force 4 r^2 < 2^h")]
theorem tangent_box_small {h : ℕ} {x x' : ℝ} {p r p₁ p₂ p₁' p₂' : ℤ} {q q' : ℕ}
    (hc : IsCentre (2 ^ h) x p₁ p₂ q) (hc' : IsCentre (2 ^ h) x' p₁' p₂' q')
    (hr : r ≠ 0) (hpr : Int.gcd p r = 1)
    (ht : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0)
    (ht' : r ^ 2 * p₁' + (-2 * p * r) * p₂' + p ^ 2 * (q' : ℤ) = 0)
    (hne : (p₁, p₂, q) ≠ (p₁', p₂', q')) (hk : boxKey h p₂' q' = boxKey h p₂ q) :
    4 * r ^ 2 < 2 ^ h := by
  have h1 := congrArg Prod.fst hk
  have h2 := congrArg Prod.snd hk
  simp only [boxKey] at h1 h2
  rw [h1] at h2
  have hsep := tangent_sep_scaled hc hc' hr hpr ht ht' rfl h1 hne
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor h2
  rw [abs_sub_comm] at hlt
  have hpos : (0 : ℝ) < 2 ^ h := by positivity
  have h3 : 4 * (r : ℝ) ^ 2 < 2 ^ h := by nlinarith
  exact_mod_cast h3

/-- The rational point of a tangent centre of a root in `(0, 1)` lies in `[−1, 2]`. -/
theorem tangent_p_range {H : ℕ} (hH : 1 ≤ H) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {p r p₁ p₂ : ℤ} {q : ℕ} (hc : IsCentre H x p₁ p₂ q) (hr : 0 < r) (hpr : Int.gcd p r = 1)
    (ht : r ^ 2 * p₁ + (-2 * p * r) * p₂ + p ^ 2 * (q : ℤ) = 0) : -r ≤ p ∧ p ≤ 2 * r := by
  obtain ⟨s, hs, hs2⟩ := tangent_shift hc hr.ne' hpr ht
  have hq0 : 0 < q := by have := hc.q_large; omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsq : |(s : ℝ) / q| ≤ 3 / 8 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (s : ℝ)]
  have hcl : |x - (p₂ : ℝ) / q| ≤ 3 / 64 := by
    refine hc.close.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpr' : (p : ℝ) / r = (p₂ : ℝ) / q - (s : ℝ) / q := by linarith
  rw [abs_le] at hsq hcl
  have h1 : -1 < (p : ℝ) / r := by linarith [hsq.1, hsq.2, hcl.1, hcl.2]
  have h2 : (p : ℝ) / r < 2 := by linarith [hsq.1, hsq.2, hcl.1, hcl.2]
  rw [lt_div_iff₀ hrR] at h1
  rw [div_lt_iff₀ hrR] at h2
  constructor
  · have : (-r : ℝ) < p := by linarith
    have : -r < p := by exact_mod_cast this
    omega
  · have : p < 2 * r := by exact_mod_cast h2
    omega

/-- **The data of a tangent-crowded root**: a centre, and a rational point `p/r` with
`4 r² < 2^h` (`tangent_box_small`) and `−r ≤ p ≤ 2r` whose tangent line carries the centre. -/
theorem tangent_data {h : ℕ} {x : ℝ} (hx : x ∈ tangentCrowded h) :
    ∃ D : (ℤ × ℤ × ℕ) × ℤ × ℕ, x ∈ cellRoots (2 ^ h) (3 * h + 6) ∧
      IsCentre (2 ^ h) x D.1.1 D.1.2.1 D.1.2.2 ∧ 0 < D.2.2 ∧ Int.gcd D.2.1 D.2.2 = 1 ∧
      (D.2.2 : ℤ) ^ 2 * D.1.1 + (-2 * D.2.1 * D.2.2) * D.1.2.1 + D.2.1 ^ 2 * (D.1.2.2 : ℤ) = 0 ∧
      4 * D.2.2 ^ 2 < 2 ^ h ∧ -(D.2.2 : ℤ) ≤ D.2.1 ∧ D.2.1 ≤ 2 * (D.2.2 : ℤ) := by
  obtain ⟨hxs, p₁, p₂, q, hc, x', -, p₁', p₂', q', hc', x'', -, p₁'', p₂'', q'', -,
    h1, -, -, hk', -, p, r, hr, hpr, ht, ht', -⟩ := hx
  lift r to ℕ using hr.le
  have hr' : 0 < r := by exact_mod_cast hr
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hsmall := tangent_box_small hc hc' hrZ hpr ht ht' h1 hk'
  obtain ⟨-, hx0, hx1, -, -⟩ := hxs.1
  obtain ⟨hp1, hp2⟩ := tangent_p_range Nat.one_le_two_pow hx0 hx1 hc hr hpr ht
  exact ⟨((p₁, p₂, q), p, r), hxs.1, hc, hr', hpr, ht, by exact_mod_cast hsmall, hp1, hp2⟩

/-! ## Arithmetic of the count -/

/-- **The harmonic sum in dyadic blocks**: `∑_{1 ≤ r < 2^t} ⌊N / r⌋ ≤ t N`. -/
theorem sum_div_le (N : ℕ) : ∀ t : ℕ, ∑ r ∈ Finset.Ico 1 (2 ^ t), N / r ≤ t * N
  | 0 => by simp
  | t + 1 => by
    have ih := sum_div_le N t
    have h1 : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← Finset.sum_Ico_consecutive _ h1 h2]
    have hblock : ∑ r ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), N / r ≤ N := by
      calc ∑ r ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), N / r
          ≤ ∑ _r ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), N / 2 ^ t := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [Finset.mem_Ico] at hr
            exact Nat.div_le_div_left hr.1 (by positivity)
        _ = 2 ^ t * (N / 2 ^ t) := by
            rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
            congr 1
            rw [pow_succ]
            omega
        _ ≤ N := Nat.mul_div_le N (2 ^ t)
    calc ∑ r ∈ Finset.Ico 1 (2 ^ t), N / r + ∑ r ∈ Finset.Ico (2 ^ t) (2 ^ (t + 1)), N / r
        ≤ t * N + N := Nat.add_le_add ih hblock
      _ = (t + 1) * N := by ring

theorem four_fib_le' (m : ℕ) : 4 * Nat.fib (m + 2) ≤ Nat.fib (m + 5) := by
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have e3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have e4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have e5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have h : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  omega

/-- Three steps of Fibonacci gain more than `21/5 > 4.2` (the limit is `φ³ ≈ 4.236`). -/
theorem fib_step (m : ℕ) : 21 * Nat.fib (m + 4) ≤ 5 * Nat.fib (m + 7) := by
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have e3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have e4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have e5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have e6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have e7 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := Nat.fib_add_two
  have h : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_le_fib_succ
  omega

/-- **The blocks do not add up to more than their top term**: with `E n = ⌈3n/2⌉`,
`2^i fib (E n + 6) ≤ 2 fib (E (n + i) + 6)` (two blocks down cost a factor `4` against
`fib (m + 3) ≥ 4 fib m`: this is `φ³ > 4`, i.e. `log₂ φ > 2/3`). -/
theorem pow_fib_le : ∀ i n : ℕ,
    2 ^ i * Nat.fib ((3 * n + 1) / 2 + 6) ≤ 2 * Nat.fib ((3 * (n + i) + 1) / 2 + 6)
  | 0, n => by
    simp only [pow_zero, one_mul, Nat.add_zero]
    omega
  | 1, n => by
    have h : Nat.fib ((3 * n + 1) / 2 + 6) ≤ Nat.fib ((3 * (n + 1) + 1) / 2 + 6) :=
      Nat.fib_mono (by omega)
    rw [pow_one]
    omega
  | i + 2, n => by
    have ih := pow_fib_le i n
    have h4 : 4 * Nat.fib ((3 * (n + i) + 1) / 2 + 6) ≤ Nat.fib ((3 * (n + i) + 1) / 2 + 9) :=
      four_fib_le' ((3 * (n + i) + 1) / 2 + 4)
    have e : (3 * (n + (i + 2)) + 1) / 2 + 6 = (3 * (n + i) + 1) / 2 + 9 := by omega
    calc 2 ^ (i + 2) * Nat.fib ((3 * n + 1) / 2 + 6)
        = 4 * (2 ^ i * Nat.fib ((3 * n + 1) / 2 + 6)) := by ring
      _ ≤ 4 * (2 * Nat.fib ((3 * (n + i) + 1) / 2 + 6)) := Nat.mul_le_mul_left _ ih
      _ = 2 * (4 * Nat.fib ((3 * (n + i) + 1) / 2 + 6)) := by ring
      _ ≤ 2 * Nat.fib ((3 * (n + i) + 1) / 2 + 9) := Nat.mul_le_mul_left _ h4
      _ = 2 * Nat.fib ((3 * (n + (i + 2)) + 1) / 2 + 6) := by rw [e]

/-- **The margin.**  `h² 2^h ≤ C fib (⌈3h/2⌉ + 1)` with `C = 84² 2^84`: the polynomial factor is
absorbed because `fib (m + 3) ≥ (21/5) fib m` beats `4 (1 + 2/h)²` from `h = 82` on. -/
theorem sq_pow_le_fib (h : ℕ) :
    h ^ 2 * 2 ^ h ≤ 84 ^ 2 * 2 ^ 84 * Nat.fib (3 * h + 3 - (3 * h + 4) / 2) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases lt_or_ge h 84 with hlt | hge
    · have h1 : h ^ 2 ≤ 84 ^ 2 := Nat.pow_le_pow_left hlt.le 2
      have h2 : 2 ^ h ≤ 2 ^ 84 := Nat.pow_le_pow_right (by norm_num) hlt.le
      have h3 : 1 ≤ Nat.fib (3 * h + 3 - (3 * h + 4) / 2) := Nat.fib_pos.mpr (by omega)
      calc h ^ 2 * 2 ^ h ≤ 84 ^ 2 * 2 ^ 84 := Nat.mul_le_mul h1 h2
        _ = 84 ^ 2 * 2 ^ 84 * 1 := (mul_one _).symm
        _ ≤ 84 ^ 2 * 2 ^ 84 * Nat.fib (3 * h + 3 - (3 * h + 4) / 2) := Nat.mul_le_mul_left _ h3
    · obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
      have ihk := ih k (by omega)
      obtain ⟨m, hm⟩ : ∃ m, 3 * k + 3 - (3 * k + 4) / 2 = m + 4 :=
        ⟨3 * k + 3 - (3 * k + 4) / 2 - 4, by omega⟩
      have hm' : 3 * (k + 2) + 3 - (3 * (k + 2) + 4) / 2 = m + 7 := by omega
      rw [hm] at ihk
      rw [hm']
      have hs := fib_step m
      have hk82 : 82 ≤ k := by omega
      have hk : 20 * (k + 2) ^ 2 ≤ 21 * k ^ 2 := by
        have := Nat.mul_le_mul_right k hk82
        nlinarith
      obtain ⟨C, hC⟩ : ∃ C, C = 84 ^ 2 * 2 ^ 84 := ⟨_, rfl⟩
      rw [← hC] at ihk ⊢
      have key : 5 * ((k + 2) ^ 2 * 2 ^ (k + 2)) ≤ 5 * (C * Nat.fib (m + 7)) := by
        calc 5 * ((k + 2) ^ 2 * 2 ^ (k + 2)) = 20 * (k + 2) ^ 2 * 2 ^ k := by ring
          _ ≤ 21 * k ^ 2 * 2 ^ k := Nat.mul_le_mul_right _ hk
          _ = 21 * (k ^ 2 * 2 ^ k) := by ring
          _ ≤ 21 * (C * Nat.fib (m + 4)) := Nat.mul_le_mul_left _ ihk
          _ = C * (21 * Nat.fib (m + 4)) := by ring
          _ ≤ C * (5 * Nat.fib (m + 7)) := Nat.mul_le_mul_left _ hs
          _ = 5 * (C * Nat.fib (m + 7)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by norm_num)

/-- **Separated points of one unit interval.**  Points `f P` with one integer part whose
`N`-fold distances exceed `d` number at most `N / d + 1`. -/
theorem card_le_of_sep {ι : Type*} (S : Finset ι) (f : ι → ℝ) (i : ℤ) (N d : ℕ) (hd : 0 < d)
    (hbox : ∀ P ∈ S, ⌊f P⌋ = i)
    (hsep : ∀ P ∈ S, ∀ P' ∈ S, P ≠ P' → (d : ℝ) < N * |f P - f P'|) :
    S.card ≤ N / d + 1 := by
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ, ∀ P, g P = ⌊(N : ℝ) * (f P - i)⌋₊ := ⟨_, fun _ => rfl⟩
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hfrac : ∀ P ∈ S, 0 ≤ f P - i ∧ f P - i < 1 := by
    intro P hP
    have h1 := Int.floor_le (f P)
    have h2 := Int.lt_floor_add_one (f P)
    rw [hbox P hP] at h1 h2
    constructor <;> linarith
  have hmaps : ∀ P ∈ S, g P / d ∈ Finset.range (N / d + 1) := by
    intro P hP
    obtain ⟨h0, h1⟩ := hfrac P hP
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.div_le_div_right ?_
    rw [hg]
    refine Nat.floor_le_of_le ?_
    calc (N : ℝ) * (f P - i) ≤ N * 1 := mul_le_mul_of_nonneg_left h1.le hNn
      _ = N := mul_one _
  have hinj : Set.InjOn (fun P => g P / d) (S : Set ι) := by
    intro P hP P' hP' heq
    by_contra hne
    simp only at heq
    rw [Finset.mem_coe] at hP hP'
    have hs := hsep P hP P' hP' hne
    obtain ⟨h0, h1⟩ := hfrac P hP
    obtain ⟨h0', h1'⟩ := hfrac P' hP'
    have ha0 : 0 ≤ (N : ℝ) * (f P - i) := mul_nonneg hNn h0
    have hb0 : 0 ≤ (N : ℝ) * (f P' - i) := mul_nonneg hNn h0'
    have ha1 := Nat.floor_le ha0
    have ha2 := Nat.lt_floor_add_one ((N : ℝ) * (f P - i))
    have hb1 := Nat.floor_le hb0
    have hb2 := Nat.lt_floor_add_one ((N : ℝ) * (f P' - i))
    rw [← hg] at ha1 ha2 hb1 hb2
    have hm := Nat.div_add_mod (g P) d
    have hm' := Nat.div_add_mod (g P') d
    have hl := Nat.mod_lt (g P) hd
    have hl' := Nat.mod_lt (g P') hd
    rw [heq] at hm
    obtain ⟨t, ht⟩ : ∃ t, t = d * (g P' / d) := ⟨_, rfl⟩
    rw [← ht] at hm hm'
    have hlt1 : g P + 1 ≤ g P' + d := by omega
    have hlt2 : g P' + 1 ≤ g P + d := by omega
    have hlt1R : (g P : ℝ) + 1 ≤ g P' + d := by exact_mod_cast hlt1
    have hlt2R : (g P' : ℝ) + 1 ≤ g P + d := by exact_mod_cast hlt2
    have habs : (N : ℝ) * |f P - f P'| < d := by
      rw [← abs_of_nonneg hNn, ← abs_mul, abs_lt]
      constructor <;> linarith
    linarith
  calc S.card = (S.image fun P => g P / d).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card (by
        intro v hv
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
        exact hmaps P hP)
    _ = N / d + 1 := Finset.card_range _

/-- The count per denominator: `(N / (4r²) + 1)` centres per sub-box times `3r + 1` values of
`p` is at most `2 N / r` once `4 r² < N`. -/
theorem fibre_arith {N r : ℕ} (hr : 1 ≤ r) (hN : 4 * r ^ 2 < N) :
    (N / (4 * r ^ 2) + 1) * (3 * r + 1) ≤ 2 * (N / r) := by
  obtain ⟨X, hX⟩ : ∃ X, X = N / (4 * r ^ 2) := ⟨_, rfl⟩
  rw [← hX]
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.div_pos hN.le (by positivity)
  have hXN : X * (4 * r ^ 2) ≤ N := by rw [hX]; exact Nat.div_mul_le_self N _
  have h1 : 4 * r * X ≤ N / r := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc 4 * r * X * r = X * (4 * r ^ 2) := by ring
      _ ≤ N := hXN
  calc (X + 1) * (3 * r + 1) ≤ (2 * X) * (4 * r) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2 * (4 * r * X) := by ring
    _ ≤ 2 * (N / r) := Nat.mul_le_mul_left _ h1

/-! ## The count of one fibre: fixed `p/r` and block `j` -/

/-- **Roots per centre**, in block `j`: at most `4 + 24 · 4^h / 2^j`
(`PlaneCentre.centreRoots_ncard_le`). -/
theorem centre_fibre_card {h j : ℕ} (V : Finset ℝ) (cen : ℝ → ℤ × ℤ × ℕ) (P : ℤ × ℤ × ℕ)
    (hV : ∀ x ∈ V, IsCentre (2 ^ h) x (cen x).1 (cen x).2.1 (cen x).2.2 ∧
      Nat.log 2 (cen x).2.2 = j) :
    (V.filter fun x => cen x = P).card ≤ 4 + 24 * (2 ^ h) ^ 2 / 2 ^ j := by
  classical
  rcases (V.filter fun x => cen x = P).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; simp
  rw [Finset.mem_filter] at hx₀
  obtain ⟨hx₀V, hx₀P⟩ := hx₀
  obtain ⟨hc₀, hj₀⟩ := hV x₀ hx₀V
  obtain ⟨p₁, p₂, q⟩ := P
  rw [hx₀P] at hc₀ hj₀
  replace hc₀ : IsCentre (2 ^ h) x₀ p₁ p₂ q := hc₀
  replace hj₀ : Nat.log 2 q = j := hj₀
  have hq0 : 0 < q := by have := hc₀.q_large; omega
  have hqj : 2 ^ j ≤ q := by rw [← hj₀]; exact Nat.pow_log_le_self 2 hq0.ne'
  have hfinZ := centreRoots_finite (2 ^ h) p₁ p₂ hq0
  have hZ := centreRoots_ncard_le (2 ^ h) p₁ p₂ hq0 hc₀.prim
  have hsub : ((V.filter fun x => cen x = (p₁, p₂, q) : Finset ℝ) : Set ℝ) ⊆
      {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q} := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxV, hxP⟩ := hx
    have hc := (hV x hxV).1
    rw [hxP] at hc
    exact hc
  have h1 : (V.filter fun x => cen x = (p₁, p₂, q)).card ≤
      {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub hfinZ
  refine h1.trans ?_
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = {x : ℝ | IsCentre (2 ^ h) x p₁ p₂ q}.ncard := ⟨_, rfl⟩
  rw [← hZdef] at hZ ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 24 * (2 ^ h) ^ 2 := ⟨_, rfl⟩
  rw [← hY] at hZ ⊢
  have hZ4 : Z ≤ 4 + Y / q := by
    by_contra hcon
    have h5 : 5 + Y / q ≤ Z := by omega
    have hm := Nat.div_add_mod Y q
    have hlt := Nat.mod_lt Y hq0
    have h6 : (5 + Y / q) * q ≤ Z * q := Nat.mul_le_mul_right q h5
    nlinarith
  have hdiv : Y / q ≤ Y / 2 ^ j := Nat.div_le_div_left hqj (by positivity)
  omega

/-- **Centres per sub-box**, for one tangent line: at most `2^h / (4 r²) + 1`
(`tangent_sep_scaled`). -/
theorem tangent_box_centres {h j : ℕ} {p : ℤ} {r : ℕ} (hr : 0 < r) (hpr : Int.gcd p r = 1)
    (V : Finset ℝ) (cen : ℝ → ℤ × ℤ × ℕ) (i : ℤ)
    (hV : ∀ x ∈ V, IsCentre (2 ^ h) x (cen x).1 (cen x).2.1 (cen x).2.2 ∧
      Nat.log 2 (cen x).2.2 = j ∧
      (r : ℤ) ^ 2 * (cen x).1 + (-2 * p * r) * (cen x).2.1 + p ^ 2 * ((cen x).2.2 : ℤ) = 0 ∧
      (boxKey h (cen x).2.1 (cen x).2.2).2 = i) :
    (V.image cen).card ≤ 2 ^ h / (4 * r ^ 2) + 1 := by
  classical
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  refine card_le_of_sep (V.image cen)
    (fun P => (2 : ℝ) ^ (2 * j + 4 - h) * ((P.2.1 : ℝ) / P.2.2)) i (2 ^ h) (4 * r ^ 2)
    (by positivity) ?_ ?_
  · intro P hP
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨-, hj, -, hb⟩ := hV x hx
    simp only [boxKey] at hb
    rw [hj] at hb
    exact hb
  · intro P hP P' hP' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hP'
    obtain ⟨hcx, hjx, htx, -⟩ := hV x hx
    obtain ⟨hcy, hjy, hty, -⟩ := hV y hy
    have hsep := tangent_sep_scaled hcx hcy hrZ hpr htx hty hjx hjy hne
    push_cast at hsep ⊢
    exact hsep

/-- **Sub-boxes per tangent line and block**: the centres of the tangent line at `p/r` in block
`j` that belong to roots with a free cell occupy at most `10 fib (E + 6)` sub-boxes,
`E = ⌈3 (j − h) / 2⌉` (`tangent_dist`, `PlaneCentre.centre_box`,
`NearZeroCount.card_free_le_of_diam`). -/
theorem tangent_boxes_card {h j : ℕ} {p : ℤ} {r : ℕ} (hr : 0 < r) (hpr : Int.gcd p r = 1)
    (W : Finset ℝ) (cen : ℝ → ℤ × ℤ × ℕ)
    (hW : ∀ x ∈ W, x ∈ cellRoots (2 ^ h) (3 * h + 6) ∧
      IsCentre (2 ^ h) x (cen x).1 (cen x).2.1 (cen x).2.2 ∧ Nat.log 2 (cen x).2.2 = j ∧
      (r : ℤ) ^ 2 * (cen x).1 + (-2 * p * r) * (cen x).2.1 + p ^ 2 * ((cen x).2.2 : ℤ) = 0) :
    (W.image fun x => (boxKey h (cen x).2.1 (cen x).2.2).2).card ≤
      10 * Nat.fib ((3 * (j - h) + 1) / 2 + 6) := by
  classical
  obtain ⟨E, hE⟩ : ∃ E, E = (3 * (j - h) + 1) / 2 := ⟨_, rfl⟩
  rw [← hE]
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have hi0 : ∀ x ∈ W, ∃ i₀ : ℕ, ∃ s : ℤ, Free i₀ ∧ s ∈ Finset.Icc (-2 : ℤ) 2 ∧
      (boxKey h (cen x).2.1 (cen x).2.2).2 = (i₀ : ℤ) + s := by
    intro x hx
    obtain ⟨hxc, hc, -, -⟩ := hW x hx
    obtain ⟨i₀, hi₀, s, hs, hkey⟩ := centre_box hxc hc
    exact ⟨i₀, s, (mem_F.mp hi₀).2, hs, hkey⟩
  choose! i0 sh hfree hsh hkey using hi0
  have hsub : (W.image fun x => (boxKey h (cen x).2.1 (cen x).2.2).2) ⊆
      ((W.image i0) ×ˢ Finset.Icc (-2 : ℤ) 2).image (fun t : ℕ × ℤ => (t.1 : ℤ) + t.2) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_image]
    exact ⟨(i0 x, sh x), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, hsh x hx⟩,
      (hkey x hx).symm⟩
  have hdiam : (W.image i0).card ≤ 2 * Nat.fib (E + 4 + 2) := by
    refine NearZeroCount.card_free_le_of_diam _ (E + 4) ?_ ?_
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact hfree x hx
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨-, hcx, hjx, htx⟩ := hW x hx
      obtain ⟨-, hcy, hjy, hty⟩ := hW y hy
      have hj2 := (centre_block hcx).1
      rw [hjx] at hj2
      have hEj : 3 * (j - h) ≤ 2 * E := by omega
      have hE1 : 1 ≤ E := by omega
      have hdx := tangent_dist hcx hrZ hpr htx hjx hEj
      have hdy := tangent_dist hcy hrZ hpr hty hjy hEj
      have hkx := hkey x hx
      have hky := hkey y hy
      simp only [boxKey] at hkx hky
      rw [hjx] at hkx
      rw [hjy] at hky
      have hsx := hsh x hx
      have hsy := hsh y hy
      rw [Finset.mem_Icc] at hsx hsy
      have fx1 := Int.floor_le ((2 : ℝ) ^ (2 * j + 4 - h) * (((cen x).2.1 : ℝ) / (cen x).2.2))
      have fy2 := Int.lt_floor_add_one
        ((2 : ℝ) ^ (2 * j + 4 - h) * (((cen y).2.1 : ℝ) / (cen y).2.2))
      rw [hkx] at fx1
      rw [hky] at fy2
      rw [abs_le] at hdx hdy
      have h2E : (2 : ℝ) ≤ 2 ^ E := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ E := pow_le_pow_right₀ (by norm_num) hE1
      have hsxR : (-2 : ℝ) ≤ (sh x : ℝ) := by exact_mod_cast hsx.1
      have hsyR : (sh y : ℝ) ≤ 2 := by exact_mod_cast hsy.2
      push_cast at fx1 fy2
      have h16 : (2 : ℝ) ^ (E + 4) = 16 * 2 ^ E := by ring
      have hR : (i0 x : ℝ) < i0 y + 2 ^ (E + 4) := by
        rw [h16]
        linarith [hdx.1, hdx.2, hdy.1, hdy.2]
      exact_mod_cast hR
  calc (W.image fun x => (boxKey h (cen x).2.1 (cen x).2.2).2).card
      ≤ (((W.image i0) ×ˢ Finset.Icc (-2 : ℤ) 2).image
          (fun t : ℕ × ℤ => (t.1 : ℤ) + t.2)).card := Finset.card_le_card hsub
    _ ≤ ((W.image i0) ×ˢ Finset.Icc (-2 : ℤ) 2).card := Finset.card_image_le
    _ = (W.image i0).card * 5 := by rw [Finset.card_product]; rfl
    _ ≤ 2 * Nat.fib (E + 4 + 2) * 5 := Nat.mul_le_mul_right _ hdiam
    _ = 10 * Nat.fib (E + 6) := by ring

/-- **The fibre of one rational point and one block.**  Roots whose centres lie on the tangent
line at `p/r`, in block `j`: at most (roots per centre) × (centres per sub-box) × (sub-boxes). -/
theorem tangent_fibre_card {h j : ℕ} {p : ℤ} {r : ℕ} (hr : 0 < r) (hpr : Int.gcd p r = 1)
    (W : Finset ℝ) (cen : ℝ → ℤ × ℤ × ℕ)
    (hW : ∀ x ∈ W, x ∈ cellRoots (2 ^ h) (3 * h + 6) ∧
      IsCentre (2 ^ h) x (cen x).1 (cen x).2.1 (cen x).2.2 ∧ Nat.log 2 (cen x).2.2 = j ∧
      (r : ℤ) ^ 2 * (cen x).1 + (-2 * p * r) * (cen x).2.1 + p ^ 2 * ((cen x).2.2 : ℤ) = 0) :
    W.card ≤ (4 + 24 * (2 ^ h) ^ 2 / 2 ^ j) * (2 ^ h / (4 * r ^ 2) + 1) *
      (10 * Nat.fib ((3 * (j - h) + 1) / 2 + 6)) := by
  classical
  obtain ⟨box, hbox⟩ : ∃ box : ℝ → ℤ, ∀ x, box x = (boxKey h (cen x).2.1 (cen x).2.2).2 :=
    ⟨_, fun _ => rfl⟩
  have himg : (W.image box).card ≤ 10 * Nat.fib ((3 * (j - h) + 1) / 2 + 6) := by
    have e : W.image box = W.image fun x => (boxKey h (cen x).2.1 (cen x).2.2).2 :=
      Finset.image_congr fun x _ => hbox x
    rw [e]
    exact tangent_boxes_card hr hpr W cen hW
  have hfib : ∀ i ∈ W.image box, (W.filter fun x => box x = i).card ≤
      (4 + 24 * (2 ^ h) ^ 2 / 2 ^ j) * (2 ^ h / (4 * r ^ 2) + 1) := by
    intro i _
    obtain ⟨V, hV⟩ : ∃ V : Finset ℝ, V = W.filter fun x => box x = i := ⟨_, rfl⟩
    rw [← hV]
    have hVmem : ∀ x ∈ V, x ∈ W ∧ box x = i := by
      intro x hx; rw [hV, Finset.mem_filter] at hx; exact hx
    have hcent : (V.image cen).card ≤ 2 ^ h / (4 * r ^ 2) + 1 := by
      refine tangent_box_centres (j := j) hr hpr V cen i fun x hx => ?_
      obtain ⟨hxW, hxi⟩ := hVmem x hx
      obtain ⟨-, hc, hj, ht⟩ := hW x hxW
      exact ⟨hc, hj, ht, by rw [← hbox]; exact hxi⟩
    have hroots : ∀ P ∈ V.image cen, (V.filter fun x => cen x = P).card ≤
        4 + 24 * (2 ^ h) ^ 2 / 2 ^ j := by
      intro P _
      refine centre_fibre_card V cen P fun x hx => ?_
      obtain ⟨-, hc, hj, -⟩ := hW x (hVmem x hx).1
      exact ⟨hc, hj⟩
    exact (Finset.card_le_mul_card_image V _ hroots).trans (Nat.mul_le_mul_left _ hcent)
  exact (Finset.card_le_mul_card_image W _ hfib).trans (Nat.mul_le_mul_left _ himg)

/-! ## The count -/

/-- **The tangent-crowded roots, counted.**  At most
`640 · fib (⌈3(h+1)/2⌉ + 6) · h² 2^h`: the exponent is `1 + (3/2) log₂ φ ≈ 2.041`. -/
theorem tangentCrowded_ncard_le (h : ℕ) :
    (tangentCrowded h).ncard ≤ 640 * (Nat.fib ((3 * h + 4) / 2 + 6) * (h ^ 2 * 2 ^ h)) := by
  classical
  have hfin : (tangentCrowded h).Finite :=
    ((cellRoots_finite _ _).subset (sharedRoots_subset _ _)).subset fun x hx => hx.1
  have hdat : ∀ x ∈ tangentCrowded h, ∃ D : (ℤ × ℤ × ℕ) × ℤ × ℕ,
      x ∈ cellRoots (2 ^ h) (3 * h + 6) ∧
      IsCentre (2 ^ h) x D.1.1 D.1.2.1 D.1.2.2 ∧ 0 < D.2.2 ∧ Int.gcd D.2.1 D.2.2 = 1 ∧
      (D.2.2 : ℤ) ^ 2 * D.1.1 + (-2 * D.2.1 * D.2.2) * D.1.2.1 + D.2.1 ^ 2 * (D.1.2.2 : ℤ) = 0 ∧
      4 * D.2.2 ^ 2 < 2 ^ h ∧ -(D.2.2 : ℤ) ≤ D.2.1 ∧ D.2.1 ≤ 2 * (D.2.2 : ℤ) :=
    fun x hx => tangent_data hx
  choose! dat hdat using hdat
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = hfin.toFinset := ⟨_, rfl⟩
  have hTmem : ∀ x ∈ T, x ∈ tangentCrowded h := by
    intro x hx; rw [hT, Set.Finite.mem_toFinset] at hx; exact hx
  rw [Set.ncard_eq_toFinset_card _ hfin, ← hT]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = Nat.fib ((3 * h + 4) / 2 + 6) := ⟨_, rfl⟩
  rw [← hΦ]
  -- split by the denominator `r`
  have hmaps : (T : Set ℝ).MapsTo (fun x => (dat x).2.2) (Finset.Ico 1 (2 ^ h)) := by
    intro x hx
    obtain ⟨-, -, hr, -, -, hsm, -, -⟩ := hdat x (hTmem x hx)
    rw [Finset.mem_coe, Finset.mem_Ico]
    show 1 ≤ (dat x).2.2 ∧ (dat x).2.2 < 2 ^ h
    have := Nat.le_self_pow (n := 2) (by norm_num) (dat x).2.2
    exact ⟨hr, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hB : ∀ r ∈ Finset.Ico 1 (2 ^ h), (T.filter fun x => (dat x).2.2 = r).card ≤
      640 * Φ * h * (2 ^ h / r) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    obtain ⟨Tr, hTr⟩ : ∃ Tr : Finset ℝ, Tr = T.filter fun x => (dat x).2.2 = r := ⟨_, rfl⟩
    rw [← hTr]
    have hTrmem : ∀ x ∈ Tr, x ∈ T ∧ (dat x).2.2 = r := by
      intro x hx; rw [hTr, Finset.mem_filter] at hx; exact hx
    rcases Tr.eq_empty_or_nonempty with he | ⟨x₁, hx₁⟩
    · rw [he]; simp
    have hsmall : 4 * r ^ 2 < 2 ^ h := by
      obtain ⟨hx₁T, hx₁r⟩ := hTrmem x₁ hx₁
      obtain ⟨-, -, -, -, -, hsm, -, -⟩ := hdat x₁ (hTmem x₁ hx₁T)
      rw [hx₁r] at hsm
      exact hsm
    obtain ⟨key, hkey⟩ : ∃ key : ℝ → ℤ × ℕ,
        ∀ x, key x = ((dat x).2.1, Nat.log 2 (dat x).1.2.2) := ⟨_, fun _ => rfl⟩
    -- the values of `(p, j)`
    have himg : (Tr.image key).card ≤ (3 * r + 1) * h := by
      have hsub : Tr.image key ⊆
          Finset.Icc (-(r : ℤ)) (2 * r) ×ˢ Finset.Icc (h + 2) (2 * h + 1) := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hxT, hxr⟩ := hTrmem x hx
        obtain ⟨-, hc, -, -, -, -, hp1, hp2⟩ := hdat x (hTmem x hxT)
        rw [hxr] at hp1 hp2
        rw [hkey, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hp1, hp2⟩, centre_block hc⟩
      calc (Tr.image key).card
          ≤ (Finset.Icc (-(r : ℤ)) (2 * r) ×ˢ Finset.Icc (h + 2) (2 * h + 1)).card :=
            Finset.card_le_card hsub
        _ = (3 * r + 1) * h := by
            rw [Finset.card_product, Int.card_Icc, Nat.card_Icc]
            congr 1 <;> omega
    -- one fibre
    have hfib : ∀ b ∈ Tr.image key, (Tr.filter fun x => key x = b).card ≤
        320 * Φ * (2 ^ h / (4 * r ^ 2) + 1) := by
      rintro ⟨p, j⟩ hb
      obtain ⟨x₀, hx₀, hx₀k⟩ := Finset.mem_image.mp hb
      rw [hkey] at hx₀k
      obtain ⟨hp₀, hj₀⟩ := Prod.mk.inj hx₀k
      obtain ⟨hx₀T, hx₀r⟩ := hTrmem x₀ hx₀
      obtain ⟨-, hc₀, -, hpr₀, -, -, -, -⟩ := hdat x₀ (hTmem x₀ hx₀T)
      rw [hp₀, hx₀r] at hpr₀
      have hjb := centre_block hc₀
      rw [hj₀] at hjb
      have hfc := tangent_fibre_card (h := h) (j := j) (p := p) hr.1 hpr₀
        (Tr.filter fun x => key x = (p, j)) (fun x => (dat x).1) (by
          intro x hx
          rw [Finset.mem_filter, hkey] at hx
          obtain ⟨hxTr, hxk⟩ := hx
          obtain ⟨hpx, hjx⟩ := Prod.mk.inj hxk
          obtain ⟨hxT, hxr⟩ := hTrmem x hxTr
          obtain ⟨hcell, hc, -, -, ht, -, -, -⟩ := hdat x (hTmem x hxT)
          rw [hpx, hxr] at ht
          exact ⟨hcell, hc, hjx, ht⟩)
      obtain ⟨i, hi⟩ : ∃ i, i = 2 * h + 1 - j := ⟨_, rfl⟩
      have hij : i + j = 2 * h + 1 := by omega
      obtain ⟨R, hR⟩ : ∃ R, R = 4 + 24 * (2 ^ h) ^ 2 / 2 ^ j := ⟨_, rfl⟩
      have hRle : R ≤ 16 * 2 ^ i := by
        have e : 24 * (2 ^ h) ^ 2 = 12 * 2 ^ i * 2 ^ j := by
          have : (2 ^ h) ^ 2 * 2 = 2 ^ i * 2 ^ j := by
            rw [← pow_mul, ← pow_succ, ← pow_add]; congr 1; omega
          nlinarith
        rw [hR, e, Nat.mul_div_cancel _ (by positivity)]
        have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        omega
      have hpf := pow_fib_le i (j - h)
      have eidx : (3 * (j - h + i) + 1) / 2 + 6 = (3 * h + 4) / 2 + 6 := by omega
      rw [eidx, ← hΦ] at hpf
      obtain ⟨Fj, hFj⟩ : ∃ Fj, Fj = Nat.fib ((3 * (j - h) + 1) / 2 + 6) := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ h / (4 * r ^ 2) := ⟨_, rfl⟩
      rw [← hR, ← hFj, ← hX] at hfc
      rw [← hFj] at hpf
      rw [← hX]
      calc (Tr.filter fun x => key x = (p, j)).card ≤ R * (X + 1) * (10 * Fj) := hfc
        _ ≤ (16 * 2 ^ i) * (X + 1) * (10 * Fj) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hRle)
        _ = 160 * (X + 1) * (2 ^ i * Fj) := by ring
        _ ≤ 160 * (X + 1) * (2 * Φ) := Nat.mul_le_mul_left _ hpf
        _ = 320 * Φ * (X + 1) := by ring
    have hcard := (Finset.card_le_mul_card_image Tr _ hfib).trans (Nat.mul_le_mul_left _ himg)
    have hA := fibre_arith hr.1 hsmall
    calc Tr.card ≤ 320 * Φ * (2 ^ h / (4 * r ^ 2) + 1) * ((3 * r + 1) * h) := hcard
      _ = 320 * Φ * h * ((2 ^ h / (4 * r ^ 2) + 1) * (3 * r + 1)) := by ring
      _ ≤ 320 * Φ * h * (2 * (2 ^ h / r)) := Nat.mul_le_mul_left _ hA
      _ = 640 * Φ * h * (2 ^ h / r) := by ring
  calc ∑ r ∈ Finset.Ico 1 (2 ^ h), (T.filter fun x => (dat x).2.2 = r).card
      ≤ ∑ r ∈ Finset.Ico 1 (2 ^ h), 640 * Φ * h * (2 ^ h / r) := Finset.sum_le_sum hB
    _ = 640 * Φ * h * ∑ r ∈ Finset.Ico 1 (2 ^ h), 2 ^ h / r := by rw [Finset.mul_sum]
    _ ≤ 640 * Φ * h * (h * 2 ^ h) := Nat.mul_le_mul_left _ (sum_div_le (2 ^ h) h)
    _ = 640 * (Φ * (h ^ 2 * 2 ^ h)) := by ring

/-- **Tangent crowding is counted**: the node `TangentCrowd.TangentCrowding` holds.  No count of
rationals near the golden-mean set is used. -/
@[blueprint (title := "Tangent-crowded roots number O(fib(3h+8)): the node TangentCrowding holds")]
theorem tangentCrowding : TangentCrowding := by
  refine ⟨640 * (84 ^ 2 * 2 ^ 84), fun h => ?_⟩
  have h1 := tangentCrowded_ncard_le h
  have h2 := sq_pow_le_fib h
  obtain ⟨A, hA⟩ : ∃ A, A = (3 * h + 4) / 2 + 6 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * h + 3 - (3 * h + 4) / 2 := ⟨_, rfl⟩
  rw [← hA] at h1
  rw [← hB] at h2
  have hAB : 3 * h + 8 = (A - 1) + (B - 1) + 1 := by omega
  have hfib : Nat.fib A * Nat.fib B ≤ Nat.fib (3 * h + 8) := by
    rw [hAB, Nat.fib_add]
    have eA : A - 1 + 1 = A := by omega
    have eB : B - 1 + 1 = B := by omega
    rw [eA, eB]
    exact Nat.le_add_left _ _
  obtain ⟨C, hC⟩ : ∃ C, C = 84 ^ 2 * 2 ^ 84 := ⟨_, rfl⟩
  rw [← hC] at h2 ⊢
  calc (tangentCrowded h).ncard ≤ 640 * (Nat.fib A * (h ^ 2 * 2 ^ h)) := h1
    _ ≤ 640 * (Nat.fib A * (C * Nat.fib B)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 640 * C * (Nat.fib A * Nat.fib B) := by ring
    _ ≤ 640 * C * Nat.fib (3 * h + 8) := Nat.mul_le_mul_left _ hfib

/-- **Collinear crowding rests on the transversal lines alone.** -/
@[blueprint (title := "Collinear crowding reduces to transversal crowding")]
theorem collinearCrowding_of_transversal (hR : TransversalCrowding) : CollinearCrowding :=
  collinearCrowding_of_split tangentCrowding hR

/-- **The shared-cell count rests on the transversal lines alone.** -/
theorem sharedCellCount_of_transversal (hR : TransversalCrowding) : SharedCellCount :=
  sharedCellCount_of_split tangentCrowding hR

/-- **The ruler's mark `2.1` rests on the transversal lines alone.** -/
@[blueprint (title := "The ruler's mark 2.1 follows from transversal crowding alone")]
theorem equidistributionMark_of_transversal (hR : TransversalCrowding) :
    ExceptionCount.EquidistributionMark :=
  equidistributionMark_of_cubicCellCount
    (cubicCellCount_of_sharedCellCount (sharedCellCount_of_transversal hR))

end NormalNumbers.BorelClass.TangentCount
