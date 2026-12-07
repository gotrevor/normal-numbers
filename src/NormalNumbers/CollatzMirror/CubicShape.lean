/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.QuadShapeAbs
import NormalNumbers.CollatzMirror.InflectCount

/-!
# The cubic stratum over an abstract shape (lane G, lap 40)

`Cubic7` is the one stratum of the `v = 1` cover with no engine yet, and it recurs at every shift
(`ZoomCancelBounded` at `v − 1`, `RecDeepBounded` at `L + 1`).  This module states its per-pair
ingredients for an **abstract** polynomial, so that one proof serves every shift.

* `shapeAt_scale`: a polynomial with the zoom shape at shift `M` is `3^M` times one with the shape
  at `0`; roots mod `3^{N+M}` of the first are roots mod `3^N` of the second
  (`dvd_eval_scale_iff`).  So the per-pair counting at any shift is the counting at shift `0`.
* `CubicShape G`: the shape at `0` with `3^7 ∣ G_1, G_2` and `v_3 G_3 = 6` (the `Cubic7` stratum).
* `cubicShape_inflForm` (lap-34 leaf (a)): an approximate inflection point `t` exists to any
  precision (`F^{[2]}` has slope valuation exactly `7`), and `G` is in inflection form at `t`.
* `cubic_crit_quadShapeA` (the reduction of lap-34 leaf (b)): at the critical level `m`
  (`G'(t) = 3^{7+2m} w₀`, `3 ∣ w₀ + u`), in the class `s = t + 3^m y + 3^{m+1} z` (`3 ∤ y`) the
  polynomial in `z` has the quadratic-type shape at height `9 + 3m` (`QuadShapeA`), so the abstract
  quadratic-type count `quadShapeA_card_le` applies with `d = m + 2`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### Generic Taylor tools -/

/-- **Truncated Taylor expansion.**  If `d` divides every Hasse derivative of order `≥ n` at `t`,
then `f(t + x)` is its Taylor polynomial of degree `< n` plus `x^n r` with `d ∣ r`. -/
theorem eval_add_taylor_trunc (f : ℤ[X]) (t x : ℤ) (n : ℕ) {d : ℤ}
    (hd : ∀ j, n ≤ j → d ∣ (hasseDeriv j f).eval t) :
    ∃ r : ℤ, d ∣ r ∧
      f.eval (t + x) = ∑ j ∈ range n, (hasseDeriv j f).eval t * x ^ j + x ^ n * r := by
  have hev : f.eval (t + x) = (taylor t f).eval x := by rw [taylor_eval, add_comm]
  have hdeg : (taylor t f).natDegree < n + ((taylor t f).natDegree + 1) := by omega
  rw [hev, eval_eq_sum_range' hdeg, Finset.sum_range_add]
  refine ⟨∑ i ∈ range ((taylor t f).natDegree + 1), (taylor t f).coeff (n + i) * x ^ i,
    Finset.dvd_sum fun i _ => ?_, ?_⟩
  · rw [taylor_coeff]; exact dvd_mul_of_dvd_left (hd _ (by omega)) _
  · congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [taylor_coeff]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring

/-- Hasse derivatives of Hasse derivatives. -/
theorem hasseDeriv_hasseDeriv_eval (j k : ℕ) (f : ℤ[X]) (s : ℤ) :
    (hasseDeriv j (hasseDeriv k f)).eval s = ((j + k).choose j : ℤ) * (hasseDeriv (j + k) f).eval s := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R := ℤ) j k) f
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h
  rw [h, eval_smul, nsmul_eq_mul]

/-- Coefficients of an affine substitution. -/
theorem coeff_comp_affine (G : ℤ[X]) (a b : ℤ) (k : ℕ) :
    (G.comp (C a + C b * X)).coeff k = (hasseDeriv k G).eval a * b ^ k := by
  have h : G.comp (C a + C b * X) = (taylor a G).comp (C b * X) := by
    rw [taylor_apply, comp_assoc]; congr 1; simp [add_comm]
  rw [h, comp_C_mul_X_coeff, taylor_coeff]

/-! ### Scaling a shift away -/

/-- **A shape at shift `M` is `3^M` times a shape at shift `0`.** -/
@[blueprint (title := "A polynomial with the zoom Taylor shape at shift M is 3^M times one with the shape at shift 0")]
theorem shapeAt_scale {M : ℕ} {F : ℤ[X]} (hF : ShapeAt M F) :
    ∃ G : ℤ[X], F = C ((3 : ℤ) ^ M) * G ∧ ShapeAt 0 G := by
  have hC : C ((3 : ℤ) ^ M) ∣ F :=
    (C_dvd_iff_dvd_coeff _ _).2 fun k => dvd_trans (pow_dvd_pow 3 (by omega)) (hF k)
  obtain ⟨G, rfl⟩ := hC
  refine ⟨G, rfl, fun k => ?_⟩
  have := hF k
  rw [coeff_C_mul, pow_add] at this
  rw [zero_add]
  exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ M ≠ 0)).1 this

/-- Roots of the scaled polynomial. -/
theorem dvd_eval_scale_iff (M N : ℕ) (G : ℤ[X]) (s : ℤ) :
    (3 : ℤ) ^ (M + N) ∣ (C ((3 : ℤ) ^ M) * G).eval s ↔ (3 : ℤ) ^ N ∣ G.eval s := by
  rw [eval_mul, eval_C, pow_add]
  exact mul_dvd_mul_iff_left (by positivity)

/-! ### The cubic shape and its inflection form -/

/-- The cubic stratum at shift `0`: the zoom shape with `3^7 ∣ G_1, G_2`, `v_3 G_3 = 6`. -/
def CubicShape (G : ℤ[X]) : Prop :=
  ShapeAt 0 G ∧ (3 : ℤ) ^ 7 ∣ G.coeff 1 ∧ (3 : ℤ) ^ 7 ∣ G.coeff 2 ∧ ¬ (3 : ℤ) ^ 7 ∣ G.coeff 3

section Cubic

variable {G : ℤ[X]}

theorem CubicShape.coeff_dvd_eight (hG : CubicShape G) {k : ℕ} (hk : 4 ≤ k) :
    (3 : ℤ) ^ 8 ∣ G.coeff k :=
  dvd_trans (pow_dvd_pow 3 (by omega)) (hG.1 k)

theorem CubicShape.unit (hG : CubicShape G) : ∃ u₀ : ℤ, ¬ (3 : ℤ) ∣ u₀ ∧ G.coeff 3 = 3 ^ 6 * u₀ := by
  obtain ⟨u₀, hu₀⟩ : (3 : ℤ) ^ 6 ∣ G.coeff 3 := by simpa using hG.1 3
  exact ⟨u₀, fun ⟨q, hq⟩ => hG.2.2.2 ⟨q, by rw [hu₀, hq]; ring⟩, hu₀⟩

theorem CubicShape.hasse_dvd_eight (hG : CubicShape G) {k : ℕ} (hk : 4 ≤ k) (s : ℤ) :
    (3 : ℤ) ^ 8 ∣ (hasseDeriv k G).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (hG.coeff_dvd_eight (by omega)) _

theorem CubicShape.hasse_three_dvd (hG : CubicShape G) (s : ℤ) :
    (3 : ℤ) ^ 6 ∣ (hasseDeriv 3 G).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  rcases n with _ | n
  · exact dvd_mul_of_dvd_right (by simpa using hG.1 3) _
  · exact dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow 3 (by omega)) (hG.coeff_dvd_eight (by omega))) _

theorem CubicShape.hasse_three_sub (hG : CubicShape G) (s : ℤ) :
    (3 : ℤ) ^ 7 ∣ (hasseDeriv 3 G).eval s - G.coeff 3 := by
  have : C ((3 : ℤ) ^ 7) ∣ hasseDeriv 3 G - C (G.coeff 3) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      exact dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow 3 (by omega)) (hG.coeff_dvd_eight (by omega))) _
  have h := C_dvd_eval this s
  simpa using h

/-- **Leaf (a): the inflection form at an approximate inflection point**, to any precision. -/
@[blueprint (title := "Cubic stratum (abstract shape): an approximate inflection point exists to any precision and the polynomial is in inflection form there")]
theorem cubicShape_inflForm (hG : CubicShape G) (N : ℕ) :
    ∃ t u : ℤ, ∃ H : ℤ[X], ¬ (3 : ℤ) ∣ u ∧ (3 : ℤ) ^ N ∣ (hasseDeriv 2 G).eval t ∧
      (hasseDeriv 3 G).eval t = 3 ^ 6 * u ∧
      InflForm G (G.eval t) (G.derivative.eval t) ((hasseDeriv 2 G).eval t) u t H := by
  obtain ⟨u₀, hu₀3, hu₀⟩ := hG.unit
  have h1 : (hasseDeriv 2 G).coeff 1 = u₀ * 3 ^ 7 := by
    rw [hasseDeriv_coeff, show 1 + 2 = 3 from rfl, hu₀]; norm_num; ring
  have hk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (7 + 1) ∣ (hasseDeriv 2 G).coeff k := by
    intro k hk
    rw [hasseDeriv_coeff]
    exact dvd_mul_of_dvd_right (hG.coeff_dvd_eight (by omega)) _
  obtain ⟨P', hP'⟩ := taylorForm_of_coeff h1 hk
  have hc : (3 : ℤ) ^ 7 ∣ (hasseDeriv 2 G).coeff 0 := by
    rw [hasseDeriv_coeff]; exact dvd_mul_of_dvd_right (by simpa using hG.2.2.1) _
  obtain ⟨t, ht⟩ := exists_root_of_taylor hP' hu₀3 hc N
  obtain ⟨q, hq⟩ := hG.hasse_three_sub t
  have h3 : (hasseDeriv 3 G).eval t = 3 ^ 6 * (u₀ + 3 * q) := by
    rw [pow_succ] at hq; linear_combination hq + hu₀
  obtain ⟨H, hH⟩ := inflForm_of_taylor G t h3 fun k hk => hG.hasse_dvd_eight hk t
  exact ⟨t, u₀ + 3 * q, H, three_not_dvd_unit_add hu₀3,
    dvd_trans (pow_dvd_pow 3 (by omega)) ht, h3, hH⟩

/-! ### The critical class is of quadratic type -/

theorem sq_sub_one_of_not_dvd {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) : (3 : ℤ) ∣ y ^ 2 - 1 := by
  have : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases this with h | h
  · exact ⟨(y / 3) * (3 * (y / 3) + 2), by
      have : y = 3 * (y / 3) + 1 := by omega
      conv_lhs => rw [this]
      ring⟩
  · exact ⟨(3 * (y / 3) + 1) * (y / 3 + 1), by
      have : y = 3 * (y / 3) + 2 := by omega
      conv_lhs => rw [this]
      ring⟩

/-- **The critical class is of quadratic type at height `9 + 3m`.**  At an approximate inflection
point `t` (`3^{8+2m} ∣ G^{[2]}(t)`, `G^{[3]}(t) = 3^6 u`), on the critical level `m`
(`G'(t) = 3^{7+2m} w₀` with `3 ∣ w₀ + u`), the substitution `s = t + 3^m y + 3^{m+1} z`
(`3 ∤ y`) gives a polynomial in `z` of shape `QuadShapeA (9 + 3m)`. -/
@[blueprint (title := "Cubic stratum: on the critical level m the class polynomial is of quadratic type at height 9 + 3m")]
theorem cubic_crit_quadShapeA (hG : CubicShape G) {t u w₀ : ℤ} {m : ℕ}
    (hQ : (3 : ℤ) ^ (8 + 2 * m) ∣ (hasseDeriv 2 G).eval t) (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hu3 : ¬ (3 : ℤ) ∣ u) (hW : G.derivative.eval t = 3 ^ (7 + 2 * m) * w₀)
    (hcrit : (3 : ℤ) ∣ w₀ + u) {y : ℤ} (hy : ¬ (3 : ℤ) ∣ y) :
    QuadShapeA (9 + 3 * m) (G.comp (C (t + 3 ^ m * y) + C ((3 : ℤ) ^ (m + 1)) * X)) := by
  set a := t + 3 ^ m * y with ha
  have hcoef := coeff_comp_affine G a ((3 : ℤ) ^ (m + 1))
  -- the first Hasse derivative at `a`
  have hd1 : (3 : ℤ) ^ (8 + 2 * m) ∣ (hasseDeriv 1 G).eval a := by
    obtain ⟨r, hr, hexp⟩ := eval_add_taylor_trunc (hasseDeriv 1 G) t (3 ^ m * y) 3
      (d := (3 : ℤ) ^ 8) fun j hj => by
        rw [hasseDeriv_hasseDeriv_eval]
        exact dvd_mul_of_dvd_right (hG.hasse_dvd_eight (by omega) t) _
    rw [← ha] at hexp
    rw [hexp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_hasseDeriv_eval]
    rw [hasseDeriv_one] at *
    have e1 : ((1 + 1).choose 1 : ℤ) = 2 := by norm_num
    have e2 : ((2 + 1).choose 2 : ℤ) = 3 := by norm_num
    rw [show (1 + 1 : ℕ) = 2 from rfl, show (2 + 1 : ℕ) = 3 from rfl] at *
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, zero_add]
    obtain ⟨q, hq⟩ := hQ
    obtain ⟨r', rfl⟩ := hr
    obtain ⟨k, hk⟩ := hcrit
    obtain ⟨j, hj⟩ := sq_sub_one_of_not_dvd hy
    rw [hW, hu, e1, e2, hq]
    refine ⟨2 * q * 3 ^ m * y + k + u * j + 3 ^ m * y ^ 3 * r', ?_⟩
    linear_combination (3 : ℤ) ^ (7 + 2 * m) * hk + (3 : ℤ) ^ (7 + 2 * m) * u * hj
  -- the second Hasse derivative at `a`
  obtain ⟨k₂, hd2⟩ : ∃ k₂ : ℤ, (hasseDeriv 2 G).eval a = 3 ^ (7 + m) * (u * y + 3 * k₂) := by
    obtain ⟨r, hr, hexp⟩ := eval_add_taylor_trunc (hasseDeriv 2 G) t (3 ^ m * y) 2
      (d := (3 : ℤ) ^ 8) fun j hj => by
        rw [hasseDeriv_hasseDeriv_eval]
        exact dvd_mul_of_dvd_right (hG.hasse_dvd_eight (by omega) t) _
    rw [← ha] at hexp
    rw [hexp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_hasseDeriv_eval]
    have e2 : ((1 + 2).choose 1 : ℤ) = 3 := by norm_num
    rw [show (1 + 2 : ℕ) = 3 from rfl] at *
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, zero_add]
    obtain ⟨q, hq⟩ := hQ
    obtain ⟨r', rfl⟩ := hr
    rw [hu, e2, hq]
    exact ⟨3 ^ m * q + 3 ^ m * y ^ 2 * r', by ring⟩
  have huy : ¬ (3 : ℤ) ∣ u * y := by
    intro h; rcases (Int.prime_three.dvd_mul).1 h with h | h
    · exact hu3 h
    · exact hy h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcoef, pow_one]
    obtain ⟨z, hz⟩ := hd1
    exact ⟨z, by rw [hz]; ring⟩
  · rw [hcoef, hd2]; exact ⟨u * y + 3 * k₂, by ring⟩
  · rw [hcoef, hd2]
    rintro ⟨z, hz⟩
    have h' : (3 : ℤ) ^ (9 + 3 * m) * (u * y + 3 * k₂) = 3 ^ (9 + 3 * m) * (3 * z) := by
      linear_combination hz
    have := mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (9 + 3 * m) ≠ 0) h'
    exact three_not_dvd_unit_add huy ⟨z, this⟩
  · rw [hcoef]
    obtain ⟨z, hz⟩ := hG.hasse_three_dvd a
    exact ⟨z, by rw [hz]; ring⟩
  · intro k hk
    rw [hcoef]
    have h2 : (3 : ℤ) ^ (9 + 3 * m + 1) ∣ 3 ^ 8 * ((3 : ℤ) ^ (m + 1)) ^ k := by
      rw [← pow_mul, ← pow_add]; exact pow_dvd_pow 3 (by nlinarith)
    exact dvd_trans h2 (mul_dvd_mul (hG.hasse_dvd_eight hk a) dvd_rfl)

/-! ### Counting in a class mod `3^j` -/

/-- **Roots in a residue class mod `3^j` are the roots of the affine substitution.** -/
theorem card_filter_affine_class (P : ℤ[X]) {j a : ℕ} (ha : a < 3 ^ j) (R N : ℕ) :
    ((range (3 ^ (R + j))).filter (fun s : ℕ => s % 3 ^ j = a ∧ (3 : ℤ) ^ N ∣ P.eval (s : ℤ))).card =
      ((range (3 ^ R)).filter (fun z : ℕ =>
        (3 : ℤ) ^ N ∣ (P.comp (C (a : ℤ) + C ((3 : ℤ) ^ j) * X)).eval (z : ℤ))).card := by
  have hj : 0 < 3 ^ j := by positivity
  have himg : (range (3 ^ (R + j))).filter
      (fun s : ℕ => s % 3 ^ j = a ∧ (3 : ℤ) ^ N ∣ P.eval (s : ℤ)) =
      ((range (3 ^ R)).filter (fun z : ℕ =>
        (3 : ℤ) ^ N ∣ (P.comp (C (a : ℤ) + C ((3 : ℤ) ^ j) * X)).eval (z : ℤ))).image
          (fun z => a + 3 ^ j * z) := by
    ext s
    simp only [mem_filter, mem_range, mem_image, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    constructor
    · rintro ⟨hs, hsc, hP⟩
      have hdm := Nat.mod_add_div s (3 ^ j)
      refine ⟨s / 3 ^ j, ⟨?_, ?_⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hj, ← pow_add]; exact hs
      · have : ((a : ℤ) + 3 ^ j * ((s / 3 ^ j : ℕ) : ℤ)) = (s : ℤ) := by
          rw [← hsc]; exact_mod_cast hdm
        rw [this]; exact hP
      · rw [← hsc]; exact hdm
    · rintro ⟨z, ⟨hz, hP⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [pow_add]
        have : a + 3 ^ j * z < 3 ^ j * (z + 1) := by nlinarith
        calc a + 3 ^ j * z < 3 ^ j * (z + 1) := this
          _ ≤ 3 ^ j * 3 ^ R := Nat.mul_le_mul_left _ hz
          _ = 3 ^ R * 3 ^ j := by ring
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      · push_cast; exact hP
  rw [himg, card_image_of_injective _ (fun z₁ z₂ h => by
    have : 3 ^ j * z₁ = 3 ^ j * z₂ := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hj this)]

/-- The critical event of an affine substitution is a critical event of the polynomial. -/
theorem critEvP_of_comp {G : ℤ[X]} {a : ℤ} {α m K : ℕ}
    (h : CritEvP (α + (m + 1)) K (G.comp (C a + C ((3 : ℤ) ^ (m + 1)) * X))) :
    CritEvP α K G := by
  obtain ⟨z, h1, h0⟩ := h
  refine ⟨a + 3 ^ (m + 1) * z, ?_, by simpa using h0⟩
  rw [derivative_comp] at h1
  simp only [eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add, derivative_C,
    derivative_mul, derivative_X, zero_add, mul_one, zero_mul] at h1
  rw [show K + (α + (m + 1)) = (m + 1) + (K + α) by ring, pow_add] at h1
  exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (m + 1) ≠ 0)).1 h1

open Classical in
/-- **Critical-class count (lap-34 leaf (b)).**  On the critical level `m` of the inflection form,
each class `x ≡ c·3^m mod 3^{m+1}` (`3 ∤ c`) carries, in the disk normalization
(range `3^{R+m+1}`, modulus `3^{R+m+2}`), at most `3^{11+3m}` plus the critical-value terms
`2·3^{⌊(K+9+3m)/2⌋+1}` on the events `CritEvP (8 + 2m) K G` (`3^{K+8+2m} ∣ G'(s₀)`,
`3^K ∣ G(s₀)`). -/
@[blueprint (title := "Cubic stratum: the critical-level class count (abstract shape), bounded by 3^(11+3m) plus critical-value terms")]
theorem cubic_critClass_card_le (hG : CubicShape G) {t u w₀ : ℤ} {m : ℕ}
    (hQ : (3 : ℤ) ^ (8 + 2 * m) ∣ (hasseDeriv 2 G).eval t) (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hu3 : ¬ (3 : ℤ) ∣ u) (hW : G.derivative.eval t = 3 ^ (7 + 2 * m) * w₀)
    (hcrit : (3 : ℤ) ∣ w₀ + u) {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) (R : ℕ) :
    (3 : ℝ) ^ (m + 2) * ((levelSet G t (R + (m + 1)) (R + (m + 2)) m c).card : ℝ) ≤
      3 ^ (9 + 3 * m + 2) + ∑ K ∈ range (R + (m + 2) + 1),
        2 * (3 : ℝ) ^ ((K + (9 + 3 * m)) / 2 + 1) * (if CritEvP (8 + 2 * m) K G then 1 else 0) := by
  have hb : (0 : ℤ) < 3 ^ (m + 1) := by positivity
  set b : ℤ := t + c * 3 ^ m with hbdef
  obtain ⟨a, ha_eq, ha_lt⟩ : ∃ a : ℕ, (a : ℤ) = b % 3 ^ (m + 1) ∧ a < 3 ^ (m + 1) := by
    refine ⟨(b % 3 ^ (m + 1)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hb.ne'), ?_⟩
    have h1 := Int.emod_lt_of_pos b hb
    have h2 := Int.emod_nonneg b hb.ne'
    have : ((b % 3 ^ (m + 1)).toNat : ℤ) < ((3 ^ (m + 1) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h2]; push_cast; exact h1
    exact_mod_cast this
  -- `a = t + 3^m y` with `y = c + 3q`
  obtain ⟨q, hq⟩ : (3 : ℤ) ^ (m + 1) ∣ (a : ℤ) - b := by
    exact ⟨-(b / 3 ^ (m + 1)), by rw [ha_eq, Int.emod_def]; ring⟩
  have hay : (a : ℤ) = t + 3 ^ m * (c + 3 * q) := by
    rw [pow_succ] at hq; linear_combination hq + hbdef
  have hy : ¬ (3 : ℤ) ∣ c + 3 * q := three_not_dvd_unit_add hc
  have hP := cubic_crit_quadShapeA hG hQ hu hu3 hW hcrit hy
  rw [← hay] at hP
  -- the level set is the affine class
  have hset : levelSet G t (R + (m + 1)) (R + (m + 2)) m c =
      (range (3 ^ (R + (m + 1)))).filter
        (fun s : ℕ => s % 3 ^ (m + 1) = a ∧ (3 : ℤ) ^ (R + (m + 2)) ∣ G.eval (s : ℤ)) := by
    unfold levelSet
    refine filter_congr fun s _ => ?_
    have key : (3 : ℤ) ^ (m + 1) ∣ (s : ℤ) - t - c * 3 ^ m ↔ s % 3 ^ (m + 1) = a := by
      rw [show (s : ℤ) - t - c * 3 ^ m = (s : ℤ) - b by rw [hbdef]; ring,
        Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← ha_eq]
      have hc' : ((s % 3 ^ (m + 1) : ℕ) : ℤ) = (s : ℤ) % 3 ^ (m + 1) := by push_cast; rfl
      rw [← hc']
      exact Nat.cast_inj
    rw [key, and_comm]
  rw [hset, card_filter_affine_class G ha_lt R (R + (m + 2))]
  have hmain := quadShapeA_card_le hP (d := m + 2) (by omega) R
  refine hmain.trans (add_le_add le_rfl (sum_le_sum fun K _ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hE : CritEvP (9 + 3 * m) K (G.comp (C (a : ℤ) + C ((3 : ℤ) ^ (m + 1)) * X))
  · have hE' : CritEvP ((8 + 2 * m) + (m + 1)) K
        (G.comp (C (a : ℤ) + C ((3 : ℤ) ^ (m + 1)) * X)) := by
      rwa [show 8 + 2 * m + (m + 1) = 9 + 3 * m by ring]
    rw [if_pos hE, if_pos (critEvP_of_comp hE')]
  · rw [if_neg hE]; split_ifs <;> norm_num

end Cubic

end NormalNumbers.CollatzMirror.Sibling
