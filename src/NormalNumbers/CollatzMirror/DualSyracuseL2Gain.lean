/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseL2

/-!
# A spectral gain for the dual Syracuse second moment: `U_{n+1} ≤ (5/3) U_n`

Lane G, lap 26.  The open node `DualCharL2Bounded` asks that the unit second moment
`U_n = Σ_{3 ∤ c < 3^{n+1}} |φ_n(c)|²` stay bounded; the exact recursion `unitMass_succ` gives
`U_{n+1} = 3 Σ_c |R φ_n(c)|²` with the rotation average `R h(c) = Σ_{a ≥ 1} 2^{-a} h(c 2^a)`, and
the only bound on record was the trivial `U_{n+1} ≤ 3 U_n` (laps 18–21: "no mechanism").

**The mechanism.**  For `n ≥ 1`, `h = φ_n` is *twisted* by `3^n`:
`h(c + 3^n) = e(1/3) h(c)` (the outer phase `e(c/3^{n+1})` of the recursion, while the inner
average is `3^n`-periodic).  Split `h = f₁ + f₂` by the class of `c` modulo `3`.

* **Orthogonality** (`sum_cross_eq_zero`).  Translation by `3^n` preserves the classes and
  multiplies `R f₁` and `R f₂` by *different* cube roots of unity on each class (the factor is
  `e(2^a/3)`, and `2^a mod 3` is forced by the class), so `Σ R f₁ · conj (R f₂) = 0` on each class.
* **One class** (`sum_rot_sq_le_of_supp`).  For `f` supported on one class `i`, the class of `c 2^a`
  alternates with `a`, so `R f(c) = ½ R f(2c)` on class `i`, and `R f(c) = ½ f(2c) + ¼ R f(4c)` on
  class `2i`.  Peter–Paul (`‖½p + ¼q‖² ≤ ⅓‖p‖² + ¼‖q‖²`) and the bijections `c ↦ 2c, 4c` give
  `A ≤ ⅓F + ¼A` on class `2i`, i.e. `A ≤ (4/9) F`, and `(1/4) A` on class `i`:
  `Σ |R f|² ≤ (5/9) Σ |f|²`.

Hence `Σ |R h|² ≤ (5/9) Σ |h|²` on units and **`U_{n+1} ≤ (5/3) U_n`** (`unitMass_succ_le`).
So the mean square of `φ_n` over units decays like `(5/9)^n` (`unitMass_le`), and at most
`6 (5/3)^n / t²` of the `2·3^{n+2}` unit residues have `|φ_{n+1}| ≥ t` (`card_large_le`).
`DualCharL2Bounded` is the same statement with `5/3` replaced by `1`; the fraction `5/9` is the
exact norm of `R` on functions supported on one class (Fourier: `(|m(θ)|² + |m(θ+½)|²)/2 ≤ 5/9`,
equality at `θ = 0`), so a further gain must use the deeper twists (`3^{n-1}`, …).

**The multi-level extension, and why it is not immediate** (numerical probe, lap 26;
not in Lean, numerics only).  For `f` supported on one coset of `⟨2^N⟩` (one class modulo
`3^{k+1}`, `N = 2·3^k`), the same argument gives `Σ |R f|² ≤ (1/3)(2^N+1)/(2^N-1) Σ |f|²`; with
exact orthogonality of the pieces at every depth this would give `U_{n+1} ≤ (1 + ε_k) U_n`,
`ε_k ≈ 2^{1-2·3^k}`, i.e. `DualCharL2Bounded`.  Control: the depth-1 cross terms
`Σ R f_r · conj (R f_{r'})` (classes mod 3) vanish to `1e-17` (`sum_cross_eq_zero`).  At depth 2
(classes mod 9) they do **not** vanish: max cross term `2.4e-2, 2.0e-2, 9.9e-3, 1.1e-3, 8.3e-4` at
`n = 2..6` (total `Σ|Rφ_n|² ≈ 0.40`).  So depth-2 orthogonality is false exactly; it holds only
approximately, with an error that decays in `n`.  The next attack is a quantitative bound on these
cross terms, not an exact identity.
-/

namespace NormalNumbers.CollatzMirror.L2Gain

open Finset ComplexConjugate
open NormalNumbers.CollatzMirror
open NormalNumbers.ConjecturePoolCollatzFourier

/-! ### The cube root of unity -/

/-- `om = e(1/3)`. -/
noncomputable def om : ℂ := ex (1 / 3)

theorem om_pow_three : om ^ 3 = 1 := by
  unfold om
  rw [pow_succ, pow_two, ← ex_add', ← ex_add']
  have h : (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = ((1 : ℕ) : ℝ) + 0 := by norm_num
  rw [h, ex_nat_add, ex_zero']

theorem norm_om : ‖om‖ = 1 := norm_ex _

theorem conj_om : conj om = om ^ 2 := by
  have h1 : om * conj om = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_om]; norm_num
  calc conj om = om ^ 3 * conj om := by rw [om_pow_three, one_mul]
    _ = om ^ 2 * (om * conj om) := by ring
    _ = om ^ 2 := by rw [h1, mul_one]

theorem ex_ne_one {t : ℝ} (h : ∀ n : ℤ, t ≠ n) : ex t ≠ 1 := by
  unfold ex
  rw [Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  apply h n
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 : ((t : ℂ) - n) * (2 * Real.pi * Complex.I) = 0 := by
    rw [sub_mul, ← hn]; ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact_mod_cast sub_eq_zero.mp h4
  · exact absurd h4 h2

theorem not_int_of_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (n : ℤ) : t ≠ n := by
  intro h
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    linarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith

theorem om_ne_one : om ≠ 1 := ex_ne_one (not_int_of_lt (by norm_num) (by norm_num))

theorem om_sq_ne_one : om ^ 2 ≠ 1 := by
  unfold om
  rw [pow_two, ← ex_add']
  exact ex_ne_one (not_int_of_lt (by norm_num) (by norm_num))

theorem om_pow_two_pow (k : ℕ) : om ^ (2 ^ k) = if Even k then om else om ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih]
    by_cases hk : Even k
    · rw [if_pos hk, if_neg (Nat.not_even_iff_odd.mpr hk.add_one)]
    · rw [if_neg hk, if_pos (Nat.even_add_one.mpr hk)]
      calc (om ^ 2) ^ 2 = om ^ 3 * om := by ring
        _ = om := by rw [om_pow_three, one_mul]

/-! ### Arithmetic in `ZMod 3` -/

theorem two_pow_zmod3 (k : ℕ) : (2 : ZMod 3) ^ k = if Even k then 1 else 2 := by
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [if_pos ⟨r, rfl⟩, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩), pow_succ, pow_mul,
      show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]

/-- If `2^k j = i` with `i, j ≠ 0` in `ZMod 3`, then `k` is even iff `i = j`. -/
theorem even_iff_of_two_pow_mul {i j : ZMod 3} (hj : j ≠ 0) {k : ℕ} (h : j * 2 ^ k = i) :
    Even k ↔ i = j := by
  rw [two_pow_zmod3] at h
  by_cases hk : Even k
  · rw [if_pos hk, mul_one] at h; exact ⟨fun _ => h.symm, fun _ => hk⟩
  · rw [if_neg hk] at h
    refine ⟨fun h' => absurd h' hk, fun hij => ?_⟩
    exfalso
    have key : ∀ j : ZMod 3, j ≠ 0 → j * 2 ≠ j := by decide
    exact key j hj (h.trans hij)

/-! ### The rotation average on `ZMod M` -/

section Abstract

variable {M : ℕ} [NeZero M]

/-- The rotation average `R f(z) = Σ_{a ≥ 0} 2^{-(a+1)} f(z 2^{a+1})` on `ZMod M`. -/
noncomputable def rot (f : ZMod M → ℂ) (z : ZMod M) : ℂ :=
  ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * f (z * 2 ^ (a + 1))

theorem exists_bound (f : ZMod M → ℂ) : ∃ B : ℝ, ∀ w, ‖f w‖ ≤ B :=
  ⟨∑ w, ‖f w‖, fun w => single_le_sum (f := fun w => ‖f w‖) (fun _ _ => norm_nonneg _)
    (mem_univ w)⟩

theorem summable_rot (f : ZMod M → ℂ) (z : ZMod M) :
    Summable fun a : ℕ => (1 / 2 : ℂ) ^ (a + 1) * f (z * 2 ^ (a + 1)) := by
  obtain ⟨B, hB⟩ := exists_bound f
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right B) (fun a => ?_)
  rw [norm_mul, norm_pow, norm_half_complex]
  gcongr
  exact hB _

/-- `R f(z) = ½ f(2z) + ½ R f(2z)`. -/
theorem rot_eq (f : ZMod M → ℂ) (z : ZMod M) :
    rot f z = (1 / 2) * f (z * 2) + (1 / 2) * rot f (z * 2) := by
  unfold rot
  rw [(summable_rot f z).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun a => ?_
    rw [show z * 2 ^ (a + 1 + 1) = z * 2 * 2 ^ (a + 1) by ring]
    ring

/-- Reindexing a class sum by a unit. -/
theorem sum_ite_mul_unit (χ : ZMod M →+* ZMod 3) (u : (ZMod M)ˣ) (hu : χ u ≠ 0) (j : ZMod 3)
    (G : ZMod M → ℝ) :
    ∑ z, (if χ z = j then G (z * u) else 0) = ∑ z, (if χ z = j * χ u then G z else 0) := by
  have e := Fintype.sum_equiv (Units.mulRight u)
    (fun z => if χ (z * u) = j * χ u then G (z * u) else 0)
    (fun z => if χ z = j * χ u then G z else 0) (fun _ => rfl)
  rw [← e]
  refine sum_congr rfl fun z _ => ?_
  rw [map_mul]
  simp only [mul_left_inj' hu]

/-- Splitting the unit sum into the two classes. -/
theorem sum_ne_zero_eq (χ : ZMod M →+* ZMod 3) {i : ZMod 3} (hi : i ≠ 0) (G : ZMod M → ℝ) :
    ∑ z, (if χ z ≠ 0 then G z else 0)
      = ∑ z, (if χ z = i then G z else 0) + ∑ z, (if χ z = 2 * i then G z else 0) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have key : ∀ t i : ZMod 3, i ≠ 0 → ((t ≠ 0 ↔ (t = i ∨ t = 2 * i)) ∧ i ≠ 2 * i) := by decide
  obtain ⟨h1, h2⟩ := key (χ z) i hi
  by_cases ha : χ z = i
  · have hb : χ z ≠ 2 * i := by rw [ha]; exact h2
    rw [if_pos (h1.mpr (Or.inl ha)), if_pos ha, if_neg hb, add_zero]
  · by_cases hb : χ z = 2 * i
    · rw [if_pos (h1.mpr (Or.inr hb)), if_neg ha, if_pos hb, zero_add]
    · have hc : ¬ χ z ≠ 0 := fun h => (h1.mp h).elim ha hb
      rw [if_neg hc, if_neg ha, if_neg hb, add_zero]

/-- Peter–Paul: `‖½p + ¼q‖² ≤ ⅓‖p‖² + ¼‖q‖²`. -/
theorem norm_half_add_quarter_sq_le (p q : ℂ) :
    ‖(1 / 2 : ℂ) * p + (1 / 4 : ℂ) * q‖ ^ 2 ≤ (1 / 3) * ‖p‖ ^ 2 + (1 / 4) * ‖q‖ ^ 2 := by
  have h := norm_add_le ((1 / 2 : ℂ) * p) ((1 / 4 : ℂ) * q)
  have hp : ‖(1 / 2 : ℂ) * p‖ = (1 / 2) * ‖p‖ := by rw [norm_mul]; norm_num
  have hq : ‖(1 / 4 : ℂ) * q‖ = (1 / 4) * ‖q‖ := by rw [norm_mul]; norm_num
  rw [hp, hq] at h
  have h0 := norm_nonneg ((1 / 2 : ℂ) * p + (1 / 4 : ℂ) * q)
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  have hsq : ‖(1 / 2 : ℂ) * p + (1 / 4 : ℂ) * q‖ ^ 2 ≤ ((1 / 2) * ‖p‖ + (1 / 4) * ‖q‖) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (‖p‖ - (3 / 2) * ‖q‖)]

variable (χ : ZMod M →+* ZMod 3)

/-- **One class.**  If `f` is supported on the class `i ≠ 0`, then
`Σ_{units} |R f|² ≤ (5/9) Σ |f|²`. -/
theorem sum_rot_sq_le_of_supp (u2 : (ZMod M)ˣ) (hu2 : (u2 : ZMod M) = 2) (h2 : χ 2 = 2)
    {i : ZMod 3} (hi : i ≠ 0) (f : ZMod M → ℂ) (hsupp : ∀ z, χ z ≠ i → f z = 0) :
    ∑ z, (if χ z ≠ 0 then ‖rot f z‖ ^ 2 else 0) ≤ (5 / 9) * ∑ z, ‖f z‖ ^ 2 := by
  have hχ2 : χ u2 ≠ 0 := by rw [hu2, h2]; decide
  have h4 : χ (2 * 2) = 1 := by rw [map_mul, h2]; decide
  have hχ4 : χ ((u2 * u2 : (ZMod M)ˣ) : ZMod M) ≠ 0 := by
    rw [Units.val_mul, hu2, h4]; decide
  have k1 : ∀ i : ZMod 3, i ≠ 0 → i * 2 ≠ i := by decide
  have k2 : ∀ i : ZMod 3, 2 * i * 2 = i := by decide
  -- class `i`: `R f(z) = ½ R f(2z)`
  have hA : ∀ z, χ z = i → rot f z = (1 / 2) * rot f (z * 2) := by
    intro z hz
    rw [rot_eq, hsupp (z * 2) (by rw [map_mul, hz, h2]; exact k1 i hi), mul_zero, zero_add]
  -- class `2i`: `R f(z) = ½ f(2z) + ¼ R f(4z)`
  have hB : ∀ z, χ z = 2 * i → rot f z = (1 / 2) * f (z * 2) + (1 / 4) * rot f (z * 2 * 2) := by
    intro z hz
    rw [rot_eq f z, hA (z * 2) (by rw [map_mul, hz, h2]; exact k2 i)]
    ring
  set A := ∑ z, (if χ z = 2 * i then ‖rot f z‖ ^ 2 else 0) with hAdef
  set F := ∑ z, ‖f z‖ ^ 2 with hF
  -- the `f`-term reindexes onto class `i`
  have hf2 : ∑ z, (if χ z = 2 * i then ‖f (z * 2)‖ ^ 2 else 0) = F := by
    have := sum_ite_mul_unit χ u2 hχ2 (2 * i) (fun w => ‖f w‖ ^ 2)
    simp only [hu2] at this
    rw [this, h2, k2 i, hF]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rfl
    · rw [hsupp z hz, norm_zero]; ring
  -- the `R f`-term reindexes onto class `2i`
  have hr4 : ∑ z, (if χ z = 2 * i then ‖rot f (z * 2 * 2)‖ ^ 2 else 0) = A := by
    have := sum_ite_mul_unit χ (u2 * u2) hχ4 (2 * i) (fun w => ‖rot f w‖ ^ 2)
    simp only [Units.val_mul, hu2] at this
    rw [h4, mul_one] at this
    rw [hAdef, ← this]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_assoc]
  have hAle : A ≤ (1 / 3) * F + (1 / 4) * A := by
    calc A ≤ ∑ z, (if χ z = 2 * i then
            (1 / 3) * ‖f (z * 2)‖ ^ 2 + (1 / 4) * ‖rot f (z * 2 * 2)‖ ^ 2 else 0) := by
          refine sum_le_sum fun z _ => ?_
          split_ifs with hz
          · rw [hB z hz]; exact norm_half_add_quarter_sq_le _ _
          · exact le_rfl
      _ = (1 / 3) * ∑ z, (if χ z = 2 * i then ‖f (z * 2)‖ ^ 2 else 0)
          + (1 / 4) * ∑ z, (if χ z = 2 * i then ‖rot f (z * 2 * 2)‖ ^ 2 else 0) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun z _ => ?_
          split_ifs <;> ring
      _ = (1 / 3) * F + (1 / 4) * A := by rw [hf2, hr4]
  -- class `i` is a quarter of class `2i`
  have hBi : ∑ z, (if χ z = i then ‖rot f z‖ ^ 2 else 0) = (1 / 4) * A := by
    have := sum_ite_mul_unit χ u2 hχ2 i (fun w => ‖rot f w‖ ^ 2)
    simp only [hu2] at this
    rw [h2, mul_comm i 2] at this
    rw [hAdef, ← this, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [hA z hz, norm_mul, norm_half_complex]; ring
    · ring
  rw [sum_ne_zero_eq χ hi, hBi, ← hAdef]
  have hF0 : 0 ≤ F := sum_nonneg fun _ _ => by positivity
  linarith

/-! ### The twisted function and the orthogonality of the two classes -/

/-- The part of `H` on the class `i`. -/
noncomputable def part (H : ZMod M → ℂ) (i : ZMod 3) (z : ZMod M) : ℂ :=
  if χ z = i then H z else 0

variable {L : ZMod M} (hL : χ L = 0) {H : ZMod M → ℂ} (hH : ∀ z, H (z + L) = om * H z)
include hL hH

theorem twist_iter (z : ZMod M) (m : ℕ) : H (z + L * m) = om ^ m * H z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z + L * ((m + 1 : ℕ) : ZMod M) = (z + L * m) + L by push_cast; ring, hH, ih]
    ring

/-- Translation by `L` multiplies `R (part i)` by `om` on class `i` and by `om²` on class `-i`. -/
theorem rot_part_add (h2 : χ 2 = 2) {i j : ZMod 3} {z : ZMod M} (hz : χ z = j) (hj : j ≠ 0) :
    rot (part χ H i) (z + L) = (if i = j then om else om ^ 2) * rot (part χ H i) z := by
  unfold rot
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have hsplit : (z + L) * 2 ^ (a + 1) = z * 2 ^ (a + 1) + L * ((2 ^ (a + 1) : ℕ) : ZMod M) := by
    push_cast; ring
  have hcl : χ (z * 2 ^ (a + 1) + L * ((2 ^ (a + 1) : ℕ) : ZMod M)) = χ (z * 2 ^ (a + 1)) := by
    rw [map_add, map_mul χ L, hL, zero_mul, add_zero]
  rw [hsplit]
  unfold part
  rw [hcl]
  by_cases hc : χ (z * 2 ^ (a + 1)) = i
  · rw [if_pos hc, if_pos hc, twist_iter χ hL hH, om_pow_two_pow]
    have hc' : j * 2 ^ (a + 1) = i := by rw [← hc, map_mul, map_pow, h2, hz]
    have he := even_iff_of_two_pow_mul hj hc'
    by_cases hij : i = j
    · rw [if_pos (he.mpr hij), if_pos hij]; ring
    · rw [if_neg (fun h => hij (he.mp h)), if_neg hij]; ring
  · rw [if_neg hc, if_neg hc]; ring

/-- **Orthogonality of the two classes.** -/
theorem sum_cross_eq_zero (h2 : χ 2 = 2) {j : ZMod 3} (hj : j ≠ 0) :
    ∑ z, (if χ z = j then rot (part χ H 1) z * conj (rot (part χ H 2) z) else 0) = 0 := by
  set S := ∑ z, (if χ z = j then rot (part χ H 1) z * conj (rot (part χ H 2) z) else 0) with hS
  set lam : ℂ := (if (1 : ZMod 3) = j then om else om ^ 2) * conj (if (2 : ZMod 3) = j then om else om ^ 2)
    with hlam
  have hshift : S = lam * S := by
    have e := Fintype.sum_equiv (Equiv.addRight L)
      (fun z => if χ (z + L) = j then rot (part χ H 1) (z + L) * conj (rot (part χ H 2) (z + L))
        else 0)
      (fun z => if χ z = j then rot (part χ H 1) z * conj (rot (part χ H 2) z) else 0)
      (fun _ => rfl)
    rw [hS]
    conv_lhs => rw [← e]
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have hcl : χ (z + L) = χ z := by rw [map_add, hL, add_zero]
    rw [hcl]
    split_ifs with hz
    · rw [rot_part_add χ hL hH h2 hz hj, rot_part_add χ hL hH h2 hz hj, map_mul, hlam]; ring
    · ring
  have hlam1 : lam ≠ 1 := by
    have key : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    rcases key j hj with rfl | rfl
    · rw [hlam, if_pos (rfl : (1 : ZMod 3) = 1), if_neg (show ¬ (2 : ZMod 3) = 1 by decide),
        map_pow, conj_om]
      intro h
      apply om_sq_ne_one
      calc om ^ 2 = om ^ 3 * om ^ 2 := by rw [om_pow_three, one_mul]
        _ = om * (om ^ 2) ^ 2 := by ring
        _ = 1 := h
    · rw [hlam, if_neg (show ¬ (1 : ZMod 3) = 2 by decide), if_pos (rfl : (2 : ZMod 3) = 2),
        conj_om]
      intro h
      apply om_ne_one
      calc om = om ^ 3 * om := by rw [om_pow_three, one_mul]
        _ = om ^ 2 * om ^ 2 := by ring
        _ = 1 := h
  have h0 : (1 - lam) * S = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hlam1
  · exact h

/-- **The gain.**  For a `om`-twisted `H`: `Σ_{units} |R H|² ≤ (5/9) Σ_{units} |H|²`. -/
theorem sum_rot_sq_le (u2 : (ZMod M)ˣ) (hu2 : (u2 : ZMod M) = 2) (h2 : χ 2 = 2) :
    ∑ z, (if χ z ≠ 0 then ‖rot H z‖ ^ 2 else 0)
      ≤ (5 / 9) * ∑ z, (if χ z ≠ 0 then ‖H z‖ ^ 2 else 0) := by
  have key : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
  have hpt : ∀ w : ZMod M, χ w ≠ 0 → H w = part χ H 1 w + part χ H 2 w := by
    intro w hw
    simp only [part]
    rcases key _ hw with h | h
    · rw [if_pos h, if_neg (show ¬ χ w = 2 by rw [h]; decide), add_zero]
    · rw [if_neg (show ¬ χ w = 1 by rw [h]; decide), if_pos h, zero_add]
  have hdec : ∀ z, χ z ≠ 0 → rot H z = rot (part χ H 1) z + rot (part χ H 2) z := by
    intro z hz
    unfold rot
    rw [← (summable_rot (part χ H 1) z).tsum_add (summable_rot (part χ H 2) z)]
    refine tsum_congr fun a => ?_
    have hne : χ (z * 2 ^ (a + 1)) ≠ 0 := by
      rw [map_mul, map_pow, h2]; exact mul_ne_zero hz (pow_ne_zero _ (by decide))
    rw [hpt _ hne]
    ring
  have hcross : ∑ z, (if χ z ≠ 0 then
      2 * (rot (part χ H 1) z * conj (rot (part χ H 2) z)).re else 0) = 0 := by
    have hsp := sum_ne_zero_eq χ (i := 1) one_ne_zero
      (fun z => 2 * (rot (part χ H 1) z * conj (rot (part χ H 2) z)).re)
    beta_reduce at hsp
    rw [hsp]
    have hc : ∀ j : ZMod 3, j ≠ 0 → ∑ z, (if χ z = j then
        2 * (rot (part χ H 1) z * conj (rot (part χ H 2) z)).re else 0) = 0 := by
      intro j hj
      have h := congrArg (fun w : ℂ => 2 * w.re) (sum_cross_eq_zero χ hL hH h2 hj)
      simp only [Complex.re_sum, mul_sum, Complex.zero_re, mul_zero] at h
      refine Eq.trans (sum_congr rfl fun z _ => ?_) h
      split_ifs <;> simp
    rw [hc 1 one_ne_zero, hc (2 * 1) (by decide), add_zero]
  have hexp : ∑ z, (if χ z ≠ 0 then ‖rot H z‖ ^ 2 else 0)
      = ∑ z, (if χ z ≠ 0 then ‖rot (part χ H 1) z‖ ^ 2 else 0)
        + ∑ z, (if χ z ≠ 0 then ‖rot (part χ H 2) z‖ ^ 2 else 0)
        + ∑ z, (if χ z ≠ 0 then
            2 * (rot (part χ H 1) z * conj (rot (part χ H 2) z)).re else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rw [hdec z hz, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    · ring
  have hp1 := sum_rot_sq_le_of_supp χ u2 hu2 h2 one_ne_zero (part χ H 1) (fun z hz => by
    simp only [part, if_neg hz])
  have hp2 := sum_rot_sq_le_of_supp χ u2 hu2 h2 (i := 2) (by decide) (part χ H 2) (fun z hz => by
    simp only [part, if_neg hz])
  have hparts : ∑ z, ‖part χ H 1 z‖ ^ 2 + ∑ z, ‖part χ H 2 z‖ ^ 2
      = ∑ z, (if χ z ≠ 0 then ‖H z‖ ^ 2 else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : χ z = 0
    · simp [part, hz, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide]
    · rw [hpt z hz, if_pos hz]
      simp only [part]
      rcases key _ hz with h | h
      · rw [if_pos h, if_neg (show ¬ χ z = 2 by rw [h]; decide), norm_zero, add_zero]; ring
      · rw [if_neg (show ¬ χ z = 1 by rw [h]; decide), if_pos h, norm_zero, zero_add]; ring
  rw [hexp, hcross, add_zero, ← hparts]
  linarith

end Abstract

/-! ### Back to the dual Syracuse characteristic function -/

/-- `φ_n` depends on `c` only modulo `3^{n+1}`. -/
theorem dualChar_mod (n c : ℕ) : dualChar n c = dualChar n (c % 3 ^ (n + 1)) := by
  conv_lhs => rw [← Nat.mod_add_div' c (3 ^ (n + 1))]
  exact dualChar_add_mul_pow n _ _

/-- **The twist.**  `φ_{m+1}(c + 3^{m+1}) = e(1/3) φ_{m+1}(c)`. -/
theorem dualChar_add_pow (m c : ℕ) :
    dualChar (m + 1) (c + 3 ^ (m + 1)) = om * dualChar (m + 1) c := by
  rw [dualChar_succ, dualChar_succ]
  change ex _ * rotAvg m (c + 3 ^ (m + 1)) = om * (ex _ * rotAvg m c)
  have h := rotAvg_add_mul_pow m c 1
  rw [one_mul] at h
  rw [h]
  have e : ((c + 3 ^ (m + 1) : ℕ) : ℝ) / 3 ^ (m + 2) = (1 / 3 : ℝ) + (c : ℝ) / 3 ^ (m + 2) := by
    push_cast; field_simp; ring
  rw [e, ex_add', om]
  ring

theorem sum_unitRes_eq (n : ℕ) (g : ℕ → ℝ) :
    ∑ c ∈ unitRes n, g c = ∑ z : ZMod (3 ^ (n + 1)),
      (if ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3) z ≠ 0 then g z.val else 0) := by
  unfold unitRes
  rw [sum_filter]
  refine sum_nbij' (fun c => (c : ZMod (3 ^ (n + 1)))) (fun z => z.val) (fun _ _ => mem_univ _)
    (fun z _ => mem_range.mpr (ZMod.val_lt z))
    (fun c hc => ZMod.val_cast_of_lt (mem_range.mp hc)) (fun z _ => ZMod.natCast_zmod_val z)
    (fun c hc => ?_)
  rw [ZMod.val_cast_of_lt (mem_range.mp hc), map_natCast]
  simp only [ne_eq, ZMod.natCast_eq_zero_iff]

/-- **`U_{n+1} ≤ (5/3) U_n`** for `n ≥ 1`. -/
@[blueprint (title := "Dual Syracuse unit second moment: first nontrivial gain, U_(n+1) <= (5/3) U_n")]
theorem unitMass_succ_le (n : ℕ) (hn : 1 ≤ n) : unitMass (n + 1) ≤ (5 / 3) * unitMass n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set χ : ZMod (3 ^ (m + 1 + 1)) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero (m + 1))) (ZMod 3)
    with hχ
  set L : ZMod (3 ^ (m + 1 + 1)) := ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1))) with hLdef
  set H : ZMod (3 ^ (m + 1 + 1)) → ℂ := fun z => dualChar (m + 1) z.val with hHdef
  have hL : χ L = 0 := by
    rw [hLdef, map_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self 3 (Nat.succ_ne_zero m)
  have hval : ∀ c : ℕ, H (c : ZMod (3 ^ (m + 1 + 1))) = dualChar (m + 1) c := by
    intro c
    simp only [hHdef]
    rw [ZMod.val_natCast, ← dualChar_mod]
  have hH : ∀ z, H (z + L) = om * H z := by
    intro z
    have : z + L = ((z.val + 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1))) := by
      rw [hLdef]; push_cast; rw [ZMod.natCast_zmod_val]
    show dualChar (m + 1) (z + L).val = om * dualChar (m + 1) z.val
    rw [this, ZMod.val_natCast, ← dualChar_mod, dualChar_add_pow]
  have hcop : Nat.Coprime 2 (3 ^ (m + 1 + 1)) := Nat.Coprime.pow_right _ (by norm_num)
  set u2 := ZMod.unitOfCoprime 2 hcop
  have hu2 : (u2 : ZMod (3 ^ (m + 1 + 1))) = 2 := by
    exact (ZMod.coe_unitOfCoprime 2 hcop).trans (by norm_num)
  have h2 : χ 2 = 2 := map_ofNat χ 2
  have hrot : ∀ z : ZMod (3 ^ (m + 1 + 1)), rotAvg (m + 1) z.val = rot H z := by
    intro z
    unfold rotAvg rot
    refine tsum_congr fun a => ?_
    -- v4.36 port: `congr 1` unfolds the complex arithmetic; name the congruence instead
    refine congrArg (_ * ·) ?_
    have : z * 2 ^ (a + 1) = ((z.val * 2 ^ (a + 1) : ℕ) : ZMod (3 ^ (m + 1 + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, hval]
  have hmain := sum_rot_sq_le χ hL hH u2 hu2 h2
  rw [unitMass_succ, unitMass, sum_unitRes_eq, sum_unitRes_eq, ← hχ]
  have e1 : ∑ z : ZMod (3 ^ (m + 1 + 1)), (if χ z ≠ 0 then ‖rotAvg (m + 1) z.val‖ ^ 2 else 0)
      = ∑ z, (if χ z ≠ 0 then ‖rot H z‖ ^ 2 else 0) := by
    refine sum_congr rfl fun z _ => ?_
    rw [hrot]
  have e2 : ∑ z : ZMod (3 ^ (m + 1 + 1)), (if χ z ≠ 0 then ‖dualChar (m + 1) z.val‖ ^ 2 else 0)
      = ∑ z, (if χ z ≠ 0 then ‖H z‖ ^ 2 else 0) := rfl
  rw [e1, e2]
  linarith

/-- **Depth two: `U_{n+1} ≤ (85/63) U_n` for `n ≥ 3`** (believed; English proof below,
exact numerical verification of every step, not yet formalized).

Proof.  Write `φ_n(c) = e(c/3^{n+1}) (G₁ + G₂)(c)` with `G_i = R (part_i φ_{n-1})`.  By
`rot_part_add` at level `n-1`, `G_i(c + 3^{n-1}) = ω^{[i χ(c)]} G_i(c)` (`[1] = 1`, `[-1] = 2`), so
`B_i = e(·/3^{n+1}) G_i` is an eigenfunction of the shift by `3^{n-1}` on each class mod 3, with
eigenvalue `e(1/9) ω^{[iχ]}`; the two `B_i` are orthogonal on every residue class mod 9.  Split
`φ_n` into the twelve pieces `Q_{r,i} = 1_{c ≡ r (9)} B_i`.  For `n ≥ 3` the shift by `3^{n-1}`
fixes residues mod 9, and `R Q_{r,i}(c + 3^{n-1}) = λ · R Q_{r,i}(c)` with
`λ = e(t/9) ω^{(t mod 3)[iχ(r)]}`, `t = r c^{-1} mod 9` (only `a` with `2^a ≡ t (9)` contribute).
The eigenvalues collide exactly in the six pairs `{(4,2),(7,1)}, {(5,2),(8,1)}, {(1,1),(7,2)},
{(2,1),(8,2)}, {(1,2),(4,1)}, {(2,2),(5,1)}`, the same for every class of `c` (numerical
probe), so the six group sums `F_g` have pairwise orthogonal `R F_g`.  Each `F_g`
lives on two of the three cosets of `⟨2^6⟩` inside one class mod 3, where `R` has norm²
`85/189` (the `2×2` block of `(1/6) Σ_k |m(θ + k/6)|² e(jk/6)` at `θ = 0`:
`(1/3)(65/63) + (1/3)(20/63)`).  Physical-space proof of the two-coset bound (the formalization
plan; support `{1, 4}` mod 9 shown, the others are its images under `c ↦ 4c`): along `c ↦ 2c` the
residues run `1 → 2 → 4 → 8 → 7 → 5 → 1`, so with `y = R f` and `Y = y` on class `5`:
`Y(c) = ½ f(2c) + ⅛ f(8c) + (1/64) Y(64c)`, `y = ½ f(2c) + (1/16) Y(16c)` on class `2`, and
`y` on classes `7, 8, 4, 1` is `½, ¼, ⅛` of `Y` resp. `½` of class `2`.  Weighted Cauchy–Schwarz
with the extremal weights `(1, 1, 40/63)` resp. `(1, 40/63)` gives, with `A = Σ_5 |Y|²`,
`p = Σ_1 |f|²`, `q = Σ_4 |f|²`: `A ≤ (2560/3969)(½p + ⅛q)` and
`Σ |y|² ≤ (3570/2560) A + (85/252) q ≤ (85/189)(p + q)` (both coefficients exactly `85/189`).
Hence `Σ |R φ_n|² ≤ (85/189) Σ |φ_n|²` and the claim.
Numerics (`n = 3..6`): decomposition error `≤ 9e-17`,
`Σ|Rφ_n|² = Σ_g Σ|R F_g|²` to `1e-6`, worst group ratio `0.349 < 85/189 = 0.450`.
**The scheme saturates at depth two** (numerical probe): refining to residues
mod 27 with the four two-step histories (72 pieces) gives the *same* six orthogonal groups (each
the lift of a depth-two residue pair; control: depth 2 recovered as 12 pieces, 6 groups), so
residue-and-history splitting alone cannot beat `85/63`; `DualCharL2Bounded` needs cancellation
*inside* a group (its Gram matrix is not block-diagonal by residue). -/
theorem unitMass_succ_le_depth_two (n : ℕ) (hn : 3 ≤ n) :
    unitMass (n + 1) ≤ (85 / 63) * unitMass n := by
  sorry

/-- `U_n ≤ #units = 2·3^n`. -/
theorem unitMass_le_card (n : ℕ) : unitMass n ≤ (unitRes n).card := by
  unfold unitMass
  calc ∑ c ∈ unitRes n, ‖dualChar n c‖ ^ 2 ≤ ∑ _c ∈ unitRes n, (1 : ℝ) := by
        refine sum_le_sum fun c _ => ?_
        have := norm_dualChar_le_one n c
        have h0 := norm_nonneg (dualChar n c)
        nlinarith
    _ = (unitRes n).card := by rw [sum_const, nsmul_eq_mul, mul_one]

theorem card_unitRes_one : (unitRes 1).card = 6 := by decide

/-- **Mean-square decay.**  `U_{n+1} ≤ 6 (5/3)^n`, i.e. the mean of `|φ_{n+1}|²` over the
`2·3^{n+1}` unit residues is at most `(5/9)^n`. -/
@[blueprint (title := "Dual Syracuse characteristic function: mean square over units decays like (5/9)^n")]
theorem unitMass_le (n : ℕ) : unitMass (n + 1) ≤ 6 * (5 / 3 : ℝ) ^ n := by
  induction n with
  | zero =>
    have := unitMass_le_card 1
    rw [card_unitRes_one] at this
    simpa using this
  | succ n ih =>
    calc unitMass (n + 1 + 1) ≤ (5 / 3) * unitMass (n + 1) := unitMass_succ_le (n + 1) (by omega)
      _ ≤ (5 / 3) * (6 * (5 / 3 : ℝ) ^ n) := by gcongr
      _ = 6 * (5 / 3 : ℝ) ^ (n + 1) := by ring

/-- **Large values are exponentially rare.**  At most `6 (5/3)^n / t²` unit residues modulo
`3^{n+2}` have `|φ_{n+1}(c)| ≥ t` (out of `2·3^{n+1}`). -/
@[blueprint (title := "Dual Syracuse characteristic function: large values on at most 6 (5/3)^n / t^2 unit residues")]
theorem card_large_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((unitRes (n + 1)).filter fun c => t ≤ ‖dualChar (n + 1) c‖).card : ℝ) * t ^ 2
      ≤ 6 * (5 / 3 : ℝ) ^ n :=
  (card_large_mul_sq_le (n + 1) ht).trans (unitMass_le n)

/-! ### The depth-two question (recorded, numerically false) -/

/-- The rotation average of the part of `φ_n` on the residue class `r` modulo `m`. -/
noncomputable def pieceRot (n m r c : ℕ) : ℂ :=
  ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) *
    (if (c * 2 ^ (a + 1)) % m = r then dualChar n (c * 2 ^ (a + 1)) else 0)

/-- **Depth-`k` orthogonality** (the statement whose truth at every depth would give
`DualCharL2Bounded` through the coset bound `(1/3)(2^N+1)/(2^N-1)`, `N = 2·3^k`).  At depth `k = 0`
(classes modulo `3`) it is `sum_cross_eq_zero`.  At depth `1` (classes modulo `9`) it is
**false numerically**: the largest cross term is `2.4e-2` at `n = 2` and `8.3e-4` at `n = 6`
(probe in the module docstring; control: the modulo-`3` cross terms are `1e-17`).  Kept as the
refuted statement; the live replacement is a decay bound on the cross terms (open, no mechanism). -/
def DepthOrthogonal (k : ℕ) : Prop :=
  ∀ n : ℕ, k + 1 ≤ n → ∀ r r' : ℕ, r < 3 ^ (k + 1) → r' < 3 ^ (k + 1) → r ≠ r' →
    ∑ c ∈ unitRes n, pieceRot n (3 ^ (k + 1)) r c * (starRingEnd ℂ) (pieceRot n (3 ^ (k + 1)) r' c)
      = 0

end NormalNumbers.CollatzMirror.L2Gain
