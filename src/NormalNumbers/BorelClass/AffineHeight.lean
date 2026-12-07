/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.PrimitiveTriples
import NormalNumbers.BorelClass.SquareClassCount

/-!
# Cubic amplification of affine-invariant quadratic failures

For a quadratic irrational `x ∈ (0,1)`, the maps
`(p + q*x)/(p+q+r)`, with primitive positive triples bounded by `M`, give at
least `M^3/2` distinct points in `(0,1)` of quadratic height at most `9 H M^2`.
Any rational-affine-invariant failure is retained. This is an arithmetic lower
count for the full property, not a uniform finite missing-word criterion.
-/

namespace NormalNumbers.BorelClass.AffineHeight

open NormalNumbers SqrtTwoRoutes SquareClassCount PrimitiveTriples

def denom (t : Triple) : ℕ := t.1 + t.2.1 + t.2.2

noncomputable def point (x : ℝ) (t : Triple) : ℝ :=
  ((t.1 : ℝ) + t.2.1 * x) / denom t

/-- Coefficients of an affine expression in an irrational are unique. -/
theorem affine_coefficients {x : ℝ} (hx : Irrational x)
    {a b c d : ℚ} (h : (a : ℝ) + b * x = c + d * x) : a = c ∧ b = d := by
  have hbd : b = d := by
    by_contra hbd
    apply hx.ne_rat ((c - a) / (b - d))
    push_cast
    apply (eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hbd)).mpr
    linarith
  subst d
  exact ⟨by exact_mod_cast (show (a : ℝ) = c by linarith), rfl⟩

/-- A primitive triple divides no nontrivial common projective scale. -/
theorem scale_dvd {t : Triple} (ht : content t = 1) {a b : ℕ}
    (h1 : a ∣ t.1 * b) (h2 : a ∣ t.2.1 * b) (h3 : a ∣ t.2.2 * b) : a ∣ b := by
  have h := Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)
  simpa only [Nat.gcd_mul_right, show Nat.gcd t.1 (Nat.gcd t.2.1 t.2.2) = 1 from ht,
    one_mul] using h

theorem point_injective (x : ℝ) (hx : Irrational x) (M : ℕ) :
    Set.InjOn (point x) (primitive M) := by
  intro t ht u hu he
  obtain ⟨htb, htp⟩ := Finset.mem_filter.mp ht
  obtain ⟨hub, hup⟩ := Finset.mem_filter.mp hu
  have htpos : 0 < denom t := by have := mem_box.mp htb; dsimp [denom]; omega
  have hupos : 0 < denom u := by have := mem_box.mp hub; dsimp [denom]; omega
  have hcross : ((t.1 * denom u : ℕ) : ℝ) + (t.2.1 * denom u : ℕ) * x =
      (u.1 * denom t : ℕ) + (u.2.1 * denom t : ℕ) * x := by
    have h := (div_eq_div_iff (by exact_mod_cast htpos.ne')
      (by exact_mod_cast hupos.ne')).mp he
    push_cast
    nlinarith [h]
  have hc := affine_coefficients hx (a := (t.1 * denom u : ℕ))
    (b := (t.2.1 * denom u : ℕ)) (c := (u.1 * denom t : ℕ))
    (d := (u.2.1 * denom t : ℕ)) (by simpa using hcross)
  have h1 : t.1 * denom u = u.1 * denom t := by exact_mod_cast hc.1
  have h2 : t.2.1 * denom u = u.2.1 * denom t := by exact_mod_cast hc.2
  have h3 : t.2.2 * denom u = u.2.2 * denom t := by
    dsimp [denom] at *
    nlinarith
  have hdu : denom t ∣ denom u := scale_dvd htp
    (h1 ▸ dvd_mul_left _ _) (h2 ▸ dvd_mul_left _ _) (h3 ▸ dvd_mul_left _ _)
  have hdt : denom u ∣ denom t := scale_dvd hup
    (h1.symm ▸ dvd_mul_left _ _) (h2.symm ▸ dvd_mul_left _ _)
      (h3.symm ▸ dvd_mul_left _ _)
  have heq := Nat.dvd_antisymm hdu hdt
  rw [← heq] at h1 h2 h3
  have hp := Nat.eq_of_mul_eq_mul_right htpos h1
  have hq := Nat.eq_of_mul_eq_mul_right htpos h2
  have hr := Nat.eq_of_mul_eq_mul_right htpos h3
  exact Prod.ext hp (Prod.ext hq hr)

theorem point_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {M : ℕ} {t : Triple} (ht : t ∈ box M) : point x t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hp, hq, hr⟩ := mem_box.mp ht
  have hpR : (0 : ℝ) < t.1 := by exact_mod_cast hp.1
  have hqR : (0 : ℝ) < t.2.1 := by exact_mod_cast hq.1
  have hrR : (0 : ℝ) < t.2.2 := by exact_mod_cast hr.1
  have hd : (0 : ℝ) < denom t := by dsimp [denom]; push_cast; positivity
  refine ⟨div_pos (by positivity) hd, (div_lt_one hd).mpr ?_⟩
  dsimp [denom]
  push_cast
  nlinarith

theorem point_irrational {x : ℝ} (hx : Irrational x)
    {M : ℕ} {t : Triple} (ht : t ∈ box M) : Irrational (point x t) := by
  have hb := mem_box.mp ht
  have hq : t.2.1 ≠ 0 := by omega
  have hd : denom t ≠ 0 := by dsimp [denom]; omega
  exact ((hx.natCast_mul hq).natCast_add t.1).div_natCast hd

theorem point_bad {P : ℝ → Prop} (hP : AffineStable P) {x : ℝ} (hx : ¬ P x)
    {M : ℕ} {t : Triple} (ht : t ∈ box M) : ¬ P (point x t) := by
  have hb := mem_box.mp ht
  have hq : (t.2.1 : ℚ) ≠ 0 := by exact_mod_cast (show t.2.1 ≠ 0 by omega)
  have hd : (denom t : ℚ) ≠ 0 := by
    exact_mod_cast (show denom t ≠ 0 by dsimp [denom]; omega)
  have he : point x t = ((t.2.1 / denom t : ℚ) : ℝ) * x + (t.1 / denom t : ℚ) := by
    dsimp [point]; push_cast; ring
  rw [he]
  exact (not_congr (affine_iff hP _ _ (div_ne_zero hq hd) x)).mpr hx

/-- Full-property exceptions in the usual bounded-coefficient quadratic family. -/
def badPoints (P : ℝ → Prop) (H : ℕ) : Set ℝ :=
  {x | Irrational x ∧ 0 < x ∧ x < 1 ∧ ¬ P x ∧
    ∃ a b c : ℤ, a ≠ 0 ∧ |a| ≤ H ∧ |b| ≤ H ∧ |c| ≤ H ∧
      (a : ℝ) * x ^ 2 + b * x + c = 0}

theorem badPoints_finite (P : ℝ → Prop) (H : ℕ) : (badPoints P H).Finite := by
  let B : Set (ℤ × ℤ × ℤ) := ↑(QuadTail.box H)
  have hB : B.Finite := Finset.finite_toSet _
  refine (hB.biUnion fun t _ => (Set.finite_singleton
    (QuadTail.rootM t.1 t.2.1 t.2.2)).insert (QuadTail.rootP t.1 t.2.1 t.2.2)).subset ?_
  intro x hx
  obtain ⟨_, _, _, _, a, b, c, ha0, ha, hb, hc, hroot⟩ := hx
  have ht : (a, b, c) ∈ B := by
    simp only [B, QuadTail.box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    rw [abs_le] at ha hb hc
    exact ⟨ha, hb, hc⟩
  simp only [Set.mem_iUnion]
  refine ⟨(a, b, c), ⟨ht, ?_⟩⟩
  rcases QuadTail.root_cases a b c ha0 x hroot with rfl | rfl
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton _))

theorem coefficient_bounds (a b c p q s H M : ℤ)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H)
    (hp : 0 ≤ p) (hpM : p ≤ M) (hq : 0 ≤ q) (hqM : q ≤ M)
    (hs : 0 ≤ s) (hsM : s ≤ 3 * M) :
    |a * s ^ 2| ≤ 9 * H * M ^ 2 ∧
    |b * q * s - 2 * a * p * s| ≤ 9 * H * M ^ 2 ∧
    |a * p ^ 2 - b * p * q + c * q ^ 2| ≤ 9 * H * M ^ 2 := by
  have hA : |a * s ^ 2| ≤ H * (3 * M) ^ 2 := by
    simp only [abs_mul, abs_pow, abs_of_nonneg hs]
    gcongr
  have hB : |b * q * s - 2 * a * p * s| ≤ H * M * (3 * M) + 2 * H * M * (3 * M) := by
    calc
      _ ≤ |b * q * s| + |2 * a * p * s| := by
        simpa using (abs_sub_le (b * q * s) 0 (2 * a * p * s))
      _ ≤ _ := by
        simp only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hq, abs_of_nonneg hs]
        norm_num
        gcongr
  have hC : |a * p ^ 2 - b * p * q + c * q ^ 2| ≤ H * M ^ 2 + H * M * M + H * M ^ 2 := by
    calc
      _ ≤ |a * p ^ 2 - b * p * q| + |c * q ^ 2| := abs_add_le _ _
      _ ≤ |a * p ^ 2| + |b * p * q| + |c * q ^ 2| := by
        apply Int.add_le_add_right
        simpa only [sub_zero, zero_sub, abs_neg] using
          (abs_sub_le (a * p ^ 2) 0 (b * p * q))
      _ ≤ _ := by
        simp only [abs_mul, abs_pow, abs_of_nonneg hp, abs_of_nonneg hq]
        gcongr
  refine ⟨by nlinarith [hA], by nlinarith [hB], ?_⟩
  nlinarith [hC, mul_nonneg hH (sq_nonneg M)]

theorem point_mem_badPoints {P : ℝ → Prop} (hP : AffineStable P)
    {H M : ℕ} {x : ℝ} (hx : x ∈ badPoints P H) {t : Triple} (ht : t ∈ box M) :
    point x t ∈ badPoints P (9 * H * M ^ 2) := by
  obtain ⟨hxi, hx0, hx1, hbad, a, b, c, ha0, ha, hb, hc, he⟩ := hx
  have hI := point_mem_Ioo hx0 hx1 ht
  refine ⟨point_irrational hxi ht, hI.1, hI.2, point_bad hP hbad ht, ?_⟩
  let p : ℤ := t.1
  let q : ℤ := t.2.1
  let s : ℤ := denom t
  have hbounds := mem_box.mp ht
  have hspos : 0 < denom t := by dsimp [denom]; omega
  have hs0 : s ≠ 0 := by dsimp [s]; exact_mod_cast hspos.ne'
  have hsM : s ≤ 3 * M := by dsimp [s, denom]; push_cast; omega
  have hcoeff := coefficient_bounds a b c p q s H M (by positivity) (by positivity)
    ha hb hc (by positivity) (by dsimp [p]; exact_mod_cast hbounds.1.2)
    (by positivity) (by dsimp [q]; exact_mod_cast hbounds.2.1.2) (by positivity) hsM
  refine ⟨a * s ^ 2, b * q * s - 2 * a * p * s,
    a * p ^ 2 - b * p * q + c * q ^ 2, mul_ne_zero ha0 (pow_ne_zero _ hs0),
    by exact_mod_cast hcoeff.1, by exact_mod_cast hcoeff.2.1,
    by exact_mod_cast hcoeff.2.2, ?_⟩
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
  change (a * s ^ 2 : ℤ) * (((p : ℝ) + q * x) / s) ^ 2 +
    (b * q * s - 2 * a * p * s : ℤ) * (((p : ℝ) + q * x) / s) +
    (a * p ^ 2 - b * p * q + c * q ^ 2 : ℤ) = 0
  push_cast
  field_simp
  linear_combination (q : ℝ) ^ 2 * he

/-- One exceptional quadratic gives cubic-many distinct exceptions at quadratic height
cost. This applies to both normality and disjunctivity; no exceptional upper estimate
is assumed or proved here. -/
@[blueprint (title := "Cubic rational-affine amplification at quadratic height cost")]
theorem cubic_amplification {P : ℝ → Prop} (hP : AffineStable P)
    {H : ℕ} {x : ℝ} (hx : x ∈ badPoints P H) (M : ℕ) :
    M ^ 3 ≤ 2 * (badPoints P (9 * H * M ^ 2)).ncard := by
  have hcard : (primitive M).card ≤ (badPoints P (9 * H * M ^ 2)).ncard := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (point x) (ht := badPoints_finite _ _)
    · intro t ht
      exact point_mem_badPoints hP hx (Finset.mem_filter.mp ht).1
    · exact point_injective x hx.1 M
  exact (primitive_lower M).trans (Nat.mul_le_mul_left 2 hcard)

/-- The height amplifier applies to failure of normality in every integer base. -/
theorem normal_cubic_amplification (b : ℕ) (hb : 2 ≤ b)
    {H : ℕ} {x : ℝ} (hx : x ∈ badPoints (IsNormal b) H) (M : ℕ) :
    M ^ 3 ≤ 2 * (badPoints (IsNormal b) (9 * H * M ^ 2)).ncard :=
  cubic_amplification (normal_affineStable b hb) hx M

/-- The same arithmetic family retains failure of disjunctivity. -/
theorem disjunctive_cubic_amplification (b : ℕ) (hb : 2 ≤ b)
    {H : ℕ} {x : ℝ} (hx : x ∈ badPoints (IsDisjunctive b) H) (M : ℕ) :
    M ^ 3 ≤ 2 * (badPoints (IsDisjunctive b) (9 * H * M ^ 2)).ncard :=
  cubic_amplification (disjunctive_affineStable b hb) hx M

/-- Every failure on the real quadratic class has a representative in `(0,1)`
with an explicit integral quadratic equation. -/
theorem exists_badPoints_of_failure {P : ℝ → Prop} (hP : AffineStable P)
    (hbad : ¬ AllQuadratic P) : ∃ H : ℕ, (badPoints P H).Nonempty := by
  have hf : ¬ ∀ D : ℕ, ¬ IsSquare D → P (Real.sqrt D) :=
    fun h => hbad ((allQuadratic_iff_sqrt hP).mpr h)
  push_neg at hf
  obtain ⟨D, hD, hDP⟩ := hf
  have hDi : Irrational (Real.sqrt D) := irrational_sqrt_natCast_iff.mpr hD
  have hD0 : D ≠ 0 := by rintro rfl; exact hD (by simp)
  have hR : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hden : (0 : ℝ) < (D + 1 : ℕ) := by positivity
  have hsq := Real.sq_sqrt hR.le
  let y : ℝ := Real.sqrt D / (D + 1 : ℕ)
  refine ⟨(D + 1) ^ 2, y, hDi.div_natCast (by omega),
    div_pos (Real.sqrt_pos.mpr hR) hden, ?_, ?_, ?_⟩
  · apply (div_lt_one hden).mpr
    have hn := Real.sqrt_nonneg (D : ℝ)
    push_cast
    nlinarith [sq_nonneg (D : ℝ)]
  · intro hy
    apply hDP
    have h := hP (D + 1) 0 (by positivity) y hy
    simpa [y, Nat.cast_add, Nat.cast_one, mul_div_cancel₀,
      ne_of_gt (show (0 : ℝ) < D + 1 by positivity)] using h
  · refine ⟨((D + 1 : ℕ) : ℤ) ^ 2, 0, -(D : ℤ), by positivity,
      ?_, by positivity, ?_, ?_⟩
    · simp
    · simp only [abs_neg, Int.abs_natCast]
      norm_cast
      nlinarith
    · dsimp [y]
      push_cast
      field_simp
      nlinarith [hsq]

/-- A class-level failure forces a cubic exceptional family. The open work is an
upper count in this bounded-height family, not a word-transfer premise. -/
@[blueprint (title := "Quadratic class failure forces cubic exceptional families")]
theorem cubic_family_of_failure {P : ℝ → Prop} (hP : AffineStable P)
    (hbad : ¬ AllQuadratic P) :
    ∃ H : ℕ, ∀ M : ℕ, M ^ 3 ≤ 2 * (badPoints P (9 * H * M ^ 2)).ncard := by
  obtain ⟨H, x, hx⟩ := exists_badPoints_of_failure hP hbad
  exact ⟨H, cubic_amplification hP hx⟩

/-- A rational control: primitive triples can collide when irrationality is dropped. -/
theorem rational_collision :
    (1, 1, 1) ∈ primitive 3 ∧ (1, 3, 2) ∈ primitive 3 ∧
      ((1, 1, 1) : Triple) ≠ (1, 3, 2) ∧ point 1 (1, 1, 1) = point 1 (1, 3, 2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [point, denom]

theorem not_point_injective_at_one : ¬ Set.InjOn (point 1) (primitive 3) := by
  intro h
  obtain ⟨ht, hu, hne, he⟩ := rational_collision
  exact hne (h ht hu he)

/-- Primitive normalization is also necessary, even for irrational inputs. -/
theorem scalar_collision (x : ℝ) : point x (1, 1, 1) = point x (2, 2, 2) := by
  norm_num [point, denom]
  ring

end NormalNumbers.BorelClass.AffineHeight
