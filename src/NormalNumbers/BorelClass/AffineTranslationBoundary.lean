/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineThirds

/-!
# A height boundary uniform in the rational translation denominator

For roots of `a*x^2+x-1`, translating by a rational number forces the new
integral leading coefficient to be a multiple of `a`. In a height box below
`2*a` it must equal `a`. Two successive rational translates then force the
translation denominator to divide two. This tests growing-denominator
completion at the actual primitive height, without estimating signed sums
by the cardinality of a boundary.
-/

namespace NormalNumbers.BorelClass.AffineTranslationBoundary

open NormalNumbers AffineHeight AffineSecondMoment AffineCoefficients AffineThirds AffineSynchronization RadicalDerivative DecayAeNormal

/-- Eliminate the irrational root from a rationally translated equation. -/
theorem translated_coefficients {x : ℝ} (hx : Irrational x)
    {a A B C p q : ℤ} (hq : q ≠ 0)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hs : (A : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B * (x + (p : ℝ) / q) + C = 0) :
    q * (a * B - A) + 2 * a * A * p = 0 ∧
      a * A * p ^ 2 + a * B * p * q + a * C * q ^ 2 + A * q ^ 2 = 0 := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hs' : (A : ℝ) * (q * x + p) ^ 2 +
      B * (q * x + p) * q + C * q ^ 2 = 0 := by
    calc
      _ = ((A : ℝ) * (x + (p : ℝ) / q) ^ 2 +
        B * (x + (p : ℝ) / q) + C) * q ^ 2 := by field_simp
      _ = 0 := by rw [hs, zero_mul]
  let L : ℤ := q * (a * B - A) + 2 * a * A * p
  let K : ℤ := a * A * p ^ 2 + a * B * p * q + a * C * q ^ 2 + A * q ^ 2
  have hlin : (((K : ℤ) : ℚ) : ℝ) + (((q * L : ℤ) : ℚ) : ℝ) * x =
      (0 : ℚ) + (0 : ℚ) * x := by
    dsimp [K, L]
    push_cast
    linear_combination (a : ℝ) * hs' - (A : ℝ) * (q : ℝ) ^ 2 * hr
  have hc := affine_coefficients hx hlin
  have hL : q * L = 0 := by exact_mod_cast hc.2
  have hK : K = 0 := by exact_mod_cast hc.1
  exact ⟨(mul_eq_zero.mp hL).resolve_left hq, hK⟩

/-- Rational translation preserves the discriminant divided by the squared
leading coefficient. The displayed identity is wholly integral. -/
theorem translated_discriminant {x : ℝ} (hx : Irrational x)
    {a A B C p q : ℤ} (hq : q ≠ 0)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hs : (A : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B * (x + (p : ℝ) / q) + C = 0) :
    a ^ 2 * (B ^ 2 - 4 * A * C) = A ^ 2 * (1 + 4 * a) := by
  obtain ⟨hL, hK⟩ := translated_coefficients hx hq hr hs
  have he : q ^ 2 * (a ^ 2 * (B ^ 2 - 4 * A * C) - A ^ 2 * (1 + 4 * a)) = 0 := by
    linear_combination
      (q * (a * B - A) + 2 * a * A * p + 2 * A * q) * hL - 4 * a * A * hK
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hq))

/-- The primitive leading height cannot decrease under rational translation
of this family; in fact every integral leading coefficient is a multiple. -/
@[blueprint (title := "Rational translates preserve the leading-height divisibility of ax²+x−1")]
theorem leading_dvd_of_translate {x : ℝ} (hx : Irrational x)
    {a A B C p q : ℤ} (hq : q ≠ 0)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hs : (A : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B * (x + (p : ℝ) / q) + C = 0) : a ∣ A := by
  have hd := translated_discriminant hx hq hr hs
  have hcop : IsCoprime a (1 + 4 * a) := ⟨-4, 1, by ring⟩
  have hdiv : a ^ 2 ∣ A ^ 2 * (1 + 4 * a) := by rw [← hd]; exact dvd_mul_right _ _
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    (hcop.pow_left.dvd_of_dvd_mul_right hdiv)

/-- Below twice the original leading coefficient, a translated root must
have an integral equation with exactly that leading coefficient. -/
theorem same_leading_of_mem_roots {x : ℝ} (hx : Irrational x)
    {H : ℕ} {a p q : ℤ} (ha : 0 < a) (hq : q ≠ 0)
    (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hy : x + (p : ℝ) / q ∈ roots H) :
    ∃ B C : ℤ, (a : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B * (x + (p : ℝ) / q) + C = 0 := by
  obtain ⟨_, _, _, _, A, B, C, hA, hAB, hBB, hCB, hs⟩ := (mem_roots H _).mp hy
  obtain ⟨A', B', C', k, hA', hAB', _, _, _, hk, rfl, rfl, rfl⟩ :=
    primitive_normalization H A B C hA hAB hBB hCB
  have hs' : (A' : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B' * (x + (p : ℝ) / q) + C' = 0 := by
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    push_cast at hs
    apply (mul_eq_zero.mp (show (k : ℝ) *
      (A' * (x + (p : ℝ) / q) ^ 2 + B' * (x + (p : ℝ) / q) + C') = 0 by
        linear_combination hs)).resolve_left hkR
  obtain ⟨t, ht⟩ := leading_dvd_of_translate hx hq hr hs'
  have hpos : 0 < t := by nlinarith only [hA', ht, ha]
  have ht1 : t = 1 := by
    rw [abs_of_pos hA'] at hAB'
    have : t < 2 := by nlinarith only [ht, hAB', hH, ha]
    omega
  have he : A' = a := by simpa [ht1] using ht
  exact ⟨B', C', by simpa [he] using hs'⟩

lemma same_leading_coefficients {x : ℝ} (hx : Irrational x)
    {a B C p q : ℤ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hs : (a : ℝ) * (x + (p : ℝ) / q) ^ 2 +
      B * (x + (p : ℝ) / q) + C = 0) :
    q * (B - 1) + 2 * a * p = 0 ∧
      a * p ^ 2 + B * p * q + C * q ^ 2 + q ^ 2 = 0 := by
  obtain ⟨hL, hK⟩ := translated_coefficients hx hq hr hs
  constructor
  · apply (mul_eq_zero.mp (show a * (q * (B - 1) + 2 * a * p) = 0 by
      linear_combination hL)).resolve_left ha
  · apply (mul_eq_zero.mp (show a * (a * p ^ 2 + B * p * q + C * q ^ 2 + q ^ 2) = 0 by
      linear_combination hK)).resolve_left ha

/-- Two successive translates inside the original height box force a
translation denominator dividing two. No coprimality restriction is needed. -/
@[blueprint (title := "Two rational translates below twice the leading height force denominator at most two")]
theorem denominator_dvd_two {x : ℝ} (hx : Irrational x)
    {H : ℕ} {a q : ℤ} (ha : 0 < a) (hq : q ≠ 0)
    (hH : (H : ℤ) < 2 * a)
    (hr : (a : ℝ) * x ^ 2 + x - 1 = 0)
    (hfirst : x + 1 / (q : ℝ) ∈ roots H)
    (hsecond : x + 2 / (q : ℝ) ∈ roots H) : q ∣ 2 := by
  obtain ⟨B, C, hB⟩ := same_leading_of_mem_roots hx ha hq hH hr
    (p := 1) (by simpa using hfirst)
  obtain ⟨D, E, hD⟩ := same_leading_of_mem_roots hx ha hq hH hr
    (p := 2) (by simpa using hsecond)
  obtain ⟨hL, hK⟩ := same_leading_coefficients hx ha.ne' hq hr hB
  obtain ⟨hL', hK'⟩ := same_leading_coefficients hx ha.ne' hq hr hD
  have he : q * (q * (E - 4 * C - 3) - 2) = 0 := by
    linear_combination hK' - 4 * hK - 2 * hL' + 4 * hL
  exact ⟨E - 4 * C - 3, (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left hq)).symm⟩

/-- A complete rational translation orbit in the original height box.
Taking fractional parts allows the orbit to wrap around zero. -/
def CompleteOrbit (H q : ℕ) (x : ℝ) : Prop :=
  ∀ k : ℕ, k < q → Int.fract (x + (k : ℝ) / q) ∈ roots H

lemma smallRoot_fract_translate {q k : ℕ} (hq : 2 < q) (hk : k ≤ 2) (n : ℕ) :
    Int.fract (smallRoot n + (k : ℝ) / q) = smallRoot n + (k : ℝ) / q := by
  have hx := smallRoot_spec n
  have hx0 := hx.2.1
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hdiv : (k : ℝ) / q ≤ 2 / 3 := by
    apply (div_le_iff₀ hqR).mpr
    nlinarith
  exact Int.fract_eq_self.mpr ⟨by positivity, by linarith [hx.2.2.1]⟩

/-- Every denominator greater than two fails on the same root, even if the
denominator grows with the height, the lag window, or the chosen root. -/
@[blueprint (title := "No growing rational denominator completes the quadratic height-boundary roots")]
theorem smallRoot_not_completeOrbit (n H q : ℕ) (hq : 2 < q)
    (hH : H < 2 * (3 * n + 7)) : ¬ CompleteOrbit H q (smallRoot n) := by
  intro hc
  have h1 := hc 1 (by omega)
  have h2 := hc 2 hq
  rw [smallRoot_fract_translate hq (by omega)] at h1 h2
  have hd : (q : ℤ) ∣ 2 := denominator_dvd_two (smallRoot_spec n).1
    (a := 3 * n + 7) (by positivity) (by omega)
    (by exact_mod_cast hH) (by simpa using (smallRoot_spec n).2.2.2)
    (by simpa using h1) (by simpa using h2)
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 2) hd
  omega

/-- The roots for which every denominator greater than two has a missing
member at the original height. This keeps the signed boundary available. -/
noncomputable def uncompletable (H : ℕ) : Finset ℝ := by
  classical
  exact (roots H).filter fun x => ∀ q : ℕ, 2 < q → ¬ CompleteOrbit H q x

/-- Linearly many roots are simultaneously outside every complete orbit of
denominator greater than two. This is a set-theoretic boundary lower bound,
not a lower bound for any signed exponential sum. -/
@[blueprint (title := "A uniform growing-denominator completion boundary contains linearly many roots")]
theorem card_uncompletable_ge (M : ℕ) : M ≤ (uncompletable (6 * M + 7)).card := by
  classical
  let S := (Finset.range M).image fun k => smallRoot (M + k)
  have hc : S.card = M := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    exact smallRoot_injective.comp (fun _ _ h => Nat.add_left_cancel h)
  calc
    M = S.card := hc.symm
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      apply Finset.mem_filter.mpr
      refine ⟨smallRoot_mem_roots (M + k) (by omega), ?_⟩
      intro q hq
      exact smallRoot_not_completeOrbit (M + k) (6 * M + 7) q hq (by omega))

/-- Candidate exact-cover repair: the denominator may depend on each root
and has no upper bound. -/
def GrowingCompletionCover (H : ℕ) : Prop :=
  ∀ x ∈ roots H, ∃ q : ℕ, 2 < q ∧ CompleteOrbit H q x

@[blueprint (title := "Arbitrary growing denominators cannot exactly cover the primitive root height box")]
theorem not_growingCompletionCover (M : ℕ) : ¬ GrowingCompletionCover (6 * M + 7) := by
  intro hc
  obtain ⟨q, hq, horbit⟩ := hc (smallRoot M) (smallRoot_mem_roots M (by omega))
  exact smallRoot_not_completeOrbit M (6 * M + 7) q hq (by omega) horbit

/-- The obstruction meets every sufficiently large height, not merely an
arithmetic subsequence. It therefore applies at the actual affine height. -/
@[blueprint (title := "Growing exact completion fails in every quadratic height box from height seven")]
theorem not_growingCompletionCover_of_seven_le {H : ℕ} (hH : 7 ≤ H) :
    ¬ GrowingCompletionCover H := by
  intro hc
  let n := (H - 7) / 3
  obtain ⟨q, hq, horbit⟩ := hc (smallRoot n) (smallRoot_mem_roots n (by dsimp [n]; omega))
  exact smallRoot_not_completeOrbit n H q hq (by dsimp [n]; omega) horbit

/-- The excluded denominator two really can form a complete orbit at the
original height. Thus the arithmetic denominator cutoff is necessary. -/
theorem denominator_two_control : CompleteOrbit 10 2 (smallRoot 1) := by
  intro k hk
  have hx := smallRoot_spec 1
  have hx0 := hx.2.1
  interval_cases k
  · have hf : Int.fract (smallRoot 1) = smallRoot 1 :=
      Int.fract_eq_self.mpr ⟨hx.2.1.le, by linarith [hx.2.2.1]⟩
    simpa [hf] using (smallRoot_mem_roots 1 (H := 10) (by decide))
  · have hf : Int.fract (smallRoot 1 + 1 / 2) = smallRoot 1 + 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by positivity, by linarith [hx.2.2.1]⟩
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at ⊢
    rw [hf]
    apply (mem_roots 10 _).mpr
    refine ⟨?_, by positivity, by linarith [hx.2.2.1], by simp,
      10, -9, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    · simpa using hx.1.add_ratCast (1 / 2)
    · have hr := hx.2.2.2
      norm_num at hr ⊢
      linear_combination hr

/-- The only denominators that can remain complete on this boundary are
one and two; both resonate at every positive binary observation time. The
norm is for that orbit, not for the complete signed root family. -/
@[blueprint (title := "Every surviving complete boundary orbit is resonant at positive binary times")]
theorem norm_rootSum_of_completeOrbit {n H q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hH : H < 2 * (3 * n + 7)) (hc : CompleteOrbit H q (smallRoot n)) :
    ‖rootSum (fiber q 1 ((q : ℝ) * smallRoot n)) ((2 : ℝ) ^ s)‖ = q := by
  have hq2 : q ≤ 2 := by
    by_contra h
    exact smallRoot_not_completeOrbit n H q (by omega) hH hc
  have hd : (q : ℤ) ∣ (2 : ℤ) ^ s := by
    have hcases : q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl
    · exact one_dvd _
    · exact dvd_pow_self (2 : ℤ) hs.ne'
  have he := rootSum_fiber hq 1 ((q : ℝ) * smallRoot n) ((2 : ℤ) ^ s)
  simp only [pow_one] at he
  rw [if_pos hd] at he
  push_cast at he
  rw [he, norm_mul, Complex.norm_natCast, norm_ee, mul_one]

end NormalNumbers.BorelClass.AffineTranslationBoundary
