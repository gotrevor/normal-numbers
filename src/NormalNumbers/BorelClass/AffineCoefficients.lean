/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineLag

/-!
# Coefficient costs for the signed quadratic lag sum

The finite coefficient box bounds the full ambient root count. All time and
coefficient sums below retain their signs; no cancellation estimate is asserted.
-/

namespace NormalNumbers.BorelClass.AffineCoefficients

open NormalNumbers SqrtTwoRoutes AffineHeight AffineFourier AffineSecondMoment
  AffineLag DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- At most two roots per coefficient triple, including degenerate triples in
the covering set only. -/
noncomputable def rootCover (H : ℕ) : Finset ℝ :=
  (QuadTail.box H).biUnion fun t =>
    {QuadTail.rootP t.1 t.2.1 t.2.2, QuadTail.rootM t.1 t.2.1 t.2.2}

theorem roots_subset_rootCover (H : ℕ) : roots H ⊆ rootCover H := by
  intro x hx
  obtain ⟨_, _, _, _, a, b, c, ha0, ha, hb, hc, hr⟩ := (mem_roots H x).mp hx
  have ht : (a, b, c) ∈ QuadTail.box H := by
    simpa only [QuadTail.box, Finset.mem_product, Finset.mem_Icc] using
      And.intro (abs_le.mp ha) (And.intro (abs_le.mp hb) (abs_le.mp hc))
  apply Finset.mem_biUnion.mpr
  refine ⟨(a, b, c), ht, ?_⟩
  rcases QuadTail.root_cases a b c ha0 x hr with rfl | rfl <;> simp

theorem card_box (H : ℕ) : (QuadTail.box H).card = (2 * H + 1) ^ 3 := by
  have h : (Finset.Icc (-(H : ℤ)) H).card = 2 * H + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [QuadTail.box, Finset.card_product, h]
  ring

/-- A uniform cubic upper bound on the actual bounded-height irrational roots. -/
@[blueprint (title := "Bounded-height quadratic roots have an explicit cubic cardinality bound")]
theorem card_roots_le (H : ℕ) : (roots H).card ≤ 2 * (2 * H + 1) ^ 3 := by
  calc
    _ ≤ (rootCover H).card := Finset.card_le_card (roots_subset_rootCover H)
    _ ≤ ∑ t ∈ QuadTail.box H,
        ({QuadTail.rootP t.1 t.2.1 t.2.2,
          QuadTail.rootM t.1 t.2.1 t.2.2} : Finset ℝ).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ QuadTail.box H, 2 := by
      apply Finset.sum_le_sum
      intro t ht
      exact Finset.card_le_two
    _ = _ := by simp [card_box, Nat.mul_comm]

theorem card_modes (R : ℕ) : (modes R).card = 2 * R := by
  have h : (0 : ℤ) ∈ Finset.Icc (-(R : ℤ)) R := by simp
  rw [modes, Finset.card_erase_of_mem h, Int.card_Icc]
  omega

/-- The discarded prefix is priced entirely in explicit polynomial parameters. -/
theorem prefix_cost_le (H R N T : ℕ) :
    2 * (modes R).card * (roots H).card * ((T : ℝ) / N) ^ 2 ≤
      8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 := by
  rw [card_modes]
  have hc : ((roots H).card : ℝ) ≤ 2 * (2 * (H : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_roots_le H
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 4 * (R : ℝ) * ((T : ℝ) / N) ^ 2 by positivity)]

/-- Divide out the common content without increasing any coefficient. -/
theorem primitive_normalization (H : ℕ) (a b c : ℤ) (ha : a ≠ 0)
    (hA : |a| ≤ (H : ℤ)) (hB : |b| ≤ (H : ℤ)) (hC : |c| ≤ (H : ℤ)) :
    ∃ A B C k : ℤ, 0 < A ∧ |A| ≤ (H : ℤ) ∧ |B| ≤ (H : ℤ) ∧
      |C| ≤ (H : ℤ) ∧ Nat.gcd A.natAbs (Nat.gcd B.natAbs C.natAbs) = 1 ∧
      k ≠ 0 ∧ a = k * A ∧ b = k * B ∧ c = k * C := by
  let g := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha)
  have hg0 : (g : ℤ) ≠ 0 := by omega
  obtain ⟨A, hAeq⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a.natAbs
    (Nat.gcd b.natAbs c.natAbs))
  obtain ⟨B, hBeq⟩ := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right a.natAbs
    (Nat.gcd b.natAbs c.natAbs)).trans (Nat.gcd_dvd_left b.natAbs c.natAbs))
  obtain ⟨C, hCeq⟩ := Int.natCast_dvd.mpr ((Nat.gcd_dvd_right a.natAbs
    (Nat.gcd b.natAbs c.natAbs)).trans (Nat.gcd_dvd_right b.natAbs c.natAbs))
  change a = (g : ℤ) * A at hAeq
  change b = (g : ℤ) * B at hBeq
  change c = (g : ℤ) * C at hCeq
  have hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs C.natAbs) = 1 := by
    have he : g = g * Nat.gcd A.natAbs (Nat.gcd B.natAbs C.natAbs) := by
      conv_lhs => unfold g; rw [hAeq, hBeq, hCeq]
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    exact (Nat.eq_of_mul_eq_mul_left hg (by simpa using he)).symm
  have bound (z Z : ℤ) (he : z = (g : ℤ) * Z) (hz : |z| ≤ (H : ℤ)) :
      |Z| ≤ (H : ℤ) := by
    rw [he, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ g)] at hz
    have hg1 : (1 : ℤ) ≤ g := by omega
    nlinarith [abs_nonneg Z]
  have hAb := bound a A hAeq hA
  have hBb := bound b B hBeq hB
  have hCb := bound c C hCeq hC
  have hA0 : A ≠ 0 := by intro h; simp [h] at hAeq; exact ha hAeq
  rcases lt_or_gt_of_ne hA0 with hneg | hpos
  · refine ⟨-A, -B, -C, -(g : ℤ), by omega, ?_, ?_, ?_, ?_, neg_ne_zero.mpr hg0,
      ?_, ?_, ?_⟩
    · simpa using hAb
    · simpa using hBb
    · simpa using hCb
    · simpa using hprim
    · simpa using hAeq
    · simpa using hBeq
    · simpa using hCeq
  · exact ⟨A, B, C, g, hpos, hAb, hBb, hCb, hprim, hg0, hAeq, hBeq, hCeq⟩

/-- A primitive coefficient triple permits cancellation of a common divisor. -/
theorem primitive_dvd_scale {a b c d k : ℤ}
    (hp : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1)
    (ha : d ∣ a * k) (hb : d ∣ b * k) (hc : d ∣ c * k) : d ∣ k := by
  have h := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha)
    (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hb) (Int.natAbs_dvd_natAbs.mpr hc))
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_mul, Nat.gcd_mul_right, hp, one_mul] using h

/-- An irrational root determines its positive primitive quadratic uniquely. -/
theorem primitive_unique {x : ℝ} (hx : Irrational x)
    {a b c A B C : ℤ} (ha : 0 < a) (hA : 0 < A)
    (hp : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1)
    (hP : Nat.gcd A.natAbs (Nat.gcd B.natAbs C.natAbs) = 1)
    (hr : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (hR : (A : ℝ) * x ^ 2 + B * x + C = 0) : a = A ∧ b = B ∧ c = C := by
  have hlin : (((a * C - A * c : ℤ) : ℚ) : ℝ) +
      (((a * B - A * b : ℤ) : ℚ) : ℝ) * x = (0 : ℚ) + (0 : ℚ) * x := by
    push_cast
    linear_combination (a : ℝ) * hR - (A : ℝ) * hr
  have hh := affine_coefficients hx hlin
  have hB : a * B = A * b := by
    have hz : a * B - A * b = 0 := by exact_mod_cast hh.2
    exact sub_eq_zero.mp hz
  have hC : a * C = A * c := by
    have hz : a * C - A * c = 0 := by exact_mod_cast hh.1
    exact sub_eq_zero.mp hz
  have hd : a ∣ A := primitive_dvd_scale hp
    (dvd_mul_right a A) (by rw [mul_comm b A, ← hB]; exact dvd_mul_right a B)
    (by rw [mul_comm c A, ← hC]; exact dvd_mul_right a C)
  have hD : A ∣ a := primitive_dvd_scale hP
    (dvd_mul_right A a) (by rw [mul_comm B a, hB]; exact dvd_mul_right A b)
    (by rw [mul_comm C a, hC]; exact dvd_mul_right A c)
  have he : a = A := le_antisymm (Int.le_of_dvd hA hd) (Int.le_of_dvd ha hD)
  subst A
  exact ⟨rfl, (mul_left_cancel₀ (ne_of_gt ha) hB).symm,
    (mul_left_cancel₀ (ne_of_gt ha) hC).symm⟩

/-- The full positive primitive coefficient box. -/
noncomputable def primitiveBox (H : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (QuadTail.box H).filter fun t => 0 < t.1 ∧
    Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1

/-- The at-most-two admissible roots of one coefficient triple. -/
noncomputable def coefficientRoots (t : ℤ × ℤ × ℤ) : Finset ℝ :=
  ({QuadTail.rootP t.1 t.2.1 t.2.2, QuadTail.rootM t.1 t.2.1 t.2.2} : Finset ℝ).filter
    fun x => Irrational x ∧ 0 < x ∧ x < 1 ∧
      (t.1 : ℝ) * x ^ 2 + t.2.1 * x + t.2.2 = 0

theorem mem_coefficientRoots {t : ℤ × ℤ × ℤ} (ht : t.1 ≠ 0) (x : ℝ) :
    x ∈ coefficientRoots t ↔ Irrational x ∧ 0 < x ∧ x < 1 ∧
      (t.1 : ℝ) * x ^ 2 + t.2.1 * x + t.2.2 = 0 := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_, h⟩
    rcases QuadTail.root_cases t.1 t.2.1 t.2.2 ht x h.2.2.2 with rfl | rfl <;> simp

theorem mem_primitiveBox {H : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ primitiveBox H ↔ |t.1| ≤ (H : ℤ) ∧ |t.2.1| ≤ (H : ℤ) ∧
      |t.2.2| ≤ (H : ℤ) ∧ 0 < t.1 ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1 := by
  simp only [primitiveBox, Finset.mem_filter, QuadTail.box, Finset.mem_product,
    Finset.mem_Icc, abs_le]
  tauto

/-- Exact coverage by primitive coefficients, with unchanged height. -/
theorem roots_eq_biUnion (H : ℕ) :
    roots H = (primitiveBox H).biUnion coefficientRoots := by
  ext x
  constructor
  · intro hx
    obtain ⟨hi, h0, h1, _, a, b, c, ha, hA, hB, hC, hr⟩ := (mem_roots H x).mp hx
    obtain ⟨A, B, C, k, hpos, hAb, hBb, hCb, hp, hk, ha, hb, hc⟩ :=
      primitive_normalization H a b c ha hA hB hC
    have hroot : (A : ℝ) * x ^ 2 + B * x + C = 0 := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      apply (mul_eq_zero.mp (show (k : ℝ) * ((A : ℝ) * x ^ 2 + B * x + C) = 0 by
        rw [ha, hb, hc] at hr
        push_cast at hr
        nlinarith [hr])).resolve_left hk'
    exact Finset.mem_biUnion.mpr ⟨(A, B, C),
      mem_primitiveBox.mpr ⟨hAb, hBb, hCb, hpos, hp⟩,
      (mem_coefficientRoots (ne_of_gt hpos) x).mpr ⟨hi, h0, h1, hroot⟩⟩
  · intro hx
    obtain ⟨⟨a, b, c⟩, ht, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ha, hb, hc, hpos, _⟩ := mem_primitiveBox.mp ht
    obtain ⟨hi, h0, h1, hr⟩ := (mem_coefficientRoots (ne_of_gt hpos) x).mp hx
    exact (mem_roots H x).mpr ⟨hi, h0, h1, not_false, a, b, c,
      ne_of_gt hpos, ha, hb, hc, hr⟩

/-- Different positive primitive triples have disjoint irrational root fibres. -/
theorem coefficientRoots_pairwise (H : ℕ) :
    (↑(primitiveBox H) : Set (ℤ × ℤ × ℤ)).PairwiseDisjoint coefficientRoots := by
  intro t ht u hu hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, _, _, htpos, htp⟩ := mem_primitiveBox.mp ht
  obtain ⟨_, _, _, hupos, hup⟩ := mem_primitiveBox.mp hu
  have hx' := (mem_coefficientRoots (ne_of_gt htpos) x).mp hx
  have hy' := (mem_coefficientRoots (ne_of_gt hupos) x).mp hy
  obtain ⟨ha, hb, hc⟩ := primitive_unique hx'.1 htpos hupos htp hup hx'.2.2.2 hy'.2.2.2
  exact hne (Prod.ext ha (Prod.ext hb hc))

/-- The coefficient sum is exact: no multiplicity weights or triangle inequality. -/
theorem rootSum_eq_coefficients (H : ℕ) (t : ℝ) :
    rootSum (roots H) t =
      ∑ q ∈ primitiveBox H, ∑ x ∈ coefficientRoots q, ee (t * x) := by
  rw [rootSum, roots_eq_biUnion, Finset.sum_biUnion (coefficientRoots_pairwise H)]

/-- All primitive coefficients and root branches, with the signed time sum intact. -/
noncomputable def coefficientLag (H b N T : ℕ) (h : ℤ) (d : ℕ) : ℂ :=
  ∑ q ∈ primitiveBox H, ∑ x ∈ coefficientRoots q,
    ∑ n ∈ Finset.range (N - T - d),
      ee ((h : ℝ) * (b : ℝ) ^ (T + n) * ((b : ℝ) ^ d - 1) * x)

@[blueprint (title := "Full quadratic lag sums are exactly signed primitive coefficient sums")]
theorem lagSum_eq_coefficients (H b N T : ℕ) (h : ℤ) (d : ℕ) :
    lagSum (roots H) b N T h d = coefficientLag H b N T h d := by
  unfold lagSum coefficientLag
  simp_rw [rootSum_eq_coefficients]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro n hn
  congr 1
  rw [pow_add]
  ring

/-- An explicit polynomial diagonal plus signed coefficient lag norms. -/
noncomputable def coefficientCost (H b N T : ℕ) (h : ℤ) : ℝ :=
  (((N - T : ℕ) : ℝ) * (2 * (2 * (H : ℝ) + 1) ^ 3) +
    2 * ∑ d ∈ Finset.Ico 1 (N - T), ‖coefficientLag H b N T h d‖) / (N : ℝ) ^ 2

theorem lagMomentCost_le_coefficientCost (H b N T : ℕ) (h : ℤ) :
    lagMomentCost (roots H) b N T h ≤ coefficientCost H b N T h := by
  unfold lagMomentCost coefficientCost
  simp_rw [lagSum_eq_coefficients]
  have hc : ((roots H).card : ℝ) ≤ 2 * (2 * (H : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_roots_le H
  gcongr

/-- The coefficient estimate needed by the actual exception-count consumer,
with the ambient root cardinality eliminated and every mode retained. -/
@[blueprint (title := "Primitive coefficient cancellation with explicit polynomial costs bounds Fourier exceptions")]
theorem fourierBadPoints_lt_of_coefficient_budget {b N T R H M : ℕ} (hTN : T ≤ N)
    {delta : ℝ} (hd : 0 < delta)
    (hbudget : 8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 +
      2 * (∑ h ∈ modes R, coefficientCost H b N T h) <
        (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_lag_budget hTN hd
  refine lt_of_le_of_lt (add_le_add (prefix_cost_le H R N T) ?_) hbudget
  gcongr with h hh
  exact lagMomentCost_le_coefficientCost H b N T h

/-- The sole remaining oscillatory term, summed over the complete mode/lag union. -/
noncomputable def coefficientTotal (H b N T R : ℕ) : ℝ :=
  ∑ h ∈ modes R, ∑ d ∈ Finset.Ico 1 (N - T), ‖coefficientLag H b N T h d‖

/-- Exact separation of the deterministic polynomial cost and the signed-sum cost. -/
theorem coefficient_budget_eq (H b N T R : ℕ) :
    8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 +
      2 * (∑ h ∈ modes R, coefficientCost H b N T h) =
    8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) ^ 2 + (N - T : ℕ)) / (N : ℝ) ^ 2 +
      4 * coefficientTotal H b N T R / (N : ℝ) ^ 2 := by
  simp only [coefficientCost]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, card_modes,
    Nat.cast_mul, Nat.cast_ofNat, div_pow]
  unfold coefficientTotal
  ring

/-- A single total signed coefficient bound now suffices; the prefix and
zero-lag costs are explicit polynomials in the height and frequency budgets. -/
@[blueprint (title := "The full coefficient cancellation budget separates polynomial and oscillatory costs")]
theorem fourierBadPoints_lt_of_coefficient_total {b N T R H M : ℕ} (hTN : T ≤ N)
    {delta : ℝ} (hd : 0 < delta)
    (hbudget :
      8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) ^ 2 + N) / (N : ℝ) ^ 2 +
      4 * coefficientTotal H b N T R / (N : ℝ) ^ 2 < (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_coefficient_budget hTN hd
  rw [coefficient_budget_eq]
  refine lt_of_le_of_lt ?_ hbudget
  have hq : ((N - T : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N T
  gcongr

end NormalNumbers.BorelClass.AffineCoefficients
