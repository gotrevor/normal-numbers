/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineSynchronization

/-!
# Third-translation cancellation and the primitive height boundary

Complete triples separated by one third cancel binary lag one at every
observation time. The bounded-height quadratic family, however, has
arbitrarily many low roots whose other two translates have primitive
leading coefficient nine times larger. Completing these triples and
charging the remainder by cardinality cannot give the unit lag bound.
-/

namespace NormalNumbers.BorelClass.AffineThirds

open NormalNumbers AffineHeight AffineFourier AffineSecondMoment
  AffineCoefficients AffineLag AffineSynchronization RadicalDerivative DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The three translates, represented as an inverse fiber without rounding. -/
noncomputable def triple (x : ℝ) : Finset ℝ := fiber 3 1 (3 * x)

@[simp] theorem triple_eq (x : ℝ) :
    triple x = {x, x + 1 / 3, x + 2 / 3} := by
  ext y
  simp [triple, fiber, preimage, Finset.range_add_one]
  ring_nf
  tauto

/-- Every integer frequency not divisible by three cancels exactly. -/
theorem rootSum_triple {t : ℤ} (ht : ¬ 3 ∣ t) (x : ℝ) :
    rootSum (triple x) t = 0 := by
  simpa [triple, ht] using rootSum_fiber (by decide : 0 < 3) 1 (3 * x) t

/-- The complementary resonance case is a full-multiplicity control. -/
theorem rootSum_triple_resonant {t : ℤ} (ht : 3 ∣ t) (x : ℝ) :
    rootSum (triple x) t = 3 * ee ((t : ℝ) * x) := by
  calc
    _ = 3 * ee ((t : ℝ) * (3 * x) / 3) := by
      simpa [triple, ht] using rootSum_fiber (by decide : 0 < 3) 1 (3 * x) t
    _ = _ := by congr 2; ring

/-- At even lag two, a one-row horizon retains all three phases. -/
theorem even_lag_control (x : ℝ) : ‖lagSum (triple x) 2 3 0 1 2‖ = 3 := by
  have he : lagSum (triple x) 2 3 0 1 2 = 3 * ee (3 * x) := by
    norm_num [lagSum] at ⊢
    simpa using rootSum_triple_resonant (dvd_refl (3 : ℤ)) x
  rw [he, norm_mul, norm_ee]
  norm_num

/-- Binary lag one never resonates with the denominator three. -/
@[blueprint (title := "Complete thirds cancel binary lag one at every observation time")]
theorem lagSum_triple (x : ℝ) (N T : ℕ) :
    lagSum (triple x) 2 N T 1 1 = 0 := by
  unfold lagSum
  apply Finset.sum_eq_zero
  intro n hn
  have ht : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ (T + n) := by
    intro h
    have hp : Prime (3 : ℤ) := by norm_num
    have := hp.dvd_of_dvd_pow h
    norm_num at this
  have he := rootSum_triple ht x
  convert he using 1 <;> push_cast <;> congr 1 <;> simp only [pow_succ] <;> ring

/-- A positive primitive leading coefficient cannot exceed the root height. -/
theorem leading_le_of_mem_roots {H : ℕ} {x : ℝ} (hx : x ∈ roots H)
    {a b c : ℤ} (ha : 0 < a)
    (hp : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) = 1)
    (hr : (a : ℝ) * x ^ 2 + b * x + c = 0) : a ≤ H := by
  obtain ⟨hi, _, _, _, A, B, C, hA, hAB, hBB, hCB, hR⟩ := (mem_roots H x).mp hx
  obtain ⟨A', B', C', k, hA', hAB', _, _, hp', hk, rfl, rfl, rfl⟩ :=
    primitive_normalization H A B C hA hAB hBB hCB
  have hR' : (A' : ℝ) * x ^ 2 + B' * x + C' = 0 := by
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    push_cast at hR
    apply (mul_eq_zero.mp (show (k : ℝ) * (A' * x ^ 2 + B' * x + C') = 0 by
      linear_combination hR)).resolve_left hkR
  have he := primitive_unique hi ha hA' hp hp' hr hR'
  simpa [he.1, abs_of_pos hA'] using hAB'

noncomputable def smallRoot (n : ℕ) : ℝ :=
  (-1 + Real.sqrt (12 * n + 29)) / (2 * (3 * n + 7))

lemma nonsquare_discriminant (n : ℕ) : ¬ IsSquare (12 * (n : ℤ) + 29) := by
  rintro ⟨v, hv⟩
  have hm := congrArg (fun z : ℤ => z % 3) hv
  have hvmod : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hvmod with h | h | h <;>
    simp [Int.add_emod, Int.mul_emod, h] at hm

lemma smallRoot_spec (n : ℕ) : Irrational (smallRoot n) ∧
    0 < smallRoot n ∧ smallRoot n < 1 / 3 ∧
      (3 * (n : ℝ) + 7) * smallRoot n ^ 2 + smallRoot n - 1 = 0 := by
  have hd : (0 : ℤ) ≤ 12 * n + 29 := by omega
  have hi := (irrational_sqrt_intCast_iff_of_nonneg hd).mpr (nonsquare_discriminant n)
  have hi' : Irrational (Real.sqrt (12 * (n : ℝ) + 29)) := by
    simpa using hi
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 12 * n + 29 by positivity)
  have hs0 := Real.sqrt_nonneg (12 * (n : ℝ) + 29)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : (0 : ℝ) < 2 * (3 * n + 7) := by positivity
  have hx : (3 * (n : ℝ) + 7) * smallRoot n ^ 2 + smallRoot n - 1 = 0 := by
    dsimp [smallRoot]
    have hs' := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) * 12 + 29 by positivity)
    field_simp
    nlinarith [hs']
  have hx0 : 0 < smallRoot n := by
    apply div_pos _ ha
    nlinarith
  refine ⟨?_, hx0, ?_, hx⟩
  · have hz : (2 * (3 * (n : ℤ) + 7)) ≠ 0 := by omega
    simpa [smallRoot, sub_eq_add_neg, add_comm] using
      (hi'.sub_intCast 1).div_intCast hz
  · have he : 0 ≤ (3 * (n : ℝ) + 7) * (smallRoot n - 1 / 3) ^ 2 := by positivity
    by_contra h
    have hg : 1 / 3 ≤ smallRoot n := le_of_not_gt h
    nlinarith [sq_nonneg (smallRoot n - 1 / 3), mul_nonneg hn (sq_nonneg (smallRoot n))]

theorem smallRoot_mem_roots (n : ℕ) {H : ℕ} (hH : 3 * n + 7 ≤ H) :
    smallRoot n ∈ roots H := by
  obtain ⟨hi, h0, h1, hr⟩ := smallRoot_spec n
  apply (mem_roots H _).mpr
  refine ⟨hi, h0, by linarith, by simp, 3 * n + 7, 1, -1,
    by omega, ?_, by norm_num; omega, by norm_num; omega, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hH
  · push_cast
    linarith

theorem smallRoot_injective : Function.Injective smallRoot := by
  intro m n he
  have hm := (smallRoot_spec m).2.2.2
  have hn := (smallRoot_spec n).2.2.2
  have hp := (smallRoot_spec n).2.1
  rw [he] at hm
  have hh : (m : ℝ) = n := by nlinarith [sq_pos_of_pos hp]
  exact_mod_cast hh

/-- Translation by one or two thirds has no hidden content cancellation. -/
theorem translated_primitive (n k : ℕ) (hk : k = 1 ∨ k = 2) :
    Nat.gcd (9 * (3 * n + 7))
      (Nat.gcd (9 - 6 * (3 * (n : ℤ) + 7) * k).natAbs
        ((3 * (n : ℤ) + 7) * k ^ 2 - 3 * k - 9).natAbs) = 1 := by
  let a : ℤ := 3 * n + 7
  let g := Nat.gcd (9 * (3 * n + 7))
    (Nat.gcd (9 - 6 * a * k).natAbs (a * k ^ 2 - 3 * k - 9).natAbs)
  have hA : (g : ℤ) ∣ 9 * a := by
    have hgA : g ∣ 9 * (3 * n + 7) := Nat.gcd_dvd_left _ _
    have hc := Int.natCast_dvd_natCast.mpr hgA
    simpa [a] using hc
  have hB : (g : ℤ) ∣ 9 - 6 * a * k := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hC : (g : ℤ) ∣ a * k ^ 2 - 3 * k - 9 := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have h9 : (g : ℤ) ∣ 27 := by
    convert dvd_add (dvd_mul_of_dvd_right hA (2 * k)) (dvd_mul_of_dvd_right hB 3) using 1 <;> ring
  have h9N : g ∣ 3 ^ 3 := by exact_mod_cast h9
  have hnot : ¬ (3 : ℤ) ∣ a * k ^ 2 - 3 * k - 9 := by
    intro h
    have hm := Int.emod_eq_zero_of_dvd h
    rcases hk with rfl | rfl <;> dsimp [a] at hm <;> omega
  obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp h9N
  change g = 1
  interval_cases j
  · simpa using hg
  · have : (3 : ℤ) ∣ a * k ^ 2 - 3 * k - 9 := by simpa [hg] using hC
    exact (hnot this).elim
  · have : (3 : ℤ) ∣ a * k ^ 2 - 3 * k - 9 := by
      exact dvd_trans (by norm_num : (3 : ℤ) ∣ 9) (by simpa [hg] using hC)
    exact (hnot this).elim
  · have : (3 : ℤ) ∣ a * k ^ 2 - 3 * k - 9 := by
      exact dvd_trans (by norm_num : (3 : ℤ) ∣ 27) (by simpa [hg] using hC)
    exact (hnot this).elim

/-- The translated roots cross the actual primitive height boundary. -/
@[blueprint (title := "Third-translates of a quadratic boundary family require ninefold leading height")]
theorem translate_not_mem_roots (n k H : ℕ) (hk : k = 1 ∨ k = 2)
    (hH : H < 9 * (3 * n + 7)) :
    smallRoot n + (k : ℝ) / 3 ∉ roots H := by
  intro hx
  have hp := translated_primitive n k hk
  have hp' : Nat.gcd (9 * (3 * (n : ℤ) + 7)).natAbs
      (Nat.gcd (9 - 6 * (3 * (n : ℤ) + 7) * k).natAbs
        ((3 * (n : ℤ) + 7) * k ^ 2 - 3 * k - 9).natAbs) = 1 := by
    have he : (9 * (3 * (n : ℤ) + 7)).natAbs = 9 * (3 * n + 7) := by
      rw [show 9 * (3 * (n : ℤ) + 7) = ((9 * (3 * n + 7) : ℕ) : ℤ) by push_cast; rfl]
      exact Int.natAbs_natCast _
    rw [he]
    exact hp
  have hroot := (smallRoot_spec n).2.2.2
  have hle := leading_le_of_mem_roots hx
    (a := 9 * (3 * n + 7)) (b := 9 - 6 * (3 * n + 7) * k)
    (c := (3 * n + 7) * k ^ 2 - 3 * k - 9) (by positivity) hp' (by
      push_cast
      linear_combination 9 * hroot)
  have : (9 * (3 * n + 7) : ℕ) ≤ H := by exact_mod_cast hle
  omega

/-- Low representatives whose two other third-translates leave the height box. -/
noncomputable def isolated (H : ℕ) : Finset ℝ :=
  (roots H).filter fun x => x < 1 / 3 ∧ x + 1 / 3 ∉ roots H ∧ x + 2 / 3 ∉ roots H

@[blueprint (title := "The quadratic height boundary leaves linearly many isolated third-orbits")]
theorem card_isolated_ge (M : ℕ) : M ≤ (isolated (6 * M + 7)).card := by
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
      refine ⟨smallRoot_mem_roots (M + k) (by omega), (smallRoot_spec _).2.2.1, ?_, ?_⟩
      · simpa using translate_not_mem_roots (M + k) 1 (6 * M + 7) (Or.inl rfl) (by omega)
      · simpa using translate_not_mem_roots (M + k) 2 (6 * M + 7) (Or.inr rfl) (by omega))

/-- Complete triples whose low representative belongs to the original family. -/
noncomputable def complete (H : ℕ) : Finset ℝ :=
  (roots H).filter fun x => x < 1 / 3 ∧ triple x ⊆ roots H

noncomputable def covered (H : ℕ) : Finset ℝ := (complete H).biUnion triple
noncomputable def remainder (H : ℕ) : Finset ℝ := roots H \ covered H

theorem covered_subset (H : ℕ) : covered H ⊆ roots H := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp hy).2.2 hx

theorem triples_disjoint (H : ℕ) :
    (↑(complete H) : Set ℝ).PairwiseDisjoint triple := by
  intro x hx y hy hne
  obtain ⟨hxR, hx1, _⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyR, hy1, _⟩ := Finset.mem_filter.mp hy
  have hx0 := ((mem_roots H x).mp hxR).2.1
  have hy0 := ((mem_roots H y).mp hyR).2.1
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [triple_eq, Finset.mem_insert, Finset.mem_singleton] at hz hz'
  rcases hz with hz | hz | hz <;> rcases hz' with hz' | hz' | hz' <;>
    apply hne <;> linarith

theorem lagSum_covered (H N T : ℕ) : lagSum (covered H) 2 N T 1 1 = 0 := by
  simp only [lagSum, rootSum, covered, Finset.sum_biUnion (triples_disjoint H)]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  exact lagSum_triple x N T

/-- Removing complete triples preserves the *entire signed* coefficient lag. -/
@[blueprint (title := "Exact third-orbit cancellation reduces the full primitive lag to its boundary remainder")]
theorem coefficientLag_eq_remainder (H N T : ℕ) :
    coefficientLag H 2 N T 1 1 = lagSum (remainder H) 2 N T 1 1 := by
  rw [← lagSum_eq_coefficients]
  have he : lagSum (remainder H) 2 N T 1 1 =
      lagSum (roots H) 2 N T 1 1 - lagSum (covered H) 2 N T 1 1 := by
    simp only [lagSum, rootSum, remainder, Finset.sum_sdiff_eq_sub (covered_subset H),
      Finset.sum_sub_distrib]
  rw [he, lagSum_covered, sub_zero]

theorem isolated_subset_remainder (H : ℕ) : isolated H ⊆ remainder H := by
  intro x hx
  obtain ⟨hxR, hx1, hxshift, _⟩ := Finset.mem_filter.mp hx
  apply Finset.mem_sdiff.mpr
  refine ⟨hxR, ?_⟩
  intro hcov
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hcov
  obtain ⟨hyR, hy1, hsub⟩ := Finset.mem_filter.mp hy
  have hy0 := ((mem_roots H y).mp hyR).2.1
  have he : x = y := by
    simp only [triple_eq, Finset.mem_insert, Finset.mem_singleton] at hxy
    rcases hxy with h | h | h <;> linarith
  subst y
  exact hxshift (hsub (by simp [triple_eq]))

theorem card_remainder_ge (M : ℕ) : M ≤ (remainder (6 * M + 7)).card :=
  (card_isolated_ge M).trans (Finset.card_le_card (isolated_subset_remainder _))

/-- The elementary bound left after exact completion; no cancellation in
this remainder is used. -/
theorem coefficientLag_le_remainder_charge (H N : ℕ) :
    ‖coefficientLag H 2 N 0 1 1‖ ≤ (N - 1 : ℕ) * (remainder H).card := by
  rw [coefficientLag_eq_remainder]
  unfold lagSum rootSum
  calc
    _ ≤ ∑ n ∈ Finset.range (N - 0 - 1),
        ∑ x ∈ remainder H, ‖ee ((1 : ℝ) *
          ((2 : ℝ) ^ (0 + n + 1) - 2 ^ (0 + n)) * x)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro n hn
      exact norm_sum_le _ _
    _ = _ := by simp [norm_ee, nsmul_eq_mul]

/-- A longer time horizon cannot pay this particular boundary charge.
This refutes the completion-plus-triangle certificate, not the actual lag bound. -/
@[blueprint (title := "The primitive height boundary defeats third-completion with an absolute remainder charge")]
theorem remainder_charge_gt_horizon (M N : ℕ) (hM : 2 ≤ M) (hN : 2 < N) :
    (N : ℝ) < (N - 1 : ℕ) * (remainder (6 * M + 7)).card := by
  have hc := card_remainder_ge M
  have hn : N < (N - 1) * (remainder (6 * M + 7)).card := by
    have hsub : N - 1 + 1 = N := by omega
    nlinarith
  exact_mod_cast hn

end NormalNumbers.BorelClass.AffineThirds
