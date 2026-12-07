/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetZeroBlocks
import NormalNumbers.ConjugateDrift.CollatzResetQuadratic

/-!
# Genuine quadratic resets with arbitrarily long zero-carry blocks

For every L >= 2 and odd q, a square root of `1-2^(L+1)` has initial reset bits
consisting of L ones followed by L-1 zeros. Its irreducible quadratic carry is zero
at every cutoff `L < R < 2L`. In particular, neither degree and q nor the number
of preceding `01` transitions can uniformly bound zero-block lengths across
annihilators. The polynomial depends on L, so the fixed-polynomial conjecture
`NonlinearResetCarryZeros` remains open.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetZeroBlocks

open Polynomial Finset
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetRealization
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzFiniteFilter
open NormalNumbers.ConjugateDrift.CollatzCarry

theorem initialOnes_hasSum (q : ℕ) (ho : Odd q) (L : ℕ) :
    HasSum (fun e => (resetCoeffQ q (initialOnes L) e : ℚ_[2]) * 2 ^ e)
      (1 - 2 ^ L : ℚ_[2]) := by
  have hs := (summable_reset q ho (initialOnes L)).hasSum
  have ht (e : ℕ) (he : L + 1 ≤ e) : resetCoeffQ q (initialOnes L) e = 0 := by
    rw [resetCoeffQ_initialOnes]
    simp [show e ≠ 0 by omega, show e ≠ L by omega]
  have he := (dyadic_prefix_eq_iff _ (resetCoeffQ_zero_or_unit q ho (initialOnes L))
    _ hs (L + 1)).mpr (fun e he => by simp [ht e he])
  have hp : (∑ e ∈ range (L + 1), resetCoeffQ q (initialOnes L) e * (2 : ℚ) ^ e) =
      1 - 2 ^ L := by
    simpa [resetCarrierQ, eval_finsetSum] using resetCarrierQ_initialOnes_eval_two q L
  have hp' : (∑ e ∈ range (L + 1),
      (resetCoeffQ q (initialOnes L) e : ℚ_[2]) * 2 ^ e) = 1 - 2 ^ L := by exact_mod_cast hp
  rw [hp'] at he
  simpa only [he] using hs

/-- An actual irrational reset, not merely a finite prefix, realizes the long block. -/
@[blueprint (title := "Genuine irreducible quadratic resets have arbitrarily long zero-carry blocks")]
theorem exists_quadratic_reset_zero_block (q : ℕ) (ho : Odd q) (L : ℕ) (hL : 2 ≤ L) :
    ∃ (y : ℤ_[2]) (b : ℕ → Bool),
      aeval (y : ℚ_[2]) (blockPolynomial L) = 0 ∧
      HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]) ∧
      (∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) ∧
      (∀ i, i < 2 * L - 1 → b i = initialOnes L i) ∧
      (∀ R, R < 2 * L - 1 → zeroOneCount b R = 0) ∧
      (∀ R, L < R → R < 2 * L →
        carrySum (resetPolynomialCoeff q b (blockPolynomial L)) 0 R = 0) := by
  obtain ⟨y, hy, hnear⟩ := exists_block_root L hL
  obtain ⟨b, hb⟩ := exists_reset_hasSum q ho y
  have hyQ : (y : ℚ_[2]) ^ 2 = 1 - 2 ^ (L + 1) := by
    have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hy
    change (y : ℚ_[2]) ^ 2 = 1 - 2 ^ (L + 1) at h
    exact h
  have hroot : aeval (y : ℚ_[2]) (blockPolynomial L) = 0 := by
    simp [blockPolynomial, hyQ]
  have hp : ∀ i, i < 2 * L - 1 → b i = initialOnes L i := by
    apply reset_prefix_eq_of_close q ho b (initialOnes L) (y : ℚ_[2])
      (1 - 2 ^ L) hb (initialOnes_hasSum q ho L) (2 * L - 1)
    exact hnear.le
  have hirr : ∀ r : ℚ, (y : ℚ_[2]) ≠ (r : ℚ_[2]) := by
    intro r hr
    have hy' := hyQ
    rw [hr] at hy'
    have he : r ^ 2 = 1 - (2 : ℚ) ^ (L + 1) := by exact_mod_cast hy'
    apply (blockPolynomial_irreducible L).not_isRoot_of_natDegree_ne_one (by simp) (x := r)
    simpa [IsRoot, blockPolynomial, he]
  refine ⟨y, b, hroot, hb, reset_infinite_support_of_irrational q ho b _ hb hirr, hp, ?_, ?_⟩
  · intro R hR
    have hc : zeroOneCount b R = zeroOneCount (initialOnes L) R := by
      unfold zeroOneCount
      congr 1
      apply filter_congr
      intro i hi
      have hiR := mem_range.mp hi
      rw [hp i (by omega), hp (i + 1) (by omega)]
    rw [hc, zeroOneCount_initialOnes_all]
  · intro R hR hR'
    rw [reset_polynomial_carry_congr q b (initialOnes L) _ R
      (fun i hi => hp i (by omega))]
    exact initialOnes_block_carry_zero q L R (by omega) hR hR'.le

/-- A proposed repair of the signed count: bound every zero block by the number
of preceding transitions, uniformly over monic irreducible quadratic annihilators.
The genuine-root family below refutes this even at fixed q. -/
def QuadraticZeroBlockBound (q : ℕ) : Prop :=
  ∃ B : ℕ → ℕ, ∀ (b : ℕ → Bool) (y : ℚ_[2]),
    HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y →
    (∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) →
    ∀ P : ℚ[X], P.Monic → Irreducible P → P.natDegree = 2 → aeval y P = 0 →
      ∀ A G : ℕ, 0 < A →
        (∀ R, A ≤ R → R ≤ A + G → carrySum (resetPolynomialCoeff q b P) 0 R = 0) →
        G ≤ B (zeroOneCount b (A + G))

@[blueprint (title := "Transition counts alone cannot uniformly bound quadratic zero blocks")]
theorem not_quadraticZeroBlockBound (q : ℕ) (ho : Odd q) : ¬ QuadraticZeroBlockBound q := by
  rintro ⟨B, hB⟩
  let L := B 0 + 4
  obtain ⟨y, b, hy, hb, hinf, _, hc, hz⟩ := exists_quadratic_reset_zero_block q ho L (by omega)
  have h := hB b (y : ℚ_[2]) hb hinf (blockPolynomial L) (blockPolynomial_monic L)
    (blockPolynomial_irreducible L) (blockPolynomial_natDegree L) hy (L + 1) (L - 3)
    (by omega) (fun R hR hR' => hz R (by omega) (by omega))
  rw [hc (L + 1 + (L - 3)) (by omega)] at h
  dsimp [L] at h
  omega

end NormalNumbers.ConjugateDrift.CollatzResetZeroBlocks
