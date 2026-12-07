/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetArithmetic

/-!
# The nonlinear cancellation premise implies a literal transition power law

Both deterministic arithmetic estimates are theorems. The only conjectural input to this
nonlinear reset count is eventual nonvanishing; algebraicity of the reset associated to an
original Collatz orbit remains a separate issue.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetPowerLaw

open Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetCount
open NormalNumbers.ConjugateDrift.CollatzResetBounds
open NormalNumbers.ConjugateDrift.CollatzResetArithmetic

/-- The complete signed reset count, with exact cancellation isolated as the only extra input. -/
@[blueprint (title := "Eventual reset noncancellation gives a transition power law without arithmetic assumptions")]
theorem reset_count_of_eventually_ne_zero
    (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (P : ℚ[X]) (hroot : aeval y P = 0)
    (hne : ∃ L, ∀ R, L ≤ R → carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ (P.natDegree + 1) := by
  obtain ⟨d, hd, hdiv⟩ := exists_scaled_reset_carry_div q ho b y hy P hroot
  let Cq := (d : ℚ) * resetCarryBound P
  have hK : Monotone (fun R => P.natDegree * zeroOneCount b R) :=
    fun _ _ h => Nat.mul_le_mul_left _ (zeroOneCount_mono b h)
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hscaled : ∃ L, ∀ R, L ≤ R →
      carrySum (scaledResetPolynomialCoeff d q b P) 0 R ≠ 0 := by
    obtain ⟨L, hL⟩ := hne
    refine ⟨L, fun R hR => ?_⟩
    rw [carrySum_scaledResetPolynomialCoeff]
    exact mul_ne_zero hdQ (hL R hR)
  obtain ⟨L, hL₀⟩ := carry_count_q_of_eventually_ne_zero q (by omega)
    (scaledResetPolynomialCoeff d q b P) 0 Cq
    (fun R => P.natDegree * zeroOneCount b R) hK hscaled hdiv
    (scaled_reset_carry_bound d q hq b P)
  have hL : ∀ N G : ℕ, Cq * q ^ (P.natDegree * zeroOneCount b N) < 2 ^ G →
      N < L + ((P.natDegree + 1) *
        (2 * (zeroOneCount b N + 1) + 1) ^ P.natDegree + 1) * G := by
    intro N G hG
    have h := hL₀ N G hG
    have heq : ((range N).filter (fun e => scaledResetPolynomialCoeff d q b P e ≠ 0)) =
        ((range N).filter (fun e => resetPolynomialCoeff q b P e ≠ 0)) := by
      ext e
      simp [scaledResetPolynomialCoeff, hdQ]
    rw [heq] at h
    exact h.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right G
      (Nat.succ_le_succ (card_resetPolynomialCoeff_support q (by omega) b P N))) L)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, Cq < 2 ^ c₀ := pow_unbounded_of_one_lt _ (by norm_num)
  let D := P.natDegree
  refine ⟨L, ((D + 1) * 3 ^ D + 1) * (q * D + c₀), fun N => ?_⟩
  let t := zeroOneCount b N
  have hqpow : (q : ℚ) ≤ 2 ^ q := by exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have hG : Cq * (q : ℚ) ^ (D * t) < 2 ^ (q * D * t + c₀) := by
    calc Cq * (q : ℚ) ^ (D * t) < 2 ^ c₀ * q ^ (D * t) :=
          mul_lt_mul_of_pos_right hc₀ (pow_pos (by exact_mod_cast ho.pos) _)
      _ ≤ 2 ^ c₀ * (2 ^ q) ^ (D * t) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqpow _) (by positivity)
      _ = 2 ^ (q * D * t + c₀) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hcount := hL N (q * D * t + c₀) hG
  have hp : 1 ≤ (t + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hs : (D + 1) * (2 * (t + 1) + 1) ^ D + 1 ≤
      ((D + 1) * 3 ^ D + 1) * (t + 1) ^ D := by
    have hm : (2 * (t + 1) + 1) ^ D ≤ 3 ^ D * (t + 1) ^ D := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) D
    nlinarith
  have hg : q * D * t + c₀ ≤ (q * D + c₀) * (t + 1) := by nlinarith
  have hb : ((D + 1) * (2 * (t + 1) + 1) ^ D + 1) * (q * D * t + c₀) ≤
      (((D + 1) * 3 ^ D + 1) * (q * D + c₀)) * (t + 1) ^ (D + 1) := by
    calc _ ≤ (((D + 1) * 3 ^ D + 1) * (t + 1) ^ D) *
          ((q * D + c₀) * (t + 1)) := Nat.mul_le_mul hs hg
      _ = _ := by rw [pow_succ]; ring
  exact hcount.le.trans (Nat.add_le_add_left hb L)

/-- A degree-D nonlinear reset root has at least power-law many literal `01` transitions,
conditional only on the frozen nonlinear eventual-nonvanishing conjecture. -/
@[blueprint (title := "Nonlinear reset noncancellation forces a literal 01 transition power law")]
theorem reset_count_of_nonlinearResetCarryZeros
    (hzeros : NonlinearResetCarryZeros) (q : ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0)
    (P : ℚ[X]) (hmonic : P.Monic) (hirr : Irreducible P)
    (hdeg : 2 ≤ P.natDegree) (hroot : aeval y P = 0) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ (P.natDegree + 1) :=
  reset_count_of_eventually_ne_zero q (by omega) ho b y hy P hroot
    (hzeros q hq ho b y hy hinf P hmonic hirr hdeg hroot)

/-- The rational reset case is unconditional: its linear minimal carry cannot cancel. -/
@[blueprint (title := "An infinite rational reset has at least square-root many 01 transitions")]
theorem rational_reset_count (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (b : ℕ → Bool) (r : ℚ)
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (r : ℚ_[2]))
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ 2 := by
  have hroot : aeval (r : ℚ_[2]) (X - C r : ℚ[X]) = 0 := by simp
  have hne : ∃ L, ∀ R, L ≤ R → carrySum (resetPolynomialCoeff q b (X - C r)) 0 R ≠ 0 := by
    refine ⟨1, fun R hR => ?_⟩
    exact monic_degree_one_carry_ne_zero q ho b (r : ℚ_[2]) hy hinf (X - C r)
      (monic_X_sub_C r) (natDegree_X_sub_C r) hroot R hR
  simpa only [natDegree_X_sub_C] using
    reset_count_of_eventually_ne_zero q hq ho b (r : ℚ_[2]) hy (X - C r) hroot hne

/-- Minimal polynomials combine the unconditional linear case with the nonlinear premise. -/
theorem algebraic_reset_count (hzeros : NonlinearResetCarryZeros)
    (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (hinf : ∀ M, ∃ e, M ≤ e ∧ resetCoeffQ q b e ≠ 0) (halg : IsAlgebraic ℚ y) :
    ∃ D L c : ℕ, 1 ≤ D ∧ ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ (D + 1) := by
  have hi := halg.isIntegral
  let P := minpoly ℚ y
  have hm : P.Monic := minpoly.monic hi
  have hr : aeval y P = 0 := minpoly.aeval ℚ y
  have hdeg : 1 ≤ P.natDegree := minpoly.natDegree_pos hi
  have hne : ∃ L, ∀ R, L ≤ R → carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0 := by
    by_cases hlin : P.natDegree = 1
    · exact ⟨1, fun R hR => monic_degree_one_carry_ne_zero q ho b y hy hinf P hm hlin hr R hR⟩
    · exact hzeros q hq ho b y hy hinf P hm (minpoly.irreducible hi) (by omega) hr
  obtain ⟨L, c, hc⟩ := reset_count_of_eventually_ne_zero q (by omega) ho b y hy P hr hne
  exact ⟨P.natDegree, L, c, hdeg, hc⟩

/-- The full conditional payoff on the original Collatz orbit. Both unresolved arithmetic
premises are explicit: reset algebraicity and eventual nonlinear noncancellation. -/
@[blueprint (title := "Reset algebraicity and noncancellation force a two-letter power-law dichotomy")]
theorem zeroOnePowerLaw_of_resetAlgebraicity (hzeros : NonlinearResetCarryZeros)
    (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) (hA : InjectiveResetAlgebraicity q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : CollatzBorel.IsOrbit (q : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) :
    ¬ Function.Injective o ∨
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
        ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (zeroOneCount b N : ℝ) := by
  by_cases hinj : Function.Injective o
  · right
    obtain ⟨y, hy, hya⟩ := hA o b horb hinj halg
    obtain ⟨D, L, c, hD, hcount⟩ := algebraic_reset_count hzeros q hq ho b y hy
      (reset_infinite_support_of_injective q ho o b horb hinj) hya
    obtain ⟨c', N₀, hc', hpower⟩ := powerLaw_of_count (zeroOneCount b) L c (D + 1) (by omega) hcount
    exact ⟨(1 : ℝ) / (D + 1 : ℕ), c', N₀, by positivity, hc', hpower⟩
  · exact Or.inl hinj

end NormalNumbers.ConjugateDrift.CollatzResetPowerLaw
