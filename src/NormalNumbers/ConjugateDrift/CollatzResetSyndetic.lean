/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetPowerLaw

/-!
# Bounded zero blocks suffice for the signed reset count

The signed carry argument does not need eventual nonvanishing.  It is enough that,
after a fixed initial segment, every bounded window contains a nonzero partial carry.
The bound may depend on the fixed annihilator.  This is formally weaker than
`NonlinearResetCarryZeros` (the converse is not claimed) and is not refuted by
the long-block family, whose annihilator changes with the block length.

For the original Collatz application we freeze only the orbit-restricted version:
the reset of an algebraic injective orbit, at its own minimal polynomial.  Arbitrary
algebraic reset values are not needed for the transition power law.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetSyndetic

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzCarryFamily
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzResetCount
open NormalNumbers.ConjugateDrift.CollatzResetBounds
open NormalNumbers.ConjugateDrift.CollatzResetArithmetic

/-- A fixed reset carry has bounded blocks of zero partial sums after a finite prefix. -/
def EventuallySyndeticResetCarry (q : ℕ) (b : ℕ → Bool) (P : ℚ[X]) : Prop :=
  ∃ L B : ℕ, ∀ R, L ≤ R → ∃ j, j ≤ B ∧
    carrySum (resetPolynomialCoeff q b P) 0 (R + j) ≠ 0

/-- The abstract signed carry count needs only bounded zero blocks, not eventual
nonvanishing.  A window of length `B + G` first reaches a nonzero partial carry
and then applies the usual denominator gap bound for the remaining `G` places. -/
@[blueprint (title := "Syndetic nonzero partial carries suffice for the signed carry count")]
theorem carry_count_q_of_syndetic_ne_zero (q : ℕ) (hq : 1 ≤ q) (γ : ℕ → ℚ)
    (r C : ℚ) (K : ℕ → ℕ) (hK : Monotone K) (B : ℕ)
    (hne : ∃ L, ∀ R, L ≤ R → ∃ j, j ≤ B ∧ carrySum γ r (R + j) ≠ 0)
    (hdiv : ∀ R, ∃ m : ℤ, carrySum γ r R * (q : ℚ) ^ K R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum γ r R| ≤ C * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C * q ^ K N < 2 ^ G →
      N < L + (((range N).filter (fun e => γ e ≠ 0)).card + 1) * (B + G) := by
  obtain ⟨L, hL⟩ := hne
  refine ⟨L, fun N G hG => ?_⟩
  have hC : 0 ≤ C := by
    have := hbd 0
    simp only [pow_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
  set f : ℕ → ℕ := fun n => ((range n).filter (fun e => γ e ≠ 0)).card with hf
  have hwin : ∀ R₀, L ≤ R₀ → R₀ + (B + G) ≤ N →
      ∃ e, R₀ ≤ e ∧ e < R₀ + (B + G) ∧ γ e ≠ 0 := by
    intro R₀ hR₀ hN
    obtain ⟨j, hj, hcarry⟩ := hL R₀ hR₀
    by_contra hno
    push_neg at hno
    have hgap := gap_bound_q q hq γ r C (K (R₀ + j + G)) (R₀ + j) G
      (fun e he₁ he₂ => hno e (by omega) (by omega)) hcarry
      (hdiv (R₀ + j + G)) (hbd (R₀ + j))
    have hindex : R₀ + j + G ≤ N := by omega
    have hmono : C * (q : ℚ) ^ K (R₀ + j + G) ≤ C * q ^ K N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (hK hindex)) hC
    linarith
  have hstep : ∀ a b, a ≤ b → (∃ e, a ≤ e ∧ e < b ∧ γ e ≠ 0) → f a + 1 ≤ f b := by
    rintro a b hab ⟨e, h₁, h₂, h₃⟩
    have hsub : (range a).filter (fun e => γ e ≠ 0) ⊂
        (range b).filter (fun e => γ e ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨e, by simp [h₂, h₃], by simp; omega⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨by omega, hx.2⟩
    exact Finset.card_lt_card hsub
  have hfmono : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hclaim : ∀ j, L + j * (B + G) ≤ N → j ≤ f (L + j * (B + G)) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have e₁ : L + (j + 1) * (B + G) = L + j * (B + G) + (B + G) := by ring
      rw [e₁] at hj ⊢
      have := ih (by omega)
      have := hstep _ _ (by omega) (hwin (L + j * (B + G)) (by omega) hj)
      omega
  by_contra hcon
  push_neg at hcon
  have h₁ := hclaim (f N + 1) (by nlinarith)
  have h₂ := hfmono _ _ (by nlinarith : L + (f N + 1) * (B + G) ≤ N)
  omega

theorem eventuallySyndeticResetCarry_of_eventually_ne_zero
    (q : ℕ) (b : ℕ → Bool) (P : ℚ[X])
    (h : ∃ L, ∀ R, L ≤ R → carrySum (resetPolynomialCoeff q b P) 0 R ≠ 0) :
    EventuallySyndeticResetCarry q b P := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, 0, fun R hR => ⟨0, le_rfl, by simpa using hL R hR⟩⟩

/-- The deterministic reset estimates plus bounded zero blocks give the same
transition power law as eventual nonvanishing.  The fixed block bound is absorbed
into the constant, so the exponent does not change. -/
@[blueprint (title := "Polynomial-dependent zero-block bounds force a transition power law")]
theorem reset_count_of_syndetic_ne_zero
    (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (P : ℚ[X]) (hroot : aeval y P = 0)
    (hsyn : EventuallySyndeticResetCarry q b P) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ (P.natDegree + 1) := by
  obtain ⟨d, hd, hdiv⟩ := exists_scaled_reset_carry_div q ho b y hy P hroot
  obtain ⟨L₀, B, hsyn⟩ := hsyn
  let Cq := (d : ℚ) * resetCarryBound P
  have hK : Monotone (fun R => P.natDegree * zeroOneCount b R) :=
    fun _ _ h => Nat.mul_le_mul_left _ (zeroOneCount_mono b h)
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hscaled : ∃ L, ∀ R, L ≤ R → ∃ j, j ≤ B ∧
      carrySum (scaledResetPolynomialCoeff d q b P) 0 (R + j) ≠ 0 := by
    refine ⟨L₀, fun R hR => ?_⟩
    obtain ⟨j, hj, hne⟩ := hsyn R hR
    refine ⟨j, hj, ?_⟩
    rw [carrySum_scaledResetPolynomialCoeff]
    exact mul_ne_zero hdQ hne
  obtain ⟨L, hL₀⟩ := carry_count_q_of_syndetic_ne_zero q (by omega)
    (scaledResetPolynomialCoeff d q b P) 0 Cq
    (fun R => P.natDegree * zeroOneCount b R) hK B hscaled hdiv
    (scaled_reset_carry_bound d q hq b P)
  have hL : ∀ N G : ℕ, Cq * q ^ (P.natDegree * zeroOneCount b N) < 2 ^ G →
      N < L + ((P.natDegree + 1) *
        (2 * (zeroOneCount b N + 1) + 1) ^ P.natDegree + 1) * (B + G) := by
    intro N G hG
    have h := hL₀ N G hG
    have heq : ((range N).filter (fun e => scaledResetPolynomialCoeff d q b P e ≠ 0)) =
        ((range N).filter (fun e => resetPolynomialCoeff q b P e ≠ 0)) := by
      ext e
      simp [scaledResetPolynomialCoeff, hdQ]
    rw [heq] at h
    exact h.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right (B + G)
      (Nat.succ_le_succ (card_resetPolynomialCoeff_support q (by omega) b P N))) L)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, Cq < 2 ^ c₀ := pow_unbounded_of_one_lt _ (by norm_num)
  let D := P.natDegree
  refine ⟨L, ((D + 1) * 3 ^ D + 1) * (B + q * D + c₀), fun N => ?_⟩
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
  have hg : B + (q * D * t + c₀) ≤ (B + q * D + c₀) * (t + 1) := by
    nlinarith
  have hb : ((D + 1) * (2 * (t + 1) + 1) ^ D + 1) *
      (B + (q * D * t + c₀)) ≤
      (((D + 1) * 3 ^ D + 1) * (B + q * D + c₀)) * (t + 1) ^ (D + 1) := by
    calc _ ≤ (((D + 1) * 3 ^ D + 1) * (t + 1) ^ D) *
          ((B + q * D + c₀) * (t + 1)) := Nat.mul_le_mul hs hg
      _ = _ := by rw [pow_succ]; ring
  exact hcount.le.trans (Nat.add_le_add_left hb L)

/-- The route-relevant cancellation premise.  It asks only about the unique reset
attached to an algebraic injective original orbit and only at that reset value's
minimal polynomial.  No arbitrary algebraic reset point occurs in the statement. -/
def InjectiveResetCarrySyndeticity (q : ℕ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (q : ℤ_[2]) 1 o b →
    Function.Injective o → IsAlgebraic ℤ (o 0) →
    ∀ y : ℚ_[2], HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y →
      IsAlgebraic ℚ y → EventuallySyndeticResetCarry q b (minpoly ℚ y)

/-- The earlier universal eventual-nonvanishing conjecture implies the new,
orbit-restricted bounded-block premise.  Degree one is already unconditional. -/
theorem injectiveResetCarrySyndeticity_of_nonlinearResetCarryZeros
    (hzeros : NonlinearResetCarryZeros) (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) :
    InjectiveResetCarrySyndeticity q := by
  intro o b horb hinj _ y hy halg
  have hinf := reset_infinite_support_of_injective q ho o b horb hinj
  have hi := halg.isIntegral
  let P := minpoly ℚ y
  have hm : P.Monic := minpoly.monic hi
  have hr : aeval y P = 0 := minpoly.aeval ℚ y
  have hdeg : 1 ≤ P.natDegree := minpoly.natDegree_pos hi
  apply eventuallySyndeticResetCarry_of_eventually_ne_zero
  by_cases hlin : P.natDegree = 1
  · exact ⟨1, fun R hR => monic_degree_one_carry_ne_zero q ho b y hy hinf P hm hlin hr R hR⟩
  · exact hzeros q hq ho b y hy hinf P hm (minpoly.irreducible hi) (by omega) hr

theorem algebraic_reset_count_of_syndetic
    (q : ℕ) (hq : 2 ≤ q) (ho : Odd q) (b : ℕ → Bool) (y : ℚ_[2])
    (hy : HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) y)
    (halg : IsAlgebraic ℚ y)
    (hsyn : EventuallySyndeticResetCarry q b (minpoly ℚ y)) :
    ∃ D L c : ℕ, 1 ≤ D ∧
      ∀ N, N ≤ L + c * (zeroOneCount b N + 1) ^ (D + 1) := by
  have hi := halg.isIntegral
  let P := minpoly ℚ y
  have hr : aeval y P = 0 := minpoly.aeval ℚ y
  obtain ⟨L, c, hc⟩ := reset_count_of_syndetic_ne_zero q hq ho b y hy P hr hsyn
  exact ⟨P.natDegree, L, c, minpoly.natDegree_pos hi, hc⟩

/-- The reset route needs only orbit-restricted algebraicity and orbit-restricted
bounded zero blocks.  This is the same literal `01` power-law conclusion as the
earlier theorem, under narrower cancellation quantifiers. -/
@[blueprint (title := "Orbit-restricted reset regularity forces a two-letter power-law dichotomy")]
theorem zeroOnePowerLaw_of_resetSyndeticity
    (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) (hA : InjectiveResetAlgebraicity q)
    (hS : InjectiveResetCarrySyndeticity q)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) :
    ¬ Function.Injective o ∨
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
        ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (zeroOneCount b N : ℝ) := by
  by_cases hinj : Function.Injective o
  · right
    obtain ⟨y, hy, hya⟩ := hA o b horb hinj halg
    have hsyn := hS o b horb hinj halg y hy hya
    obtain ⟨D, L, c, hD, hcount⟩ :=
      algebraic_reset_count_of_syndetic q (by omega) ho b y hy hya hsyn
    obtain ⟨c', N₀, hc', hpower⟩ :=
      powerLaw_of_count (zeroOneCount b) L c (D + 1) (by omega) hcount
    exact ⟨(1 : ℝ) / (D + 1 : ℕ), c', N₀, by positivity, hc', hpower⟩
  · exact Or.inl hinj

end NormalNumbers.ConjugateDrift.CollatzResetSyndetic
