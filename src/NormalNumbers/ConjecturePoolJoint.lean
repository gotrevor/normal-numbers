/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.MasterPiSq
import NormalNumbers.MasterConsequences
import NormalNumbers.StonehamSumsBoundary
import NormalNumbers.ExplicitPQ
import Architect

/-!
# The joint BBP pilot for π² and log 2

We use the repository's rational-projection formulation of joint normality.
The finite-family criterion below isolates the BBP representation required by
Hypothesis A.  The paper verification for the two-constant family is in
`docs/conjecture-pool/joint-pilot.md`.
-/

namespace NormalNumbers.ConjecturePool

open Filter Polynomial MasterConjectures

/-- Independence of the coordinates together with 1, expressed on rational projections. -/
def IrrationalProjections {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ q : Fin d → ℚ, q ≠ 0 → Irrational (∑ i, (q i : ℝ) * x i)

/-- Proper base-16 BBP data for each irrational projection.  Rational projections,
including the zero projection, need no representation for the criterion. -/
def HexProjectionData {d : ℕ} (x : Fin d → ℝ) : Prop :=
  ∀ q : Fin d → ℚ, Irrational (∑ i, (q i : ℝ) * x i) →
    ∃ p s : ℤ[X], p ≠ 0 ∧ p.natDegree < s.natDegree ∧
      (∀ n : ℕ, 1 ≤ n → s.eval (n : ℤ) ≠ 0) ∧
      Tendsto (fun n : ℕ => (16 : ℝ) ^ n * ((∑ i, (q i : ℝ) * x i) -
        kickedPartial 16 (fun j => ((p.eval (j : ℤ) : ℤ) : ℝ) /
          ((s.eval (j : ℤ) : ℤ) : ℝ)) n)) atTop (nhds 0)

/-- The arithmetic criterion holds in every binary power base. -/
@[blueprint (title := "Joint BBP normality from irrational projections")]
theorem jointNormal_two_pow_iff {d : ℕ} (x : Fin d → ℝ) (k : ℕ) (hk : 0 < k)
    (hA : BaileyCrandallHypA) (hBBP : HexProjectionData x) :
    IsRationallyJointNormal (2 ^ k) x ↔ IrrationalProjections x := by
  constructor
  · intro hj q hq
    have htwo := isNormal_of_isNormal_pow (b := 2) le_rfl hk (hj q hq)
    rintro ⟨r, hr⟩
    rw [← hr] at htwo
    exact ExplicitPQ.not_isNormal_two_ratCast r htwo
  · intro hi q hq
    obtain ⟨p, s, hp, hdeg, hs, ht⟩ := hBBP q (hi q hq)
    have hhex := hypA_isNormal_of_kicked hA p s 16 (by decide) hp hdeg hs
      _ (fun _ _ => rfl) _ (hi q hq) ht
    exact PowerBase.isNormal_pow (b := 2) (by decide) hk
      (isNormal_of_isNormal_pow (b := 2) (K := 4) le_rfl (by decide) hhex)

/-- One base-16 kick packages four consecutive terms of the binary log series. -/
noncomputable def logTwoHexKick (n : ℕ) : ℝ :=
  8 / (4 * (n : ℝ) - 3) + 4 / (4 * n - 2) + 2 / (4 * n - 1) + 1 / (4 * n)

theorem kickedPartial_logTwoHex (n : ℕ) :
    kickedPartial 16 logTwoHexKick n = lnTwoPartial (4 * n) := by
  induction n with
  | zero => simp [kickedPartial, lnTwoPartial]
  | succ n ih =>
    rw [kickedPartial, Finset.sum_range_succ]
    change kickedPartial 16 logTwoHexKick n + _ = _
    rw [ih, Nat.mul_succ]
    iterate 4 rw [lnTwoPartial_succ]
    simp only [logTwoHexKick, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    have hp : (2 : ℝ) ^ (4 * n) = (16 : ℝ) ^ n := by rw [pow_mul]; norm_num
    simp only [pow_succ, hp]
    rw [show 4 * ((n : ℝ) + 1) - 3 = 4 * n + 1 by ring,
        show 4 * ((n : ℝ) + 1) - 2 = 4 * n + 1 + 1 by ring,
        show 4 * ((n : ℝ) + 1) - 1 = 4 * n + 1 + 1 + 1 by ring,
        show 4 * ((n : ℝ) + 1) = 4 * n + 1 + 1 + 1 + 1 by ring]
    field_simp
    ring

/-- Four-at-a-time grouping preserves the scaled-tail condition in Hypothesis A. -/
theorem tendsto_logTwoHex_tail : Tendsto (fun n : ℕ => (16 : ℝ) ^ n *
    (Real.log 2 - kickedPartial 16 logTwoHexKick n)) atTop (nhds 0) := by
  have h := tendsto_pow_mul_lnTwoTail.comp
    (show Tendsto (fun n : ℕ => 4 * n) atTop atTop from
      tendsto_atTop_mono (fun n : ℕ => show n ≤ 4 * n by omega) tendsto_id)
  simpa [Function.comp_def, lnTwoTail, kickedPartial_logTwoHex, pow_mul,
    show (2 : ℝ) ^ 4 = 16 by norm_num] using h

/-- The proper BBP data for every irrational projection of the named pair. -/
def PiSqLogHexData : Prop := HexProjectionData ![Real.pi ^ 2, Real.log 2]

private noncomputable def logFactor (j : ℤ) : ℤ[X] := C 4 * X - C j

private noncomputable def logQ : ℤ[X] :=
  logFactor 3 * logFactor 2 * logFactor 1 * logFactor 0

private noncomputable def logP : ℤ[X] :=
  8 * logFactor 2 * logFactor 1 * logFactor 0 +
  4 * logFactor 3 * logFactor 1 * logFactor 0 +
  2 * logFactor 3 * logFactor 2 * logFactor 0 +
      logFactor 3 * logFactor 2 * logFactor 1

private theorem logQ_eval_ne (j : ℕ) (hj : 1 ≤ j) : logQ.eval (j : ℤ) ≠ 0 := by
  simp only [logQ, logFactor, eval_sub, eval_mul, eval_C, eval_X]
  apply ne_of_gt
  have : (1 : ℤ) ≤ j := by exact_mod_cast hj
  repeat' apply mul_pos
  all_goals omega

private theorem logRatio (j : ℕ) (hj : 1 ≤ j) :
    ((logP.eval (j : ℤ) : ℤ) : ℝ) / ((logQ.eval (j : ℤ) : ℤ) : ℝ) = logTwoHexKick j := by
  simp [logP, logQ, logFactor, logTwoHexKick]
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  field_simp (disch := linarith)

@[blueprint (title := "Proper BBP representations for the π² and log 2 projections")]
theorem piSqLogHexData : PiSqLogHexData := by
  intro q hi
  let a := q 0
  let b := q 1
  let A : ℤ := a.num * b.den
  let B : ℤ := b.num * a.den
  let D : ℤ := (a.den : ℤ) * b.den
  let P := C A * (piSqP * logQ) + C B * (logP * piSqQ)
  let Q := C D * (piSqQ * logQ)
  have hD : D ≠ 0 := mul_ne_zero (by exact_mod_cast a.den_nz) (by exact_mod_cast b.den_nz)
  have hQ (j : ℕ) (hj : 1 ≤ j) : Q.eval (j : ℤ) ≠ 0 := by
    simpa only [Q, eval_C, eval_mul] using
      mul_ne_zero hD (mul_ne_zero (piSqQ_ne j hj) (logQ_eval_ne j hj))
  have hval (j : ℕ) (hj : 1 ≤ j) :
      ((P.eval (j : ℤ) : ℤ) : ℝ) / ((Q.eval (j : ℤ) : ℤ) : ℝ) =
      (a : ℝ) * piSqShiftKick j + (b : ℝ) * logTwoHexKick j := by
    rw [← piSq_hr j hj, ← logRatio j hj, Rat.cast_def a, Rat.cast_def b]
    simp only [P, Q, A, B, D, eval_C, eval_add, eval_mul, Int.cast_add, Int.cast_mul,
      Int.cast_natCast]
    have hπ : ((piSqQ.eval (j : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast piSqQ_ne j hj
    have hL : ((logQ.eval (j : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast logQ_eval_ne j hj
    field_simp
  let r := fun j : ℕ => ((P.eval (j : ℤ) : ℤ) : ℝ) / ((Q.eval (j : ℤ) : ℤ) : ℝ)
  have hpart (n : ℕ) : kickedPartial 16 r n =
      (a : ℝ) * kickedPartial 16 piSqShiftKick n + (b : ℝ) * kickedPartial 16 logTwoHexKick n := by
    simp only [kickedPartial, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show r (j+1) = _ from hval (j+1) (by omega)]
    ring
  let x := (a : ℝ) * Real.pi ^ 2 + (b : ℝ) * Real.log 2
  change Irrational (∑ i, (q i : ℝ) * (![Real.pi ^ 2, Real.log 2] i)) at hi
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hi ⊢
  change Irrational x at hi
  have ht : Tendsto (fun n : ℕ => (16 : ℝ) ^ n * (x - kickedPartial 16 r n)) atTop (nhds 0) := by
    have h := ((tendsto_piSq_tail piSqBBP_proved).const_mul (a : ℝ)).add
      (tendsto_logTwoHex_tail.const_mul (b : ℝ))
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro n
    rw [hpart]
    dsimp [x]
    ring
  have hP : P ≠ 0 := by
    intro he
    have hzero (n : ℕ) : kickedPartial 16 r n = 0 := by simp [kickedPartial, r, he]
    simp only [hzero, sub_zero] at ht
    have hlim : Tendsto (fun n : ℕ => |(16 : ℝ)^n * x|) atTop (nhds 0) := by
      simpa using ht.abs
    have hle : |x| ≤ 0 := ge_of_tendsto' hlim fun n => by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (16 : ℝ)^n)]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
    exact hi (abs_nonpos_iff.mp hle ▸ ⟨0, by simp⟩)
  have hπQ : piSqQ ≠ 0 := fun h => piSqQ_ne 1 le_rfl (by simp [h])
  have hLQ : logQ ≠ 0 := fun h => logQ_eval_ne 1 le_rfl (by simp [h])
  have hdL : logQ.natDegree = 4 := by unfold logQ logFactor; compute_degree!
  have hdP : logP.natDegree ≤ 3 := by unfold logP logFactor; compute_degree!
  have hdeg : P.natDegree < Q.natDegree := by
    rw [show Q.natDegree = 18 by
      simp [Q, natDegree_mul, hD, hπQ, hLQ, piSqQ_natDegree, hdL]]
    have := piSqP_natDegree_le
    have := piSqQ_natDegree
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (natDegree_C_mul_le ..)
      exact lt_of_le_of_lt natDegree_mul_le (by omega : piSqP.natDegree + logQ.natDegree < 18)
    · apply lt_of_le_of_lt (natDegree_C_mul_le ..)
      exact lt_of_le_of_lt natDegree_mul_le (by omega : logP.natDegree + piSqQ.natDegree < 18)
  exact ⟨P, Q, hP, hdeg, hQ, ht⟩

/-- Hypothesis A reduces joint normality of this pair to precisely its arithmetic input. -/
@[blueprint (title := "Exact arithmetic criterion for joint normality of π² and log 2")]
theorem piSqLog_joint_iff (hA : BaileyCrandallHypA) (k : ℕ) (hk : 0 < k) :
    IsRationallyJointNormal (2 ^ k) ![Real.pi ^ 2, Real.log 2] ↔
      IrrationalProjections ![Real.pi ^ 2, Real.log 2] :=
  jointNormal_two_pow_iff _ k hk hA piSqLogHexData

/-- Schanuel supplies the algebraic independence premise via the prime 2 in
`algebraicIndependent_pi_log_primes_of_algIndepLogs` in lean-formalizations. -/
@[blueprint (title := "Joint normality of π² and log 2 from Hypothesis A and algebraic independence")]
theorem piSqLog_joint_of_algIndependent (hA : BaileyCrandallHypA)
    (h : AlgebraicIndependent ℚ ![Real.pi, Real.log 2]) (k : ℕ) (hk : 0 < k) :
    IsRationallyJointNormal (2 ^ k) ![Real.pi ^ 2, Real.log 2] := by
  apply (piSqLog_joint_iff hA k hk).2
  intro q hq
  rintro ⟨r, hr⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hr
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (q 0) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (q 1) * MvPolynomial.X 1
  have he : P = MvPolynomial.C r := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    simpa [P] using hr.symm
  have eval_at (v : Fin 2 → ℚ) : q 0 * v 0 ^ 2 + q 1 * v 1 = r := by
    simpa [P] using congrArg (MvPolynomial.eval v) he
  have hzero : r = 0 := by simpa using (eval_at 0).symm
  have h₀ : q 0 = 0 := by simpa [hzero] using eval_at ![1, 0]
  have h₁ : q 1 = 0 := by simpa [hzero] using eval_at ![0, 1]
  apply hq
  funext i
  fin_cases i <;> assumption

end NormalNumbers.ConjecturePool
