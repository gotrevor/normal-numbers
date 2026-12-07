/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CantorSelfSimilar

/-!
# Existence of the two-map self-similar law

The coding map reads fair coins as affine branches.  A false coin applies `x ↦ x / 2`; a true
coin applies `x ↦ (x + 1) / 6`.  Pushing the fair-coin product measure through this convergent
coding gives the required stationary probability measure.
-/

open MeasureTheory
open scoped ENNReal

namespace NormalNumbers.CollatzMirror.TwoMapExistence

open NormalNumbers.ExplicitSquare
open NormalNumbers.CantorSelfSimilar

/-- Contraction ratio selected by one coin. -/
noncomputable def branchRatio (b : Bool) : ℝ := if b then 1 / 6 else 1 / 2

/-- Translation selected by one coin. -/
noncomputable def branchOffset (b : Bool) : ℝ := if b then 1 / 6 else 0

private lemma branchRatio_nonneg (b : Bool) : 0 ≤ branchRatio b := by
  cases b <;> simp [branchRatio] <;> positivity

private lemma branchRatio_le (b : Bool) : branchRatio b ≤ (1 / 2 : ℝ) := by
  cases b <;> simp [branchRatio] <;> norm_num

private lemma branchOffset_nonneg (b : Bool) : 0 ≤ branchOffset b := by
  cases b <;> simp [branchOffset] <;> positivity

private lemma branchOffset_le (b : Bool) : branchOffset b ≤ (1 / 6 : ℝ) := by
  cases b <;> simp [branchOffset] <;> norm_num

/-- The contribution made by the `n`-th affine branch. -/
noncomputable def codeTerm (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  branchOffset (ω n) * ∏ j ∈ Finset.range n, branchRatio (ω j)

private lemma codeTerm_nonneg (ω : ℕ → Bool) (n : ℕ) : 0 ≤ codeTerm ω n := by
  apply mul_nonneg (branchOffset_nonneg _)
  exact Finset.prod_nonneg fun _ _ => branchRatio_nonneg _

private lemma codeTerm_le (ω : ℕ → Bool) (n : ℕ) :
    codeTerm ω n ≤ (1 / 6 : ℝ) * (1 / 2 : ℝ) ^ n := by
  unfold codeTerm
  apply mul_le_mul (branchOffset_le _) ?_ (Finset.prod_nonneg fun _ _ => branchRatio_nonneg _)
    (by positivity)
  calc
    ∏ j ∈ Finset.range n, branchRatio (ω j) ≤ ∏ _j ∈ Finset.range n, (1 / 2 : ℝ) := by
      exact Finset.prod_le_prod₀ (fun _ _ => branchRatio_nonneg _) (fun _ _ => branchRatio_le _)
    _ = (1 / 2 : ℝ) ^ n := by simp

lemma codeTerm_summable (ω : ℕ → Bool) : Summable (codeTerm ω) := by
  exact Summable.of_nonneg_of_le (codeTerm_nonneg ω) (codeTerm_le ω)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      (1 / 6 : ℝ))

/-- The point coded by an infinite fair-coin branch sequence. -/
noncomputable def point (ω : ℕ → Bool) : ℝ := ∑' n, codeTerm ω n

lemma measurable_point : Measurable point := by
  apply Measurable.tsum
  intro n
  have h1 : Measurable fun ω : ℕ → Bool => branchOffset (ω n) :=
    (measurable_of_countable branchOffset).comp (measurable_pi_apply n)
  have h2 : Measurable fun ω : ℕ → Bool => ∏ j ∈ Finset.range n, branchRatio (ω j) :=
    Finset.measurable_prod _ fun j _ =>
      (measurable_of_countable branchRatio).comp (measurable_pi_apply j)
  exact h1.mul h2

private lemma prod_branchRatio_consB (c : Bool) (ω : ℕ → Bool) (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), branchRatio (consB c ω j) =
      branchRatio c * ∏ j ∈ Finset.range n, branchRatio (ω j) := by
  induction n with
  | zero => simp [consB]
  | succ n ih =>
      calc
        ∏ j ∈ Finset.range (n + 1 + 1), branchRatio (consB c ω j) =
            (∏ j ∈ Finset.range (n + 1), branchRatio (consB c ω j)) *
              branchRatio (consB c ω (n + 1)) := by rw [Finset.prod_range_succ]
        _ = (branchRatio c * ∏ j ∈ Finset.range n, branchRatio (ω j)) *
              branchRatio (ω n) := by rw [ih]; simp [consB]
        _ = branchRatio c * ∏ j ∈ Finset.range (n + 1), branchRatio (ω j) := by
          rw [Finset.prod_range_succ]
          ring

private lemma codeTerm_cons_succ (c : Bool) (ω : ℕ → Bool) (n : ℕ) :
    codeTerm (consB c ω) (n + 1) = branchRatio c * codeTerm ω n := by
  unfold codeTerm
  rw [prod_branchRatio_consB]
  simp [consB]
  ring

/-- Prepending a coin applies its corresponding affine branch to the coded tail. -/
lemma point_consB (c : Bool) (ω : ℕ → Bool) :
    point (consB c ω) = branchOffset c + branchRatio c * point ω := by
  unfold point
  rw [← (codeTerm_summable (consB c ω)).sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  rw [tsum_congr (codeTerm_cons_succ c ω), tsum_mul_left]
  simp [codeTerm, consB]

lemma point_consB_false (ω : ℕ → Bool) : point (consB false ω) = point ω / 2 := by
  rw [point_consB]
  simp [branchOffset, branchRatio]
  ring

lemma point_consB_true (ω : ℕ → Bool) : point (consB true ω) = (point ω + 1) / 6 := by
  rw [point_consB]
  simp [branchOffset, branchRatio]
  ring

/-- A probability measure stationary for `x ↦ x/2` and `x ↦ (x+1)/6`. -/
theorem exists_stationary : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ν = (2⁻¹ : ℝ≥0∞) • (ν.map fun x : ℝ => x / 2) +
      (2⁻¹ : ℝ≥0∞) • (ν.map fun x : ℝ => (x + 1) / 6) := by
  let ν : Measure ℝ := coinMeasure.map point
  have hνprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  refine ⟨ν, hνprob, ?_⟩
  have hmapped := congrArg (fun m : Measure (ℕ → Bool) => m.map point) coinMeasure_eq
  rw [Measure.map_add _ _ measurable_point, Measure.map_smul _ measurable_point.aemeasurable,
    Measure.map_smul _ measurable_point.aemeasurable,
    Measure.map_map measurable_point (measurable_consB true),
    Measure.map_map measurable_point (measurable_consB false)] at hmapped
  have htrue : point ∘ consB true = (fun x : ℝ => (x + 1) / 6) ∘ point := by
    funext ω
    exact point_consB_true ω
  have hfalse : point ∘ consB false = (fun x : ℝ => x / 2) ∘ point := by
    funext ω
    exact point_consB_false ω
  rw [htrue, hfalse] at hmapped
  dsimp [ν]
  rw [Measure.map_map (by fun_prop) measurable_point,
    Measure.map_map (by fun_prop) measurable_point]
  simpa [add_comm] using hmapped

end NormalNumbers.CollatzMirror.TwoMapExistence
