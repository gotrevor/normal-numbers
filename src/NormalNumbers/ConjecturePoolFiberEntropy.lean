/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolFiberFinite

/-!
# Fiber collisions and entropy: the finite layer of `FiberCollisionDecay`

`ConjecturePoolHostFiber` reduced the lane's Rudolph input to `HostFiber.FiberCollisionDecay`: for a
`×3`-invariant probability `μ` with exponentially small ternary cylinders, the fiber collision
`fiberQ μ (k+1) L` is small uniformly in the tail rank `L`.  This file is the finite half of a proof
of that node.  Everything here is a statement about the finitely many cell masses
`cellMass μ (3^n) w = μ(cell w)`; no conditional expectation appears.

**Objects.**
* `collision μ K L = Σ_a Σ_j μ(j·3^L + a)² / μ(a)`: the expected collision of the head (top `K`
  ternary digits) given the next `L` digits.  `fiberQ ≤ √collision` (`fiberQ_le_sqrt_collision`).
* `cellEntropy μ n = Σ_w negMulLog μ(w)`: Shannon entropy of the rank-`3^n` cell partition.

**The finite theorem** (`collision_le_one_sub`).  For each rate `ρ < 1` there are `K₀` and `θ₀ > 0`,
depending on `ρ` only, such that every `×3`-invariant probability with cylinder decay at rate `ρ`
(any constant) has `collision μ K₀ L ≤ 1 - θ₀` for every `L`.  Proof:
* stationarity makes the entropy increments `Δ_n = H_{n+1} - H_n` non-increasing
  (`cellEntropy_add_two_le`, submodularity of Shannon entropy);
* decay gives `H_n ≥ n log(1/ρ) - log C` (`cellEntropy_ge`), so every `Δ_n ≥ log(1/ρ)`
  (`cellEntropy_succ_sub_ge`; the constant `C` drops out);
* hence `H(head_K | tail_L) = H_{K+L} - H_L ≥ K log(1/ρ)`;
* a Fano-type bound (`cellEntropy_add_sub_le`) caps the same conditional entropy by
  `(1 + K log 3)(1 - q) + √(1 - q)`, `q = collision μ K L`.

That the constants do not depend on `C` is what the limit layer (`ConjecturePoolFiberMartingale`)
uses: it applies `collision_le_one_sub` to an invariant sub-measure of `μ`, renormalized.
-/

open MeasureTheory Finset Real

namespace NormalNumbers.ConjecturePoolDigits.FiberEntropy

open HostFiber FiberLevy

/-- Mass of the rank-`N` cell `c`, i.e. of `[c/N, (c+1)/N)` on the circle. -/
noncomputable def cellMass (μ : Measure UnitAddCircle) (N c : ℕ) : ℝ :=
  μ.real (cell N ⁻¹' {c})

/-- The expected collision of the top `K` ternary digits given the next `L` digits. -/
noncomputable def collision (μ : Measure UnitAddCircle) (K L : ℕ) : ℝ :=
  ∑ a ∈ range (3^L), ∑ j ∈ range (3^K),
    (cellMass μ (3^K * 3^L) (j * 3^L + a)) ^ 2 / cellMass μ (3^L) a

/-- Shannon entropy (natural logarithm) of the rank-`3^n` cell partition. -/
noncomputable def cellEntropy (μ : Measure UnitAddCircle) (n : ℕ) : ℝ :=
  ∑ w ∈ range (3^n), negMulLog (cellMass μ (3^n) w)

/-- Exponential decay of the ternary cells at rate `ρ`, with some constant. -/
def DecayAt (μ : Measure UnitAddCircle) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, m < 3^k → cellMass μ (3^k) m ≤ C * ρ^k

/-! ## Cell bookkeeping -/

theorem cellMass_eq_cm (μ : Measure UnitAddCircle) (n w : ℕ) :
    cellMass μ (3 ^ n) w = circleCoding.cm μ n w := rfl

theorem cellEntropy_eq_ent (μ : Measure UnitAddCircle) (n : ℕ) :
    cellEntropy μ n = circleCoding.ent μ n := rfl

theorem collision_eq_circleColl (μ : Measure UnitAddCircle) (K L : ℕ) :
    collision μ K L = circleCoding.coll μ K L := by
  simp [collision, DigitCoding.coll, DigitCoding.cm, cellMass, pow_add]

theorem cell_preimage_eq_image (k m : ℕ) (hm : m < 3 ^ k) :
    cell (3 ^ k) ⁻¹' {m} = (fun x : ℝ => (x : UnitAddCircle)) ''
      Set.Ico ((m : ℝ) / 3 ^ k) (((m : ℝ) + 1) / 3 ^ k) := by
  have hpos : (0 : ℝ) < 3 ^ k := by positivity
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_Ico]
  constructor
  · intro hx
    refine ⟨lift x, ?_, coe_lift x⟩
    have h0 := (lift_mem x).1
    unfold cell at hx
    rw [Nat.floor_eq_iff (by positivity)] at hx
    push_cast at hx
    constructor
    · rw [div_le_iff₀ hpos]; linarith [hx.1]
    · rw [lt_div_iff₀ hpos]; linarith [hx.2]
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hm' : ((m : ℝ) + 1) ≤ 3 ^ k := by exact_mod_cast hm
    have ht0 : 0 ≤ t := le_trans (by positivity) ht1
    have ht1' : t < 1 := lt_of_lt_of_le ht2 (by rw [div_le_one hpos]; exact hm')
    unfold cell
    rw [lift_coe', Int.fract_eq_self.2 ⟨ht0, ht1'⟩, Nat.floor_eq_iff (by positivity)]
    push_cast
    rw [div_le_iff₀ hpos] at ht1
    rw [lt_div_iff₀ hpos] at ht2
    constructor <;> linarith

/-- The cell of a point is the image of a half-open interval: `TernaryCylinderDecay` in cell form. -/
theorem exists_decayAt_of_ternaryCylinderDecay {μ : Measure UnitAddCircle}
    (h : RudolphFourier.TernaryCylinderDecay μ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ DecayAt μ ρ := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hdec⟩ := h
  refine ⟨ρ, hρ, hρ1, C, hC, fun k m hm => ?_⟩
  unfold cellMass
  rw [cell_preimage_eq_image k m hm]
  exact hdec k m hm

/-- The lap-19 frozen form of `cellMass_tail`, with no finiteness hypothesis on `μ`.
**Refuted (lap 20)** by `not_cellMassTailUnconditional`: `μ.real` sends infinite masses
to `0`, so an infinite invariant atom inside a tail cell breaks additivity.  The leaf is now
`cellMass_tail` with `[IsFiniteMeasure μ]`; no downstream declaration used the unconditional form. -/
def CellMassTailUnconditional : Prop :=
  ∀ μ : Measure UnitAddCircle, MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ →
    ∀ K L a : ℕ, a < 3 ^ L →
      cellMass μ (3 ^ L) a = ∑ j ∈ range (3 ^ K), cellMass μ (3 ^ K * 3 ^ L) (j * 3 ^ L + a)

theorem cell_coe_of_mem (N : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    cell N (t : UnitAddCircle) = ⌊(N : ℝ) * t⌋₊ := by
  unfold cell; rw [lift_coe', Int.fract_eq_self.2 ⟨h0, h1⟩]

/-- An infinite `×3`-invariant measure: an infinite atom at `0` plus the period-2 orbit
`{1/8, 3/8}`. -/
noncomputable def tailCounterMeasure : Measure UnitAddCircle :=
  (⊤ : ENNReal) • Measure.dirac 0 + Measure.dirac ((1 / 8 : ℝ) : UnitAddCircle) +
    Measure.dirac ((3 / 8 : ℝ) : UnitAddCircle)

theorem tailCounterMeasure_invariant :
    MeasurePreserving (fun x : UnitAddCircle => 3 • x) tailCounterMeasure tailCounterMeasure := by
  have hm : Measurable (fun x : UnitAddCircle => 3 • x) := (continuous_nsmul 3).measurable
  refine ⟨hm, ?_⟩
  unfold tailCounterMeasure
  rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm]
  have e0 : (3 • (0 : UnitAddCircle)) = 0 := nsmul_zero 3
  have e1 : (3 • ((1 / 8 : ℝ) : UnitAddCircle)) = ((3 / 8 : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul]; norm_num
  have e2 : (3 • ((3 / 8 : ℝ) : UnitAddCircle)) = ((1 / 8 : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, show (3 • (3 / 8 : ℝ)) = 1 / 8 + 1 by norm_num,
      AddCircle.coe_add_period]
  simp only [e0, e1, e2]
  rw [add_assoc, add_assoc, add_comm (Measure.dirac ((3 / 8 : ℝ) : UnitAddCircle))]

theorem tailCounterMeasure_apply (N c : ℕ) :
    tailCounterMeasure (cell N ⁻¹' {c}) =
      (⊤ : ENNReal) * (cell N ⁻¹' {c}).indicator 1 (0 : UnitAddCircle) +
      (cell N ⁻¹' {c}).indicator 1 ((1 / 8 : ℝ) : UnitAddCircle) +
      (cell N ⁻¹' {c}).indicator 1 ((3 / 8 : ℝ) : UnitAddCircle) := by
  have hs : MeasurableSet (cell N ⁻¹' {c}) := measurable_cell N (measurableSet_singleton c)
  unfold tailCounterMeasure
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

/-- **Refutation of the lap-19 frozen form of `cellMass_tail`** (no finiteness hypothesis). -/
theorem not_cellMassTailUnconditional : ¬ CellMassTailUnconditional := by
  intro h
  have key := h tailCounterMeasure tailCounterMeasure_invariant 1 1 0 (by norm_num)
  have c0 : ∀ N, cell N (0 : UnitAddCircle) = 0 := fun N => cell_zero N
  have c18 : ∀ N : ℕ, cell N ((1 / 8 : ℝ) : UnitAddCircle) = ⌊(N : ℝ) * (1 / 8)⌋₊ := fun N =>
    cell_coe_of_mem N _ (by norm_num) (by norm_num)
  have c38 : ∀ N : ℕ, cell N ((3 / 8 : ℝ) : UnitAddCircle) = ⌊(N : ℝ) * (3 / 8)⌋₊ := fun N =>
    cell_coe_of_mem N _ (by norm_num) (by norm_num)
  have f1 : ⌊((3 ^ 1 : ℕ) : ℝ) * (1 / 8)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)
  have f2 : ⌊((3 ^ 1 : ℕ) : ℝ) * (3 / 8)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have f3 : ⌊((3 ^ 1 * 3 ^ 1 : ℕ) : ℝ) * (1 / 8)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  have f4 : ⌊((3 ^ 1 * 3 ^ 1 : ℕ) : ℝ) * (3 / 8)⌋₊ = 3 :=
    (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  simp only [cellMass, Measure.real, tailCounterMeasure_apply, Set.indicator, Set.mem_preimage,
    Set.mem_singleton_iff, c0, c18, c38, f1, f2, f3, f4, Finset.sum_range_succ,
    Finset.sum_range_zero] at key
  simp [Finset.sum_range_succ] at key

/-- **Stationarity.**  Under `×3`-invariance the tail cell `a` (digits `K+1 … K+L`) has the mass of
the rank-`3^L` cell `a`.  (Lap 20: `[IsFiniteMeasure μ]` added; the lap-19 form without it is
`CellMassTailUnconditional`, refuted by `not_cellMassTailUnconditional`.) -/
theorem cellMass_tail {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (K L a : ℕ) (ha : a < 3^L) :
    cellMass μ (3^L) a = ∑ j ∈ range (3^K), cellMass μ (3^K * 3^L) (j * 3^L + a) := by
  rw [← pow_add]
  exact DigitCoding.cm_top_iter (D := circleCoding) h3 K L a ha

/-! ## Collision: comparison with `fiberQ`, monotonicity -/

/-- `fiberQ ≤ √collision` (Cauchy–Schwarz over the tail cells). -/
theorem fiberQ_le_sqrt_collision {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (K L : ℕ) :
    fiberQ μ K L ≤ Real.sqrt (collision μ K L) := by
  rw [collision_eq_circleColl]
  unfold fiberQ
  rw [← pow_add]
  exact DigitCoding.sum_sqrt_le_sqrt_coll (D := circleCoding) h3 K L

/-- A longer tail can only raise the collision (Cauchy–Schwarz on the refined tail cells). -/
theorem collision_le_collision_succ {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (K L : ℕ) :
    collision μ K L ≤ collision μ K (L + 1) := by
  rw [collision_eq_circleColl, collision_eq_circleColl]
  exact DigitCoding.coll_le_coll_succ h3 K L

/-- Moving a digit from the tail into the head can only lower the collision. -/
theorem collision_succ_le {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (K L : ℕ) :
    collision μ (K + 1) L ≤ collision μ K (L + 1) := by
  rw [collision_eq_circleColl, collision_eq_circleColl]
  exact DigitCoding.coll_succ_le h3 K L

/-! ## Entropy increments -/

/-- **Submodularity under stationarity**: `H_{n+2} + H_n ≤ 2 H_{n+1}`, i.e. the increments
`Δ_n = H_{n+1} - H_n` do not increase.  (`H(x₁Bx_{n+2}) + H(B) ≤ H(x₁B) + H(Bx_{n+2})`.) -/
theorem cellEntropy_add_two_le {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (n : ℕ) :
    cellEntropy μ (n + 2) + cellEntropy μ n ≤ 2 * cellEntropy μ (n + 1) :=
  DigitCoding.ent_submod (D := circleCoding) h3 n

/-- Decay bounds the entropy from below: every cell has `-log μ(w) ≥ n log(1/ρ) - log C`. -/
theorem cellEntropy_ge {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {ρ C : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 < C)
    (hdec : ∀ k m : ℕ, m < 3^k → cellMass μ (3^k) m ≤ C * ρ^k) (n : ℕ) :
    n * Real.log (1/ρ) - Real.log C ≤ cellEntropy μ n :=
  DigitCoding.ent_ge (D := circleCoding) hρ hC hdec n

/-- **Every entropy increment is at least `log(1/ρ)`.**  The constant `C` drops out: a single
increment below `log(1/ρ)` would bound all later ones, against `cellEntropy_ge`. -/
theorem cellEntropy_succ_sub_ge {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {ρ : ℝ}
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hdec : DecayAt μ ρ) (n : ℕ) :
    Real.log (1/ρ) ≤ cellEntropy μ (n + 1) - cellEntropy μ n := by
  obtain ⟨C, hC, hd⟩ := hdec
  exact DigitCoding.ent_succ_sub_ge (D := circleCoding) h3 hρ hC hd n

/-! ## The Fano-type cap -/

/-- **Fano-type cap.**  The conditional entropy of the head given the tail is at most
`(1 + K log 3)(1 - q) + √(1 - q)`, `q = collision μ K L`.  Per tail cell: the largest head weight
`m ≥ Σ w²`; `negMulLog m ≤ 1 - m`; Jensen on the other atoms gives `s log 3^K + negMulLog s`,
`s = 1 - m`; and `negMulLog s ≤ √s`.  Then Cauchy–Schwarz over the tails. -/
theorem cellEntropy_add_sub_le {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]
    (h3 : MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ) (K L : ℕ) :
    cellEntropy μ (K + L) - cellEntropy μ L ≤
      (1 + K * Real.log 3) * (1 - collision μ K L) + Real.sqrt (1 - collision μ K L) := by
  rw [collision_eq_circleColl]
  exact DigitCoding.ent_add_sub_le (D := circleCoding) h3 K L

/-! ## The finite theorem -/

/-- **Collision stays below one, uniformly.**  For each rate `ρ < 1` there are `K₀` and `θ₀ > 0`,
depending only on `ρ`, with `collision μ K₀ L ≤ 1 - θ₀` for every `×3`-invariant probability with
decay at rate `ρ` (any constant) and every tail rank `L`. -/
theorem collision_le_one_sub {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K₀ : ℕ, ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ μ : Measure UnitAddCircle, IsProbabilityMeasure μ →
      MeasurePreserving (fun x : UnitAddCircle => 3 • x) μ μ → DecayAt μ ρ →
      ∀ L : ℕ, collision μ K₀ L ≤ 1 - θ₀ := by
  have hlam : 0 < Real.log (1 / ρ) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ, hρ1⟩)
  refine ⟨1, Real.log (1 / ρ) ^ 2 / 12, by positivity, fun μ hμ h3 hdec L => ?_⟩
  obtain ⟨C, hC, hd⟩ := hdec
  rw [collision_eq_circleColl]
  exact DigitCoding.coll_one_le_one_sub (D := circleCoding) h3 hρ hρ1 hC hd L

end NormalNumbers.ConjecturePoolDigits.FiberEntropy
