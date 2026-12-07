/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RatAffine

/-!
# The arc criterion and the sumset lemma

**Arc criterion** (`isDisjunctive_of_cluster_interior`): if every point of a set `U` with nonempty
interior is a cluster point of the binary circle orbit of `x`, then `x` is disjunctive.  This lowers
the bar from "every word" to "one arc of limit points".

**Sumset lemma** (`add_of_joint_product`): if a product `A × B` lies in the joint limit set of the
orbits of `x` and `y`, and `A + B` has interior, then `x + y` is disjunctive.  It produces a
disjunctive number from two numbers that need not be disjunctive.
-/

namespace NormalNumbers.SqrtTwoRoutes.ArcSumset

open NormalNumbers Filter Pointwise

/-- The binary circle orbit is `2 ^ n • x` on the circle. -/
theorem circleOrbit_two_eq (x : ℝ) (n : ℕ) :
    circleOrbit 2 x n = (2 ^ n : ℕ) • (x : DisjunctiveCircle) := by
  rw [circleOrbit, circleFlow_apply]

/-- Shifting the orbit by `k` is applying `2 ^ k •` to it. -/
theorem circleOrbit_two_add (x : ℝ) (n k : ℕ) :
    circleOrbit 2 x (n + k) = (2 ^ k : ℕ) • circleOrbit 2 x n := by
  rw [circleOrbit_two_eq, circleOrbit_two_eq, smul_smul, ← pow_add, add_comm]

/-- The cluster set of the binary orbit is forward invariant under `2 ^ k •`. -/
theorem mapClusterPt_pow_smul (x : ℝ) {z : DisjunctiveCircle}
    (hz : MapClusterPt z atTop (circleOrbit 2 x)) (k : ℕ) :
    MapClusterPt ((2 ^ k : ℕ) • z) atTop (circleOrbit 2 x) := by
  have h1 : MapClusterPt ((2 ^ k : ℕ) • z) atTop
      ((fun w : DisjunctiveCircle => (2 ^ k : ℕ) • w) ∘ circleOrbit 2 x) :=
    hz.continuousAt_comp (continuous_const_smul _).continuousAt
  have h2 : ((fun w : DisjunctiveCircle => (2 ^ k : ℕ) • w) ∘ circleOrbit 2 x) =
      circleOrbit 2 x ∘ fun n => n + k := by
    funext n
    exact (circleOrbit_two_add x n k).symm
  rw [h2, mapClusterPt_comp, map_add_atTop_eq_nat] at h1
  exact h1

/-- **Arc expansion.**  A ball `(c - ε, c + ε)` covers the circle after enough doublings. -/
theorem exists_pow_smul_mem_ball (c : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∃ k : ℕ, ∃ s ∈ Metric.ball c ε,
      (2 ^ k : ℕ) • (s : DisjunctiveCircle) = (t : DisjunctiveCircle) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hkε : 1 < 2 ^ k * ε := by
    rw [div_lt_iff₀ hε] at hk
    linarith
  set m : ℤ := ⌊(2 : ℝ) ^ k * (c - ε) - t⌋ + 1 with hm
  have hm1 : (2 : ℝ) ^ k * (c - ε) - t < m := by
    rw [hm]; push_cast; exact Int.lt_floor_add_one _
  have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ k * (c - ε) - t + 1 := by
    rw [hm]; push_cast; linarith [Int.floor_le ((2 : ℝ) ^ k * (c - ε) - t)]
  refine ⟨k, (t + m) / 2 ^ k, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; nlinarith
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ hpos.ne', AddCircle.coe_add]
    have h0 : ((m : ℝ) : DisjunctiveCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simp⟩
    rw [h0, add_zero]

/-- **Arc criterion.**  A cluster set of the doubling orbit with interior forces disjunctivity. -/
theorem isDisjunctive_of_cluster_interior (x : ℝ) (U : Set DisjunctiveCircle)
    (hU : (interior U).Nonempty) (h : ∀ z ∈ U, MapClusterPt z atTop (circleOrbit 2 x)) :
    IsDisjunctive 2 x := by
  obtain ⟨z₀, hz₀⟩ := hU
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  have hopen : IsOpen (((↑) : ℝ → DisjunctiveCircle) ⁻¹' interior U) :=
    isOpen_interior.preimage (AddCircle.continuous_mk' 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen c hz₀
  have hall : ∀ w : DisjunctiveCircle, MapClusterPt w atTop (circleOrbit 2 x) := by
    intro w
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective w
    obtain ⟨k, s, hs, hks⟩ := exists_pow_smul_mem_ball c hε t
    have hsU : (s : DisjunctiveCircle) ∈ U := interior_subset (hball hs)
    have := mapClusterPt_pow_smul x (h _ hsU) k
    rw [hks] at this
    exact this
  rw [isDisjunctive_iff_denseRange_circleOrbit]
  intro w
  have hw := (mapClusterPt_atTop_iff_forall_mem_closure.1 (hall w)) 0
  exact closure_mono (Set.image_subset_range _ _) hw

/-- **Sumset lemma.**  A product in the joint cluster set whose sumset has interior. -/
theorem add_of_joint_product (x y : ℝ) (A B : Set DisjunctiveCircle)
    (hjoint : ∀ a ∈ A, ∀ b ∈ B,
      MapClusterPt (a, b) atTop (fun n => (circleOrbit 2 x n, circleOrbit 2 y n)))
    (hsum : (interior (A + B)).Nonempty) : IsDisjunctive 2 (x + y) := by
  refine isDisjunctive_of_cluster_interior (x + y) (A + B) hsum ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hcomp := (hjoint a ha b hb).continuousAt_comp
    (continuous_add (M := DisjunctiveCircle)).continuousAt
  have heq : ((fun p : DisjunctiveCircle × DisjunctiveCircle => p.1 + p.2) ∘
      fun n => (circleOrbit 2 x n, circleOrbit 2 y n)) = circleOrbit 2 (x + y) := by
    funext n
    simp only [Function.comp, circleOrbit_two_eq, AddCircle.coe_add, smul_add]
  rw [heq] at hcomp
  exact hcomp

/-- **The open crux of the sumset route**: the joint
cluster set of the doubling orbits of `x` and `y` contains a product `A × B` whose sumset has
interior.  Open for `(√2, √3)`; controls show it cannot follow from linear disjointness
alone. -/
def JointProductCrux (x y : ℝ) : Prop :=
  ∃ A B : Set DisjunctiveCircle, (interior (A + B)).Nonempty ∧ ∀ a ∈ A, ∀ b ∈ B,
    MapClusterPt (a, b) atTop (fun n => (circleOrbit 2 x n, circleOrbit 2 y n))

/-- The crux gives a disjunctive sum. -/
theorem add_of_jointProductCrux {x y : ℝ} (h : JointProductCrux x y) :
    IsDisjunctive 2 (x + y) :=
  let ⟨A, B, hsum, hjoint⟩ := h
  add_of_joint_product x y A B hjoint hsum

end NormalNumbers.SqrtTwoRoutes.ArcSumset
