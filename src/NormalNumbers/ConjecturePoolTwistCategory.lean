/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.ClusterPt

/-! The Baire-category step for twisted digit triangles.  A finite observation depends
continuously on the twist.  Reindexing rows propagates any recurrent defect along the
doubling orbit, which is dense in the 3-adic units. -/

namespace NormalNumbers.ConjecturePoolTwistCategory

open Set Filter Topology

variable {X Y : Type*} [TopologicalSpace X]

/-- If a sequence of open tests succeeds infinitely often on a dense set of parameters,
it succeeds infinitely often on a residual set. -/
theorem residual_frequently_of_dense (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hd : Dense {x | ∃ᶠ n in atTop, x ∈ U n}) :
    ∀ᶠ x in residual X, ∃ᶠ n in atTop, x ∈ U n := by
  simp only [frequently_atTop] at hd ⊢
  apply eventually_countable_forall.mpr
  intro K
  let tail := ⋃ n ≥ K, U n
  have hmem (x : X) : x ∈ tail ↔ ∃ n, K ≤ n ∧ x ∈ U n := by simp [tail]
  have hopen : IsOpen tail := isOpen_iUnion fun n => isOpen_iUnion fun _ => ho n
  have hdense : Dense tail := by
    apply hd.mono
    intro x hx
    exact (hmem x).2 (hx K)
  have hev : ∀ᶠ x in residual X, x ∈ tail := residual_of_dense_open hopen hdense
  exact hev.mono fun x hx => (hmem x).1 hx

/-- An attainable limit shared by a dense orbit is a cluster point for a residual set
of parameters.  Applied to empirical laws, the target can be Haar or any other limit. -/
theorem residual_cluster_of_dense [PseudoMetricSpace Y] (f : ℕ → X → Y)
    (hc : ∀ n, Continuous (f n)) (y : Y)
    (hd : Dense {x | MapClusterPt y atTop (fun n => f n x)}) :
    ∀ᶠ x in residual X, MapClusterPt y atTop (fun n => f n x) := by
  have hball (k : ℕ) : ∀ᶠ x in residual X,
      ∃ᶠ n in atTop, f n x ∈ Metric.ball y (1 / ((k : ℝ)+1)) := by
    apply residual_frequently_of_dense (fun n => f n ⁻¹' Metric.ball y (1 / ((k : ℝ)+1)))
      (fun n => Metric.isOpen_ball.preimage (hc n))
    exact hd.mono fun x hx => Metric.nhds_basis_ball_inv_nat_succ.mapClusterPt_iff_frequently.mp hx k trivial
  filter_upwards [eventually_countable_forall.mpr hball] with x hx
  exact Metric.nhds_basis_ball_inv_nat_succ.mapClusterPt_iff_frequently.mpr fun k _ => hx k

end NormalNumbers.ConjecturePoolTwistCategory
