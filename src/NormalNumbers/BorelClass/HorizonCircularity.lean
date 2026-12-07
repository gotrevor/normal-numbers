/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.RelativeHorizon
import NormalNumbers.BorelClass.AffineDiagonal

/-!
# The relative-dense Fourier inputs are the Borel conjecture

`RelativeHorizon` weakened the all-degree Fourier count by letting the time
threshold `N₀` depend arbitrarily on the chosen amplifier scale `M`.  For a
fixed scale the root family of height `height d H M` is a *finite* set, so this
weakening throws away every interaction between the family size and the
observation time.  Under the Borel conjecture each of those finitely many
roots is normal, every fixed nonzero mode of each decays, and the full signed
moment tends to zero; the arbitrary threshold then absorbs everything.

This module proves that converse.  Together with
`RelativeHorizon.borel_of_windowAverageMomentBound` it shows that
`DegreeWindowAverageMomentBound`, `DegreeCofinalDenseMomentBound` and
`DegreeCofinalDenseFourierScarcity` are each *equivalent* to
`Amplify.BorelConjecture b`.  The lap-37 analytic target is therefore the
headline restated, exactly as `AffineDiagonal` found for the slow-growing
quadratic family.  A family-averaged method can only gain over the headline
through a threshold controlled by the scale, as in
`GenericFourier.DegreePolynomialFourierScarcity`, which `FourierUniformity`
shows to be equivalent to a uniform polynomial cutoff.
-/

namespace NormalNumbers.BorelClass.HorizonCircularity

open Filter Topology
open NormalNumbers GenericAffine AffineFourier GenericFourier RelativeHorizon
open scoped BigOperators

set_option maxHeartbeats 800000

/-- Every member of the all-degree root family is covered by the Borel
headline. -/
theorem normal_of_mem_badPoints {b d T : ℕ} (hB : Amplify.BorelConjecture b)
    {x : ℝ} (hx : x ∈ GenericAffine.badPoints (fun _ => False) d T) :
    IsNormal b x := by
  obtain ⟨hi, _, _, _, f, hf, _, _, he⟩ := hx
  exact hB x ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp ⟨f, hf, he⟩) hi

/-- Under the Borel conjecture the full signed root/mode moment of each
fixed finite family tends to zero in the observation time. -/
theorem tendsto_fullMoment_of_borel {b : ℕ} (hb : 2 ≤ b)
    (hB : Amplify.BorelConjecture b) (d R T : ℕ) :
    Tendsto (fun L => fullMoment b d L R T) atTop (𝓝 0) := by
  unfold fullMoment AffineSecondMoment.moment
  have h0 : (0 : ℝ) = ∑ _h ∈ AffineSecondMoment.modes R,
      ∑ _x ∈ (GenericAffine.badPoints_finite (fun _ => False) d T).toFinset,
        (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun h hh => tendsto_finsetSum _ fun x hx => ?_
  have hxS := (Set.Finite.mem_toFinset _).mp hx
  have ht := AffineDiagonal.tendsto_fourierMean_of_normal hb
    (normal_of_mem_badPoints hB hxS) h ((AffineSecondMoment.mem_modes R h).mp hh).1
  simpa using ht.norm.pow 2

/-- The Borel conjecture supplies the lap-37 short-window averaged moment
bound, at every scale `M ≥ max M₀ 1`. -/
@[blueprint (title := "The Borel conjecture implies the short-window averaged Fourier moment bound")]
theorem windowAverageMomentBound_of_borel {b : ℕ} (hb : 2 ≤ b)
    (hB : Amplify.BorelConjecture b) : DegreeWindowAverageMomentBound b := by
  intro d _ H K J M₀
  set M := max M₀ 1 with hMdef
  have hM : 1 ≤ M := le_max_right _ _
  set B : ℝ := (M : ℝ) ^ 2 * ((1 : ℝ) / (J + 1 : ℕ)) ^ 2 with hBdef
  have hBpos : 0 < B := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  have hev := (tendsto_fullMoment_of_borel hb hB d ((2 * M + 1) * K)
    (height d H M)).eventually (gt_mem_nhds hBpos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, max N₁ 1, le_max_left _ _, hM, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro N hN
  simp only
  have hcard : (Finset.Icc N (N + N / (2 * (J + 1)))).card = N / (2 * (J + 1)) + 1 := by
    rw [Nat.card_Icc, Nat.add_assoc, Nat.add_sub_cancel_left]
  unfold horizonMomentSum
  calc
    ∑ L ∈ Finset.Icc N (N + N / (2 * (J + 1))),
        fullMoment b d L ((2 * M + 1) * K) (height d H M)
        < ∑ _L ∈ Finset.Icc N (N + N / (2 * (J + 1))), B := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨N, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩
      · intro L hL
        exact hN₁ L ((le_max_left _ _).trans (hN.trans (Finset.mem_Icc.mp hL).1))
    _ = ((N / (2 * (J + 1)) + 1 : ℕ) : ℝ) * B := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- The short-window averaged moment input is the Borel conjecture. -/
@[blueprint (title := "The short-window averaged Fourier moment bound is equivalent to the Borel conjecture")]
theorem windowAverageMomentBound_iff_borel (b : ℕ) (hb : 2 ≤ b) :
    DegreeWindowAverageMomentBound b ↔ Amplify.BorelConjecture b :=
  ⟨borel_of_windowAverageMomentBound b hb, windowAverageMomentBound_of_borel hb⟩

/-- The relative-dense moment input is the Borel conjecture. -/
@[blueprint (title := "The relative-dense Fourier moment bound is equivalent to the Borel conjecture")]
theorem cofinalDenseMomentBound_iff_borel (b : ℕ) (hb : 2 ≤ b) :
    DegreeCofinalDenseMomentBound b ↔ Amplify.BorelConjecture b :=
  ⟨borel_of_cofinalDenseMomentBound b hb, fun hB =>
    cofinalDenseMomentBound_of_windowAverage (windowAverageMomentBound_of_borel hb hB)⟩

/-- The relative-dense count input is the Borel conjecture. -/
@[blueprint (title := "Relative-dense Fourier scarcity is equivalent to the Borel conjecture")]
theorem cofinalDenseScarcity_iff_borel (b : ℕ) (hb : 2 ≤ b) :
    DegreeCofinalDenseFourierScarcity b ↔ Amplify.BorelConjecture b :=
  ⟨borel_of_cofinalDenseScarcity b hb, fun hB =>
    cofinalDenseScarcity_of_momentBound ((cofinalDenseMomentBound_iff_borel b hb).mpr hB)⟩

end NormalNumbers.BorelClass.HorizonCircularity
