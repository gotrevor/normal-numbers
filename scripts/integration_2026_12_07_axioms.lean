/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseUniformProof
import NormalNumbers.CollatzMirror.RecD8Cub8Quad
import NormalNumbers.CollatzMirror.NineGap
import NormalNumbers.CollatzMirror.IntegerNormalLog
import NormalNumbers.CollatzMirror.FourierSixDvdNormal
import NormalNumbers.CollatzMirror.FourierThreeBudget
import NormalNumbers.CollatzMirror.BinomialProfileSharp
import NormalNumbers.ConjecturePoolRidoutTop
import NormalNumbers.ConjecturePoolStewartGap
import NormalNumbers.ConjecturePoolTwistCeiling
import NormalNumbers.ConjecturePoolOneDigit
import NormalNumbers.ConjecturePoolMiddleTwist
import NormalNumbers.ConjugateDrift.CollatzRational
import NormalNumbers.ConjugateDrift.CollatzCarry
import NormalNumbers.ConjugateDrift.CollatzCarryBinary
import NormalNumbers.ConjugateDrift.CollatzDigitChange
import NormalNumbers.ConjugateDrift.CollatzCoupledSwitchLimit
import NormalNumbers.BorelClass.SharpExponent
import NormalNumbers.BorelClass.BoundaryMahler
import NormalNumbers.BorelClass.LatticeAssembly
import NormalNumbers.BorelClass.LatticeCap
import NormalNumbers.BorelClass.LatticeK
import NormalNumbers.ConjecturePoolTwistPeriodicSharp
import NormalNumbers.ConjecturePoolTwistDualReset
import NormalNumbers.ConjecturePoolTwistSubspaceSource
import NormalNumbers.UniformBadTailCounting
import NormalNumbers.UniformBadFold

/-!
# Axiom footprints of the headline theorems, 2026-12-07 integration

`lake env lean scripts/integration_2026_12_07_axioms.lean` after `lake build`.  One `#print axioms`
per headline, grouped by topic; the last line is a `sorry` control that must show `sorryAx`.
The output is recorded in `docs/notes/2026-12-integration.md`.
-/

-- Collatz mirror: dual Syracuse, sibling recursion, normal-log
#print axioms NormalNumbers.ConjecturePoolCollatzFourier.dualSyracuseUniform
#print axioms NormalNumbers.ConjecturePoolCollatzFourier.subsetPhaseUniform
#print axioms NormalNumbers.CollatzMirror.Sibling.recD8Cub8QuadBounded
#print axioms NormalNumbers.CollatzMirror.Sibling.diskColl_le_of_not_nine_dvd
#print axioms NormalNumbers.CollatzMirror.collatz_mirror_normal_log
#print axioms NormalNumbers.CollatzMirror.ae_isNormal_six_dvd_twoMap
#print axioms NormalNumbers.ConjecturePoolCollatzFourier.axisSummable
#print axioms NormalNumbers.CollatzMirror.driftDistributionNonzero
-- Conjecture pool: ternary digit words of 2^n
#print axioms NormalNumbers.ConjecturePoolDigits.siteWordDecay_iff_middleZeroRuns_of_ridout
#print axioms NormalNumbers.ConjecturePoolDigits.ternaryNonzeroLinearIO_of_normal
#print axioms NormalNumbers.ConjecturePoolDigits.noRunLimit_of_twistRunCeiling
#print axioms NormalNumbers.ConjecturePoolDigits.noRunLimit_iff_oneDigitDensity
#print axioms NormalNumbers.ConjecturePoolDigits.not_twistMiddleUniform
-- Conjugate drift: Collatz carries and digit changes
#print axioms NormalNumbers.ConjugateDrift.CollatzRational.algebraicDichotomy_three_iff
#print axioms NormalNumbers.ConjugateDrift.CollatzCarry.oddStepPowerLaw
#print axioms NormalNumbers.ConjugateDrift.CollatzCarryBinary.oddStepPowerLaw_one
#print axioms NormalNumbers.ConjugateDrift.CollatzDigitChange.digit_change_count
#print axioms NormalNumbers.ConjugateDrift.CollatzDigitChange.transition_powerLaw_of_congruence
#print axioms NormalNumbers.ConjugateDrift.CollatzDigitChange.inv_sqrt_seventeen_transitions
#print axioms NormalNumbers.ConjugateDrift.CollatzCoupledSwitchLimit.not_transition_polynomial_of_coupled_switch
-- Borel class: sharp prefix exponent, boundary Mahler screen
#print axioms NormalNumbers.BorelClass.SharpExponent.deepPrefix_sharp_exponent_all
#print axioms NormalNumbers.BorelClass.BoundaryMahlerScreen.charTwo_boundary_sibling
#print axioms NormalNumbers.BorelClass.BoundaryMahlerScreen.boundaryMahler_of_allQuadHit
#print axioms NormalNumbers.BorelClass.BoundaryMahlerScreen.fract_orbit_finite
-- Borel class: lattice exponents
#print axioms NormalNumbers.BorelClass.LatticeAssembly.sevenThirdsMark
#print axioms NormalNumbers.BorelClass.LatticeCap.capMark
#print axioms NormalNumbers.BorelClass.LatticeCap.exceptionExponent_23_10
#print axioms NormalNumbers.BorelClass.LatticeK.kcover_rpow
#print axioms NormalNumbers.BorelClass.LatticeK.exceptionExponent_11_5
-- Conjecture pool: twist zones
#print axioms NormalNumbers.ConjecturePoolDigits.TwistPeriodic.not_periodicBudget_four
#print axioms NormalNumbers.ConjecturePoolDigits.TwistPeriodic.valuation_principle
#print axioms NormalNumbers.ConjecturePoolDigits.TwistDualReset.not_runExcessVanishes
#print axioms NormalNumbers.ConjecturePoolDigits.TwistDualReset.exists_twist_stacked
#print axioms NormalNumbers.ConjecturePoolDigits.TwistSubspaceSource.schlickeweiTwoThree_of_subspace
-- Uniform badness threshold (gate 6; `foldRoute449` is the open crux)
#print axioms NormalNumbers.UniformBadThreshold.TailCounting.refinedScreen_misses_at_best
#print axioms NormalNumbers.UniformBadThreshold.Fold.tailBudgetSuffices449F
#print axioms NormalNumbers.UniformBadThreshold.Fold.good5_alive
#print axioms NormalNumbers.UniformBadThreshold.Fold.foldRoute449

-- control: must report `sorryAx`
theorem integration_2026_12_07_sorry_control : (1 : ℕ) = 2 := by sorry
#print axioms integration_2026_12_07_sorry_control
