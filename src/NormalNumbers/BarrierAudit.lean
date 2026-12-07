/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Barriers
import NormalNumbers.PiDisjunctiveRoutes.BBPBackward
import NormalNumbers.UniformBadTailMechanism
import NormalNumbers.UniformBadTailRefute
import NormalNumbers.UniformBadFold
import NormalNumbers.LiteratureDigitsOfPowers
import NormalNumbers.ErdosTriples
import NormalNumbers.PairDecoupleProve
import NormalNumbers.PairDecoupleRefute
import NormalNumbers.SwingC1Log
import NormalNumbers.SwingC1
import NormalNumbers.SwingC2
import NormalNumbers.SwingC3Leaf
import NormalNumbers.TwoPointBet
import NormalNumbers.ExplicitSquareNonNormal
import NormalNumbers.GrowingLocalizedLogDiagonal
import NormalNumbers.Hertling
import NormalNumbers.CPrimeSiteFactorization
import NormalNumbers.CoefmassInputs
import NormalNumbers.CoefmassProducer
import NormalNumbers.CoefmassTSWDirect
import NormalNumbers.JointLambertAGPRange
import NormalNumbers.Erdos257AllPrimes
import NormalNumbers.MahlerDriftOne
import NormalNumbers.LevinSparse
import NormalNumbers.DeterministicBD
import NormalNumbers.ConjugateEntropy
import NormalNumbers.IndependenceRelative
import NormalNumbers.PrimeLambertOscillation
import NormalNumbers.SwingC3Rotation
import NormalNumbers.LinearFormsScales
import NormalNumbers.LogCastingOutStretch
import NormalNumbers.EntropyProfilesStretch
import NormalNumbers.FiniteStateSelectionStretch
import NormalNumbers.SchmidtGamesStretch
import NormalNumbers.CantorBadNormal
import NormalNumbers.CantorBadNormalRetired
import NormalNumbers.CantorExactExponentStretch
import NormalNumbers.StretchBFR
import NormalNumbers.CantorExactExponentProfile
import NormalNumbers.CantorRepetition
import NormalNumbers.QSpanCriterion
import NormalNumbers.StonehamSums
import NormalNumbers.ComputableReal
import NormalNumbers.KurtzRandom
import NormalNumbers.MahlerProductBlock
import NormalNumbers.UniformBadThreshold
import NormalNumbers.UniformBadJoint
import NormalNumbers.UniformBadNewhouse
import NormalNumbers.UniformBadFive
import NormalNumbers.UniformBadNineHalves
import NormalNumbers.UniformBadTower
import NormalNumbers.UniformBadTowerReview
import NormalNumbers.UniformBadNextReview
import NormalNumbers.UniformBadCoherent
import NormalNumbers.UniformBadEntryReview
import NormalNumbers.UniformBadTailReview
import NormalNumbers.UniformBadTailObstruction
import NormalNumbers.UniformBadTail
import NormalNumbers.StonehamSumsNormal
import NormalNumbers.VandeheyProof
import NormalNumbers.StonehamPairsNormal
import NormalNumbers.StonehamPrimeClass
import NormalNumbers.SqrtTwoRoutes.ConvolutionCarry
import NormalNumbers.SqrtTwoRoutes.SuperCatalan
import NormalNumbers.BorelClass.FoldTail
import NormalNumbers.CollatzMirror.GapPos
import NormalNumbers.CollatzMirror.DualSyracuseL2Gain

/-!
# Barrier audit: every open crux names a sibling it must fail on

`#barrier_audit` (`Barriers/Core.lean`) fails the build unless every declaration of the default
target with a direct `sorry` is one of:

* a **crux** in `cruxLinks`, naming at least one registered barrier (`Barriers.lean`) and saying
  how its mechanism must use something the sibling lacks;
* a **waiver** in `waivers`, with the reason no barrier applies (a leaf lemma, a
  literature-strength analytic input, a wiring step, a refutation bet), or the candidate sibling
  that is not yet in Lean;
* the declaration of a `frozen` barrier.

It also checks every barrier's tier against `collectAxioms`.

The run below sees only what this file imports, as a quick local check.  The authoritative run
is the last command of the root file `src/NormalNumbers.lean`, which imports every module, so a
`sorry` in a module not imported here still fails the default build.  Link it here, importing
its module.

**A new `sorry` in the build fails this file** until it is linked or waived.  A crux or waiver
whose `sorry` disappears fails it too, so both lists track the open frontier.  Converting a
waiver into a crux means stating its sibling in Lean (`Barriers/Siblings.lean`).
-/

namespace NormalNumbers.Barriers

/-- Each frozen headline `sorry` and the barriers its mechanism must fail on. -/
def cruxLinks : List CruxLink := [
  ⟨``UniformBadThreshold.Fold.foldRoute449,
   [``uniformBad_base_two],
   "gate 6: the exact core now runs over {2,3,5}; its growth must still come from the JOINT phases \
    (base 2 alone dies at exponent ≤ log₂ 3), and the fold tail must be charged with the new core's \
    own weights, not the gate-4 ones"⟩,
  ⟨``UniformBadThreshold.Tail.tailChargeBudget449,
   [``uniformBad_base_two],
   "the tail charges must be WEIGHTED by the proved gate-4 core weights (spread about 3020), and must \
    respect the single-base floor: base 2 alone dies at exponent ≤ log₂ 3, so the budget must come \
    from the joint {2,3} growth 9/5 per level, not from any one base"⟩,
  ⟨``UniformBadThreshold.cStar_le_nine_halves,
   [``uniformBad_base_two],
   "the engine must make base 3 exact alongside base 2: the two-rate counting engine (base 2 exact, \
    base 3 counted) bottoms out at c⋆ ≤ 124/25 and provably has no certificate at 9/2 \
    (not_nineHalvesBalance), nor does the per-stage engine even with only bases 2 and 3 \
    (not_perStageCert); base 2 alone refuses any c ≤ log₂ 3"⟩,
  ⟨``UniformBadThreshold.cStar_le_four,
   [``uniformBad_base_two],
   "the construction must keep the small bases jointly away from the rationals; the base-2 \
    barrier shows exponent ≤ log₂ 3 is impossible, so any mechanism must use c > log₂ 3 per base"⟩,
  ⟨``UniformBadThreshold.Newhouse.thickCore_four,
   [``uniformBad_base_two],
   "the thick core must not contain base 2: E₂ alone has thickness 1 at c = 3 and dies at c ≤ log₂ 3, \
    so the route must pair base 2 against a core whose thickness beats 1/τ(E₂)"⟩,
  ⟨``UniformBadThreshold.Count.jointCoreSubEigen_four,
   [``uniformBad_base_two],
   "the {2,3} core certificate must respect the single-base floor: base 2 alone at exponent \
    ≤ log₂ 3 has no survivors, so the certificate's growth comes from c = 4 > log₂ 3"⟩,
  ⟨``LevinSparse.exists_absNormal_base2_fast,
   [``stoneham_two_not_six, ``cantorLiouville_three_dvd],
   "base-2 discrepancy o(N^{-1/2}) does not reach bases 2^a·m: stoneham23 is base-2 normal and \
    fails base 6, so the Schmidt-type transfer must use something stoneham23 lacks"⟩,
  ⟨``Hertling.blockForcing, [``richExactly_two_impossible],
   "the forcing must use DepClosed R: without it, it would build a real rich exactly in {2}"⟩,
  ⟨``CastingOut.conjC1Log, [``log_normal_not_simply_normal, ``order_k_normal_not_normal],
   "a log-averaged law must not yield natural frequencies, and fixed-L laws must not be read as \
    normality"⟩,
  ⟨``CastingOut.castLawLog_one, [``log_normal_not_simply_normal],
   "log-simple normality of G4_b is strictly weaker than simple normality; the proof must stay \
    on the log rung"⟩,
  ⟨``CastingOut.hDepthAll, [``castUniform_false, ``tt_noExc_constOne],
   "window correlations of ω must use non-pretentiousness (fails for g = 1) and must not imply \
    the uniform casting-out law, which every normal number violates"⟩,
  ⟨``CastingOut.hAutoCorrAll, [``castUniform_false, ``tt_noExc_constOne],
   "the lag-L autocorrelation must come out b^{-L}, not uniform, and must use the nontrivial \
    character j"⟩,
  ⟨``CastingOut.multiElliott_all, [``tt_noExc_constOne],
   "Elliott-type cancellation must use that the twists are non-pretentious"⟩,
  ⟨``CastingOut.twoPointWeightedAvg_all, [``tt_noExc_constOne],
   "the averaged two-point bound must use m ≢ 0 mod b (the twist is non-pretentious)"⟩,
  ⟨``PrimeLambert.phaseOscillation, [``fermat_lambert_rational],
   "phase oscillation must use the prime index set: the doubling-set Lambert series is rational"⟩,
  ⟨``Erdos257.erdos257_allPrimes,
   [``hypE_logRate, ``squarefree_powTwo_encoding, ``fermat_lambert_rational],
   "gap sets need a frame other than HypE, single-survivor encodings fail at base 2, and the \
    argument must use primality or unit weights (a weighted doubling-set series is rational)"⟩,
  ⟨``GrowingLocalizedLog.exists_unbounded_of_constant, [``normal_prefix_limit],
   "the diagonal must control Weyl means on the windows between stages, not only prefixes"⟩,
  ⟨``ExplicitSquare.inv_logDecay_squares, [``sparse_logDecay_wall, ``sparse_polyDecay_wall],
   "squares give ~√n free digits, above Barrier 2's log n; power decay is impossible (Barrier 1), \
    so the proof must land on a logarithmic rate"⟩,
  ⟨``Adder.Background.exists_prime_nonresidue, [``driftOne_fails_at_71],
   "the statement is false at p = 71, so the argument must use p ≥ 73"⟩,
  ⟨``LinearFormsScales.furstenbergLogAvoid_holds,
   [``furstenberg_constAvoid_false, ``powersOfTwo_constAvoid],
   "the rate c / log q must tend to 0 (a constant rate is false by Furstenberg), and the \
    argument must use the independence of 2 and 3: for the dependent pair {2ᵏ} a constant rate \
    holds, so a lacunarity-only avoidance argument would prove the false constant rate for Σ"⟩,
  ⟨``LogCastingOut.simplyNormalLog_of_growingDepth, [``log_normal_not_simply_normal],
   "the log Weyl criterion yields log equidistribution only; the conclusion must stay on the log \
    rung, since a log-normal number need not be simply normal"⟩,
  ⟨``EntropyProfiles.ae_isNormal_self_base_sq_of_timesP_ergodic, [``cantor_not_normal_three_pow],
   "with x in place of (x + 1)² the claim is false (the Cantor measure is ×3-ergodic and no Cantor \
    point is 3-normal), so the mechanism must use the curvature of the map"⟩,
  ⟨``CantorBadNormal.midStages,
   [``cantor_not_normal_three_pow, ``perStage_dead_not_enough],
   "the cancellation must use 3 ∤ b (3ⁿp/q does not cancel for q | 3ᵏ) and the arithmetic of \
    the centres p/q (dyadic centres give e(2ⁿp/2ᵏ) = 1, and per-stage dead counts alone admit a \
    never 2-normal descent)"⟩,
  ⟨``CantorBadNormal.aliveOffMix_resLaw,
   [``cantor_not_normal_three_pow, ``perStage_dead_not_enough],
   "the same-cylinder obstacle pairs must cancel by the arithmetic of the centres p/q: for dyadic \
    centres every dead child sits on a binary zero run, so the excess phase is coherent (probe: \
    coherence 0.96); per-stage dead counts alone do not suffice.  Whether the b = 3 barrier \
    binds this node or only the Cantor main term is undecided.  Averaging over the obstacle \
    numerators gives only a constant saving on the preperiodic families \
    (PreperiodicNumeratorDispersion, believed false), so their decay must come from the middle \
    ternary digits of h b^m"⟩,
  ⟨``CantorBadNormal.fourierPairRate_descent_of_deadRateDecay,
   [``cantor_not_normal_three_pow, ``perStage_dead_not_enough],
   "the pair-averaged Cantor products must use 3 ∤ b, and the dead-stage hypothesis must be a \
    probability decay, not a per-stage dead count (counts alone admit a never 2-normal descent)"⟩,
  ⟨``QSpan.qSpanNormal_sqrt_two_sqrt_three, [``liouville_pair_qSpan],
   "the argument must use something √2, √3 have and the sparse Liouville pair lacks (algebraicity, \
    bounded partial quotients, …): a pair-universal argument would put a normal number in the \
    Liouville pair's span"⟩]

/-- Open `sorry`s that are not cruxes, and why no barrier applies. -/
def waivers : List Waiver := [
  ⟨``CollatzMirror.L2Gain.unitMass_succ_le_depth_two,
   "open research leaf of lane G (dual Syracuse L2 gain at depth two, 85/63, \
    numerically verified, not formalized); the lane records that the scheme saturates at depth \
    two, so it is not the crux of DualCharL2Bounded. Waived at the 2026-12-07 integration (the \
    lane never imported this module at the root)"⟩,
  ⟨``CollatzMirror.Sibling.not_deep8Bounded,
   "refutation leaf of lane G (Deep8Bounded is false, English proof plus zoom.py evidence \
    with a flat control); a negative result about a sibling node, not a barrier crux. Waived at \
    the 2026-12-07 integration (the lane never imported this module at the root)"⟩,
  ⟨``BorelClass.FoldTail.tanCells_card_le,
   "open research leaf of lane E (Borel-class exception ruler, lap 38): a \
    spacing count of fractions near K; a counting estimate inside the lane, not a barrier crux. \
    Waived at the 2026-12-07 integration (the lane's tip had not run the root audit)"⟩,
  ⟨``BorelClass.FoldTail.foldTail_mark,
   "open research leaf of lane E (lap 38): layer-cake plumbing from proved \
    pieces plus the named hypothesis FoldTail; not a barrier crux. Waived at the 2026-12-07 \
    integration (the lane's tip had not run the root audit)"⟩,
  ⟨``PiDisjunctiveRoutes.BBPBackward.backward_hasSum_zero,
   "frozen auxiliary 2-adic identity, with a logarithm-of-roots-of-unity paper argument; \
    no disjunctivity implication is asserted or uses it. The missing formal step is \
    convergent power-series algebra in Q_2(i), not a digit-distribution crux"⟩,
  ⟨``UniformBadThreshold.TailReview.hull_13_808,
   "finite exact fact (Good449 and coreWeight on the 4096 level-25 descendants of (13, 808)), \
    the witness of a REFUTATION of an off-path conjecture node (APKillFrostman449); computed \
    exactly by tail5_hull.py and an independent DFS"⟩,
  ⟨``UniformBadThreshold.TailReview.descMass_13_808_pos,
   "finite exact fact (descMass 13 808 25 = 2655262458957/1072633893121), witness of the \
    APKillFrostman449 refutation; same computation as hull_13_808"⟩,
  ⟨``UniformBadThreshold.TailReview.not_apKillUniform449,
   "refutation of the off-path node APKillUniform449 6 (37/20) by an exact finite witness \
    ((13, 808), level 32, one base-5 stage-9 window: 1.046% against 0.269%)"⟩,
  ⟨``UniformBadThreshold.TailReview.not_regularPotential449_sixty,
   "refutation of the off-path node RegularPotential449 60 by an exact finite witness \
    (Good cell (10, 573), descMass ratio 71.62)"⟩,
  ⟨``UniformBadThreshold.TailReview.not_regularPotential2_449_45,
   "refutation of the off-path node RegularPotential2_449 45 by an exact finite witness \
    (Good cell (6, 61), descMass ratio 45.1115)"⟩,
  ⟨``UniformBadThreshold.TailReview.tailChargeBudget449_of_nodes,
   "bookkeeping reduction of the gate-5 crux to the named conjecture nodes APKillUniform449, \
    RegularPotential449, OrphanSmall449 (all hypotheses); lap 3 refuted h1 and h4 \
    (UniformBadTailRefute), so the implication is vacuous"⟩,
  ⟨``UniformBadThreshold.TailReview.childConcentration_18,
   "a finite exact computation on 7 cells (classify and Good449 at levels 18, 24), recording the \
    gate-5 kill-test mechanism; off the proof route of cStar_le_449"⟩,
  ⟨``UniformBadThreshold.Newhouse.e2_four_facts,
   "off the route (the wiring uses the proved e15_facts); a computation about the explicit set E₂(4)"⟩,
  ⟨``ErdosTriples.tripleTrivial_of_sum_le_160,
   "a finite computation: 12403 exact carry-automaton decisions (experiments/erdos-triples, \
    known-answer suite test_triple.py); discharge is a Lean automaton with a soundness lemma"⟩,
  ⟨``ErdosTriples.exceptionalSet_eq_zero_of_gapTriplesEventually,
   "wiring lemma (a leaf): the proved integer wiring erdos406_of_gapTriplesEventually lifted to \
    3-adic digits (parity, valuation shift, residues); English proof in the docstring"⟩,
  ⟨``IndependenceRelative.not_isRelativeBlock_small,
   "a finite computation stated as a sibling: the blocksearch probe's non-certification over \
    small direction sets; it closes a route, no open crux uses it"⟩,
  ⟨``ConjugateEntropy.fsDimUpper_le_of_sum_rat,
   "a leaf: the span_dimension_budget block-entropy argument with both terms upper (Fekete in ℓ); \
    B–D 2506.12929 Prop. 4.9(d) for point entropy, bridge to Dim_FS not formalized"⟩,
  ⟨``ConjugateEntropy.fsDim_le_of_sum_rat,
   "a leaf: the span_dimension_budget argument itself with a rational third term; B–D Prop. 4.9(b)"⟩,
  ⟨``ConjugateEntropy.exists_sum_zero_normal_half,
   "a sibling: the base-4 digit split showing the 1/2 in half_of_normal_of_sum_rat is sharp for \
    abstract triples; no open crux uses it"⟩,
  ⟨``Adder.IsProductBlock.liouville_cover,
   "a leaf: the B–B 1994 Thm 3.1 Liouville witness with 'digit d absent from m·B' in place of a \
    run of g−1 (orbit_liouvilleMul_lt's argument)"⟩,
  ⟨``Adder.isRung_five_two_three,
   "a finite computation: rung checker (carry automaton, label-filtered SCCs)"⟩,
  ⟨``Adder.not_isRung_five_four_five_small,
   "a finite computation: an avoided-digit-set assignment with a live SCC for each small T"⟩,
  ⟨``Adder.not_runCover_four_small,
   "a finite computation: exact ILP set cover (HiGHS dual bound)"⟩,
  ⟨``Adder.runCover_three_one_three_five_seven,
   "a leaf: units mod 8 (hand proof in the docstring)"⟩,
  ⟨``Adder.twoAdic_runFree,
   "a leaf: one forbidden base-2^t digit per odd multiplier (hand proof in the docstring)"⟩,
  ⟨``Adder.runCover_three_mixed,
   "a finite computation: exact carry automaton (mahler_run_cover_exact.py)"⟩,
  ⟨``Adder.exists_irrational_noOnes,
   "a leaf: nested-interval potential argument (hand proof in the docstring)"⟩,
  ⟨``Adder.IsWordSetBlock.runs_liouville_cover,
   "a leaf: liouville_cover's argument for runs of ones"⟩,
  ⟨``Adder.not_isWordSetBlock_runs_three_small,
   "a finite computation: word-channel carry automaton (mahler_block among/runs)"⟩,
  ⟨``Adder.isWordSetBlock_runs_three_nine,
   "a finite computation: word-channel carry automaton (mahler_block among/runs)"⟩,
  ⟨``Adder.not_isWordSetBlock_extremeDigits,
   "a finite computation: word-channel carry automaton (mahler_block among/runs)"⟩,
  ⟨``Adder.isWordSetBlock_four_extreme,
   "a finite computation: word-channel carry automaton (mahler_block among/runs)"⟩,
  ⟨``Adder.IsWordBlock.liouville_cover,
   "a leaf: liouville_cover's argument with words for digits"⟩,
  ⟨``Adder.IsWordBlock.exists_ge,
   "a leaf: liouville_cover at B = 1 plus a window count on 0^k m 0^k"⟩,
  ⟨``Adder.isWordBlock_two_three_thirteen,
   "a finite computation: word-channel carry automaton collapse"⟩,
  ⟨``Adder.isWordBlock_two_two_one_three_five,
   "a finite computation: word-channel carry automaton collapse"⟩,
  ⟨``Adder.not_isWordBlock_two_two_pair,
   "a finite computation: a non-collapsing word-channel SCC for each pair"⟩,
  ⟨``Adder.not_isProductBlock_five_twelve_erase,
   "a finite computation: 12 non-collapsing carry-automaton core cycles, each an irrational witness"⟩,
  ⟨``Adder.isProductBlock_five_twelve,
   "a finite computation: carry-automaton collapse certificates, needs a sparse checker"⟩,
  ⟨``Adder.isProductBlock_five_thirteen,
   "a finite computation: carry-automaton collapse certificates, needs a sparse checker"⟩,
  ⟨``Adder.isProductBlock_five_fourteen,
   "a finite computation: carry-automaton collapse certificates, needs a sparse checker"⟩,
  ⟨``Adder.isProductBlock_five_fifteen,
   "a finite computation: carry-automaton collapse certificates, needs a sparse checker"⟩,
  ⟨``Adder.isProductBlock_five_seventeen,
   "a finite computation: carry-automaton collapse certificates, needs a sparse checker"⟩,
  ⟨``Adder.IsProductBlock.base5_card_ge_five,
   "a finite computation: liouville_cover over B ≤ 300 plus an exact set cover (ILP optimum 5)"⟩,
  ⟨``CastingOut.not_pairDecouple_all,
   "refutation bet against the C1 swing's input; if proved it becomes a barrier itself"⟩,
  ⟨``CastingOut.weylLambertTwist_holds,
   "no sibling in Lean yet; candidate: a Lambert constant over primes in a progression mod Q, \
    whose ×b orbit correlates with a character mod Q"⟩,
  ⟨``CastingOut.tailLargeDecouple_holds,
   "sieve decoupling (fundamental lemma plus level of distribution), no digit mechanism"⟩,
  ⟨``SwingC2.shiftedDivisorIncidence_holds,
   "analytic input: Brun–Titchmarsh plus a Linnik-type lower bound"⟩,
  ⟨``SwingC2.constructionInputs_even, "off the headline path (quadratic-residue layer)"⟩,
  ⟨``JointLambert.exceptionalModulus_gt_log, "analytic input: exceptional (Siegel) zeros"⟩,
  ⟨``JointLambert.agpExpRange_holds, "analytic input, blocked on exceptionalModulus_gt_log"⟩,
  ⟨``PrimeModel.SiteFactor.twistedSiegelWalfisz,
   "literature-strength analytic input (Selberg–Delange with characters)"⟩,
  ⟨``PrimeModel.SiteFactor.multBVResidue_of, "wiring from cited Bombieri–Vinogradov inputs"⟩,
  ⟨``PrimeModel.SiteFactor.card_siteAssignments, "combinatorial identity (a leaf)"⟩,
  ⟨``PrimeModel.SiteFactor.siteFactorization_of,
   "walled route, recorded in Maze (site factorization via log-power BV)"⟩,
  ⟨``PrimeModel.SiteFactor.siteFactorization_of_depthUniform,
   "C′-quantitative chain; candidate sibling: all primes (ρ = log 2), where the bound must go \
    trivial (HEADLINES H1), not yet a Lean statement"⟩,
  ⟨``PrimeModel.SiteFactor.pairSecondOrder_of,
   "C′-quantitative chain; same candidate sibling (ρ = log 2) as siteFactorization_of_depthUniform"⟩,
  ⟨``PrimeModel.SiteFactor.cprimeResidueQuad_of,
   "C′-quantitative assembly; same candidate sibling (ρ = log 2), not yet a Lean statement"⟩,
  ⟨``PrimeModel.SiteFactor.cprimeResidueQuad_of_scheduled,
   "C′-quantitative assembly from the scheduled statement; same candidate sibling (ρ = log 2), \
    not yet a Lean statement"⟩,
  ⟨``PrimeModel.SiteFactor.cprimeResidueQuad_of_scheduled',
   "C′-quantitative assembly from both scheduled statements; same candidate sibling \
    (ρ = log 2), not yet a Lean statement"⟩,
  ⟨``PrimeModel.SiteFactor.multBVOmegaRestricted_of,
   "wiring: squarefull convolution over the cited MultBVResidue (a leaf)"⟩,
  ⟨``PrimeModel.SiteFactor.siteFactorizationScheduled_of_kernelDecay,
   "assembly from cited/paper inputs (BV, augmented TV, Riesz M4, Mertens-AP) plus the proved \
    rieszEnergyTail; paper proof refereed, docs/notes/coefmass-bv-ledger-2026-10-11.md"⟩,
  ⟨``PrimeModel.SiteFactor.pairSecondOrderScheduled_of,
   "upper-bound sieve from cited inputs (Brun–Titchmarsh, two-forms sieve, Mertens-AP); \
    paper proof refereed, docs/notes/pair-second-order-2026-10-11.md"⟩,
  ⟨``Erdos257.towerGapPrimes_gapSet, "Mertens with error term per block (a leaf)"⟩,
  ⟨``Erdos257.squareBlockPrimes_weakRate, "Mertens with error term per block (a leaf)"⟩,
  ⟨``Erdos257.squareBlockPrimes_not_mertensRate, "Mertens with error term per block (a leaf)"⟩,
  ⟨``ComputableReal.not_isKurtzRandom_of_isComputableReal,
   "known theorem (Kurtz 1981: computable ⇒ not Kurtz random); Primrec bookkeeping, no new mechanism"⟩,
  ⟨``ExplicitSquare.ae_isNormal_of_logDecay,
   "known theorem (Davenport–Erdős–LeVeque) transcribed; no new mechanism"⟩,
  ⟨``ExplicitSquare.oneFreqZero_sparseReal_squares, "a leaf of the squares construction"⟩,
  ⟨``ExplicitSquare.sparseReal_pos, "a leaf of the squares construction"⟩,
  ⟨``Deterministic.quadraticLogWitness_of_cor14, "wiring from cited Manai 2026 Cor 1.4"⟩,
  ⟨``LogCastingOut.omegaModDigit_logTwoWord_of_zetaExponent,
   "corollary of Tao 2016 log Elliott (proved in the repo) plus the ledger's zeta input, for the \
    carry-free sibling of G4_b; low novelty, English proof in the docstring"⟩,
  ⟨``EntropyProfiles.exists_strictMono_biLipschitz_cantorSet_not_isNormal_two,
   "construction lemma (known embedding, Mattila–Saaranen 2009 / Deng–Wen–Xiong–Xi 2011); a \
    sharpness guard for HochmanShmerkinCantorDiff1, not a new mechanism"⟩,
  ⟨``EntropyProfiles.exists_strictMono_biLipschitz_cantorSet_absAbnormal,
   "construction: the headline's tree embedding with scale-dependent digit targets; extends the \
    sharpness guard, no new mechanism"⟩,
  ⟨``FiniteState.isNormal_cpSeq,
   "believed literature-strength leaf: Champernowne counting (Becher–Carton 2018 Thm 7.7.1); \
    Carton–Perifel is cited for k ≥ 7 (Literature.cartonPerifel_normal), needed for k ≤ 6"⟩,
  ⟨``FiniteState.not_isNormal_of_zeroFreqHalf,
   "a leaf: zero-frequency 1/2 ≠ 1/k contradicts simple normality"⟩,
  ⟨``FiniteState.k_dvd_scaled_delayEnum, "a leaf: arithmetic of the one-letter delay relabeling"⟩,
  ⟨``FiniteState.not_kAdicEquidist_delayEnum,
   "a leaf: residue 1 mod k is never hit, from k_dvd_scaled_delayEnum"⟩,
  ⟨``Literature.DigitsOfPowers.persistence_bounded_of_smoothDigitOmission,
   "wiring lemma (a leaf): digit-product arithmetic from the open node SmoothDigitOmission; \
    English proof in the docstring"⟩,
  ⟨``QSpan.exists_pair_exponentTwo_qSpan_not_normal,
   "a sibling, stated for the Maze row on Diophantine inputs (registered as a Maze witness, not a \
    barrier: it refutes a route, no open crux uses it); proof from span_dimension_budget plus \
    Bénard–He–Zhang"⟩,
  ⟨``QSpan.span_dimension_budget,
   "a leaf: block-entropy subadditivity through bounded carries, plus the block-entropy \
    characterization of dim_FS/Dim_FS (BHV 2005); possibly literature-adjacent (Doty–Lutz–Nandakumar \
    2007 treat one number and rational arithmetic)"⟩,
  ⟨``StretchBFR.windowCount_of_inverseSum,
   "conditional wiring (Fourier expansion over the q-interval); records that single-sum \
    cancellation reaches only m > b − δ b' (singleSum_insufficient)"⟩,
  ⟨``StretchBFR.card_near_cantor_le, "a leaf: the classical covering count of rationals near K"⟩,
  ⟨``CantorExactExponentProfile.ae_isNormal_of_profileOK,
   "open node; the elementary orbit port is blocked in the run shadow (Maze row 'elementary orbit \
    port to 3 | b'); live route via the Baker discrepancy input"⟩,
  ⟨``CantorExactExponentProfile.exists_computable_mem_cantorSet_irrExponent_normalProfile,
   "the unconditional form of exists_computable_normalProfile_of_baker (proved); open only for \
    the cited Baker–Wüstholz + Erdős–Turán input Literature.BakerLogDiscrepancyEff"⟩,
  ⟨``CantorExactExponentProfile.ae_isNormal_of_profileOK_of_gelfond,
   "conjectural implication: a Gelfond-strength two-log bound suffices for the run shadows; \
    the elementary t^k ≠ 3^j rate does not"⟩,
  ⟨``FiniteState.isFNormal_delayEnum_of_normal,
   "a leaf: O(1) cost of composing with the delay transducer and its finite-state right inverse"⟩,
  ⟨``SqrtTwoRoutes.ConvCarry.sq_eq_two_iff_carry_bounded,
   "a leaf: Cauchy product of nonnegative summable series plus a geometric tail bound (hand \
    proof in the docstring); a coordinate change on a route Maze records as vacuous \
    ('Sqrt2 screen: isolation-aware convolution-carry bounds'), not a crux"⟩,
  ⟨``SqrtTwoRoutes.SuperCatalan.superCatalan_bracket,
   "a leaf: the arcsine-moment expansion of 8ᵏ√2 (checked exactly at J = k for k ≤ 120 by \
    super_catalan_sqrt2.py); evidence on the walled route 'Sqrt2 route: super-Catalan \
    bracket for 8^k sqrt 2 (2-adic columns)', not a crux"⟩,
  ⟨``SqrtTwoRoutes.SuperCatalan.vonSzily_completion,
   "a leaf: the one-sided binomial expansion of √2 (T + T⁻¹)^(2k), T = √2 − 1 (residual \
    < 1e-311 at k = 5, 17, 40, 100); evidence on the same walled super-Catalan route, \
    not a crux"⟩]

#barrier_audit allBarriers, cruxLinks, waivers

end NormalNumbers.Barriers
