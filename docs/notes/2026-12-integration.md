# December 2026 integration: new headline results

[ Written by Claude, 2026-12-07.  The Lean files are the authority. ]

This update brings several research lines into the library at Lean / Mathlib v4.36.0.  Below are the
headline declarations, in plain mathematical terms, with their evidence tier.

**Tiers.**  *Axiom-clean* means `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]`
(verified 2026-12-07 09:44 EST, on a green `lake build` of this tree, by `lake env lean scripts/integration_2026_12_07_axioms.lean`, whose `sorry`
control reports `sorryAx`).  *Unconditional* means no hypothesis `Prop` argument; *conditional* means
the theorem takes the named open statement or literature result as a hypothesis.  Literature results
enter as hypothesis `Prop`s, never as axioms, so they do not show in the axiom lists.  Of the 38 headlines below, 37 are axiom-clean; `UniformBadThreshold.Fold.foldRoute449` is the one open crux and reports `sorryAx`.

## Collatz mirror and two-map measures

A *two-map measure* is a probability measure on `ℝ` invariant under the two maps of the Collatz mirror
construction (`CollatzMirror.IsTwoMapMeasure`).

- `ConjecturePoolCollatzFourier.subsetPhaseUniform`: the coefficient mass of the twisted `2^x` axis has
  the summable majorant `C/(x+1)²`, uniformly over twists `3 ∤ c`.  Axiom-clean, unconditional.
- `ConjecturePoolCollatzFourier.dualSyracuseUniform`: for every two-map measure, the dual Syracuse
  twisted axis values have a summable bound, uniform over unit twists.  Axiom-clean, unconditional.
- `ConjecturePoolCollatzFourier.axisSummable`: both Fourier axes `ν̂(2^x)` and `ν̂(3^y)` of every
  two-map measure are absolutely summable.  Axiom-clean, unconditional.
- `CollatzMirror.driftDistributionNonzero`: for every two-map measure some twisted drift constant is
  nonzero.  Axiom-clean, unconditional.
- `CollatzMirror.ae_isNormal_six_dvd_twoMap`: almost every point of a two-map measure is normal in
  every base divisible by `6`.  Axiom-clean, unconditional.
- `CollatzMirror.collatz_mirror_normal_log`: for every base `b ≥ 2`, block `w` and `ε, δ > 0`, for
  all large `L` and `K ≥ K₀ + 3⌈log₃ b⌉L`, all but a `δ` share of the odd `N < 2^K` have the first `L`
  base-`b` digits of their Collatz mirror `ε`-balanced on `w` (normality at scale `≍ log N`).
  Axiom-clean, unconditional.
- `CollatzMirror.Sibling.diskColl_le_of_not_nine_dvd`: for every gap `e` with `9 ∤ e`, the disk
  collision count is `O(e + 1)` uniformly in the depth.  Axiom-clean, unconditional.
- `CollatzMirror.Sibling.recD8Cub8QuadBounded`: the quadratic-type part of the cubic rung of the
  depth-8 sub-recursion is bounded.  Axiom-clean, unconditional.

## Ternary digits of the powers of two

`C₃` is the base-3 number formed by writing the ternary expansions of `1, 2, 4, 8, …` one after another.

- `ConjecturePoolDigits.noRunLimit_iff_oneDigitDensity`: the weakest rung of the word-decay ladder
  (a positive share of non-run windows in the triangle of `2^n`) is equivalent to positive lower
  density of the ternary digit `1` in that triangle.  Axiom-clean, unconditional.
- `ConjecturePoolDigits.ternaryNonzeroLinearIO_of_normal`: if `C₃` is normal in base 3, then `2^n` has
  linearly many nonzero ternary digits for infinitely many `n`.  Axiom-clean, conditional on normality
  of `C₃`.
- `ConjecturePoolDigits.noRunLimit_of_twistRunCeiling`: a uniform twist run-share ceiling below `1`
  implies the weakest rung.  Axiom-clean, conditional on the ceiling.
- `ConjecturePoolDigits.not_twistMiddleUniform`: decay of middle zero runs fails for some 3-adic twists,
  so the untwisted case needs integrality.  Axiom-clean, unconditional (a refutation).
- `ConjecturePoolDigits.siteWordDecay_iff_middleZeroRuns_of_ridout`: under Furstenberg-type atomless
  rigidity and Ridout's theorem, ternary word decay for the powers of two is equivalent to decay of the
  middle zero runs of every `d·2^n`, `gcd(d, 6) = 1`.  Axiom-clean, conditional on those two inputs.

### Twist zones

- `ConjecturePoolDigits.TwistPeriodic.valuation_principle`: if a combination `Σ eᵢ 2^(nᵢ)` is divisible
  by `3^ν` but its product with the twist `c` is not divisible by `3^J`, then
  `3^ν ≤ Σ |eᵢ| dist(c 2^(nᵢ), 3^J ℤ)`.  Axiom-clean, unconditional.
- `ConjecturePoolDigits.TwistPeriodic.not_periodicBudget_four`: the uniform periodic budget fails for
  the constant `4`, by an explicit twist at `v = 262`, `l = 3` checked by the kernel.  Axiom-clean,
  unconditional.
- `ConjecturePoolDigits.TwistDualReset.exists_twist_stacked` and `…not_runExcessVanishes`: a unit twist
  whose stacked runs carry a positive share at every scale, so one run per column does not carry almost
  all near sites.  Axiom-clean, unconditional.
- `ConjecturePoolDigits.TwistSubspaceSource.schlickeweiTwoThree_of_subspace`: the `{∞, 2, 3}` rational
  case of the Subspace Theorem used in this development follows from the transcribed Subspace Theorem
  over `ℚ` (Waldschmidt 2009, Theorem 4.4).  Axiom-clean, conditional on that literature statement.
  See [twist-zones.md](twist-zones.md).

## Conjugate drift: 3x + 1 on 2-adic integers

- `ConjugateDrift.CollatzRational.algebraicDichotomy_three_iff`: the algebraic dichotomy for `3x + 1`
  splits exactly into the periodicity conjecture for rational 2-adic integers and normality of the
  itineraries of irrational algebraic ones.  Axiom-clean, unconditional (an equivalence of open
  statements).
- `ConjugateDrift.CollatzCarry.oddStepPowerLaw`: the odd `3x + 1` steps along the orbit of an algebraic
  irrational 2-adic integer obey a power law, with exponent `1/(D+1)`, `D` the degree.  Axiom-clean,
  unconditional.
- `ConjugateDrift.CollatzCarryBinary.oddStepPowerLaw_one`: an algebraic irrational 2-adic integer has at
  least `c N^(1/(D+1))` ones among its first `N` binary digits.  Axiom-clean, unconditional.
- `ConjugateDrift.CollatzDigitChange.digit_change_count` and `…transition_powerLaw_of_congruence`: for a
  2-adic root of `P` such that some `u` divides every coefficient of `P` except the constant one,
  `N ≤ c (z(N) + 1)^(deg P)`, with `z(N)` the number of `01` transitions among the first `N` digits.
  Axiom-clean, unconditional.
- `ConjugateDrift.CollatzDigitChange.inv_sqrt_seventeen_transitions`: both 2-adic roots of `17x² = 1`
  satisfy `N ≤ 69 (z(N) + 1)²`.  Axiom-clean, unconditional.
- `ConjugateDrift.CollatzCoupledSwitchLimit.not_transition_polynomial_of_coupled_switch`: the coupled
  switch bound, even with the periodic-window estimate and a polynomial odd-step bound, does not imply
  polynomial transition growth.  Axiom-clean, unconditional (a limit of the method).

## Binary digits of quadratic irrationals

- `BorelClass.SharpExponent.deepPrefix_sharp_exponent_all`: for `0 ≤ A < 1` (`A = a/b`), the number of
  non-square `D < X` whose `√D` has no `11` among the first `⌊A log₂ X⌋` binary digits is at least
  `c X^(1 - Aσ)` for large `X` and at most `C X^θ` for every `θ > 1 - Aσ`, where `σ = 1 - log₂ φ`.
  Axiom-clean, unconditional.  See [sqrt-digit-prefixes.md](sqrt-digit-prefixes.md).
- `BorelClass.LatticeCap.capMark`: every exponent above `3/(2 - log₂ φ) ≈ 2.2975` bounds the number of
  exceptions of height `≤ H` of the ruler; `…exceptionExponent_23_10` is the case `O(H^2.3)`.
  Axiom-clean, unconditional.
- `BorelClass.LatticeAssembly.sevenThirdsMark`: the exceptions of height `≤ H` number `O(H^(7/3))`.
  Axiom-clean, unconditional.
- `BorelClass.LatticeK.exceptionExponent_11_5`: `O(H^(11/5))`; `BorelClass.LatticeK.kcover_rpow` is the
  covering bound behind it (exceptions `δ`-separated within `w` number at most
  `2 + 12 (w/δ)^(log₂ φ)`).  Axiom-clean, unconditional.  See [ruler-and-carries.md](ruler-and-carries.md).
- `BorelClass.BoundaryMahlerScreen.charTwo_boundary_sibling`: over `𝔽₂`, the period-doubling series is
  quadratic over `𝔽₂(X)`, not rational, and lies in the golden-mean boundary-avoiding class, so the
  characteristic-2 analogue of the boundary-avoiding Mahler statement is false.  Axiom-clean,
  unconditional.
- `BorelClass.BoundaryMahlerScreen.boundaryMahler_of_allQuadHit`: the statement that every irrational
  quadratic in `(0, 1)` hits `11` implies the boundary-avoiding Mahler statement.  Axiom-clean,
  conditional.  (`…fract_orbit_finite`, a supporting lemma: the `×2` orbit of a rational pair in
  `(ℚ/ℤ)²` is finite.)

## Uniform badness threshold

- `UniformBadThreshold.TailCounting.refinedScreen_misses_at_best`: the refined counting screen misses
  its budget at its best parameter `γ = 641/25`.  Axiom-clean, unconditional (a certified negative).
- `UniformBadThreshold.Fold.tailBudgetSuffices449F` and `…good5_alive`: the wiring from the weighted
  `{2, 3, 5}` core to the `4.49` threshold.  Axiom-clean, unconditional.
- `UniformBadThreshold.Fold.foldRoute449`: the core's tail-budget route.  **Open**: it is proved by
  `sorry`, and `#print axioms` reports `[propext, sorryAx, Classical.choice, Quot.sound]`.

## What is not here

Four conjecture-pool modules that need a newer port of an external dependency, and some unfinished or
out-of-build modules, stay out of this update.  The library's open `sorry`s (119, counted by a
comment-aware scan of `src/`) are the registered open nodes and waivers recorded by the Maze and barrier
audits.
