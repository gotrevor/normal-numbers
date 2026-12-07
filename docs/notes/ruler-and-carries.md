# Quadratic irrationals with no `11` in binary: a ruler, and what carries do

All declarations below are in the Lean 4 / Mathlib library of this repository, under
`src/NormalNumbers/BorelClass/`, except
`QuadTail` (`src/NormalNumbers/SqrtTwoRoutes/QuadTail.lean`).  Each result is cited by its
declaration name; the file is the part of the name before the dot.

## The question

Is every real quadratic irrational in `(0, 1)` forced to contain the block `11` in its binary
expansion?  Equivalently, does the golden-mean Cantor set
`K = {x ∈ [0,1) : no two adjacent ones in binary}` (`dim K = log₂ φ ≈ 0.694`) contain a quadratic
irrational?  A yes would follow from Borel's conjecture (algebraic irrationals are normal); a
quadratic irrational in `K` would be a real algebraic irrational that is not disjunctive in
base 2.  Whether a Cantor set of this kind contains an algebraic irrational is Mahler's question
and is open; the complexity bounds of Adamczewski and Bugeaud do not reach it, because `K` has
positive entropy.  The statement is the open node `QuadTail.AllQuadHit`.

Nothing below settles it.  What follows is a set of theorems about the counting problem around
it, and one structural finding: the carries of real arithmetic reduce counts below what is
possible in characteristic 2, but only 2-adic rigidity has produced exact zeros.

## 1. The ruler

Let `exceptions H` be the quadratic irrationals in `(0,1)` of height at most `H` with no `11`
(`Amplify.exceptions`).

- **Amplification** (`Amplify.amplify`): one exception of height `H` gives at least
  `fib (m + 2)` exceptions of height at most `12 H 4^m`, by prefixing `11`-free words.
- **The ruler** (`Amplify.allQuadHit_iff_sparse`,
  `ExceptionCount.allQuadHit_iff_exceptionExponent`): `AllQuadHit` holds if and only if
  `#exceptions H = O(H^(1/3))`, if and only if there are none.  So the individual statement is a
  count of order below `H^(1/3)` in a family of about `H³` numbers.
- **From above** (`ExceptionCount.exceptions_ncard_le`, `exceptionExponent_27_10`):
  `#exceptions H ≤ 2 (2H+1)² fib(n + 2)` whenever `3H ≤ 2^n`, hence `O(H^2.7)`.  One pencil
  `(a, b)` and one dyadic cell of width at most `1/(3H)` fix the constant term.
- **Second mark** (`ExceptionCountTwo.exceptions_ncard_le_two`, `exceptionExponent_12_5`): for
  `1 ≤ H ≤ 2^h`, `#exceptions H ≤ 2 (2H+1) (fib (2h+10) + 260 fib (2h+7))`, hence `O(H^2.4)` (the
  argument gives `1 + 2 log₂ φ ≈ 2.389`).  Fix the leading coefficient `a` and a free cell of
  depth `2h + 8`.  Two polynomials with roots in the cell differ by a linear form that is small at
  the root, so the cell is near a fraction of height at most `2H`
  (`ExceptionCountTwo.near_of_pair`); distinct such fractions are `(2H)^-2` apart, which bounds
  the pairs (cell, difference) by `260 fib (2h + 7)` (`NearZeroCount.near_card_le`).  No
  exponential sum and no second moment; it consumes no carry and also runs in characteristic 2.
- **Third mark** (`LatticeAssembly.sevenThirdsMark`): `#exceptions H = O(H^(7/3))`.  At depth
  `n = ⌈9h/4⌉ + 4` the primitive polynomials with a root in one cell are counted in the lattice
  `ℤ³` by rank: at most one on a line; at most `768 H³ 2^-n` when they span `ℝ³`
  (`LatticeMark.rank3_card_le`, a fundamental-parallelepiped count); and on a plane with primitive
  normal `(p₁, p₂, q)`, `D' = p₂² − p₁ q ≠ 0`, at most `3 + 69 H² q/(2^n |D'|)`
  (`LatticeAssembly.plane_cell_near`: the slopes `b/a` and `a/b` of distinct members are `q/H²`
  apart).  A cell with `E` members has its normal near it (`big_cell_normal`), and the cells with
  at least `E` members number `O(H⁶ τ / (2^n E³))` by a count of normals through the divisor
  bound (`normal_sum_le`, `bigCells_card_le`); summing over free cells gives the mark
  (`exceptions_le_lattice`).  No second moment and no count of points near `K`; the method stops
  at `3/(2 − log₂ φ) ≈ 2.2975`, the same value as the second-moment cap
  (`SecondMomentCap.secondMoment_cap`).  Like the first two marks it consumes no carry and also
  runs in characteristic 2.
- **The cap of that method** (`LatticeCap.capMark`): if `3q < p (2 − log₂ φ)` then
  `#exceptions H = O(H^(p/q))`; so every exponent above `3/(2 − log₂ φ) ≈ 2.2975` is a mark, for
  example `2.3` (`LatticeCap.exceptionExponent_23_10`, from `φ²³ < 2¹⁶`).  The same count is
  used at the depth `2^n ≈ 16 H^(p/q)` with a divisor bound `τ(m)^k = O(m)`,
  `2/k ≤ (p/q)(2 − log₂ φ) − 3` (`LatticeCap.lattice_count`).  Below `2.2975` the method needs an
  input it does not have: correlations between cells, or a count of rationals near `K`.
- **Counting exceptions, not members** (`LatticeK.kCapMark`): with `λ = log₂ φ`, if
  `3qλ(4 − 3λ) < p(3 − λ − λ²)` then `#exceptions H = O(H^(p/q))`; so every exponent above
  `3λ(4 − 3λ)/(3 − λ − λ²) ≈ 2.1895` is a mark, for example `2.2`
  (`LatticeK.exceptionExponent_11_5`).  The members of one plane cell have roots separated at a
  scale fixed by the plane (`LatticeK.far_sep`, `inner_sep`), and an exception lies in `K` at
  every depth, so `N` separated roots hold at most `2 + 12 N^λ` exceptions
  (`LatticeK.kcover_rpow`).  Each plane bound becomes its `λ`-th power (`plane_exc_B`,
  `plane_exc_far`, `plane_exc_q`), the count of crowded cells is unchanged
  (`excCells_card_le`), and a dyadic layer cake gives the mark (`exceptions_le_K`).  This
  withdraws the earlier reading that `2.2975` is where a count near `K` becomes necessary.  The
  method now stops at the rank-three term `O(fib(n + 2) H³ 2^-n)` (cells whose members span
  `ℤ³`, `LatticeMark.rank3_card_le`), where no separation of the roots is known.
- **Lines of the lattice** (`LatticeLine.lineCapMark`): if `qλ(8 − 4λ − λ²) < p(2 − λ²)` then
  `#exceptions H = O(H^(p/q))`; so every exponent above `λ(8 − 4λ − λ²)/(2 − λ²) ≈ 2.1682` is a
  mark, for example `2.17` (`LatticeLine.exceptionExponent_217_100`, from `log₂ φ < 25/36`).  A
  short primitive `v ∈ ℤ³` (Dirichlet, `LatticeLine.dirichlet_vec`) splits the members of a
  rank-three cell into lines `f₀ + ℤv`.  On one line `a_g (y − x)(y − x̄) = (j − j') v(y)`
  (`LatticeLine.line_gap`), so the roots form near-arithmetic progressions at `5h + 6` dyadic
  scales (`line_pair`, `liouville_val`), and each progression meets `K` in `O(N^λ)` points
  (`line_exc_le`).  A rank-three cell then holds `O(h H³ 2^-n J^(λ−1))` exceptions,
  `J ≈ H 2^(-n/3)` (`LatticeLine.rank3_exc_le`), and the layer cake at `2^n ≈ H^2.58` gives the
  mark.  Below `2.1682` both the plane term and rank-three cells with no short vector bind.
- **The next mark** (open node `CubicCell.CubicCellCount`, implying exponent `2.1` by
  `CubicCell.equidistributionMark_of_cubicCellCount`): roots with a free cell of depth
  `3 log₂ H + 6` number `O(H^(3 log₂ φ))`, exponent `≈ 2.083`, which is where any free-cell count
  stops.  An exact count to `H = 128` supports it.  A root alone in its cell is charged to the cell
  (`CubicCell.cellRoots_ncard_le`), so the node reduces to the open node `CubicCell.SharedCellCount`
  about roots that share their cell (`cubicCellCount_of_sharedCellCount`); at `H = 128` those are
  `16` of `7649`.  The structure is proved: polynomials with roots in one
  cell of depth `n`, `12 H³ < 2^n`, are coplanar in `ℤ³` (`CubicCell.coplanar_of_same_cell`), and
  for two of them the resultant `n₂² − n₁ n₃` of the cross product `n` is a nonzero integer of
  size `O(H⁴ 2^-n)` (`CubicCell.jacobian_disc_bound`, `jacobian_disc_ne_zero`).  So only cells
  holding two roots cost anything, and they sit near roots `ν/m` of `ν² ≡ D (mod m)` with
  `m ≤ 2H²`, `0 < |D| ≲ H` (`CubicCell.shared_pair`).  Separation counts those with `m ≤ H`; for larger `m` the count needs
  the distribution of such roots at scale `1/(Hm)` over `K`, for which no mechanism is known.
- **Most of the next mark needs no congruence input** (laps 24–29).  The plane of a shared cell has
  a primitive normal `(p₁, p₂, q)` with `7H < q ≤ 2H²` whose point `(p₁/q, p₂/q)` lies within
  `9/(64Hq)` of the parabola `u = v²` (`PlaneCentre.shared_has_centre`); three such centres in a
  sub-box of width `2^h/(16·4^j)` are collinear, and one plane holds at most `2 + 12H²/q` primitive
  polynomials, so the roots in sub-boxes with at most `K` centres number `≤ 800 K fib (3h + 8)`
  (`PlaneCentre.uncrowded_ncard_le` for `K = 2`, `CrowdedK.uncrowdedK_ncard_le`).  More than `K`
  centres of a sub-box lie on one primitive line `(A, B, C)` with `A ≠ 0` and `4K|A| ≤ 2^h`
  (`CrowdedK.crowdedK_line`).  Lines tangent to the parabola at a rational point are counted
  outright (`TangentCount.tangentCrowding`, by a separation `r²/(qq')` and a harmonic sum).  So the
  mark `2.1` follows from one open node, `CrowdedK.CrowdedKCount`: for some `K`, the roots in
  sub-boxes with more than `K` centres off the tangent lines number `O(fib (3h + 8))`
  (`CrowdedK.equidistributionMark_of_crowdedK`).  A heuristic count (not a theorem) puts its hard
  part on lines with leading coefficient between `H^0.7` and `H/4K`, where a bound is again a count
  of roots of quadratic congruences near `K` below their mean spacing.
- **Second moments stop at `2.30`** (`SecondMomentCap.secondMoment_cap`, `cap_gt_two_point_two`):
  a second-moment count over cells cannot pass exponent `3/(2 − log₂ φ)`, even with Poisson
  variance.

## 2. The characteristic-2 sibling

Over `𝔽₂⟦X⟧` squaring is the spread map `f(X) ↦ f(X²)`, so every square has no two adjacent ones
(`CharTwoCount.sq_no_adjacent`), and squaring maps quadratic irrationals injectively to sibling
exceptions (`CharTwoCount.sq_exception`).  The sibling of the ruler's target exponent is false
(`CharTwoCount.sibling_not_exponent_third`).  Any argument that also runs when `2 = 0` therefore
cannot prove `AllQuadHit`: a proof has to use a carry.

## 3. Zeros from 2-adic rigidity

The pencils `a x² − 2^L x + c` are where carries can be read directly: the root satisfies
`2^L x = c + a x²`, so its expansion is a sum of shifted Catalan blocks `C_k a^k c^(k+1)`.

- `LacunaryZero.exists_block_pair`: for all `a, c ≥ 1`, block `0` or block `4` has two adjacent
  ones (the odd part of `C_k a^k c^(k+1)` modulo 4).  Hence `LacunaryZero.lacunary_hit`: when
  `(ac)^6 4^7 < 2^L` the small root has an `11` before digit `9L`.
- `LacunaryZero.Family`, `family_no_exception`: an explicit family that has no exception at any
  height, is closed under `y ↦ (W + y)/2^m`, and is closed under the shift up to depth about
  `2(K − 2)L`.  `LacunarySharp.sharpFamily_no_exception` doubles that depth, and
  `LacunarySharp.blockY_lt_floor_of_overlap` shows this display mechanism ends there.
- **The cube lemma** (`CubeBlock.odd_cube_pair`): every odd `c > 1` has an `11` in `c` or in `c³`
  (write `c = 1 + 2^α y`; then `c³ ≡ 1 + 3·2^α mod 2^(α+2)`).  Consequence
  (`CubeBlock.cubePencil_no_exception`): for `L ≥ 10` and `15c⁴ + 5c < 4^L` (about
  `c < 2^(L/2)`), no root in `(0,1)` of `x² − 2^L x + c` is `11`-free.
- The top-bit analogue of the cube lemma is false (`CubeBlock.topCube_counterexample`).
- **The band `2^(L/2) ≲ c ≲ 2^(2L/3)`.**  Past `c ≈ 2^(L/2)` the block `5c⁴` covers the low bits of
  `2c³`, and the root displays `c`, `c²` and `2c³` above its lowest `⌊log₂ c⌋` bits
  (`BandZero.floor_window`).  One integer statement, `BandZero.BandZero` (an odd `c > 1` with `c`
  and `c²` both `11`-free has an `11` in `2c³` above its lowest `⌊log₂ c⌋` bits, for both values of
  the carry from below), gives the whole band: `BandZero.band_hit_all` (under `BandZero`, for
  `L ≥ 15` and every `c ≥ 1` with `20c³ + 8c < 4^L`, no root in `(0,1)` is `11`-free).  The parity
  of `c` plays no role (`BandZero.bandCut_two_mul`, `hit_of_quarter`).
- What is proved of that statement.  (a) It holds for every `c < 2^56`
  (`BandZero.bandOK_lt_dfs`: a search of the 2-adic tree of residues `r` with `r`, `r²` free, with
  a soundness proof `chk_sound` and one compiled evaluation), so
  `BandZero.band_hit_all_dfs`: **for `15 ≤ L ≤ 86` and every `c ≥ 1` with `20c³ + 8c < 4^L` there
  is no `11`-free root**, with no hypothesis.  (b) It holds whenever the top of `c³` has no carry
  (`BandTop.top_pair`: the `11` of the factor `3`, read from the top), so the statement is
  equivalent to its restriction to the carry class (`BandZero.bandZero_iff_carry`); and on the
  carry class the top of `5c⁴` reads `11` (`BandTop.carry_pair_four`), which settles the pencil
  for every `L` where that top is displayed (`BandZero.band_hit_gap`, `band_hit_sparse`).  So
  zeros also come from the top of the blocks, with no 2-adic input, once four blocks are in
  view; with three blocks the top-down tree of real `ξ` with `ξ, ξ², ξ³` all `11`-free grows
  (numerically, about `1.08` per bit).

- **Other pencils: the second block of every quadratic.**  For a root of `A x² + B x + C` and
  every integer `m`, `m x ≡ A x² + (m + B) x (mod 1)` (`ShiftMultiplier.fract_mul_of_root`; the
  case `m = 2^L` is `ShiftedPencil.fract_shift_of_root`).  So an `11`-free root lies in the
  two-block set `{x ∈ K : fract (A x² + q x) ∈ fract (m K)}`, `q = m 2^L + B`
  (`ShiftMultiplier.mem_multJoint_of_root`), which constrains digits when `B` is within a bounded
  distance of `−m 2^L`.  At `m = 1` two whole pencils are closed, for every `L` and every integer
  `c`: `x² − (2^L + 1) x + c` (`ShiftedPencil.succPencil_hit`; the two-block set is `{0}`, a
  borrow) and `3x² − (2^L + 2) x + c` (`ShiftedPencil.tangentPencil_hit`, irrational roots; the
  second block is `2/3 + 3 (x − 1/3)²`, tangent to the edge of `K`).  These are the only
  pairs `(A, q)` whose image of `(0, 2/3)` lies in the top gap of `K`
  (`ShiftMultiplier.topGap_iff`), and `x² + 2^L x − c` has exceptions only for
  `c/2^L ∈ [1/√3, 2/3]` (`ShiftedPencil.plusPencil_hit`).  Both closures are one inequality on the
  second block.  In the first pencil the `11` starts by digit `L + 2`, so that closure is a
  statement about a fixed prefix; in the second its depth is about `L − 2 log₂ |x − 1/3|`.
  Multipliers: an irrational `11`-free `z` has `3z` and `11z` (mod 1) **not** `11`-free
  (`ShiftMultiplier.not_free_three_mul`, `not_free_eleven_mul`), so the second block of the
  pencils `A x² + (q − 3·2^L) x + c` has an `11` (`threeShift_block_hit`); this closes no whole pencil.
  What the two multipliers do give is a pair statement: **for every irrational `x ≥ 0`, `x` or
  `3x` has `11` at infinitely many binary positions, and likewise `x` or `11x`**
  (`MultiplierBlocks.three_recurrence`, `eleven_recurrence`, from `pair_recurrence`; the instance
  `sqrt_two_recurrence` names `√2`).  It does not say which of the two.  Among the odd
  `3 ≤ m ≤ 129` these are the only multipliers with that property
  (`MultiplierBlocks.linearIsolatedOnly`): for every other one, two `11`-free blocks `u₁ ≠ u₂` of
  the same length return at one carry `c` (`m uᵢ + c = c 2^ℓ + oᵢ` with `oᵢ` `11`-free), and
  their free concatenations are `11`-free irrationals `z` with `fract (m z)` `11`-free
  (`not_linearIsolated_of_blocks`; 62 witnesses, `table_cert`).  Every `11`-free `m` and every
  `m = 2^k − 1`, `k ≥ 3`, has such a pair (`not_linearIsolated_of_free`,
  `not_linearIsolated_mersenne`).  For `m ≡ 3 (mod 4)` the carry is never `0`
  (`Blocks.carry_pos`): no finite `11`-free `w > 0` has `m w` `11`-free
  (`not_free_mul_of_three_mod_four`), so the 2-adic set is isolated by every such `m` and the real
  set only by `3` and `11` below `129`.
  Exact searches find no further pencil closed as a whole (every `c`) in the box
  `0 < |A| ≤ 8`, `|q| ≤ 10` for `m = 1, 3, 5, 7` (section 5).  Residue classes of `c` are
  another matter (next item).

- **Phases: closed residue classes.**  If the polynomial is `d (A x² + B x) + C` with `d ∤ C`, the
  second block is exact with a phase: `2^L x = A x² + (2^L + B) x + C/d`
  (`PhasePencil.shift_of_root_phase`).  At the multiplier `3` the two-block set above is the union
  of three phase sets (`PhasePencil.multJoint_three_eq`), so it can be uncountable while one
  residue class of `c` is closed.  For every `L`, every root in `(0,1)` of
  `3x² + 3(2^L − 1)x − c` with `c ≡ 2 (mod 3)` has an `11` (`PhasePencil.thirdPencil_hit`; the tail
  is `2/3 + x(1 − x)`; in the coordinates of the multiplier `3` this pencil lies in the searched
  box, `three_box_pencil_hit`).  So does every irrational root of `9x² + 3(2^L − 2)x − c`,
  `c ≡ 2 (mod 3)`, and of `12x² − 12(2^L + 1)x + c`, `c ≡ 11 (mod 12)`
  (`thirdTangentPencil_hit`, `twelfthPencil_hit`).  With a phase `ρ ∈ [0, 1)` the image of
  `(0, 2/3)` under `A x² + q x + ρ` lies in one translate of the top gap exactly for
  `(A, q, ρ) = (0, 0, [2/3, 1))`, `(−1, 1, [2/3, 3/4))`, `(1, −1, {0} ∪ [11/12, 1))` and
  `(3, −2, {0})` (`PhaseGap.topGapPhase_iff`; the case `ρ = 0` is `topGap_iff`,
  `PhaseGap.topGapPhase_zero`).  So the top-gap mechanism is exhausted with phases too.  An exact
  scan of the phase sets with `0 < |A| ≤ 8`, `|q| ≤ 10` and phases of denominator `3, 5, 7, 12`
  finds one more closed set, by the second-level gap `(7/12, 5/8)` of `K`: every irrational root
  in `(0, 1)` of `36x² − 12(2^L + 2)x + c`, `c ≡ 11 (mod 12)`, has an `11`
  (`PhaseGap.secondGapPencil_hit`, from `phaseJoint_three_neg_two_eleven`; the tail is
  `7/12 + 3 (x − 1/3)²`).  In each
  closed class the `11` lies in a window after digit `L`; none of this is recurrence.  The
  translation by `1/3` also isolates `K` (`PhasePencil.not_free_add_third`), so for every
  irrational `x ≥ 0`, `x` or `x + 1/3` has `11` at infinitely many positions
  (`PhasePencil.add_third_recurrence`).

Shift closure to all depths would make each member recurrent, which is the single-number problem
again (`LacunaryZero.shift_closed_hit_iff_recurrent`).

## 4. Carries give rates: the joint set of `x` and `x²`

For the pencil `x² − 2^L x + c` the bits of the root after position `L` are the bits of `x²`.
So an exception is a point of
`JointSet = {x ∈ [0,1) : x and x² both 11-free} = K ∩ f⁻¹(K)`, `f(x) = x²`
(`TopDimension.JointSet`), the slice of `K × K` by the parabola `y = x²`.  In characteristic 2
every `11`-free number has an `11`-free square, so the sibling's joint count is all of
`fib (n + 2)` (`TopFloor.card_F_eq`), which is not `O((8/5)^n)`
(`TopFloor.not_free_rate_eight_fifths`).

- **2-adic joint rate** (`CubeBlock.squareJointRate`):
  `#{r < 2^k : r and r² mod 2^k both 11-free} ≤ 12 (2^20 + 138) (3/2)^k`.  Proof: a weighted row
  count (tile inequality) whose weights carry the pending carry and the last bits, tiles that
  multiply across row pieces, and a potential that contracts by `(3/2)^α` per row
  (`SquareTile`, `SquareRate`).
- **The edge** (`TopSquare.pencil_mem_topJ`): if a root in `(0,1)` of `x² − 2^L x + c` is
  `11`-free, then `c` lies in `TopJ L = {X < 2^L : X free, X·X/2^L (+0, 1 or 2) free}`.  No size
  condition on `c`.
- **Top-half joint rate** (`TopQueue.topJ_below_golden`): `#TopJ n = O((8/5)^n)`.  Here the carry
  into a window of `x²` comes from the bits below it, not yet chosen.  The proof reads the tree
  one piece at a time against a queue of pushed look-ahead pieces (`TopQueue.out_split`,
  `step_carry`, `push_cell`), with a potential over the nodes `(μ / 2^E, κ)` (`TopPotential`) and
  a reduction of leading zeros (`TopReduce`).  Consequences: the whole pencil has `O((8/5)^L)`
  exceptions (`TopQueue.pencilSet_ncard_below_golden`), and
- **Dimension reading** (`TopDimension.cells_ncard_below_golden`): `JointSet` meets `O((8/5)^n)`
  dyadic cells of side `2^(-n)`, so its upper box dimension is at most `log₂(8/5) ≈ 0.678`,
  below `dim K = log₂ φ ≈ 0.694`.
- **The floor** (`TopFloor.topJ_card_ge`): `fib (n/2 + 2) ≤ #TopJ n` for `n ≥ 6`.  So bounds
  through `TopJ` never show that a pencil has no exception.  A top-down tree on the bits of `c`
  sees two `L`-blocks of the root; the third depends on every bit of `c`.
- **The joint set is large** (`TopGrow.cells_grow`, `TopGrow.jointSetCellsGrow`): at least `2^m`
  dyadic cells of side `2^(-(40 + 15m))` meet `JointSet`.  The proof is a tree of robust choices
  (`TopGrow.node_step`): a node is a cell of `x` and a cell of `x²` with the look-ahead
  `x²`-minus-cell in a fixed window, and every node has two children at most 15 bits deeper
  whatever the unknown low bits are.  The block length has to be chosen per look-ahead box: no
  fixed length serves every box (`TopGrow.fixed_block_fails`).
- **Hausdorff dimension** (`TopHausdorff.dimH_jointSet_ge`, `dimH_jointSet_le`):
  `1/15 ≤ dim_H JointSet ≤ log₂(8/5)`, and `log₂(8/5) < log₂ φ`
  (`TopHausdorff.logb_eight_fifths_lt_logb_golden`).  The lower bound uses no measure: two
  `11`-free reals in different dyadic cells of side `2^(-D)` are more than `2^(-D-2)` apart
  (`TopHausdorff.free_separated`), so the inverse of the tree's parametrisation, followed by the
  binary coding of the path, is Hölder of exponent `1/15` onto `[0, 1]`
  (`TopHausdorff.decode_holder`).  The upper bound is the cover above.
- **The drop as a comparison of dimensions** (`GoldenDim.dimH_jointSet_lt_golden`):
  `dim_H JointSet < dim_H K`, with `dim_H K = log₂ φ` proved (`GoldenDim.dimH_golden_eq`: the
  cover by the `fib (n+2)` free cells, and a tree of even free words of `s + 1` bits indexed by
  `⌊log₂ fib (s+2)⌋` bits of a path, decoded Hölder as above, `GoldenDim.dimH_golden_ge_of`).
- **The pair is resonant** (`GoldenDim.resonance`, `GoldenDim.pow_half_mem_jointSet`,
  `GoldenDim.deriv_sq_pow_half`): `1/2 ∈ JointSet` and `(x²)'(1/2) = 1`; every `2^(-k)` lies in
  `JointSet` with derivative `2^(1-k)`.  So `log |f'(x)| / log ρ` is rational at points of
  `K ∩ f⁻¹(K)` for every contraction ratio `ρ` (see "Prior work" below).
- **The rate `3/2` is out of reach of product tiles** (`TopQueue.not_qTile32_four`): pieces of 4
  bits have no queue certificate at rate `(3/2)^4`.  Proof: a nonnegative integer vector `v` on 46
  states with `T v > (3/2)^4 v` on its support, `T` the monotone operator of the tile inequality
  (`TopQueue.subCert`, evaluated by the Lean kernel); at the state maximising `v/φ` a certificate
  `φ` would contradict it.

The weight tables of the tile and queue inequalities and the robust-choice tree were found
numerically and are checked in Lean by compiled evaluation (`SquareTile`, `SquareRate`, `TopCert`,
`TopGrowCert`).

## 5. Open

- `QuadTail.AllQuadHit`: the question itself.
- `TopFloor.PencilZero`: every root in `(0,1)` of `x² − 2^L x + c`, `1 ≤ c < 2^L`, has an `11`.
  Proved for `c` up to about `2^(L/2)`, and up to about `2^(2L/3)` for `15 ≤ L ≤ 86` (section 3);
  an exact search finds no other survivor to depth `6L` for `L ≤ 18`.  The floor above shows it needs a third block.
- `BandZero.BandZero`, equivalently `BandZero.BandCarry`: the band statement of section 3.
  Checked for `c < 2^56` in Lean and for `c < 2^72` by the same search outside Lean (`3801298`
  integers with `c`, `c²` free, no failure).  Neither the 2-adic tree nor the top-down tree
  closes it: with five or more low bits of `2c³` hidden the 2-adic survivors grow, and the top
  tree grows as said above; a proof has to couple the high and the low digits of `c³`.
- `TopSquare.TopJointRate`: `#TopJ n = O((3/2)^n)`.  The product form of the queue certificate
  cannot reach it for pieces of 4 bits (`TopQueue.not_qTile32_four`, section 4; numerically also
  not for 5 and 6 bits); the reopen condition is `TopQueue.QTile32`.
- `TopDimension.JointSetExpectedRate`: box dimension `2 log₂ φ − 1 ≈ 0.388` (per-bit rate
  `φ²/2`), the "sum minus one" value.  Exact counts give per-bit rates `1.429, 1.388, 1.367` at
  `n = 20, 28, 36`.  The proved interval `[1/15, log₂(8/5)] ≈ [0.067, 0.678]` is far from sharp at
  both ends.
- `ExceptionCount.EquidistributionMark`: exponent `2.1` for the ruler; it follows from
  `CubicCell.CubicCellCount` (section 1).
- `ShiftedPencil.TwoBlockWall`, `ShiftMultiplier.MultiplierWall`: in the box `0 < |A| ≤ 8`,
  `|q| ≤ 10` the two-block sets at `m = 1` (other than the two closed pairs) and at `m = 3, 5, 7`
  are uncountable.  Evidence only: covering cells spread over a number of half-length prefixes
  that grows by a factor `4` to `7` from depth `28` to `40` for every pair.  (A raw cell count is
  not enough: at a tangency it grows like `fib (n/2)`.)  These are statements about sets.  They
  do not stop a residue class of a pencil from closing (`PhasePencil.three_box_pencil_hit`,
  section 3).
- `MultiplierBlocks.LinearIsolatedAll`: among all odd `m ≥ 3`, only `3` and `11` have
  `{z ∈ K : fract (m z) ∈ K}` inside the rationals.  Proved for `m ≤ 129`, for `11`-free `m` and
  for `m = 2^k − 1` (section 3).  An exact search finds two return blocks at one carry for every
  other odd `m ≤ 20001` (block length at most `21`).  No uniform construction is known for
  `m ≡ 3 (mod 4)`.

## Cited hypotheses

None of the theorems above assumes a literature result.  `Amplify.allQuadHit_of_borel` derives
`AllQuadHit` from Borel's conjecture in base 2, stated as the hypothesis
`Amplify.BorelConjecture 2`.

## What is not claimed

- Nothing here decides whether a quadratic irrational lies in `K`, and the pencil counts are over
  a family of about `2H` members at height `H`, not over all `H³`: they do not move the ruler.
- **Prior work.**  The search covered web results for intersections of Cantor sets with their
  images under nonlinear maps, nonlinear slices of Cantor products, and normality of nonlinear
  images (Hochman–Shmerkin, Algom–Baker–Shmerkin).  For the analogous circle problem
  (`x² + y² = 1` against the middle-third Cantor dust) the "sum minus one" dimension is stated as
  expected, not proved (arXiv:2507.16510), and positive dimension of such slices (for
  `x^α + y^α = 1`, every `α > 1`) is a 2026 result (arXiv:2610.29793).  The closest result is
  Jiang, Li, Li and Wu, *Dimension drop for intersections of Cantor sets* (arXiv:2607.19813,
  2026); only its abstract was read.  It proves `dim_B⁺ (f(E) ∩ E) < dim_H E` for `E` generated by
  a homogeneous self-similar IFS with ratio `ρ` (open set condition, `dim_H E < 1`) and a `C¹`
  diffeomorphism `f`, provided `log |f'(x)| / log ρ ∉ ℚ` at every `x ∈ E ∩ f⁻¹(E)`; its
  quantitative statement is for missing-digit sets and affine `f`.  For `K` and `f(x) = x²` that
  hypothesis fails at `x = 1/2` whatever `ρ` is (`GoldenDim.resonance`), and the natural IFS of
  `K` (`x/2`, `1/2 + x/4`) is not homogeneous.  So, as far as the abstract shows, the drop
  `dim_H JointSet < dim_H K` is not an instance of that theorem; whether the paper treats resonant
  points elsewhere was not checked, and novelty of the qualitative drop is not claimed.  What this
  note offers is the bound `log₂(8/5)` and its method, at a resonant pair.  Han Yu
  (arXiv:2309.00130) proves the "optimal" (sum-minus-one) reduction for intersections of large
  missing-digit sets with non-degenerate manifolds; whether its dimension threshold can hold for
  `K × K` was not checked (if it did, `TopDimension.JointSetExpectedRate` would follow in its
  dimension form).  Novelty of the positive lower bound is not claimed either.
- The step that most needs an expert check is the reading of `TopJ` as the covering count of
  `JointSet` (`TopDimension.cells_subset`, a short real-analysis lemma) and the statement of the
  edge `TopSquare.pencil_mem_topJ`: both are proved, but they carry the translation from the
  real numbers to the finite count.

## How to build

```
lake build NormalNumbers.BorelClass.TopHausdorff NormalNumbers.BorelClass.TopGrowFixed \
  NormalNumbers.BorelClass.TopDimension NormalNumbers.BorelClass.TopFloor \
  NormalNumbers.BorelClass.SquareJointRateProved NormalNumbers.BorelClass.CubeBlock \
  NormalNumbers.BorelClass.ExceptionCount NormalNumbers.BorelClass.LacunarySharp \
  NormalNumbers.BorelClass.BandCarry NormalNumbers.BorelClass.BandAll \
  NormalNumbers.BorelClass.GoldenDim NormalNumbers.BorelClass.MultiplierBlocks \
  NormalNumbers.BorelClass.PhaseGap NormalNumbers.BorelClass.ExceptionCountTwo \
  NormalNumbers.BorelClass.CubicCell NormalNumbers.BorelClass.LatticeAssembly \
  NormalNumbers.BorelClass.LatticeCap
```

Lean and Mathlib v4.36.0 (`lean-toolchain`, `lake-manifest.json`).  The certificate module
`TopCert` takes about six minutes to evaluate, `BandDfs` about one and a half.
