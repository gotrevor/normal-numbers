# Binary `11`-free prefixes in the family `√D`

For an integer `D`, let `N(X, ℓ)` count the `D < X` for which the first `ℓ`
fractional binary digits of `√D` contain no adjacent ones.  The repository proves
an unconditional upper bound at depth `log₂ X` and a two-sided bound just below
that depth.

## Results

The definition `SqrtBlock.PrefixFree ℓ x` says that `11` does not occur at any
start before digit `ℓ`.  In this repository:

- [`FareyCell.deepPrefix_one_seven_tenths`](../../src/NormalNumbers/BorelClass/FareyCell.lean)
  proves that, for some constant `C` and every `X`,
  `N(X, Nat.log 2 X) ≤ C X^(7/10)`.  This count includes squares.
- [`FareyLower.deepPrefix_two_sided_ninety_nine`](../../src/NormalNumbers/BorelClass/FareyLower.lean)
  proves that, for all sufficiently large `X`, the number of **non-square**
  `D < X` with no `11` in the first
  `Nat.log 2 X * 99 / 100` digits lies between
  `c X^(69/100)` and `C X^(7/10)`, for positive constants `c, C`.
  The independent random-cell model predicts exponent
  `1 - 0.99(1 - log₂ φ) ≈ 0.6973`, between the proved exponents.
- The parameter-level statements
  [`FareyCell.prefixFree_card_le_farey`](../../src/NormalNumbers/BorelClass/FareyCell.lean)
  and
  [`FareyLower.prefixFree_card_ge_half`](../../src/NormalNumbers/BorelClass/FareyLower.lean)
  retain the underlying depth, block-size, and logarithmic conditions rather
  than only the exponent corollaries.

`src/NormalNumbers/BorelClass/SharpExponent.lean` states the
general exponent.  Write `σ = 1 - log₂ φ ≈ 0.3058` and `A = a/b`:

- `SharpExponent.deepPrefixNonsquare_sharp`: for `1/2 < A ≤ 1` and every
  `θ > 1 - Aσ`, the non-square count at depth `Nat.log 2 X * a / b` is at most
  `C X^θ` for every `X`.
- `SharpExponent.deepPrefixLower_sharp`: for `1/2 < A < 1` it is at least
  `c X^(1 - Aσ)` for all large `X`, with no `X^ε` loss.
- `SharpExponent.deepPrefix_sharp_two_sided` combines the two: at every depth
  `A log₂ X` with `1/2 < A < 1`, the count is `X^(1 - Aσ + o(1))`, the
  random-model exponent.
- Shallow depths, elementarily (every wide cell is full,
  `SharpExponent.card_cells_ge`): `deepPrefixNonsquare_sharp_shallow`
  (`A ≤ 1/2`) and `deepPrefixLower_sharp_shallow` (`A < 1/2`).
  `deepPrefixLower_sharp_half` covers `A = 1/2` (two digits deeper, by
  monotonicity).  `SharpExponent.deepPrefix_sharp_exponent_all` states the
  exponent `1 - Aσ` from both sides for every rational `0 ≤ A < 1`.

No literature hypothesis is used in these results.

## Mechanism

Write `D = m² + j`, put `Q = 2^ℓ`, and use
`⌊Q√D⌋ = mQ + k`.  The condition on the first `ℓ` binary digits restricts
`k` to the `fib (ℓ+2)` integers below `Q` whose binary words avoid `11`.
After an exact fibre count, the error in a dyadic cell count is controlled by
geometric sums with steps `2hk/Q`.

The upper bound groups these steps into dyadic shells.  Farey separation and
upper/lower regularity of the `11`-free words bound, on average over a shell,
how often `hk/Q` is close to an integer.  A smooth cell majorant then gives

```text
N(M², ℓ) ≪ fib(ℓ+2) (ℓ+1)² (M² / 2^ℓ + 1).
```

For the lower bound, a smooth minorant is applied on the upper half of the
square blocks.  When the Farey error is smaller than the main term it gives a
fixed positive proportion of the same random-model count.

## Scope and limitations

- These are family-average statements.  They do not prove that `√2`, or any
  fixed algebraic irrational, contains `11`.
- They concern one binary word, not normality or disjunctivity.
- The matching lower bound holds for every rational depth `A log₂ X` with
  `0 ≤ A < 1`, not at `A = 1`; the upper bound holds for all `0 ≤ A ≤ 1`.
- Past `log₂ X`, the absolute-value argument has a proved floor
  (`SubCell.gridErr_floor`).  Progress there requires cancellation in quadratic
  digital exponential sums.  The conditional nodes `SubCellWeyl` and
  `SubCellPow.SubCellWeylPow` record sufficient forms; neither is claimed here.
- No claim of priority is made.  The repository's literature search was scoped
  to inputs for this proof campaign, not a comprehensive novelty review.

## Verification

From the repository root:

```text
LEAN_NUM_THREADS=2 lake build NormalNumbers.BorelClass.FareyLower
```

The headline declarations were also checked with `#print axioms`; they use only `propext`, `Classical.choice`, and `Quot.sound`.
