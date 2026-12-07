/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TripleCountFive
import NormalNumbers.SqrtTwoRoutes.PowThreeBridge
import NormalNumbers.SqrtTwoRoutes.PowThreeCert
import NormalNumbers.SqrtTwoRoutes.EightFloor
import NormalNumbers.SqrtTwoRoutes.WindowedAlternatingCoupled

/-!
# Six recurrent triples from recurring alternating words

Read `TripleCountFive.lean`, `PowThreeBridge.lean`, `WindowedAlternatingCoupled.lean`.

`TripleCountFive` shows that for an irrational `x`, one of `x, 3x, 5x` has at least five recurrent
binary triples, and that five is sharp.  This file shows that the extra hypothesis "both `010` and
`101` recur in `y`" lifts the bound to six, and that the menu `{y, 5y}` already suffices.

**The cell graph.**  Let `c n = ⌊120 · frac(2^n y)⌋` (`cellQ 120 y n`).  One doubling sends cell
`i` to `2i` or `2i + 1` modulo `120` (`cellQ_step`).  Since `8 · 1 · 15 = 8 · 5 · 3 = 120`, the
triple of `y` at `n` is exactly `c n / 15 mod 8` and the triple of `5y` at `n` is exactly
`c n / 3 mod 8` (`tv_cell`): no cell straddles a triple boundary.

**The certificate.**  Suppose `y` and `5y` each have at most five recurrent triples.  Late in the
orbit every triple shown is a recurrent one (`late_in`), so pad the recurrent triple values to
five-element sets `S1 ∋ 2, 5` and `S5` (`pad`).  Late cells then lie in the allowed set
`A = {i : i / 15 % 8 ∈ a, i / 3 % 8 ∈ b}` of a listed certificate `(a, b, r)` with `S1 ⊆ a`,
`S5 ⊆ b` (`certs_cover`).  Each certificate packs a rank `r i` per cell, checked by `decide +kernel`
(`certs_ok`): ranks never increase along an edge inside `A`; a cell of rank `≡ 0 (mod 3)` does not
have both children inside `A` at its own rank; a cell of rank `≡ 1` (resp. `≡ 2`) has top triple
different from `010` (resp. `101`).  Along the orbit the rank is eventually constant
(`eventually_const`).  If its residue is `0` the orbit is eventually deterministic, hence
eventually periodic (`PowThreeCert.eventually_periodic_of_det`), so `y` is rational
(`not_irrational_of_cell_periodic`).  Otherwise `010` or `101` stops recurring in `y`.  The
certificates come from the condensation of the allowed graph: rank `3 · height + tag`, where the
tag records a strongly connected component without a branching node, or one missing `010`, or one
missing `101`.  The `62` certificates were generated offline by a Python script that is not in
the repo; only the `decide +kernel` checks are trusted.  `certs_teeth` is the failing control: the
all-zero rank fails every certificate.

Scope.  Proved, with no hypothesis `Prop`s:
* `six_of_alternating_one_five`: for every irrational `y` in which both `010` and `101` recur, one
  of `y, 5y` has at least six of the eight binary triples recurring; `six_of_alternating` is the
  same over the menu `{1, 3, 5}`.
* `sqrtTwo_alternating_recurs`: one fixed `m₀ ∈ {1, 3, 5, 7}` has both `010` and `101` recurring
  in `m₀ √2` (pigeonhole over `sqrtTwo_covers_alternating_coupled_unconditional`).
* `sqrtTwo_six_seven`, `sqrtTwo_six_nine`: some `m` in `{1, 3, 5, 7, 15, 25, 35}` (hence in the
  nine-element menu `{1, 3, 5, 7, 9, 15, 21, 25, 35}`) has at least six recurrent triples in
  `m √2`.

Weight.  `six_of_alternating` is a statement about arbitrary irrationals under a recurrence
hypothesis on `010, 101`; it does not by itself say anything about `√2`.  The `√2` statements are
about a seven- (or nine-) element menu of multiples, not the three-element menu
`{√2, 3√2, 5√2}`, and the winning multiple is not identified.  No frequency or waiting-time
statement is made, and nothing is claimed about whether six is sharp under the hypothesis.
-/

namespace NormalNumbers.SqrtTwoRoutes.TripleCountSix

open NormalNumbers TriplePin TwoFrequency WindowedBlock PowThreeBridge TripleCountFive

/-! ## The finite certificate -/

/-- The triple of `y` read from a level-`120` cell. -/
def lab1 (i : ℕ) : ℕ := i / 15 % 8

/-- The triple of `5y` read from a level-`120` cell. -/
def lab5 (i : ℕ) : ℕ := i / 3 % 8

/-- The allowed cells for label sets `a` (of `y`) and `b` (of `5y`). -/
def inA (a b : Finset ℕ) (i : ℕ) : Bool := decide (lab1 i ∈ a) && decide (lab5 i ∈ b)

/-- The packed rank of cell `i` (six bits per cell). -/
def rk (r i : ℕ) : ℕ := (r >>> (6 * i)) % 64

/-- The local certificate condition at cell `i`. -/
def nodeOK (a b : Finset ℕ) (r i : ℕ) : Bool :=
  !inA a b i ||
    ((!inA a b (2 * i % 120) || decide (rk r (2 * i % 120) ≤ rk r i)) &&
     (!inA a b ((2 * i + 1) % 120) || decide (rk r ((2 * i + 1) % 120) ≤ rk r i)) &&
     (if rk r i % 3 = 0 then
        !(inA a b (2 * i % 120) && inA a b ((2 * i + 1) % 120) &&
          decide (rk r (2 * i % 120) = rk r i) && decide (rk r ((2 * i + 1) % 120) = rk r i))
      else if rk r i % 3 = 1 then decide (lab1 i ≠ 2) else decide (lab1 i ≠ 5)))

/-- Certificates `(a, b, r)`: label masks for `y` and `5y`, and packed ranks. -/
def certs : List (Finset ℕ × Finset ℕ × ℕ) := [
  ({0, 1, 2, 3, 5}, {0, 1, 2, 3, 4, 5, 6, 7}, 0xc30c30c30c924f3090c30c000000000000000000000000000000000000000000000618630f3061800000000000c30c30c30c92523c90c30c618631548624961531b7a1),
  ({0, 1, 2, 4, 5}, {0, 1, 2, 3, 4, 5, 7}, 0x685e24f6030c30c300000018c5d25d70000000000000000000000000000c68526c618300c5d700000000000000000024c5c30c30c300c5c618f5d25d7),
  ({0, 1, 2, 4, 5}, {0, 1, 2, 3, 5, 6, 7}, 0x618c0c06db1830c325225a18055a0c00000000000000000000000000030c024c0c000055a25a0c000000000000618f18069a0c000025225a0c055b19e864),
  ({0, 1, 2, 4, 5}, {0, 1, 2, 4, 5, 6, 7}, 0x36150063c30c32497863c600338938e0000000000000000000000030c300360948600000338e0000000000061866d50033830c300000338600638938e),
  ({0, 1, 2, 4, 5}, {0, 2, 3, 4, 5, 6, 7}, 0x618c3090000000c325249a48655a3c00c90000000000000000000000030c324c3000c655a55a3cc00000000000618f3c969a3c00c325249a3c60000000c6),
  ({0, 1, 2, 4, 5}, {0, 1, 3, 4, 5, 6}, 0x618000048c0030c300000f18649e02192a0000000000000000000000030c324901518600f24000000000000000000c6093cc0030c300f6c000049e021927),
  ({0, 1, 2, 4, 5}, {0, 1, 3, 4, 6, 7}, 0x31800003cc0030c31893c01860000186e10000000000000000000000000c300000f18630f2400000000000000031803c90000030c31894800003150186de),
  ({0, 1, 2, 4, 5}, {1, 2, 3, 4, 6}, 0x318049818c5400000000001860000153000000000000000000000000000c300000f54000324054f0000000000000004950000030c0003540186195240000),
  ({0, 1, 2, 5, 6}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x30c324f3c618000000000000000000000618c3090c30c00000000000000000000000000000000000000000000030c324c30618000000000000000000000618f3c90c30c30c32524861865552586de),
  ({0, 1, 2, 5, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x3091860c30c300000000000000000000000000000000000000000000618c3090c30c00000000000000000000000000000000000000000000030c324c30618000000000000000000000618f3c90c30c30c32524861865552586de),
  ({0, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5, 6, 7}, 0xc30c30c30c924f79b1895400000000000c30c318624f00000000000000000000000618630f78c6030c31862520000000000000000000000000000000000c30c318624c),
  ({0, 2, 3, 5, 6}, {0, 1, 2, 3, 4, 5, 7}, 0x63d824f3c61800000000000c30cc61518300c3090c30c00000000000000000000000000000000096124890c300000024c3061800000000000000000000000000000000000000000000c30c318624c),
  ({0, 2, 3, 5, 6}, {0, 1, 2, 3, 5, 6, 7}, 0x61803121861800000000000c30c000018924f0c00c30c00000000000000000000000000000000092552490c30c618030f0c00000000000000000000000000000000000000000000000000c30c624c),
  ({0, 2, 3, 5, 6}, {0, 1, 2, 4, 5, 6, 7}, 0x63d80063c61800000000000030cc6150000033090030c00000000000000000000000000000000096094890c30c63db0033061800000000000000000000000000000000000000000000c300318624c),
  ({0, 2, 3, 5, 6}, {0, 1, 3, 4, 5, 6, 7}, 0x30f0060c00000000000c30033cc1893c00000c300000000000000000000000000000000000000f2460c30c618f3120060c00000000000000000000000000000000000000000000000c300624c),
  ({0, 2, 3, 5, 6}, {0, 2, 3, 4, 5, 6, 7}, 0x61890000000000000000000c30c00c618930f1830000000000000000000000000000000000000000000c30c30c618930f1800000000000000000000000000000000000000000000000c30000000c6),
  ({0, 2, 3, 5, 6}, {1, 2, 3, 4, 5, 6, 7}, 0x63d231e3c00000000000000c30cc48018961b3090c30c00000000000000000000000000000000094800000c30c63d531b3061800000000000000000000000000000000000000000000c30c3180000),
  ({0, 2, 3, 5, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x3091860c30c30000000000000000000000000000000004891860c30d831e3090c30c00000000000000000000003c91860c30c30000000000152466de3061800000000000000000000000000000000000000000000c30c318624c),
  ({0, 2, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x30c324f84c6030c318625200000000000618c79b1895400000000000c30c318624f0000000000000000000000030c324c78c6030c31862520000000000000000000000000000000000c30c318624c),
  ({0, 2, 4, 5, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x3091860c30c300000000000000000000000000000000000000000000618c79b1895400000000000c30c318624f0000000000000000000000030c324c78c6030c31862520000000000000000000000000000000000c30c318624c),
  ({0, 2, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x79b6095551861924890c30c30c324f3c618000000000000000000000618c3090c30c00000000000000000000000000000000000000000000030c324c3061800000000000000000000000000000000000000000000c30c318624c),
  ({1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5, 6}, 0xc30c30c300924f6cc54f18618600001224000000000000000000000000000000000618630f6d82490123030c30c30c30c300001278c48f180000000000000000000000),
  ({1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 5, 7}, 0xc30c30c30c300948c30618618618300000000000000000000000000000000000000000018948f2492430030c30c30c30c30c3000000306180000000000000000000000),
  ({1, 2, 3, 4, 5}, {0, 1, 2, 3, 4, 6, 7}, 0x30c30c324054c48618618618c4800000000000000000000000000000000000001860000122493d20c00c30c30c30c30c324048c000000000000000000000000000),
  ({1, 2, 3, 4, 5}, {0, 1, 2, 3, 5, 6, 7}, 0xc30c00000c924f0c078f18618631525b24000000000000000000000000000000000618030f0c000061b3030c00c30c30c30c92521806cf180000000000000000000000),
  ({1, 2, 3, 4, 5}, {0, 1, 2, 4, 5, 6, 7}, 0x30c30c30000033cc00618618630c5492400000000000000000000000000000000061860033c92490000030c30030c30c30c924648c006180000000000000000000000),
  ({1, 2, 3, 4, 5}, {0, 2, 3, 4, 5, 6, 7}, 0xc30c00c30c924f3cc0000000c631555b24000000000000000000000000000000000618630f3c00c961b3030c30000000c30c925248c6cf180000000000000000000000),
  ({1, 2, 3, 5, 6}, {0, 1, 2, 3, 4, 5, 7}, 0x63d824f3c61800000000000c30cc61518300c3090c30c00000000000000000000000000000000096124890c300000024c3061800000000000c30cc6d51830000000c30c0000000000000000000000),
  ({1, 2, 3, 5, 6}, {0, 1, 2, 3, 5, 6, 7}, 0x61803121861800000000000c30c000018924f0c00c30c00000000000000000000000000000000092552490c30c618030f0c00000000000000c30cc60c1892521800c30c0000000000000000000000),
  ({1, 2, 3, 5, 6}, {0, 1, 2, 4, 5, 6, 7}, 0x63d80063c61800000000000030cc6150000033090030c00000000000000000000000000000000096094890c30c63db0033061800000000000030cc6d51897863c90030c0000000000000000000000),
  ({1, 2, 3, 5, 6}, {0, 1, 3, 4, 5, 6, 7}, 0x30f0060c00000000000c30033cc1893c00000c300000000000000000000000000000000000000f2460c30c618f3120060c00000000000c300348c1894952460c3000000000000000000000000),
  ({1, 2, 3, 5, 6}, {0, 2, 3, 4, 5, 6, 7}, 0x61890000000000000000000c30c00c618930f1830000000000000000000000000000000000000000000c30c30c618930f1800000000000000000000c61893122430c30c0000000000000000000000),
  ({1, 2, 3, 5, 6}, {1, 2, 3, 4, 5, 6, 7}, 0x63d231e3c00000000000000c30cc48018961b3090c30c00000000000000000000000000000000094800000c30c63d531b3061800000000000c30c000018961e3c90c30c0000000000000000000000),
  ({1, 2, 3, 5, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x3091860c30c30000000000000000000000000000000004891860c30d831e3090c30c00000000000000000000003c91860c30c30000000000152466de3061800000000004891860c30d83213c90c30c0000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 6}, 0x30c324f7982460000030c300000000000618c6cc54f1830c30000122400000000000000000000000000000000030c324c6d82460123030c300000000000000f78c48f180000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 7}, 0x30c30c948c2461830000000000000000000063cc2461830c30c30000000000000000000000000000000000000000000c63cc2461830030c3000000000000000000246180000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 1, 2, 3, 4, 6, 7}, 0xc31895522463120c00c300000000000318048c3c61830c31893c00000000000000000000000000000000000000c300000f24630f0c00c30000000000031803cc000000000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 1, 2, 3, 5, 6, 7}, 0x30c024f19e24655b3030c000000000000618c0c06cf1830c32522582400000000000000000000000000000000030c024c0c00005583030c000000000000618f18060f180000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 1, 2, 4, 5, 6, 7}, 0x30c30064892463183030c30000000000000033cc0061830c32495492400000000000000000000000000000000030c30033c92460000030c300000000000618648c006180000000000000000000000),
  ({1, 2, 4, 5, 6}, {0, 2, 3, 4, 5, 6, 7}, 0x30c30000000c655b3030c300000000000618c3090000000c32524982400000000000000000000000000000000030c324c3000c65583030c300000000000618f3c960f180000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 1, 2, 3, 4, 5, 6}, 0x60c30c300000000000000000000000000000000000000000000618c6cc54f1830c30000122400000000000000000000000000000000030c324c6d82460123030c300000000000000f78c48f180000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 1, 2, 3, 4, 5, 7}, 0x1830000000c30000000000000000000000000000000000000000000000063cc2461830c30c30000000000000000000000000000000000000000000c63cc2461830030c3000000000000000000246180000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 1, 2, 3, 4, 6, 7}, 0x3091800c300000000000000000000000000000000000000000000000318048c3c61830c31893c00000000000000000000000000000000000000c300000f24630f0c00c30000000000031803cc000000000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 1, 2, 3, 5, 6, 7}, 0x3091860c00c300000000000000000000000000000000000000000000618c0c06cf1830c32522582400000000000000000000000000000000030c024c0c00005583030c000000000000618f18060f180000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 1, 2, 4, 5, 6, 7}, 0x3091830c30000000000000000000000000000000000000000000000000033cc0061830c32495492400000000000000000000000000000000030c30033c92460000030c300000000000618648c006180000000000000000000000),
  ({1, 2, 4, 5, 7}, {0, 2, 3, 4, 5, 6, 7}, 0x3091860c30c300000000000000000000000000000000000000000000618c3090000000c32524982400000000000000000000000000000000030c324c3000c65583030c300000000000618f3c960f180000000000000000000000),
  ({1, 2, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x79b6095551861924890c30c30c324f3c618000000000000000000000618c3090c30c00000000000000000000000000000000000000000000030c324c30618000000000000000000000618f3c90c30c0000000000000000000000),
  ({2, 3, 4, 5, 6}, {0, 1, 2, 3, 4, 5, 7}, 0x63db3124892430c30000000c30cc6d824300f3cc1861800000000000000000000000000000000096d554c18300000030f3c92430c30030c3000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 6}, {0, 1, 2, 3, 5, 6, 7}, 0x61803121892430c30c30c00c30c000024924f0c018618000000000000000000000000000000000925530c18618618030f0c00000c30c30c0000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 6}, {0, 1, 2, 4, 5, 6, 7}, 0x63db0064892430c30c30c30030cc6d80000033cc0061800000000000000000000000000000000096c954c1861863de0033c92430000030c3000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 6}, {0, 1, 3, 4, 5, 6, 7}, 0x3120090c30c30c30c30c300348f2494800001860000000000000000000000000000000000000123061861861923150090c30c30c0000000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 6}, {0, 2, 3, 4, 5, 6, 7}, 0x618c0000000c30c30c30c30c30c00c92493d22460000000000000000000000000000000000000000000c618618618c3122400c30c30c30c3000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 6}, {1, 2, 3, 4, 5, 6, 7}, 0x63d231e4800000c30c30c30c30cc48024961b3cc1861800000000000000000000000000000000094800001861863d531b3c92400c30c30c3000000000000000000000000000000000000000000000),
  ({2, 3, 4, 5, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x3091860c30c30000000000000000000000000000000004891860c30d831e3cc1861800000000000000000000003c91860c30c30000000000152466de3c92430c30c30c3000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 7}, 0x18300000018f6524890c300f65924f3c618000000000030f65565518300c3090c30c000000000000000000000024300f6551926524890c300000024c306180000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {0, 1, 2, 3, 5, 6, 7}, 0x34d24d18018d0c00000c30cd0c055b18618000000000034d0c00001922580c00c30c000000000000000000000034d24d0c018f19e2490c30cf1805580c0000000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {0, 1, 2, 4, 5, 6, 7}, 0x9217866d50036494890000036590063c61800000000000036496550000033090030c00000000000000000000000000036550066494890c30c66db003306180000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {0, 2, 3, 4, 5, 6, 7}, 0x5964963c61963000c30c30d63090000000000000000005963000c619b4a11830000000000000000000000000005964963060000000c30c30d83c97a1180000000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {0, 1, 3, 4, 6, 7}, 0x79b60054c0000122460c30c000024f0060c00000000000000093cc1863c00000c300000000000000000000000085b60000018600f2460c30c030f0000060c0000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {1, 2, 3, 4, 6, 7}, 0x9e484079200001b3c00c30c030f2583000000000000000000093c01865402490c30c0000000000000000000000aa48407921863c00000c30c0312000006180000000000000000000000000000000000000000000000000000000),
  ({2, 3, 5, 6, 7}, {1, 3, 4, 5, 6}, 0x95461860150c00030c00005520000000000000003d50090c00153c00000c300000000000000000000000000c5400001860000000000153066120060c0000000000000000000000000000000000000000000000000000000),
  ({2, 4, 5, 6, 7}, {0, 1, 2, 3, 4, 5, 6, 7}, 0x85e6cc55824919254c1861830c324f4892430c30c30c300000000000618c3cc1861800000000000000000000000000000000000000000000030c324c3c92430c30c30c3000000000000000000000000000000000000000000000)]

/-- Every certificate passes the local check at every cell. -/
theorem certs_ok : ∀ c ∈ certs, (List.range 120).all (nodeOK c.1 c.2.1 c.2.2) = true := by
  decide +kernel

/-- Every pair of five-element label sets, the first containing `2` and `5`, is dominated by a
certificate. -/
theorem certs_cover : ∀ S1 ∈ (Finset.range 8).powersetCard 5, 2 ∈ S1 → 5 ∈ S1 →
    ∀ S5 ∈ (Finset.range 8).powersetCard 5, ∃ c ∈ certs, S1 ⊆ c.1 ∧ S5 ⊆ c.2.1 := by
  decide +kernel

/-- Teeth: with the all-zero rank, every certificate fails the local check. -/
theorem certs_teeth : ∀ c ∈ certs, (List.range 120).all (nodeOK c.1 c.2.1 0) = false := by
  decide +kernel

/-! ## Soundness along a cell path -/

theorem nodeOK_spec {a b : Finset ℕ} {r i : ℕ} (h : nodeOK a b r i = true)
    (hi : inA a b i = true) :
    (inA a b (2 * i % 120) = true → rk r (2 * i % 120) ≤ rk r i) ∧
    (inA a b ((2 * i + 1) % 120) = true → rk r ((2 * i + 1) % 120) ≤ rk r i) ∧
    (rk r i % 3 = 0 → ¬ (inA a b (2 * i % 120) = true ∧ inA a b ((2 * i + 1) % 120) = true ∧
      rk r (2 * i % 120) = rk r i ∧ rk r ((2 * i + 1) % 120) = rk r i)) ∧
    (rk r i % 3 = 1 → lab1 i ≠ 2) ∧ (rk r i % 3 = 2 → lab1 i ≠ 5) := by
  unfold nodeOK at h
  rw [hi] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases h1 with h1 | h1
    · rw [e] at h1; exact absurd h1 (by decide)
    · exact h1
  · rcases h2 with h2 | h2
    · rw [e] at h2; exact absurd h2 (by decide)
    · exact h2
  · rintro ⟨e0, e1, e2, e3⟩
    rw [if_pos e, e0, e1] at h3
    simp [e2, e3] at h3
  · rw [if_neg (by omega), if_pos e] at h3
    simpa using h3
  · rw [if_neg (by omega), if_neg (by omega)] at h3
    simpa using h3

/-- A sequence of naturals that never increases after `N` is eventually constant. -/
theorem eventually_const {R : ℕ → ℕ} {N : ℕ} (h : ∀ n ≥ N, R (n + 1) ≤ R n) :
    ∃ n₀ ≥ N, ∀ n ≥ n₀, R n = R n₀ := by
  classical
  have hex : ∃ v, ∃ n ≥ N, R n = v := ⟨R N, N, le_rfl, rfl⟩
  obtain ⟨n₀, hn₀, hv⟩ := Nat.find_spec hex
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  have hle : R n ≤ R n₀ := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact le_trans (h k (by omega)) ih
  have hge : Nat.find hex ≤ R n := Nat.find_min' hex ⟨n, by omega, rfl⟩
  omega

/-- **Path soundness.**  A cell path that eventually stays in the allowed set of a checked
certificate, and along which both top triples `010` and `101` recur, is eventually periodic. -/
theorem path_sound {c : ℕ → ℕ} {a b : Finset ℕ} {r N : ℕ}
    (hok : (List.range 120).all (nodeOK a b r) = true)
    (hlt : ∀ n, c n < 120)
    (hstep : ∀ n, c (n + 1) = 2 * c n % 120 ∨ c (n + 1) = (2 * c n + 1) % 120)
    (hA : ∀ n ≥ N, inA a b (c n) = true)
    (h2 : ∀ M, ∃ n ≥ M, lab1 (c n) = 2) (h5 : ∀ M, ∃ n ≥ M, lab1 (c n) = 5) :
    ∃ a p, 0 < p ∧ ∀ n ≥ a, c (n + p) = c n := by
  have hnode : ∀ n, nodeOK a b r (c n) = true := fun n => by
    rw [List.all_eq_true] at hok
    exact hok _ (List.mem_range.mpr (hlt n))
  have hspec := fun n (hn : n ≥ N) => nodeOK_spec (hnode n) (hA n hn)
  have hmono : ∀ n ≥ N, rk r (c (n + 1)) ≤ rk r (c n) := by
    intro n hn
    have s := hspec n hn
    have A1 := hA (n + 1) (by omega)
    rcases hstep n with e | e <;> rw [e] at A1 ⊢
    · exact s.1 A1
    · exact s.2.1 A1
  obtain ⟨n₀, hn₀, hconst⟩ := eventually_const (R := fun n => rk r (c n)) hmono
  rcases (by omega : rk r (c n₀) % 3 = 0 ∨ rk r (c n₀) % 3 = 1 ∨ rk r (c n₀) % 3 = 2)
    with h0 | h1 | h2'
  · refine PowThreeCert.eventually_periodic_of_det (q := 120) (N := n₀) (fun n _ => hlt n) ?_
    intro n hn n' hn' he
    by_contra hne
    have s := hspec n (by omega)
    have R0 := hconst n hn
    have A1 := hA (n + 1) (by omega)
    have A2 := hA (n' + 1) (by omega)
    have R1 := hconst (n + 1) (by omega)
    have R2 := hconst (n' + 1) (by omega)
    rw [← R0] at R1 R2
    rw [R0] at s
    have s3 := s.2.2.1 h0
    rw [← R0] at s3
    rcases hstep n with e1 | e1 <;> rcases hstep n' with e2 | e2 <;> rw [← he] at e2
    · exact hne (e1.trans e2.symm)
    · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A1, A2, R1, R2⟩
    · rw [e1] at A1 R1; rw [e2] at A2 R2; exact s3 ⟨A2, A1, R2, R1⟩
    · exact hne (e1.trans e2.symm)
  · exfalso
    obtain ⟨n, hn, hl⟩ := h2 n₀
    exact (hspec n (by omega)).2.2.2.1 (by rw [hconst n hn]; exact h1) hl
  · exfalso
    obtain ⟨n, hn, hl⟩ := h5 n₀
    exact (hspec n (by omega)).2.2.2.2 (by rw [hconst n hn]; exact h2') hl

/-! ## From real orbits to the cell path -/

/-- **Exact triples from level-`120` cells.**  If `8 m k = 120`, the triple of `m y` at `n` is
`c n / k mod 8`. -/
theorem tv_cell (y : ℝ) {m k : ℕ} (hmk : 8 * m * k = 120) (n : ℕ) :
    4 * dg ((m : ℝ) * y) n + 2 * dg ((m : ℝ) * y) (n + 1) + dg ((m : ℝ) * y) (n + 2) =
      cellQ 120 y n / k % 8 := by
  have hk : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h <;> [simp [h] at hmk; exact h]
  have h3 := EightFloor.three_bits ((m : ℝ) * y) n
  rw [WindowedBlock.orb_mul, EightFloor.floor_8_fract] at h3
  have hb := cellQ_bounds 120 y n
  set c := cellQ 120 y n
  set t := orb y n
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hmkr : (8 : ℝ) * m * k = 120 := by exact_mod_cast hmk
  have e8 : (8 : ℝ) * ((m : ℝ) * t) = 120 * t / k := by
    rw [eq_div_iff hkr.ne', ← hmkr]; ring
  have hq' := Nat.div_mul_le_self c k
  have hq2' : c + 1 ≤ (c / k + 1) * k := by
    have := Nat.lt_mul_div_succ c hk; rw [mul_comm]; omega
  generalize c / k = q at hq' hq2' ⊢
  have hq : (q : ℝ) * k ≤ c := by exact_mod_cast hq'
  have hq2 : (c : ℝ) + 1 ≤ ((q : ℝ) + 1) * k := by exact_mod_cast hq2'
  push_cast at hb
  have hfl : ⌊8 * ((m : ℝ) * t)⌋ = ((q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, e8, le_div_iff₀ hkr, div_lt_iff₀ hkr, Int.cast_natCast]
    constructor <;> nlinarith
  rw [hfl] at h3
  have : ((q % 8 : ℕ) : ℤ) = ((q : ℕ) : ℤ) % 8 := by push_cast; rfl
  omega

theorem tv_cell_one (y : ℝ) (n : ℕ) :
    4 * dg y n + 2 * dg y (n + 1) + dg y (n + 2) = lab1 (cellQ 120 y n) := by
  have := tv_cell y (m := 1) (k := 15) (by norm_num) n
  simpa [lab1] using this

theorem tv_cell_five (y : ℝ) (n : ℕ) :
    4 * dg ((5 : ℕ) * y) n + 2 * dg ((5 : ℕ) * y) (n + 1) + dg ((5 : ℕ) * y) (n + 2) =
      lab5 (cellQ 120 y n) :=
  tv_cell y (m := 5) (k := 3) (by norm_num) n

/-- A recurring triple of `y` recurs as a top label along the cell path. -/
theorem lab1_recurs {y : ℝ} {d e f : ℕ} (h : Recurs y [d, e, f]) :
    ∀ M, ∃ n ≥ M, lab1 (cellQ 120 y n) = 4 * d + 2 * e + f := by
  intro M
  obtain ⟨n, hn, ho⟩ := h M
  rw [occursAt_triple_iff] at ho
  refine ⟨n, hn, ?_⟩
  rw [← tv_cell_one, ho.1, ho.2.1, ho.2.2]

/-- **Late triples are recurrent.**  Past some point every triple shown by `z` recurs in `z`. -/
theorem late_in (z : ℝ) : ∃ N, ∀ n ≥ N,
    4 * dg z n + 2 * dg z (n + 1) + dg z (n + 2) ∈ (recTriples z).image val := by
  classical
  have h : ∀ w ∈ triples, ∃ N, ∀ n ≥ N, OccursAt 2 z w n → w ∈ recTriples z := by
    intro w hw
    by_cases hr : Recurs z w
    · exact ⟨0, fun _ _ _ => mem_recTriples.mpr ⟨hw, hr⟩⟩
    · unfold Recurs at hr
      push Not at hr
      obtain ⟨N, hN⟩ := hr
      exact ⟨N, fun n hn ho => absurd ho (hN n hn)⟩
  choose! Nf hNf using h
  refine ⟨triples.sup Nf, fun n hn => ?_⟩
  have key : ∀ a ≤ 1, ∀ b ≤ 1, ∀ c ≤ 1, [a, b, c] ∈ triples := by decide
  have hw := key _ (dg_le z n) _ (dg_le z (n + 1)) _ (dg_le z (n + 2))
  have ho : OccursAt 2 z [dg z n, dg z (n + 1), dg z (n + 2)] n :=
    (occursAt_triple_iff z _ _ _ n).mpr ⟨rfl, rfl, rfl⟩
  have hmem := hNf _ hw n (le_trans (Finset.le_sup hw) hn) ho
  rw [tv_of_occurs hw ho]
  exact Finset.mem_image_of_mem _ hmem

/-- Recurrent triple values lie in `[0, 8)`. -/
theorem image_val_sub (z : ℝ) : (recTriples z).image val ⊆ Finset.range 8 := by
  have hv : ∀ w ∈ triples, val w < 8 := by decide
  intro v hv'
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
  exact Finset.mem_range.mpr (hv w (mem_recTriples.mp hw).1)

/-- Pad a set of at most five labels to a five-element set. -/
theorem pad {V : Finset ℕ} (hV : V ⊆ Finset.range 8) (hc : V.card ≤ 5) :
    ∃ S ∈ (Finset.range 8).powersetCard 5, V ⊆ S := by
  obtain ⟨S, hVS, hS8, hSc⟩ := Finset.exists_subsuperset_card_eq hV hc (by simp)
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨hS8, hSc⟩, hVS⟩

/-! ## The main theorems -/

/-- **Six recurrent triples, menu `{y, 5y}`.**  If `y` is irrational and both `010` and `101` recur
in `y`, then one of `y, 5y` has at least six of the eight binary triples recurring. -/
theorem six_of_alternating_one_five (y : ℝ) (hy : Irrational y) (h2 : Recurs y [0, 1, 0])
    (h5 : Recurs y [1, 0, 1]) :
    ∃ m ∈ ({1, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * y)).card := by
  by_contra hno
  push Not at hno
  have c1 := hno 1 (by simp)
  have c5 := hno 5 (by simp)
  rw [Nat.cast_one, one_mul] at c1
  obtain ⟨S1, hS1, hV1⟩ := pad (image_val_sub y) (le_trans Finset.card_image_le (by omega))
  obtain ⟨S5, hS5, hV5⟩ := pad (image_val_sub ((5 : ℕ) * y))
    (le_trans Finset.card_image_le (by omega))
  have m2 : 2 ∈ S1 := hV1 (Finset.mem_image.mpr
    ⟨[0, 1, 0], mem_recTriples.mpr ⟨by simp [triples], h2⟩, rfl⟩)
  have m5 : 5 ∈ S1 := hV1 (Finset.mem_image.mpr
    ⟨[1, 0, 1], mem_recTriples.mpr ⟨by simp [triples], h5⟩, rfl⟩)
  obtain ⟨⟨a, b, r⟩, hc, ha, hb⟩ := certs_cover S1 hS1 m2 m5 S5 hS5
  obtain ⟨N1, hN1⟩ := late_in y
  obtain ⟨N5, hN5⟩ := late_in ((5 : ℕ) * y)
  obtain ⟨p0, p, hp, hper⟩ := path_sound (c := cellQ 120 y) (N := N1 + N5) (certs_ok _ hc)
    (cellQ_lt (by norm_num) y) (cellQ_step (by norm_num) y)
    (fun n hn => by
      have i1 := hN1 n (by omega)
      have i5 := hN5 n (by omega)
      rw [tv_cell_one] at i1
      rw [tv_cell_five] at i5
      simp only [inA, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ha (hV1 i1), hb (hV5 i5)⟩)
    (by simpa using lab1_recurs h2) (by simpa using lab1_recurs h5)
  exact not_irrational_of_cell_periodic (by norm_num) hp hper hy

/-- **Six recurrent triples, menu `{y, 3y, 5y}`.** -/
theorem six_of_alternating (y : ℝ) (hy : Irrational y) (h2 : Recurs y [0, 1, 0])
    (h5 : Recurs y [1, 0, 1]) :
    ∃ m ∈ ({1, 3, 5} : Finset ℕ), 6 ≤ (recTriples ((m : ℝ) * y)).card := by
  obtain ⟨m, hm, h⟩ := six_of_alternating_one_five y hy h2 h5
  refine ⟨m, ?_, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  omega

/-! ## The `√2` instance -/

/-- **One fixed multiple of `√2` carries both alternating triples arbitrarily late.** -/
theorem sqrtTwo_alternating_recurs : ∃ m₀ ∈ ({1, 3, 5, 7} : Finset ℕ),
    Recurs ((m₀ : ℝ) * Real.sqrt 2) [0, 1, 0] ∧ Recurs ((m₀ : ℝ) * Real.sqrt 2) [1, 0, 1] := by
  by_contra hno
  have stop : ∀ m ∈ ({1, 3, 5, 7} : Finset ℕ), ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ¬ (OccursAt 2 ((m : ℝ) * Real.sqrt 2) [0, 1, 0] i ∧
        OccursAt 2 ((m : ℝ) * Real.sqrt 2) [1, 0, 1] j) := by
    intro m hm
    have h : ¬ (Recurs ((m : ℝ) * Real.sqrt 2) [0, 1, 0] ∧
        Recurs ((m : ℝ) * Real.sqrt 2) [1, 0, 1]) := fun H => hno ⟨m, hm, H⟩
    rw [not_and_or] at h
    rcases h with h | h <;> unfold Recurs at h <;> push Not at h <;> obtain ⟨N, hN⟩ := h
    · exact ⟨N, fun i hi _ _ ho => hN i hi ho.1⟩
    · exact ⟨N, fun _ _ j hj ho => hN j hj ho.2⟩
  obtain ⟨N1, g1⟩ := stop 1 (by simp)
  obtain ⟨N3, g3⟩ := stop 3 (by simp)
  obtain ⟨N5, g5⟩ := stop 5 (by simp)
  obtain ⟨N7, g7⟩ := stop 7 (by simp)
  obtain ⟨m, hm, ⟨i, hi, -, hoi⟩, ⟨j, hj, -, hoj⟩⟩ :=
    sqrtTwo_covers_alternating_coupled_unconditional (N1 + N3 + N5 + N7)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact g1 i (by omega) j (by omega) ⟨hoi, hoj⟩
  · exact g3 i (by omega) j (by omega) ⟨hoi, hoj⟩
  · exact g5 i (by omega) j (by omega) ⟨hoi, hoj⟩
  · exact g7 i (by omega) j (by omega) ⟨hoi, hoj⟩

/-- **Six recurrent triples in a multiple of `√2`, seven-element menu.** -/
theorem sqrtTwo_six_seven : ∃ m ∈ ({1, 3, 5, 7, 15, 25, 35} : Finset ℕ),
    6 ≤ (recTriples ((m : ℝ) * Real.sqrt 2)).card := by
  obtain ⟨m₀, hm₀, hA, hB⟩ := sqrtTwo_alternating_recurs
  have h0 : m₀ ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₀; omega
  obtain ⟨m, hm, h⟩ := six_of_alternating_one_five _ (irrational_sqrt_two.natCast_mul h0) hA hB
  refine ⟨m * m₀, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm hm₀ ⊢
    rcases hm with rfl | rfl <;> rcases hm₀ with rfl | rfl | rfl | rfl <;> simp
  · rw [show ((m * m₀ : ℕ) : ℝ) * Real.sqrt 2 = (m : ℝ) * ((m₀ : ℝ) * Real.sqrt 2) by
      push_cast; ring]
    exact h

/-- **Six recurrent triples in a multiple of `√2`, nine-element menu** `{1,3,5}·{1,3,5,7}`. -/
theorem sqrtTwo_six_nine : ∃ m ∈ ({1, 3, 5, 7, 9, 15, 21, 25, 35} : Finset ℕ),
    6 ≤ (recTriples ((m : ℝ) * Real.sqrt 2)).card := by
  obtain ⟨m, hm, h⟩ := sqrtTwo_six_seven
  refine ⟨m, ?_, h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  omega

end NormalNumbers.SqrtTwoRoutes.TripleCountSix
