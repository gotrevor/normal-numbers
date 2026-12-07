/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopPotential
import NormalNumbers.BorelClass.TopReduce
import NormalNumbers.BorelClass.TopCert
import NormalNumbers.BorelClass.TopObstruct

/-!
# The top-half joint rate `8/5`: assembly

Lane E, laps 7 and 8; see `TopQueue.lean`.

The headline `topJ_below_golden` (`#TopJ n = O((8/5)^n)`) from the queue certificates
(`qTileAt`, `rTileAt`, checked by `native_decide` in `TopCert`) and the potential argument
(`topJ_card_le_of_tiles`).  `#print axioms topJ_below_golden` (lane E lap 9, 2026-12-05): the trust
base and the nine `TopCert` certificates `certQ_4 … certQ_7`, `certR_3 … certR_7`.
-/

namespace NormalNumbers.BorelClass.TopQueue

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.SquareTile (top)
open NormalNumbers.BorelClass.TopSquare (TopJ pencilSet pencilSet_subset)

/-! ## Certificates and the count -/

/-- Queue certificates for pieces of `4, 5, 6, 7` bits.

For `b = 4, 5, 6`: integer tables found by `probe8_queue.py table Q b 3 8 5` and
re-checked in exact arithmetic over every cell by `probe8_queue.py verify` (0 violated
inequalities; control: the `b = 4` table at rate `(3/2)^4` has 189 violations).  Weight ratios on
`[0, 2^(b+1))`: `1.89, 2.07, 2.38`, below `(5/4)^b`.  Proved by the `native_decide` certificates
`TopCert.qTileAt_cert` (lane E lap 9). -/
theorem qTileAt (b : ℕ) (h4 : 4 ≤ b) (h7 : b ≤ 7) : QTileAt b :=
  qTileAt_cert b h4 h7

/-- Single-piece row certificates for rows of `3 … 7` bits.

Floating-point rates of the exact single-row model per row are `3.47, 4.75, 6.67` at `3, 4, 5`
bits against `(8/5)^b = 4.10, 6.55, 10.5`.  Integer tables from `probe8_queue.py table R b 3 8 5`;
proved by the `native_decide` certificates `TopCert.rTileAt_cert` (lane E lap 9). -/
theorem rTileAt (b : ℕ) (h3 : 3 ≤ b) (h7 : b ≤ 7) : RTileAt b :=
  rTileAt_cert b h3 h7

/-- **The potential argument.**  Queue certificates for `4 … 7` bits and single-piece row
certificates for `3 … 7` bits give the top-half joint rate `8/5`.

Proof: `TopPotential.stratum_card_le` (the tree induction on the fibers of the nodes `(μ / 2^E, κ)`
with the queue potential, `#St N s e ≤ C (5/4)^s (8/5)^N` for every stratum `s ≥ 3`) and
`TopReduce.topJ_card_le_of_strata` (leading zeros reduce to the core with fuzz `≤ 4`, the core is
the union of the strata, and `∑_s (25/32)^s` converges). -/
theorem topJ_card_le_of_tiles (hQ : ∀ b, 4 ≤ b → b ≤ 7 → QTileAt b)
    (hR : ∀ b, 3 ≤ b → b ≤ 7 → RTileAt b) :
    ∃ C : ℕ, ∀ n, 5 ^ n * (TopJ n).card ≤ C * 8 ^ n :=
  topJ_card_le_of_strata (stratum_card_le hQ hR)

/-- **The top-half joint rate is below the golden ratio**: `#TopJ n = O((8/5)^n)`, against
`#F n = fib (n + 2)` free numbers (`TopFloor.card_F_eq`, `TopFloor.not_free_rate_eight_fifths`) and
the floor `fib (n/2 + 2) ≤ #TopJ n` (`TopFloor.topJ_card_ge`).  Kernel-checked modulo nine compiled
finite computations (`TopCert`). -/
@[blueprint (title := "Top-half joint rate 8/5, below golden: #{X < 2^n : X and top half of X^2 both 11-free} = O((8/5)^n)")]
theorem topJ_below_golden : ∃ C : ℕ, ∀ n, 5 ^ n * (TopJ n).card ≤ C * 8 ^ n :=
  topJ_card_le_of_tiles qTileAt rTileAt

/-- Hence the whole pencil `x² - 2^L x + c` (every `c`) has `O((8/5)^L)` exceptions, against the
`fib (L + 2)` free `c`. -/
theorem pencilSet_ncard_below_golden :
    ∃ C : ℕ, ∀ L, 5 ^ L * (pencilSet L).ncard ≤ C * 8 ^ L := by
  obtain ⟨C, hC⟩ := topJ_below_golden
  refine ⟨C, fun L => le_trans (Nat.mul_le_mul_left _ ?_) (hC L)⟩
  calc (pencilSet L).ncard ≤ (↑(TopJ L) : Set ℕ).ncard :=
        Set.ncard_le_ncard (pencilSet_subset L) (Finset.finite_toSet _)
    _ = (TopJ L).card := Set.ncard_coe_finset _

/-! ## The rate `3/2` in the product form -/

/-- **Open node (reopen condition for `3/2` by product queue tiles).**  A queue certificate at rate
`(3/2)^b`.  Floating point (`probe8_queue.py rate Q b 3`): the rate per piece is
`6.23, 8.49, 11.94, 17.01` at `b = 4, 5, 6, 7` against `(3/2)^b = 5.06, 7.59, 11.39, 17.09`: it
fails at `4, 5, 6` and passes by `0.4%` at `7`.  A proof of `TopSquare.TopJointRate` along these
lines needs it for a set of sizes generating every `s ≥ 8` (the sizes `7, 8, 9` leave
`s = 10 … 13, 19, 20`), and another argument for `s ≤ 7`, where the exact single-row model is
`1.514` per bit at `s = 3`. -/
def QTile32 (b : ℕ) : Prop :=
  ∃ φ : ℕ → ℕ → ℕ, (∀ κ ζ, 1 ≤ φ κ ζ) ∧ QTile b 3 φ (3 ^ b) (2 ^ b)

/-- **Obstruction**: with the boundary weight `xiQ`, pieces of `4` bits have no queue certificate at
rate `3/2`.

Proved in `TopObstruct.lean` (`no_qTile_four`) by a sub-eigenvector: an integer vector `v ≥ 0` on
46 states with `T v > (3/2)^4 v` on its support for the tile's monotone operator `T` (growth at
least `6.0667` per piece against `(3/2)^4 = 5.0625`; the certificate `subCert` is evaluated by the
kernel).  At the state maximising `v / φ` the certificate inequality of any positive `φ` and the
strict inequality of `v` collide.  Lane E lap 7 stated this with `sorry`; lap 11 proved
it. -/
theorem not_qTile32_four : ¬ QTile32 4 :=
  no_qTile_four

end NormalNumbers.BorelClass.TopQueue
