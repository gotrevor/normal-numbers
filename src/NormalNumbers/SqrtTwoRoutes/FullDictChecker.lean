/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrioMaskChecker

/-!
# The Boolean checker for `FullDictWords` (definitions only)

Read `FullDictWords.lean` for the use.  `avoidW w k a u`: no internal `w`-bit word
`(u >>> s) % 2^w`, `s ≤ k - w`, of the `k`-bit word `u` equals `a`.  `admW w k a b c u`: `u` avoids
`a`, and for some carry pair `(i, j)` in `TrioMaskChecker.pairs`, `(3u + i) mod 2^k` avoids `b` and
`(5u + j) mod 2^k` avoids `c`.  `checkW w k B`: for every `a, b, c < 2^w` at most `B` words
`u < 2^k` are admissible (staged: filter by `a`, then by `b`, then count per `c`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FullDictChecker

open NormalNumbers.SqrtTwoRoutes.TrioMaskChecker

/-- No internal `w`-bit word of the `k`-bit word `u` equals `a`. -/
def avoidW (w k a u : Nat) : Bool := (List.range (k + 1 - w)).all fun s => (u >>> s) % 2 ^ w != a

/-- The second stream passes for some carry pair. -/
def stage3W (w k b u : Nat) : Bool := pairs.any fun p => avoidW w k b ((3 * u + p.1) % 2 ^ k)

/-- **Admissible** for the missing words `a, b, c`. -/
def admW (w k a b c u : Nat) : Bool :=
  avoidW w k a u && pairs.any fun p =>
    avoidW w k b ((3 * u + p.1) % 2 ^ k) && avoidW w k c ((5 * u + p.2) % 2 ^ k)

/-- The count bound for one `(a, b)` and a pre-filtered word list `U`. -/
def checkC (w k B a b : Nat) (U : List Nat) : Bool :=
  (List.range (2 ^ w)).all fun c => Nat.ble (U.filter (admW w k a b c)).length B

/-- The count bound for one `a` and the words `U₁` avoiding `a`. -/
def checkB (w k B a : Nat) (U₁ : List Nat) : Bool :=
  (List.range (2 ^ w)).all fun b => checkC w k B a b (U₁.filter (stage3W w k b))

/-- The count bound for one `a`. -/
def checkA (w k B a : Nat) : Bool := checkB w k B a ((List.range (2 ^ k)).filter (avoidW w k a))

/-- **The certificate**: every `(a, b, c)` admits at most `B` words of `k` bits. -/
def checkW (w k B : Nat) : Bool := (List.range (2 ^ w)).all (checkA w k B)

end NormalNumbers.SqrtTwoRoutes.FullDictChecker
