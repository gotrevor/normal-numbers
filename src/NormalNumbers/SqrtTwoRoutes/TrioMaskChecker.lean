/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-!
# The Boolean checker for `TrioMaskWords` (definitions only)

Read `TrioMaskWords.lean` for the use.  A *mask* `M < 256` is a set of triple codes (bit `c` set
means code `c` allowed).  For a `k`-bit word `w`, `tri k w` is the mask of its `k - 2` internal
triple codes `(w >>> r) % 8`, `r < k - 2`.  `adm k M₁ M₃ M₅ u`: for some carry pair `(i, j)` in
`pairs`, every internal triple of `u`, `(3u + i) mod 2^k` and `(5u + j) mod 2^k` is allowed by
`M₁`, `M₃`, `M₅`.  `check k B`: for every triple of five-code masks at most `B` words `u < 2^k` are
admissible.  It filters by `stage` (the `M₁`, `M₃` part) once per `(M₁, M₃)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioMaskChecker

/-- Mask of the triple codes `(w >>> r) % 8`, `r < s`. -/
def triAux (w : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 => triAux w s ||| (1 <<< ((w >>> s) % 8))

/-- Mask of the `k - 2` internal triples of the `k`-bit word `w`. -/
def tri (k w : Nat) : Nat := triAux w (k - 2)

/-- `a ⊆ M` as bit sets. -/
def sub (a M : Nat) : Bool := a &&& M == a

/-- The seven carry pairs `(⌊3t⌋, ⌊5t⌋)`, `0 ≤ t < 1`. -/
def pairs : List (Nat × Nat) := [(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (2, 4)]

/-- Number of set bits among the low eight. -/
def pop8 (m : Nat) : Nat := (List.range 8).countP (fun c => m.testBit c)

/-- The `56` five-code masks. -/
def five : List Nat := (List.range 256).filter (fun m => pop8 m == 5)

/-- The first stream passes. -/
def stage1 (k M₁ u : Nat) : Bool := sub (tri k u) M₁

/-- The second stream passes for some carry pair. -/
def stage3 (k M₃ u : Nat) : Bool := pairs.any (fun p => sub (tri k ((3 * u + p.1) % 2 ^ k)) M₃)

/-- **Admissible**: some carry pair makes all three words legal. -/
def adm (k M₁ M₃ M₅ u : Nat) : Bool :=
  sub (tri k u) M₁ && pairs.any (fun p =>
    sub (tri k ((3 * u + p.1) % 2 ^ k)) M₃ && sub (tri k ((5 * u + p.2) % 2 ^ k)) M₅)

/-- The count bound for one `(M₁, M₃)` and a pre-filtered word list `U`. -/
def checkU (k B M₁ M₃ : Nat) (U : List Nat) : Bool :=
  five.all fun M₅ => Nat.ble (U.filter (adm k M₁ M₃ M₅)).length B

/-- The count bound for one `M₁` and the words `U₁` passing the first stream. -/
def checkU1 (k B M₁ : Nat) (U₁ : List Nat) : Bool :=
  five.all fun M₃ => checkU k B M₁ M₃ (U₁.filter (stage3 k M₃))

/-- The count bound for one `M₁`. -/
def checkAt (k B M₁ : Nat) : Bool := checkU1 k B M₁ ((List.range (2 ^ k)).filter (stage1 k M₁))

/-- **The certificate**: every five-code mask triple admits at most `B` words of `k` bits. -/
def check (k B : Nat) : Bool := five.all (checkAt k B)

end NormalNumbers.SqrtTwoRoutes.TrioMaskChecker
