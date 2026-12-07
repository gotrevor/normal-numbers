/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.Main
import NormalNumbers.SqrtTwoRoutes.RationalFamily

/-!
# The dyadic puncture theorem at the library's frozen statement

`SqrtTwoRoutes.RationalFamily.DyadicPunctureClassification` froze item 7b (Maze O2) in the
library, and `DyadicPuncture.DyadicPunctureClassification` is the target the dyadic-puncture proof
was written against, in its own Lake root before the fold.  The two definitions (and their
`planeEval`) are the same text, so they are definitionally equal, and the proof discharges the
library's statement from Siegel's theorem as a hypothesis (`DyadicPuncture.SiegelFinite`, the Tau
Ceti roadmap's `siegel_finite` signature, used only through its type).
-/

namespace NormalNumbers.SqrtTwoRoutes.RationalFamily

/-- The folded proof's target is the library's frozen item 7b. -/
theorem dyadicPunctureClassification_iff :
    DyadicPuncture.DyadicPunctureClassification ↔ DyadicPunctureClassification :=
  Iff.rfl

/-- **Item 7b (Maze O2), conditional on Siegel.**  Number-field points on infinitely many dyadic
fibres of an irreducible plane curve force a birational monomial parametrization `t = c U^k`. -/
theorem dyadicPunctureClassification_of_siegelFinite (hS : DyadicPuncture.SiegelFinite) :
    DyadicPunctureClassification :=
  dyadicPunctureClassification_iff.mp (DyadicPuncture.dyadicPuncture hS)

end NormalNumbers.SqrtTwoRoutes.RationalFamily

#print axioms DyadicPuncture.dyadicPuncture
#print axioms NormalNumbers.SqrtTwoRoutes.RationalFamily.dyadicPunctureClassification_of_siegelFinite
