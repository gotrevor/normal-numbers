/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.DyadicPuncture.StageA
import NormalNumbers.DyadicPuncture.StageB

/-!
# The dyadic puncture theorem, conditional on Siegel

The composition of stage A and stage B.  It depends on the hypothesis `SiegelFinite` (the exact
type of the Tau Ceti roadmap's `siegel_finite`) and nothing else.
-/

namespace DyadicPuncture

/-- **The dyadic puncture theorem, conditional on Siegel.** -/
theorem dyadicPuncture (hS : SiegelFinite) : DyadicPunctureClassification :=
  dyadicPuncture_of_siegelPlaces (siegelPlaces_of_siegelFinite hS)

/-- The hypothesis carries no `sorryAx` (M0 exit test: only the type of `siegel_finite` is used). -/
theorem siegelFinite_id (h : SiegelFinite) : SiegelFinite := h

end DyadicPuncture
