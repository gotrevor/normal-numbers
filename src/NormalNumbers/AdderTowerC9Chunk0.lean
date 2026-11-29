/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC9KData

/-! Chunk 0 of the C9 kernel sweep: states `[0, 6144)`. -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c9_chunk0_b0 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 0) 768 = true := by
  decide +kernel

theorem c9_chunk0_b1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 1) 768 = true := by
  decide +kernel

theorem c9_chunk0_b2 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 2) 768 = true := by
  decide +kernel

theorem c9_chunk0_b3 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 3) 768 = true := by
  decide +kernel

theorem c9_chunk0_b4 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 4) 768 = true := by
  decide +kernel

theorem c9_chunk0_b5 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 5) 768 = true := by
  decide +kernel

theorem c9_chunk0_b6 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 6) 768 = true := by
  decide +kernel

theorem c9_chunk0_b7 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (0 + 768 * 7) 768 = true := by
  decide +kernel

theorem c9_chunk0 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      0 6144 = true := by
  refine checkEdgesOnP_of_blocks 0 768 8 fun j hj => ?_
  interval_cases j
  · exact c9_chunk0_b0
  · exact c9_chunk0_b1
  · exact c9_chunk0_b2
  · exact c9_chunk0_b3
  · exact c9_chunk0_b4
  · exact c9_chunk0_b5
  · exact c9_chunk0_b6
  · exact c9_chunk0_b7

end NormalNumbers.Adder
