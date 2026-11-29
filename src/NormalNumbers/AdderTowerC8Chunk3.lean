/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC8KData

/-! Chunk 3 of the C8 kernel sweep: states `[27648, 36864)`. -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c8_chunk3_b0 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 0) 768 = true := by
  decide +kernel

theorem c8_chunk3_b1 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 1) 768 = true := by
  decide +kernel

theorem c8_chunk3_b2 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 2) 768 = true := by
  decide +kernel

theorem c8_chunk3_b3 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 3) 768 = true := by
  decide +kernel

theorem c8_chunk3_b4 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 4) 768 = true := by
  decide +kernel

theorem c8_chunk3_b5 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 5) 768 = true := by
  decide +kernel

theorem c8_chunk3_b6 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 6) 768 = true := by
  decide +kernel

theorem c8_chunk3_b7 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 7) 768 = true := by
  decide +kernel

theorem c8_chunk3_b8 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 8) 768 = true := by
  decide +kernel

theorem c8_chunk3_b9 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 9) 768 = true := by
  decide +kernel

theorem c8_chunk3_b10 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 10) 768 = true := by
  decide +kernel

theorem c8_chunk3_b11 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (27648 + 768 * 11) 768 = true := by
  decide +kernel

theorem c8_chunk3 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      27648 9216 = true := by
  refine checkEdgesOnP_of_blocks 27648 768 12 fun j hj => ?_
  interval_cases j
  · exact c8_chunk3_b0
  · exact c8_chunk3_b1
  · exact c8_chunk3_b2
  · exact c8_chunk3_b3
  · exact c8_chunk3_b4
  · exact c8_chunk3_b5
  · exact c8_chunk3_b6
  · exact c8_chunk3_b7
  · exact c8_chunk3_b8
  · exact c8_chunk3_b9
  · exact c8_chunk3_b10
  · exact c8_chunk3_b11

end NormalNumbers.Adder
