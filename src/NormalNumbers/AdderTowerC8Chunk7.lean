/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC8KData

/-! Chunk 7 of the C8 kernel sweep: states `[64512, 73728)`. -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c8_chunk7_b0 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 0) 768 = true := by
  decide +kernel

theorem c8_chunk7_b1 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 1) 768 = true := by
  decide +kernel

theorem c8_chunk7_b2 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 2) 768 = true := by
  decide +kernel

theorem c8_chunk7_b3 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 3) 768 = true := by
  decide +kernel

theorem c8_chunk7_b4 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 4) 768 = true := by
  decide +kernel

theorem c8_chunk7_b5 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 5) 768 = true := by
  decide +kernel

theorem c8_chunk7_b6 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 6) 768 = true := by
  decide +kernel

theorem c8_chunk7_b7 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 7) 768 = true := by
  decide +kernel

theorem c8_chunk7_b8 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 8) 768 = true := by
  decide +kernel

theorem c8_chunk7_b9 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 9) 768 = true := by
  decide +kernel

theorem c8_chunk7_b10 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 10) 768 = true := by
  decide +kernel

theorem c8_chunk7_b11 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      (64512 + 768 * 11) 768 = true := by
  decide +kernel

theorem c8_chunk7 :
    checkEdgesOnP (zfamPred c8Family) c8LiveK c8RhoK c8OmegaK c8ForcedK
      64512 9216 = true := by
  refine checkEdgesOnP_of_blocks 64512 768 12 fun j hj => ?_
  interval_cases j
  · exact c8_chunk7_b0
  · exact c8_chunk7_b1
  · exact c8_chunk7_b2
  · exact c8_chunk7_b3
  · exact c8_chunk7_b4
  · exact c8_chunk7_b5
  · exact c8_chunk7_b6
  · exact c8_chunk7_b7
  · exact c8_chunk7_b8
  · exact c8_chunk7_b9
  · exact c8_chunk7_b10
  · exact c8_chunk7_b11

end NormalNumbers.Adder
