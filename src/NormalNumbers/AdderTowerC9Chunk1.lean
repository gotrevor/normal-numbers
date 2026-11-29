/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC9KData

/-! Chunk 1 of the C9 kernel sweep: states `[6144, 12288)`. -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c9_chunk1_b0 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 0) 768 = true := by
  decide +kernel

theorem c9_chunk1_b1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 1) 768 = true := by
  decide +kernel

theorem c9_chunk1_b2 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 2) 768 = true := by
  decide +kernel

theorem c9_chunk1_b3 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 3) 768 = true := by
  decide +kernel

theorem c9_chunk1_b4 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 4) 768 = true := by
  decide +kernel

theorem c9_chunk1_b5 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 5) 768 = true := by
  decide +kernel

theorem c9_chunk1_b6 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 6) 768 = true := by
  decide +kernel

theorem c9_chunk1_b7 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 7) 768 = true := by
  decide +kernel

theorem c9_chunk1_b8 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 8) 768 = true := by
  decide +kernel

theorem c9_chunk1_b9 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 9) 768 = true := by
  decide +kernel

theorem c9_chunk1_b10 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 10) 768 = true := by
  decide +kernel

theorem c9_chunk1_b11 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 11) 768 = true := by
  decide +kernel

theorem c9_chunk1_b12 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 12) 768 = true := by
  decide +kernel

theorem c9_chunk1_b13 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 13) 768 = true := by
  decide +kernel

theorem c9_chunk1_b14 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 14) 768 = true := by
  decide +kernel

theorem c9_chunk1_b15 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (6144 + 768 * 15) 768 = true := by
  decide +kernel

theorem c9_chunk1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      6144 12288 = true := by
  refine checkEdgesOnP_of_blocks 6144 768 16 fun j hj => ?_
  interval_cases j
  · exact c9_chunk1_b0
  · exact c9_chunk1_b1
  · exact c9_chunk1_b2
  · exact c9_chunk1_b3
  · exact c9_chunk1_b4
  · exact c9_chunk1_b5
  · exact c9_chunk1_b6
  · exact c9_chunk1_b7
  · exact c9_chunk1_b8
  · exact c9_chunk1_b9
  · exact c9_chunk1_b10
  · exact c9_chunk1_b11
  · exact c9_chunk1_b12
  · exact c9_chunk1_b13
  · exact c9_chunk1_b14
  · exact c9_chunk1_b15

end NormalNumbers.Adder
