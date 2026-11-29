/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC9KData

/-! Chunk 2 of the C9 kernel sweep: states `[12288, 18432)`. -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c9_chunk2_b0 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 0) 768 = true := by
  decide +kernel

theorem c9_chunk2_b1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 1) 768 = true := by
  decide +kernel

theorem c9_chunk2_b2 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 2) 768 = true := by
  decide +kernel

theorem c9_chunk2_b3 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 3) 768 = true := by
  decide +kernel

theorem c9_chunk2_b4 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 4) 768 = true := by
  decide +kernel

theorem c9_chunk2_b5 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 5) 768 = true := by
  decide +kernel

theorem c9_chunk2_b6 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 6) 768 = true := by
  decide +kernel

theorem c9_chunk2_b7 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 7) 768 = true := by
  decide +kernel

theorem c9_chunk2_b8 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 8) 768 = true := by
  decide +kernel

theorem c9_chunk2_b9 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 9) 768 = true := by
  decide +kernel

theorem c9_chunk2_b10 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 10) 768 = true := by
  decide +kernel

theorem c9_chunk2_b11 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 11) 768 = true := by
  decide +kernel

theorem c9_chunk2_b12 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 12) 768 = true := by
  decide +kernel

theorem c9_chunk2_b13 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 13) 768 = true := by
  decide +kernel

theorem c9_chunk2_b14 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 14) 768 = true := by
  decide +kernel

theorem c9_chunk2_b15 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 15) 768 = true := by
  decide +kernel

theorem c9_chunk2_b16 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 16) 768 = true := by
  decide +kernel

theorem c9_chunk2_b17 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 17) 768 = true := by
  decide +kernel

theorem c9_chunk2_b18 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 18) 768 = true := by
  decide +kernel

theorem c9_chunk2_b19 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 19) 768 = true := by
  decide +kernel

theorem c9_chunk2_b20 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 20) 768 = true := by
  decide +kernel

theorem c9_chunk2_b21 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 21) 768 = true := by
  decide +kernel

theorem c9_chunk2_b22 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 22) 768 = true := by
  decide +kernel

theorem c9_chunk2_b23 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (12288 + 768 * 23) 768 = true := by
  decide +kernel

theorem c9_chunk2 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      12288 18432 = true := by
  refine checkEdgesOnP_of_blocks 12288 768 24 fun j hj => ?_
  interval_cases j
  · exact c9_chunk2_b0
  · exact c9_chunk2_b1
  · exact c9_chunk2_b2
  · exact c9_chunk2_b3
  · exact c9_chunk2_b4
  · exact c9_chunk2_b5
  · exact c9_chunk2_b6
  · exact c9_chunk2_b7
  · exact c9_chunk2_b8
  · exact c9_chunk2_b9
  · exact c9_chunk2_b10
  · exact c9_chunk2_b11
  · exact c9_chunk2_b12
  · exact c9_chunk2_b13
  · exact c9_chunk2_b14
  · exact c9_chunk2_b15
  · exact c9_chunk2_b16
  · exact c9_chunk2_b17
  · exact c9_chunk2_b18
  · exact c9_chunk2_b19
  · exact c9_chunk2_b20
  · exact c9_chunk2_b21
  · exact c9_chunk2_b22
  · exact c9_chunk2_b23

end NormalNumbers.Adder
