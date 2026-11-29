/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineBlocks
import NormalNumbers.AdderTowerC9KData

/-! Chunk 4b1 of the C9 kernel sweep: states `[27648, 29184)`.

First half of the split chunk 4b `[27648, 30720)`: that range's
`decide +kernel` OOM'd at its tail (exit 137) even at 3072 states, so it was
halved again to 1536-state sub-chunks (see `AdderTowerC9Chunk4b2`). -/

namespace NormalNumbers.Adder

-- v4.36 port: one `decide +kernel` per 768-state block (`checkEdgesOnP_of_blocks`); a single
-- kernel evaluation over the whole chunk exceeds the build box's memory.
theorem c9_chunk4b1_b0 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 0) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 1) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b2 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 2) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b3 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 3) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b4 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 4) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b5 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 5) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b6 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 6) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b7 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 7) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b8 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 8) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b9 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 9) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b10 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 10) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b11 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 11) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b12 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 12) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b13 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 13) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b14 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 14) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b15 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 15) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b16 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 16) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b17 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 17) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b18 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 18) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b19 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 19) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b20 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 20) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b21 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 21) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b22 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 22) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b23 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 23) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b24 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 24) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b25 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 25) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b26 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 26) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b27 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 27) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b28 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 28) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b29 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 29) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b30 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 30) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b31 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 31) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b32 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 32) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b33 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 33) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b34 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 34) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b35 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 35) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b36 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 36) 768 = true := by
  decide +kernel

theorem c9_chunk4b1_b37 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      (27648 + 768 * 37) 768 = true := by
  decide +kernel

theorem c9_chunk4b1 :
    checkEdgesOnP (zfamPred c9Family) c9LiveK c9RhoK c9OmegaK c9ForcedK
      27648 29184 = true := by
  refine checkEdgesOnP_of_blocks 27648 768 38 fun j hj => ?_
  interval_cases j
  · exact c9_chunk4b1_b0
  · exact c9_chunk4b1_b1
  · exact c9_chunk4b1_b2
  · exact c9_chunk4b1_b3
  · exact c9_chunk4b1_b4
  · exact c9_chunk4b1_b5
  · exact c9_chunk4b1_b6
  · exact c9_chunk4b1_b7
  · exact c9_chunk4b1_b8
  · exact c9_chunk4b1_b9
  · exact c9_chunk4b1_b10
  · exact c9_chunk4b1_b11
  · exact c9_chunk4b1_b12
  · exact c9_chunk4b1_b13
  · exact c9_chunk4b1_b14
  · exact c9_chunk4b1_b15
  · exact c9_chunk4b1_b16
  · exact c9_chunk4b1_b17
  · exact c9_chunk4b1_b18
  · exact c9_chunk4b1_b19
  · exact c9_chunk4b1_b20
  · exact c9_chunk4b1_b21
  · exact c9_chunk4b1_b22
  · exact c9_chunk4b1_b23
  · exact c9_chunk4b1_b24
  · exact c9_chunk4b1_b25
  · exact c9_chunk4b1_b26
  · exact c9_chunk4b1_b27
  · exact c9_chunk4b1_b28
  · exact c9_chunk4b1_b29
  · exact c9_chunk4b1_b30
  · exact c9_chunk4b1_b31
  · exact c9_chunk4b1_b32
  · exact c9_chunk4b1_b33
  · exact c9_chunk4b1_b34
  · exact c9_chunk4b1_b35
  · exact c9_chunk4b1_b36
  · exact c9_chunk4b1_b37

end NormalNumbers.Adder
