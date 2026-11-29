/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderBaseG
import NormalNumbers.AdderEngineBlocks

/-! Base-7 Mahler collapse certificate for digit `0` (see
`MahlerBase7Exact.lean` for the statement and the per-digit subset table).
Kept in its own module: the seven kernel `decide`s together exhaust memory in
one `lean` process, but each is under two minutes on its own. -/

namespace NormalNumbers.Adder

open NormalNumbers

/-- Digit `0`: channels [1, 2, 3, 4, 5, 6, 8], ambient `5760`, 12 live. -/
def m7Chans0 (w : ℕ) : List ZChannel := [⟨1, 0, [w]⟩, ⟨2, 0, [w]⟩, ⟨3, 0, [w]⟩, ⟨4, 0, [w]⟩, ⟨5, 0, [w]⟩, ⟨6, 0, [w]⟩, ⟨8, 0, [w]⟩]

def m7live0 : ℕ → Bool := fun s => [720, 840, 864, 1590, 2432, 2456, 3303, 4047, 4169, 4895, 4919, 5759].contains s

def m7rho0 : ℕ → ℕ := fun s =>
  (([(840, 1), (864, 3), (1590, 4), (2432, 1), (2456, 5), (3303, 1), (4047, 2), (4169, 3), (4895, 1), (5759, 6)] : List (ℕ × ℕ)).lookup s).getD 0

def m7omega0 : ℕ → ℕ := fun s =>
  (([(744, 1), (1440, 1), (1464, 1), (1560, 1), (1584, 1), (1592, 1), (1710, 1), (1712, 1), (2310, 1), (2312, 1), (2430, 1), (2462, 1), (2576, 1), (2582, 1), (3176, 1), (3182, 1), (3296, 1), (3302, 1), (3327, 1), (3423, 1), (3447, 1), (4023, 1), (4143, 1), (4167, 1), (4175, 1), (4193, 1), (4199, 1), (4889, 1), (4913, 1), (5039, 1)] : List (ℕ × ℕ)).lookup s).getD 0

def m7forced0 : ℕ → Option (ℕ × ℕ) := fun s =>
  ([(720, (1, 720)), (840, (1, 2432)), (864, (1, 4169)), (1590, (2, 1590)), (2432, (2, 4895)), (2456, (3, 2456)), (3303, (4, 840)), (4047, (4, 4047)), (4169, (5, 864)), (4895, (5, 3303)), (4919, (5, 4919)), (5759, (6, 5759))] : List (ℕ × ℕ × ℕ)).lookup s

-- v4.36 port: the edge sweep runs as one `decide +kernel` per 360-state block, plus the forced
-- sweep (`checkCertA_of_blocks`); the single whole-certificate `decide` exceeds the box's memory.
theorem m7_cert0_b0 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 0) 360 = true := by
  decide +kernel

theorem m7_cert0_b1 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 1) 360 = true := by
  decide +kernel

theorem m7_cert0_b2 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 2) 360 = true := by
  decide +kernel

theorem m7_cert0_b3 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 3) 360 = true := by
  decide +kernel

theorem m7_cert0_b4 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 4) 360 = true := by
  decide +kernel

theorem m7_cert0_b5 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 5) 360 = true := by
  decide +kernel

theorem m7_cert0_b6 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 6) 360 = true := by
  decide +kernel

theorem m7_cert0_b7 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 7) 360 = true := by
  decide +kernel

theorem m7_cert0_b8 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 8) 360 = true := by
  decide +kernel

theorem m7_cert0_b9 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 9) 360 = true := by
  decide +kernel

theorem m7_cert0_b10 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 10) 360 = true := by
  decide +kernel

theorem m7_cert0_b11 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 11) 360 = true := by
  decide +kernel

theorem m7_cert0_b12 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 12) 360 = true := by
  decide +kernel

theorem m7_cert0_b13 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 13) 360 = true := by
  decide +kernel

theorem m7_cert0_b14 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 14) 360 = true := by
  decide +kernel

theorem m7_cert0_b15 : checkEdgesOnA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 m7live0 m7rho0 m7omega0 m7forced0 (0 + 360 * 15) 360 = true := by
  decide +kernel

theorem m7_cert0_forced : checkForcedA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 5760 m7live0 m7forced0 = true := by
  decide +kernel

theorem m7_cert0 : checkCertA (fun σ s' => gfamPred 7 (m7Chans0 0) (σ % 7) (σ / 7) s')
    7 5760 m7live0 m7rho0 m7omega0 m7forced0 = true := by
  refine checkCertA_of_blocks 360 16 (fun j hj => ?_) m7_cert0_forced
  interval_cases j
  · exact m7_cert0_b0
  · exact m7_cert0_b1
  · exact m7_cert0_b2
  · exact m7_cert0_b3
  · exact m7_cert0_b4
  · exact m7_cert0_b5
  · exact m7_cert0_b6
  · exact m7_cert0_b7
  · exact m7_cert0_b8
  · exact m7_cert0_b9
  · exact m7_cert0_b10
  · exact m7_cert0_b11
  · exact m7_cert0_b12
  · exact m7_cert0_b13
  · exact m7_cert0_b14
  · exact m7_cert0_b15


end NormalNumbers.Adder
