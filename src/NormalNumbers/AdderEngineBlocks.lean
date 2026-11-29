/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AdderEngineSplit
import NormalNumbers.AdderEngineCoreG

/-!
# Block decomposition of a chunked sweep (v4.36 port)

`checkEdgesOnP` over `[lo, lo + m·k)` is the conjunction of its `k` blocks of length `m`.  The
chunk certificates `AdderTowerC8Chunk*` / `AdderTowerC9Chunk*` use this to run one
`decide +kernel` per block instead of one over the whole chunk: a single kernel evaluation over
thousands of states needs more memory than the build box has, while each block is small.
-/

namespace NormalNumbers.Adder

theorem checkEdgesOnP_add {fpred : ℕ → ℕ → ℕ → Option ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (lo a b : ℕ) :
    checkEdgesOnP fpred live rho omega forced lo (a + b) =
      (checkEdgesOnP fpred live rho omega forced lo a &&
        checkEdgesOnP fpred live rho omega forced (lo + a) b) := by
  unfold checkEdgesOnP
  rw [List.range_add, List.all_append, List.all_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem checkEdgesOnP_of_blocks {fpred : ℕ → ℕ → ℕ → Option ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (lo m : ℕ) :
    ∀ k : ℕ, (∀ j, j < k → checkEdgesOnP fpred live rho omega forced (lo + m * j) m = true) →
      checkEdgesOnP fpred live rho omega forced lo (m * k) = true
  | 0, _ => by simp [checkEdgesOnP]
  | k + 1, h => by
    rw [Nat.mul_succ, checkEdgesOnP_add,
      checkEdgesOnP_of_blocks lo m k (fun j hj => h j (by omega)), h k (by omega)]
    rfl

theorem checkEdgesP_of_blocks {fpred : ℕ → ℕ → ℕ → Option ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (m k : ℕ)
    (h : ∀ j, j < k → checkEdgesOnP fpred live rho omega forced (0 + m * j) m = true) :
    checkEdgesP fpred (m * k) live rho omega forced = true := by
  have hall := checkEdgesOnP_spec (checkEdgesOnP_of_blocks 0 m k h)
  exact checkEdgesP_of_edgeOkP fun s' hs' => by simpa using hall s' hs'

theorem checkEdgesOnA_add {fstep : ℕ → ℕ → Option ℕ} {A : ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (lo a b : ℕ) :
    checkEdgesOnA fstep A live rho omega forced lo (a + b) =
      (checkEdgesOnA fstep A live rho omega forced lo a &&
        checkEdgesOnA fstep A live rho omega forced (lo + a) b) := by
  unfold checkEdgesOnA
  rw [List.range_add, List.all_append, List.all_map]
  simp only [Function.comp_def, Nat.add_assoc]

theorem checkEdgesOnA_of_blocks {fstep : ℕ → ℕ → Option ℕ} {A : ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (lo m : ℕ) :
    ∀ k : ℕ, (∀ j, j < k → checkEdgesOnA fstep A live rho omega forced (lo + m * j) m = true) →
      checkEdgesOnA fstep A live rho omega forced lo (m * k) = true
  | 0, _ => by simp [checkEdgesOnA]
  | k + 1, h => by
    rw [Nat.mul_succ, checkEdgesOnA_add,
      checkEdgesOnA_of_blocks lo m k (fun j hj => h j (by omega)), h k (by omega)]
    rfl

theorem checkCertA_of_blocks {fstep : ℕ → ℕ → Option ℕ} {A : ℕ} {live : ℕ → Bool}
    {rho omega : ℕ → ℕ} {forced : ℕ → Option (ℕ × ℕ)} (m k : ℕ)
    (h : ∀ j, j < k → checkEdgesOnA fstep A live rho omega forced (0 + m * j) m = true)
    (hf : checkForcedA fstep A (m * k) live forced = true) :
    checkCertA fstep A (m * k) live rho omega forced = true := by
  have hall := checkEdgesOnA_spec (checkEdgesOnA_of_blocks 0 m k h)
  exact checkCertA_of_parts (checkEdgesA_of_edgeOkA fun s' hs' => by simpa using hall s' hs') hf

end NormalNumbers.Adder
