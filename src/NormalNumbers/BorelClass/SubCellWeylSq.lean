/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SubCellWeyl

/-!
# The sub-cell crux in mean square

Lane D, lap 5.

`SubCellWeyl.SubCellWeyl` asks for `L¹` cancellation of the grid sums `gridT ℓ M h` on dyadic
step ranges.  Its mean-square form `SubCellWeylSq` is the form a variance argument would
target: `∑_{h ∈ [H, 2H)} |gridT h|²` is a smoothed pair count of the grid residues
`y_{k,m} = (A_k - 2km) mod Q` at scale `Q/H`.  `subCellWeyl_of_sq`: the mean-square node implies
the `L¹` node (Cauchy–Schwarz over the range), hence the edge
`SubCellWeyl.deepPrefixNonsquare_of_subCellWeyl`.
-/

namespace NormalNumbers.BorelClass.SubCellWeylSq

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.SubCellWeyl

/-- **Open node (conjectural): the grid sums in mean square on dyadic step ranges.**  For
`M² ≤ Q = 2^ℓ` and `2M ≤ 2^c < Q`:
`∑_{h ∈ [2^c, 2^(c+1))} |gridT ℓ M h|² ≤ C (ℓ+1)^(2κ) F M (2^c + Q/M)² / 2^c`, `F = fib (ℓ+2)`.
On ranges `2^c ≥ Q/M` this is `mean |gridT|² ≲ F M`: the variance of the number of grid residues
in a random window of length `Q/2^c` is of Poisson size.

Evidence (`experiments/borel_class/subcell_l2_probe.js`, `_run.txt`, lap 5, exact phases,
400 sampled steps per range, `ℓ = 16 … 22`, `Q/M² = 4 … 16384`): `rms |gridT| / √(F M)` is
`0.98 … 1.28` on all ranges `2^c ≥ Q/M`, and `rms/mean ≈ 1.13 … 1.2` throughout (a complex
Gaussian gives `2/√π ≈ 1.128`): no heavy tail; the largest sampled `|gridT|` is
`2.3 … 10 √(F M)`.  On the low ranges `rms/√(F M) ≈ 1.13 √2 (Q/(2^c M))^0.35`, inside the slack.
Mechanism for a proof: none known (see `SubCellWeyl.SubCellWeyl`; the `h = 0` mass `(F M)²`
must cancel, so an upper bound on close pairs is not enough). -/
def SubCellWeylSq (κ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M c : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → 2 * M ≤ 2 ^ c → c < ℓ →
    ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ ^ 2 ≤
      C * ((ℓ : ℝ) + 1) ^ (2 * κ) * ((Nat.fib (ℓ + 2) : ℝ) * M) *
        ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M) ^ 2 / 2 ^ c

/-- **The mean-square node implies the `L¹` node** (Cauchy–Schwarz over the `2^c` steps). -/
theorem subCellWeyl_of_sq {κ : ℕ} (h2 : SubCellWeylSq κ) : SubCellWeyl κ := by
  obtain ⟨C, hC0, hC⟩ := h2
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun ℓ M c hM hMℓ h2c hcℓ => ?_⟩
  have hb := hC ℓ M c hM hMℓ h2c hcℓ
  have hcard : ((Ico (2 ^ c) (2 ^ (c + 1))).card : ℝ) = 2 ^ c := by
    rw [Nat.card_Ico, pow_succ]
    have : 2 ^ c * 2 - 2 ^ c = 2 ^ c := by omega
    rw [this]; push_cast; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Ico (2 ^ c) (2 ^ (c + 1)))
    (f := fun h => ‖gridT ℓ M h‖)
  set S := ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ)
  set L : ℝ := (ℓ : ℝ) + 1
  set W : ℝ := (2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M
  have hF0 : 0 ≤ F * M := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hW0 : 0 ≤ W := by positivity
  have hc0 : (0 : ℝ) < 2 ^ c := by positivity
  have hsq : S ^ 2 ≤ (Real.sqrt C * L ^ κ * Real.sqrt (F * M) * W) ^ 2 := by
    have e : (Real.sqrt C * L ^ κ * Real.sqrt (F * M) * W) ^ 2 = C * L ^ (2 * κ) * (F * M) * W ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt hF0, ← pow_mul, mul_comm κ 2]
    rw [e]
    calc S ^ 2 ≤ ((Ico (2 ^ c) (2 ^ (c + 1))).card : ℝ) *
          ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ ^ 2 := by
          simpa [hS] using hcs
      _ ≤ 2 ^ c * (C * L ^ (2 * κ) * (F * M) * W ^ 2 / 2 ^ c) := by
          rw [hcard]; exact mul_le_mul_of_nonneg_left hb hc0.le
      _ = C * L ^ (2 * κ) * (F * M) * W ^ 2 := by field_simp
  have hT0 : 0 ≤ Real.sqrt C * L ^ κ * Real.sqrt (F * M) * W := by positivity
  calc S = Real.sqrt (S ^ 2) := (Real.sqrt_sq hS0).symm
    _ ≤ Real.sqrt ((Real.sqrt C * L ^ κ * Real.sqrt (F * M) * W) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * L ^ κ * Real.sqrt (F * M) * W := Real.sqrt_sq hT0

/-- **The edge from the mean-square node.** -/
theorem deepPrefixNonsquare_of_subCellWeylSq {κ : ℕ} (h2 : SubCellWeylSq κ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 11 / 10) (67 / 100) :=
  deepPrefixNonsquare_of_subCellWeyl (subCellWeyl_of_sq h2)

end NormalNumbers.BorelClass.SubCellWeylSq
