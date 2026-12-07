/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SubCellWeyl

/-!
# The sub-cell crux in Farey form: Gauss sums over `11`-free Farey fractions

Lane D, lap 7.

At the decisive steps `h ≈ Q/M` of `SubCellWeyl` / `SubCellPow.SubCellWeylPow`, the grid sum
`gridT ℓ M h` is, cluster by cluster, `M` times a term of a quadratic Gauss sum modulo `4h` restricted to
the Farey fractions `a/(2h)` whose first `ℓ` binary digits avoid `11`: writing `2hk = jQ + t`,
`|t| < Q/M`, the phase is `h k²/Q² = j²/(4h) + j t/(2hQ) + t²/(4hQ²)` and the clusters
`{k : ‖2hk/Q‖ < 1/M}` have width `Q/(hM) ≈ 1`.  The same objects appear `2`-adically
(`k ≡ h⁻¹ t/2 mod Q/2`); both pictures are recorded in `docs/borel-class/maze-rows-pending.md`
(lap 7).

This file states that form as a **model** of the crux, with no `√D`, no grid, no `m`:
`fareyGauss ℓ r = ∑_{a < 2r, ⌊2^ℓ a/(2r)⌋ 11-free} e(-a²/(4r))`, and the node
`FareyGaussSqrt κ` (square-root cancellation on average over dyadic ranges of the modulus).

**It is a model, not a reduction** (probe `experiments/borel_class/farey_cluster_probe.js`,
`_run.txt`, lap 7; `ℓ = 14 … 18`, `Q/M² = 4, 16`, about 150 steps `h ∈ [Q/M, 2Q/M)` each):
in units of `√(F M)`, mean `|gridT| = 0.98 … 1.09`, mean `|M fareyGauss| = 1.63 … 1.91`, and
mean `|gridT_ℝ - M fareyGauss| = 1.50 … 1.64`, where `gridT_ℝ(h) = ∑ e(-h n²/Q²)` is the floor-free
grid sum.  So the sharp one-point-per-cluster form has the right size and the same arithmetic (Gauss
phase `e(-j²/(4h))`, Farey fractions in the Cantor set) but is not pointwise close: the dropped
phase `e(j t/(2hQ))` and the replacement of the kernel `G_M(t/Q)` by `M` change each cluster by
`O(1)` relative.  An edge to `SubCellPow.SubCellWeylPow` needs the node with the exact cluster
weights (smooth weights in `m`, Taylor expansion of `e(j t/(2hQ))`); none is proved.
The same probe shows the floor is harmless: mean `|gridT - gridT_ℝ| = 0.02 … 0.08 √(F M)`.
-/

namespace NormalNumbers.BorelClass.FareyGauss

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy

/-- The numerators `a < 2r` whose Farey fraction `a/(2r)` has `11`-free first `ℓ` binary digits
(`⌊2^ℓ a/(2r)⌋ ∈ freeWords ℓ`). -/
noncomputable def fareyTerms (ℓ r : ℕ) : Finset ℕ :=
  (range (2 * r)).filter fun a => 2 ^ ℓ * a / (2 * r) ∈ freeWords ℓ

/-- The Gauss sum modulo `4r` over the `11`-free Farey fractions of denominator `2r`:
`∑_{a ∈ fareyTerms ℓ r} e(-a²/(4r))`. -/
noncomputable def fareyGauss (ℓ r : ℕ) : ℂ :=
  ∑ a ∈ fareyTerms ℓ r, ee (-((a : ℝ) ^ 2) / (4 * r))

/-- The trivial bound. -/
lemma norm_fareyGauss_le (ℓ r : ℕ) : ‖fareyGauss ℓ r‖ ≤ (fareyTerms ℓ r).card := by
  unfold fareyGauss
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ee, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]

/-- **Open node (conjectural): square-root cancellation in the Farey–Gauss sums, on average
over dyadic ranges of the modulus.**  For `c < ℓ`, `F = fib (ℓ+2)`:
`∑_{r ∈ [2^c, 2^(c+1))} ‖fareyGauss ℓ r‖ ≤ C (ℓ+1)^κ 2^c √(2^c F/2^ℓ + 1)`.
The number of terms is `≈ 2r F/2^ℓ` (Farey packing, `FareyCell.nearPairs_le`), so this is
mean `|Γ| ≲ √(mean number of terms)`.

Evidence (`experiments/borel_class/farey_gauss_probe.js`, `_run.txt`, lap 7, 2026-12-05;
exact phases, up to 512 sampled `r` per range, `ℓ = 20 … 26`, `2^c = 2^10 … 2^14`, mean number of
terms `64 … 439`): `mean |Γ| / √(mean T) = 0.87 … 0.96`; random phases on the same terms (control,
complex random walk `√π/2 ≈ 0.886`): `0.81 … 0.86`; phase dropped (control, must fail):
`|Γ|/√T = √T = 8 … 21`.  `rms/√T` drifts `1.08 → 1.33`: a heavy tail from moduli with a large
power of `2`, where the terms are many more (`r = 2^c`: `T = fib (c+3)`, e.g. `233` against a mean
`64`) and the sum is digital with `|Γ| ≈ T^0.63` (cf. `experiments/borel_class/fib_gauss_pow2_probe.js`,
`log|S_L|/log F_L → 0.62`; a single such `r` costs `≤ T` and fits the node's allowance).
Mechanism for a proof: none known.  It is a quadratic large-sieve statement for Farey fractions
weighted by the `11`-free Cantor measure; routes recorded as losing are in
`docs/borel-class/maze-rows-pending.md` (laps 5–7). -/
def FareyGaussSqrt (κ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ c : ℕ, c < ℓ →
    ∑ r ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖fareyGauss ℓ r‖ ≤
      C * ((ℓ : ℝ) + 1) ^ κ * 2 ^ c *
        Real.sqrt ((2 : ℝ) ^ c * Nat.fib (ℓ + 2) / 2 ^ ℓ + 1)

/-- **Open node (conjectural): a power saving `η` in the Farey–Gauss sums** (the weakest
form; `FareyGaussSqrt` gives every `η ≤ 1/2`). -/
def FareyGaussPow (η : ℝ) (κ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ c : ℕ, c < ℓ →
    ∑ r ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖fareyGauss ℓ r‖ ≤
      C * ((ℓ : ℝ) + 1) ^ κ * 2 ^ c *
        ((2 : ℝ) ^ c * Nat.fib (ℓ + 2) / 2 ^ ℓ + 1) ^ (1 - η)

/-- `FareyGaussSqrt κ → FareyGaussPow (1/2) κ` (the two bounds coincide). -/
theorem fareyGaussPow_half_of_sqrt {κ : ℕ} (h : FareyGaussSqrt κ) : FareyGaussPow (1 / 2) κ := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, hC0, fun ℓ c hc => (hC ℓ c hc).trans (le_of_eq ?_)⟩
  rw [Real.sqrt_eq_rpow]
  norm_num

end NormalNumbers.BorelClass.FareyGauss
