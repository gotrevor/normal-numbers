/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseNewton
import NormalNumbers.SqrtTwoRoutes.PairWindow

/-!
# All-phase Newton certificates under Ridout: the crux drops from `3ℓ` to `(1 + δ)ℓ`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`AllPhase.cubic_ceiling` caps the certified length at `C + 2e < 3ℓ` using only `E ≥ 7`.  Ridout's
theorem (`PairWindow.RidoutDyadic`, a literature hypothesis, p-adic Roth for dyadic denominators)
says much more at the cut itself: `τ_N ≥ c · 2^(-εN)` (`tau_lower`).  Fed into
`AllPhase.shadow_bound`, with `e ≤ ℓ` from the cubic ceiling, the certified length is
`(1 + o(1)) ℓ`.  So (`failsLate_of_ridout`) the open crux `AllPhase.AllPhaseFailsLate` follows from
a unit start avoiding `11` for `(1 + δ) ℓ` digits at every late cut, for one fixed `δ > 0`.

**CONDITIONAL REDUCTION (kernel, hypothesis `RidoutDyadic`).**  The remaining hypothesis is a
statement about the denominator `q = ⌊2^ℓ √2⌋` alone: a fraction `s/q` within `q^-(1+δ)` of the
golden-mean Cantor set.  Numerically (`experiments/allphase/cover.py`) the slowest unit waits
`2.0` to `3.7` times `ℓ` at every cut `N ≤ 22`.
-/

namespace NormalNumbers.SqrtTwoRoutes.AllPhaseRidout

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase

/-- **Ridout at the cut.**  Under `RidoutDyadic`, `τ_N ≥ c · 2^(-εN)`. -/
theorem tau_lower (hR : PairWindow.RidoutDyadic) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, c ≤ uN N * (2 : ℝ) ^ (ε * N) := by
  have halg : IsAlgebraic ℚ (Real.sqrt 2) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C 2, Polynomial.X_pow_sub_C_ne_zero (by norm_num) _, by simp⟩
  obtain ⟨c, hc, h⟩ := hR _ halg irrational_sqrt_two ε hε
  refine ⟨c, hc, fun N => ?_⟩
  have h1 := h (pN N) N
  have hP : (0 : ℝ) < 2 ^ N := by positivity
  have hu : |Real.sqrt 2 - ((pN N : ℤ) : ℝ) / 2 ^ N| = uN N / 2 ^ N := by
    have : Real.sqrt 2 - ((pN N : ℤ) : ℝ) / 2 ^ N = uN N / 2 ^ N := by
      unfold uN; push_cast; field_simp
    rw [this, abs_of_nonneg (div_nonneg (uN_mem N).1 hP.le)]
  rw [hu] at h1
  have hsplit : (2 : ℝ) ^ ((1 + ε) * (N : ℝ)) = 2 ^ N * 2 ^ (ε * N) := by
    rw [add_mul, one_mul, Real.rpow_add (by norm_num), Real.rpow_natCast]
  rw [hsplit, div_le_div_iff₀ (by positivity) hP] at h1
  have h2 : (0 : ℝ) < 2 ^ (ε * N) := by positivity
  nlinarith

/-- **Ridout ceiling.**  Under `RidoutDyadic`, the certified length at the cut is
`(1 + o(1)) ℓ`, not `3ℓ`: the crux `AllPhaseFailsLate` needs only a unit start avoiding `11`
for `(1 + δ) ℓ` digits, one fixed `δ > 0`, at every late cut. -/
theorem failsLate_of_ridout (hR : PairWindow.RidoutDyadic) (δ : ℝ) (hδ : 0 < δ)
    (hslow : ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) ⌊(1 + δ) * ((N - e N : ℕ) : ℝ)⌋₊) :
    AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := hslow
  obtain ⟨c, hc, hτ⟩ := tau_lower hR (ε := δ / 8) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (pow_pos hc 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 * (K + 3) / δ)
  refine ⟨max N₀ (max 4 N₁), fun N hN C ⟨hcert, ha⟩ => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set ℓ := N - e N with hℓ
  set L := ⌊(1 + δ) * (ℓ : ℝ)⌋₊
  obtain ⟨s, h0, hsq, hco, hsl⟩ := hN₀ N hN0
  have hLdef : ⌊(1 + δ) * ((N - e N : ℕ) : ℝ)⌋₊ = L := rfl
  rw [hLdef] at hsl
  obtain ⟨v, hv, hocc⟩ := ha s h0 hsq hco
  simp only [List.length_cons, List.length_nil] at hv
  have hLC : L ≤ C := by
    by_contra hlt; exact hsl v (by omega) hocc
  have hLR : (1 + δ) * (ℓ : ℝ) < L + 1 := Nat.lt_floor_add_one _
  have hCR : (L : ℝ) ≤ C := by exact_mod_cast hLC
  have hcub := cubic_ceiling N C hN4 hcert
  have hcubR : (C : ℝ) + 2 * e N < 3 * ℓ := by exact_mod_cast hcub
  have heN := e_le N
  have hNl : (N : ℝ) = ℓ + e N := by
    have : N = ℓ + e N := by omega
    exact_mod_cast this
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have hℓL : ℓ ≤ L := Nat.le_floor (by nlinarith)
  have he' : e N ≤ ℓ := by omega
  have he : (e N : ℝ) ≤ ℓ := by exact_mod_cast he'
  have hN2 : (N : ℝ) ≤ 2 * ℓ := by linarith
  -- the shadow with Ridout
  have hsh := shadow_bound N C hcert
  have hmant := (mantissa N hN4).2
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hq2 : (q N : ℝ) < 2 ^ ((ℓ : ℝ) + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one]
    nlinarith
  have hu0 := (uN_mem N).1
  have hτN := hτ N
  have hsq2 : c ^ 2 ≤ uN N ^ 2 * (2 : ℝ) ^ (δ / 2 * ℓ) := by
    have hE : (0 : ℝ) ≤ 2 ^ (δ / 8 * N) := by positivity
    have h1 : c ^ 2 ≤ (uN N * 2 ^ (δ / 8 * N)) ^ 2 := pow_le_pow_left₀ hc.le hτN 2
    have h2 : ((2 : ℝ) ^ (δ / 8 * N)) ^ 2 ≤ 2 ^ (δ / 2 * ℓ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast; nlinarith
    calc c ^ 2 ≤ (uN N * 2 ^ (δ / 8 * N)) ^ 2 := h1
      _ = uN N ^ 2 * ((2 : ℝ) ^ (δ / 8 * N)) ^ 2 := by ring
      _ ≤ uN N ^ 2 * 2 ^ (δ / 2 * ℓ) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hCpow : (2 : ℝ) ^ (C : ℝ) = 2 ^ C := Real.rpow_natCast 2 C
  have hkey : (2 : ℝ) ^ ((C : ℝ) - K) < 2 ^ ((ℓ : ℝ) + 1 + δ / 2 * ℓ) := by
    have hK' : (2 : ℝ) ^ ((C : ℝ) - K) = 2 ^ C * (1 / 2) ^ K := by
      rw [Real.rpow_sub (by norm_num), hCpow, Real.rpow_natCast, one_div_pow, mul_one_div]
    rw [hK', Real.rpow_add (by norm_num) _ (δ / 2 * ℓ)]
    have hC0 : (0 : ℝ) < 2 ^ C := by positivity
    have hD0 : (0 : ℝ) < 2 ^ (δ / 2 * ℓ) := by positivity
    calc (2 : ℝ) ^ C * (1 / 2) ^ K < 2 ^ C * c ^ 2 := mul_lt_mul_of_pos_left hK hC0
      _ ≤ 2 ^ C * (uN N ^ 2 * 2 ^ (δ / 2 * ℓ)) := mul_le_mul_of_nonneg_left hsq2 hC0.le
      _ = (2 ^ C * uN N ^ 2) * 2 ^ (δ / 2 * ℓ) := by ring
      _ < 2 ^ ((ℓ : ℝ) + 1) * 2 ^ (δ / 2 * ℓ) :=
          mul_lt_mul_of_pos_right (hsh.trans hq2) hD0
  have hexp := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 hkey
  -- `(1+δ)ℓ - 1 - K < ℓ + 1 + δℓ/2`, so `ℓ < 2(K+2)/δ`, against `ℓ ≥ N/2 ≥ N₁/2`
  have hN1R : (N₁ : ℝ) ≤ N := by exact_mod_cast hNN1
  have hbig : 4 * (K + 3) < δ * N₁ := by
    have := (div_lt_iff₀ hδ).1 hN₁; linarith
  nlinarith

end NormalNumbers.SqrtTwoRoutes.AllPhaseRidout
