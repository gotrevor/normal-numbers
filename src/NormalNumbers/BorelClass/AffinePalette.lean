/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineThirds

/-!
# Fixed rational-translation palettes have common resonant lags

Completing a rational translation orbit of denominator `q` is an exact
frequency filter.  This can cancel a lag only when `q` does not divide its
frequency.  For any finite palette of denominators coprime to the base, the
product of their Euler totients is a positive lag at which every denominator
resonates simultaneously.

The obstruction already occurs on explicit finite families of distinct
quadratic irrationals inside the repository's bounded-height root set.  It
does not refute estimates that retain signs across different completed
orbits, use denominators growing with the lag window, or estimate the
primitive-height boundary by another mechanism.
-/

namespace NormalNumbers.BorelClass.AffinePalette

open NormalNumbers AffineSecondMoment AffineLag AffineSynchronization DecayAeNormal
open scoped BigOperators

/-- The explicit denominator-`q` translation orbit based at `sqrt 2 - 1`.
Its points are `(sqrt 2 - 1 + k) / q`, for `k < q`. -/
noncomputable def quadraticOrbit (q : ℕ) : Finset ℝ :=
  fiber q 1 (Real.sqrt 2 - 1)

/-- Every point in the test orbit is an actual distinct bounded-height
quadratic root. -/
theorem quadraticOrbit_subset_roots {q : ℕ} (hq : 0 < q) :
    quadraticOrbit q ⊆ roots (18 * q ^ 2) := by
  simpa [quadraticOrbit] using
    (fiber_subset_roots hq sqrt_two_sub_one_mem_roots 1)

/-- At a resonant lag, the one-row signed lag on a complete denominator-`q`
orbit has its full cardinality.  There is no cancellation to charge. -/
@[blueprint (title := "A resonant rational-translation orbit has full quadratic multiplicity")]
theorem norm_lagSum_quadraticOrbit_one_row {b q d : ℕ} (hb : 0 < b) (hq : 0 < q)
    (hres : q ∣ b ^ d - 1) :
    ‖lagSum (quadraticOrbit q) b (d + 1) 0 1 d‖ = q := by
  have hbpow : 1 ≤ b ^ d := one_le_pow₀ hb
  have hresZ : ((q : ℕ) : ℤ) ∣ (((b ^ d - 1 : ℕ) : ℤ)) := by
    exact_mod_cast hres
  have hroot := rootSum_fiber hq 1 (Real.sqrt 2 - 1)
    (((b ^ d - 1 : ℕ) : ℤ))
  rw [if_pos (by simpa using hresZ)] at hroot
  push_cast at hroot
  have hlag : lagSum (quadraticOrbit q) b (d + 1) 0 1 d =
      q * ee ((((b ^ d - 1 : ℕ) : ℝ) * (Real.sqrt 2 - 1)) / q) := by
    simp only [lagSum, Nat.add_sub_cancel_left, Nat.sub_zero, Finset.sum_range_one,
      Nat.zero_add, Int.cast_one, one_mul, quadraticOrbit, pow_zero]
    have hcast : ((b ^ d - 1 : ℕ) : ℝ) = (b : ℝ) ^ d - 1 := by
      rw [Nat.cast_sub hbpow]
      push_cast
      rfl
    rw [← hcast]
    simpa only [pow_one, Nat.cast_pow] using hroot
  rw [hlag, norm_mul, Complex.norm_natCast, norm_ee, mul_one]

/-- A common candidate lag for a finite palette of rational denominators. -/
def palettePeriod (Q : Finset ℕ) : ℕ :=
  ∏ q ∈ Q, Nat.totient q

theorem palettePeriod_pos {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 < q) :
    0 < palettePeriod Q := by
  apply Finset.prod_pos
  intro q hq
  exact Nat.totient_pos.mpr (by have := hQ q hq; omega)

/-- Euler's theorem makes every denominator in a finite coprime palette
resonate at `palettePeriod`. -/
@[blueprint (title := "Every finite coprime denominator palette has a common resonant lag")]
theorem dvd_pow_palettePeriod_sub_one {b : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, 1 < q ∧ Nat.Coprime b q) {q : ℕ} (hq : q ∈ Q) :
    q ∣ b ^ palettePeriod Q - 1 := by
  have htot : Nat.totient q ∣ palettePeriod Q := by
    exact Finset.dvd_prod_of_mem (fun r => Nat.totient r) hq
  have heuler : b ^ Nat.totient q ≡ 1 [MOD q] :=
    Nat.ModEq.pow_totient (hQ q hq).2
  have hpow := heuler.pow (palettePeriod Q / Nat.totient q)
  have hmul : Nat.totient q * (palettePeriod Q / Nat.totient q) = palettePeriod Q :=
    Nat.mul_div_cancel' htot
  rw [← pow_mul, hmul, one_pow] at hpow
  have hb : 0 < b := by
    by_contra hz
    have hb0 : b = 0 := by omega
    subst b
    have hqgt := (hQ q hq).1
    have hcop := (hQ q hq).2
    simp at hcop
    omega
  exact (Nat.modEq_iff_dvd' (one_le_pow₀ hb)).mp hpow.symm

/-- Candidate certificate: a fixed finite palette supplies an exactly
cancelling complete orbit at every positive lag. -/
def FixedPaletteCancellation (b : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ q ∈ Q,
    lagSum (quadraticOrbit q) b (d + 1) 0 1 d = 0

/-- No finite palette of denominators greater than one and coprime to the
base can cancel every lag.  The common Euler lag is a full-multiplicity
quadratic control for every denominator in the palette. -/
@[blueprint (title := "Fixed rational-translation palettes cannot cover the growing lag window")]
theorem not_fixedPaletteCancellation {b : ℕ} {Q : Finset ℕ} (hb : 0 < b)
    (hQ : ∀ q ∈ Q, 1 < q ∧ Nat.Coprime b q) :
    ¬ FixedPaletteCancellation b Q := by
  intro hcancel
  let d := palettePeriod Q
  have hd : 0 < d := palettePeriod_pos fun q hq => (hQ q hq).1
  obtain ⟨q, hq, hz⟩ := hcancel d hd
  have hqpos : 0 < q := by have := (hQ q hq).1; omega
  have hnorm := norm_lagSum_quadraticOrbit_one_row hb hqpos
    (dvd_pow_palettePeriod_sub_one hQ hq)
  rw [hz, norm_zero] at hnorm
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  linarith

end NormalNumbers.BorelClass.AffinePalette
