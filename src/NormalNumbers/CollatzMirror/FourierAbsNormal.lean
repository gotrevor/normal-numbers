/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierMixedNormal
import NormalNumbers.CollatzMirror.FourierWordParseval
import NormalNumbers.CollatzMirror.FourierCoprimeNormal
import NormalNumbers.CollatzMirror.FourierThreeDvdNormal
import NormalNumbers.CollatzMirror.FourierTwoDvdNormal
import NormalNumbers.CollatzMirror.FourierSixDvdNormal

/-!
# Almost every Collatz mirror is absolutely normal, with no cited input (statements)

Lane G, lap 12.  The FROZEN
`MirrorNormal.ae_absolutelyNormal_mirrorMeasure` takes the cited `HochmanShmerkinTwoMap`.  Laps 10–11
removed it for the bases `2^i 3^j`.  This file states the remaining four classes of bases for a
two-map measure `ν` and derives the headline from them.

* `b` prime to 6: averaged decay `sum_nuHat_coprime_pow_sq_le` (`FourierWordParseval`, lap 12)
  plus Davenport–Erdős–LeVeque (`FourierCoprimeNormal`, lap 13).
* `6 ∣ b`: the lap-11 lattice argument with the moving twist `K b'^m` (`v_2`, `v_3` unchanged)
  (`FourierSixDvdNormal`, lap 14).
* `2 ∣ b`, `3 ∤ b`: pointwise uniform decay of `ν̂(c 2^x)` (`3 ∤ c`) from the level majorant
  `unifLevel`, lifted over `v_3(K)` by the lattice (`FourierTwoDvdNormal`, lap 13).
* `3 ∣ b`, `2 ∤ b`: pointwise uniform decay of `ν̂(u 3^y)` (odd `u`) from `budgetDecay`, lifted
  over `v_2(K)` by column exits (`FourierThreeDvdNormal`, lap 13).

All four are proved; the headline needs no cited input.

**FROZEN statements (lap 12):** `ae_isNormal_coprime_uncond`, `ae_isNormal_six_dvd_uncond`,
`ae_isNormal_two_dvd_uncond`, `ae_isNormal_three_dvd_uncond`, `ae_isNormal_uncond`,
`ae_absolutelyNormal_mirror_uncond`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

/-- **FROZEN (lap 12).**  Bases prime to 6.  Proved (lap 13): `ae_isNormal_coprime_twoMap`
(`FourierCoprimeNormal`), DEL from `sum_nuHat_coprime_pow_sq_le` along `(t+1)^27`. -/
theorem ae_isNormal_coprime_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime b 6) : ∀ᵐ x ∂ν, IsNormal b x :=
  ae_isNormal_coprime_twoMap hν hb hcop

/-- **FROZEN (lap 12).**  Bases divisible by 6.  Proved (lap 14): `ae_isNormal_six_dvd_twoMap`
(`FourierSixDvdNormal`), the lap-11 exit bound with the moving twist `h (b^{d+1} - 1) b'^m`
(valuations at 2 and 3 independent of `m`, `d`). -/
theorem ae_isNormal_six_dvd_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (h6 : 6 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x :=
  ae_isNormal_six_dvd_twoMap hν hb h6

/-- **FROZEN (lap 12).**  Even bases prime to 3.  Proved (lap 13): `ae_isNormal_two_dvd_twoMap`
(`FourierTwoDvdNormal`), pointwise bound along `c 2^x` (`3 ∤ c`) from the level majorant, lifted
over `v_3(K)`. -/
theorem ae_isNormal_two_dvd_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (h2 : 2 ∣ b) (h3 : ¬ 3 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x :=
  ae_isNormal_two_dvd_twoMap hν hb h2 h3

/-- **FROZEN (lap 12).**  Odd bases divisible by 3.  Proved (lap 13):
`ae_isNormal_three_dvd_twoMap` (`FourierThreeDvdNormal`), pointwise rate along `u 3^y` from
`budgetDecay`, lifted over `v_2(K)`. -/
theorem ae_isNormal_three_dvd_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (h3 : 3 ∣ b) (h2 : ¬ 2 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x :=
  ae_isNormal_three_dvd_twoMap hν hb h3 h2

/-- **FROZEN (lap 12).**  Every base, for a two-map measure. -/
theorem ae_isNormal_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (b : ℕ) (hb : 2 ≤ b) :
    ∀ᵐ x ∂ν, IsNormal b x := by
  by_cases h2 : 2 ∣ b <;> by_cases h3 : 3 ∣ b
  · exact ae_isNormal_six_dvd_uncond hν hb (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h3)
  · exact ae_isNormal_two_dvd_uncond hν hb h2 h3
  · exact ae_isNormal_three_dvd_uncond hν hb h3 h2
  · refine ae_isNormal_coprime_uncond hν hb ?_
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact Nat.Coprime.mul_right ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_two).mpr h2))) ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd
      Nat.prime_three).mpr h3)))

/-- **FROZEN (lap 12).  Almost every Collatz mirror is normal in every base, with no cited
input**: the FROZEN `MirrorNormal.ae_absolutelyNormal_mirrorMeasure` without
`HochmanShmerkinTwoMap`. -/
@[blueprint (title := "Collatz mirror: almost every mirror is absolutely normal, with no cited input")]
theorem ae_absolutelyNormal_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, ∀ b : ℕ, 2 ≤ b → IsNormal b x := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  have hhMeas : Measurable hMap := by unfold hMap; fun_prop
  have hν' : ∀ᵐ x ∂ν, ∀ b : ℕ, 2 ≤ b → IsNormal b (hMap x) := by
    rw [ae_all_iff]; intro b
    by_cases hb : 2 ≤ b
    · filter_upwards [ae_isNormal_uncond hν b hb] with x hx _
      have := NormalNumbers.isNormal_rat_mul_add _ hb x (1 / 3) (1 / 3) (by norm_num) hx
      convert this using 1
      unfold hMap
      push_cast
      ring
    · exact Eventually.of_forall fun x h => (hb h).elim
  let hInv : ℝ → ℝ := fun y => 3 * y - 1
  have hInvMeas : Measurable hInv := by dsimp [hInv]; fun_prop
  have hmapInv : (ν.map hMap).map hInv = ν := by
    rw [Measure.map_map hInvMeas hhMeas]
    convert Measure.map_id
    funext x
    dsimp [hInv, Function.comp_def]
    unfold hMap
    ring
  have hn' : ∀ᵐ x ∂(ν.map hMap).map hInv, ∀ b : ℕ, 2 ≤ b → IsNormal b (hMap x) := by
    rw [hmapInv]; exact hν'
  filter_upwards [ae_of_ae_map hInvMeas.aemeasurable hn'] with x hx
  have e : hMap (hInv x) = x := by dsimp [hInv]; unfold hMap; ring
  rw [e] at hx
  exact hx

end NormalNumbers.CollatzMirror
