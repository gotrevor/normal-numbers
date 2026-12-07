/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionTruncation

/-!
# Finite run patterns on original imaginary quadratic orbits

The defining quadratic is allowed to vary with the prefix. This distinction
is essential: these results do not construct one algebraic orbit with the
infinite geometric itinerary, or refute any orbit-dependent transition bound.
-/

namespace NormalNumbers.ConjugateDrift.CollatzQuadraticPrefixes

open Polynomial Function Finset
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzOriginalNorm
open NormalNumbers.ConjugateDrift.CollatzTransitionTruncation
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier

/-- The negative radicand used below has exactly `2m+3` binary digits. Thus the
construction spends asymptotically two bits of defining height per forced bit. -/
theorem negative_square_bitLength (a m : ℕ) (ha : Odd a) (ham : a < 2 ^ m) :
    Nat.size (Int.natAbs ((a : ℤ) ^ 2 - 2 ^ (2 * m + 3))) = 2 * m + 3 := by
  let d : ℤ := (a : ℤ) ^ 2 - 2 ^ (2 * m + 3)
  have hlt : (a : ℤ) < 2 ^ m := by exact_mod_cast ham
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  have ha0 : (0 : ℤ) < a := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => by subst a; simp at ha)
  have hpow3 : (2 : ℤ) ^ (2 * m + 3) = 8 * ((2 : ℤ) ^ m) ^ 2 := by
    rw [show 2 * m + 3 = m + m + 3 by omega, pow_add, pow_add]
    norm_num
    ring
  have hpow2 : (2 : ℤ) ^ (2 * m + 2) = 4 * ((2 : ℤ) ^ m) ^ 2 := by
    rw [show 2 * m + 2 = m + m + 2 by omega, pow_add, pow_add]
    norm_num
    ring
  have hd : d < 0 := by
    dsimp [d]
    rw [hpow3]
    nlinarith [sq_nonneg ((a : ℤ) - 2 ^ m)]
  have hlZ : (2 : ℤ) ^ (2 * m + 2) ≤ -d := by
    dsimp [d]
    rw [hpow3, hpow2]
    nlinarith [sq_nonneg ((a : ℤ) - 2 ^ m)]
  have huZ : -d < (2 : ℤ) ^ (2 * m + 3) := by
    dsimp [d]
    nlinarith [sq_pos_of_pos ha0]
  have hl : 2 ^ (2 * m + 2) ≤ d.natAbs := by
    exact_mod_cast (show (2 : ℤ) ^ (2 * m + 2) ≤ (d.natAbs : ℤ) by
      rw [Int.ofNat_natAbs_of_nonpos hd.le]
      exact hlZ)
  have hu : d.natAbs < 2 ^ (2 * m + 3) := by
    exact_mod_cast (show (d.natAbs : ℤ) < (2 : ℤ) ^ (2 * m + 3) by
      rw [Int.ofNat_natAbs_of_nonpos hd.le]
      exact huZ)
  have hlo : 2 * m + 2 < Nat.size d.natAbs := Nat.lt_size.mpr hl
  have hhi : Nat.size d.natAbs ≤ 2 * m + 3 := Nat.size_le.mpr hu
  change Nat.size d.natAbs = 2 * m + 3
  omega

/-- Height-refined Hensel lifting of an odd integer approximation to a square
root of a negative integer. -/
theorem negative_square_near_height (a m : ℕ) (ha : Odd a) (ham : a < 2 ^ m) :
    ∃ (d : ℤ) (y : ℤ_[2]), d < 0 ∧ Odd d ∧ y ^ 2 = d ∧
      (2 : ℤ_[2]) ^ m ∣ y - a ∧ -(2 : ℤ) ^ (2 * m + 3) ≤ d ∧
      Nat.size d.natAbs = 2 * m + 3 := by
  let d : ℤ := (a : ℤ) ^ 2 - 2 ^ (2 * m + 3)
  have hneg : d < 0 := by
    have hlt : (a : ℤ) < 2 ^ m := by exact_mod_cast ham
    have hp : (0 : ℤ) < 2 ^ m := by positivity
    dsimp [d]
    rw [show 2 * m + 3 = m + m + 3 by omega, pow_add, pow_add]
    norm_num
    nlinarith [sq_nonneg ((a : ℤ) - 2 ^ m)]
  have hodd : Odd d := by
    exact (show Odd ((a : ℤ) ^ 2) from (by exact_mod_cast ha.pow)).sub_even
      ((even_two : Even (2 : ℤ)).pow_of_ne_zero (by omega))
  have hanorm : ‖(a : ℤ_[2])‖ = 1 := by
    exact norm_int_eq_one_of_odd (Y := (a : ℤ)) (by exact_mod_cast ha)
  let F : (ℤ_[2])[X] := X ^ 2 - C (d : ℤ_[2])
  have hev : aeval (a : ℤ_[2]) F = 2 ^ (2 * m + 3) := by
    simp [F, d]
  have hder : aeval (a : ℤ_[2]) F.derivative = 2 * a := by norm_num [F]
  have hdernorm : ‖(2 : ℤ_[2]) * a‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, hanorm, mul_one]
    exact PadicInt.norm_p
  have hsmall : ‖aeval (a : ℤ_[2]) F‖ < ‖aeval (a : ℤ_[2]) F.derivative‖ ^ 2 := by
    rw [hev, hder, hdernorm, CollatzSubspace.norm_two_pow']
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨y, hy, hnear, _⟩ := hensels_lemma (p := 2) (F := F) (a := (a : ℤ_[2])) hsmall
  have hyroot : y ^ 2 = d := sub_eq_zero.mp (by simpa [F] using hy)
  rw [hder, hdernorm] at hnear
  have hother : ‖y + a‖ = (2 : ℝ)⁻¹ := by
    have hh := PadicInt.norm_add_eq_max_of_ne
      (show ‖y - a‖ ≠ ‖(2 : ℤ_[2]) * a‖ by rw [hdernorm]; exact ne_of_lt hnear)
    rw [hdernorm, max_eq_right hnear.le] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hprod : (y - a) * (y + a) = -(2 : ℤ_[2]) ^ (2 * m + 3) := by
    have hh := hyroot
    dsimp [d] at hh
    push_cast at hh
    linear_combination hh
  have hn := congrArg norm hprod
  rw [norm_mul, hother, norm_neg, CollatzSubspace.norm_two_pow'] at hn
  have hexact : ‖y - a‖ = ((2 : ℝ)⁻¹) ^ (2 * m + 2) := by
    rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ] at hn
    nlinarith
  refine ⟨d, y, hneg, hodd, hyroot, ?_, ?_, ?_⟩
  · apply Ideal.mem_span_singleton.mp
    apply (PadicInt.norm_le_pow_iff_mem_span_pow (y - (a : ℤ_[2])) m).mp
    rw [hexact, zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).mpr (by omega)
  · dsimp [d]; nlinarith [sq_nonneg (a : ℤ)]
  · exact negative_square_bitLength a m ha ham

/-- An odd integer approximation can be lifted to a square root of a negative
integer without losing its prescribed dyadic precision. -/
theorem negative_square_near (a m : ℕ) (ha : Odd a) (ham : a < 2 ^ m) :
    ∃ (d : ℤ) (y : ℤ_[2]), d < 0 ∧ Odd d ∧ y ^ 2 = d ∧
      (2 : ℤ_[2]) ^ m ∣ y - a ∧ -(2 : ℤ) ^ (2 * m + 3) ≤ d := by
  obtain ⟨d, y, hd, hodd, hy, hnear, hbound, _⟩ := negative_square_near_height a m ha ham
  exact ⟨d, y, hd, hodd, hy, hnear, hbound⟩

theorem not_isRat_of_negative_square {d : ℤ} (hd : d < 0) {x : ℤ_[2]}
    (hx : x ^ 2 = d) : ¬ CollatzRational.IsRat x := by
  rintro ⟨D, c, hD, hc⟩
  have hsq : ((d * D ^ 2 : ℤ) : ℤ_[2]) = ((c ^ 2 : ℤ) : ℤ_[2]) := by
    push_cast
    rw [← hc, ← hx]
    ring
  have hZ : d * D ^ 2 = c ^ 2 := Int.cast_injective hsq
  have hneg := mul_neg_of_neg_of_pos hd (sq_pos_of_ne_zero hD)
  nlinarith [sq_nonneg c]

/-- Negative radicands make both full norm carries positive on every original
orbit, a stronger control than mere nonvanishing. -/
theorem normCarry_pos_of_negative (d : ℤ) (hd : d < 0)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (ho : IsOrbit (3 : ℤ_[2]) 1 o b)
    (hx : o 0 ^ 2 = d) (h : ℤ) (k : ℕ) : 0 < normCarry d h b (k + 2) := by
  have hnum : 0 < normNumer d h b (k + 2) := by
    have hn := mul_neg_of_neg_of_pos hd
      (show (0 : ℤ) < 3 ^ (2 * ones b 0 (k + 2)) by positivity)
    unfold normNumer
    nlinarith [sq_nonneg ((sc b (k + 2) : ℤ) + h * 2 ^ (k + 2))]
  have he := Int.mul_ediv_cancel' (normNumer_dvd d h o b ho hx k)
  change 2 ^ (k + 3) * normCarry d h b (k + 2) = normNumer d h b (k + 2) at he
  have hp : (0 : ℤ) < 2 ^ (k + 3) := by positivity
  nlinarith

/-- Height-refined realization of a finite parity prefix. -/
theorem exists_negative_quadratic_prefix_height (a : ℕ → Bool) (ha : a 0 = true) (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      Injective o ∧ (∀ n, n < N → b n = a n) ∧ -(2 : ℤ) ^ (2 * N + 7) ≤ d ∧
      Nat.size d.natAbs = 2 * N + 7 := by
  obtain ⟨c, hc⟩ := CollatzItinerary.exists_orbit_of_itinerary a
  let r := (c 0).appr (N + 2)
  have hrdvd : (2 : ℤ_[2]) ^ (N + 2) ∣ c 0 - r :=
    Ideal.mem_span_singleton.mp (PadicInt.appr_spec (N + 2) (c 0))
  obtain ⟨w, hw⟩ := hrdvd
  have hr : Odd r := by
    apply Nat.not_even_iff_odd.mp
    intro heven
    obtain ⟨u, hu⟩ := even_iff_two_dvd.mp heven
    have hdvd : (2 : ℤ_[2]) ∣ c 0 := by
      refine ⟨(u : ℤ_[2]) + 2 ^ (N + 1) * w, ?_⟩
      have hu' : (r : ℤ_[2]) = 2 * u := by exact_mod_cast hu
      rw [hu', show N + 2 = (N + 1) + 1 by omega, pow_succ] at hw
      linear_combination hw
    have hnorm : ‖c 0‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd]
      exact hdvd
    rw [(norm_opposite_center c a hc 0).2 ha] at hnorm
    exact lt_irrefl _ hnorm
  obtain ⟨d, y, hd, hodd, hy, ⟨z, hz⟩, hbound, hheight⟩ :=
    negative_square_near_height r (N + 2) hr ((c 0).appr_lt (N + 2))
  obtain ⟨o, b, h0, ho⟩ := exists_orbit 3 1 (by decide) (by decide) y
  have hroot : o 0 ^ 2 = d := by rwa [h0]
  refine ⟨d, o, b, hd, hodd, ho, hroot, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact not_isRat_of_negative_square hd hroot
      (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b ho h)
  · have hp := orbit_prefix_congr (N + 2) 3 o c b a (z - w) ho (fun n _ => hc n)
      (by rw [h0]; linear_combination hz - hw)
    exact fun n hn => hp n (by omega)
  · convert hbound using 1 <;> congr 2 <;> omega
  · convert hheight using 1 <;> omega

/-- Every finite parity prefix starting with one occurs on an injective
original orbit at a square root of a negative odd integer. The radicand varies
with the prefix; there is no assertion about a single infinite itinerary. -/
@[blueprint (title := "Every finite odd parity prefix occurs on an original imaginary quadratic orbit")]
theorem exists_negative_quadratic_prefix (a : ℕ → Bool) (ha : a 0 = true) (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      Injective o ∧ (∀ n, n < N → b n = a n) ∧ -(2 : ℤ) ^ (2 * N + 7) ≤ d := by
  obtain ⟨d, o, b, hd, hodd, ho, hx, hi, hp, hbound, _⟩ :=
    exists_negative_quadratic_prefix_height a ha N
  exact ⟨d, o, b, hd, hodd, ho, hx, hi, hp, hbound⟩

/-- Height-refined positive-norm realization of a finite parity prefix. -/
theorem exists_positive_norm_prefix_height (a : ℕ → Bool) (ha : a 0 = true) (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧ (∀ n, n < N → b n = a n) ∧
      Nat.size d.natAbs = 2 * N + 7 ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) := by
  obtain ⟨d, o, b, hd, hodd, ho, hx, hi, hp, _, hheight⟩ :=
    exists_negative_quadratic_prefix_height a ha N
  refine ⟨d, o, b, hd, hodd, ho, hx, ?_, hi, hp, hheight,
    normCarry_pos_of_negative d hd o b ho hx⟩
  refine ⟨X ^ 2 - C d, X_pow_sub_C_ne_zero (by norm_num) _, ?_⟩
  simp [hx]

/-- All full original norms are positive in the finite realization. Thus
positivity, exact run valuations, and the center-switch identities cannot
exclude a finite pattern uniformly in the defining quadratic. -/
@[blueprint (title := "Arbitrary finite run patterns coexist with positive original quadratic norm carries")]
theorem exists_positive_norm_prefix (a : ℕ → Bool) (ha : a 0 = true) (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧ (∀ n, n < N → b n = a n) ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) := by
  obtain ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp, _, hpos⟩ :=
    exists_positive_norm_prefix_height a ha N
  exact ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp, hpos⟩

theorem zeroOneCount_prefix_congr (a b : ℕ → Bool) (N : ℕ)
    (h : ∀ n, n < N + 1 → a n = b n) : zeroOneCount a N = zeroOneCount b N := by
  unfold zeroOneCount
  congr 1
  apply filter_congr
  intro n hn
  rw [h n (by have := mem_range.mp hn; omega),
    h (n + 1) (by have := mem_range.mp hn; omega)]

/-- The realized geometric prefix has radicand bit length exactly `2N+9`. -/
theorem geometric_prefix_realized_height (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧
      (∀ n, n < N + 1 → b n = CollatzTransitionBalanced.geometric n) ∧
      zeroOneCount b N = zeroOneCount CollatzTransitionBalanced.geometric N ∧
      Nat.size d.natAbs = 2 * N + 9 ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) := by
  obtain ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp, hheight, hpos⟩ :=
    exists_positive_norm_prefix_height CollatzTransitionBalanced.geometric (by decide) (N + 1)
  refine ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp,
    zeroOneCount_prefix_congr b _ N hp, ?_, hpos⟩
  omega

/-- The geometric control survives every finite test on original quadratic
orbits, even with positive full norms. Its radicand changes with the horizon. -/
@[blueprint (title := "Every finite geometric itinerary is realized by a positive-norm quadratic orbit")]
theorem geometric_prefix_realized (N : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧
      (∀ n, n < N + 1 → b n = CollatzTransitionBalanced.geometric n) ∧
      zeroOneCount b N = zeroOneCount CollatzTransitionBalanced.geometric N ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) := by
  obtain ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp, hc, _, hpos⟩ :=
    geometric_prefix_realized_height N
  exact ⟨d, o, b, hd, hodd, ho, hx, halg, hi, hp, hc, hpos⟩

/-- A polynomial transition bound cannot have constants uniform over original
negative quadratic radicands. This leaves all orbit-dependent constants open. -/
@[blueprint (title := "Polynomial transition constants must depend on the original quadratic seed")]
theorem no_uniform_quadratic_transition_bound (D L C : ℕ) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (N : ℕ),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) ∧
      L + C * (zeroOneCount b N + 1) ^ D < N := by
  obtain ⟨N, hN⟩ := CollatzTransitionBalanced.no_polynomial_transition_bound_geometric D L C
  obtain ⟨d, o, b, hd, hodd, ho, hx, halg, hi, _, hc, hpos⟩ := geometric_prefix_realized N
  refine ⟨d, o, b, N, hd, hodd, ho, hx, halg, hi, hpos, ?_⟩
  rwa [hc]

/-- The finite geometric family defeats every height-augmented uniform
transition estimate whose linear height coefficient is strictly below one
half. At slope one half the exact height `2N+9` absorbs the whole horizon, so
this family ceases to test a fixed-seed estimate. -/
@[blueprint (title := "Finite quadratic controls force a half-height threshold")]
theorem no_subhalf_height_quadratic_transition_bound
    (D L C A B : ℕ) (hAB : 2 * A < B) :
    ∃ (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (N : ℕ),
      d < 0 ∧ Odd d ∧ IsOrbit (3 : ℤ_[2]) 1 o b ∧ o 0 ^ 2 = d ∧
      IsAlgebraic ℤ (o 0) ∧ Injective o ∧
      (∀ h : ℤ, ∀ k, 0 < normCarry d h b (k + 2)) ∧
      A * Nat.size d.natAbs + B * (L + C * (zeroOneCount b N + 1) ^ D) < B * N := by
  obtain ⟨N, hN⟩ := CollatzTransitionBalanced.no_polynomial_transition_bound_geometric
    D (9 * A + B * L) (B * C)
  obtain ⟨d, o, b, hd, hodd, ho, hx, halg, hi, _, hc, hheight, hpos⟩ :=
    geometric_prefix_realized_height N
  refine ⟨d, o, b, N, hd, hodd, ho, hx, halg, hi, hpos, ?_⟩
  rw [hheight, hc]
  have hscale : (2 * A + 1) * N ≤ B * N :=
    Nat.mul_le_mul_right N (by omega)
  calc
    A * (2 * N + 9) + B * (L + C * (zeroOneCount CollatzTransitionBalanced.geometric N + 1) ^ D) =
        2 * A * N + ((9 * A + B * L) + (B * C) *
          (zeroOneCount CollatzTransitionBalanced.geometric N + 1) ^ D) := by ring
    _ < 2 * A * N + N := Nat.add_lt_add_left hN _
    _ = (2 * A + 1) * N := by ring
    _ ≤ B * N := hscale

end NormalNumbers.ConjugateDrift.CollatzQuadraticPrefixes
