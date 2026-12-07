/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzTransitionBalanced

/-!
# Original quadratic norms at run boundaries

Keep the original annihilator `X²-d`, the cumulative odd count, and both centers
`o n` and `o n + 1`. Unlike a reset carrier, these quantities come directly from
the original orbit. This is the full quadratic residual, not the coefficient-
truncated convolution `carrySum` from `CollatzCarry`.
-/

namespace NormalNumbers.ConjugateDrift.CollatzOriginalNorm

open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzStammer
open NormalNumbers.ConjugateDrift.CollatzCarry

/-- The numerator of the original quadratic residual, with an integral center. -/
def normNumer (d h : ℤ) (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ((sc b n : ℤ) + h * 2 ^ n) ^ 2 - d * 3 ^ (2 * ones b 0 n)

/-- The integral norm carry. Exact divisibility is proved on an actual quadratic orbit. -/
def normCarry (d h : ℤ) (b : ℕ → Bool) (n : ℕ) : ℤ :=
  normNumer d h b n / 2 ^ (n + 1)

/-- Factoring at the original root retains all dyadic and ternary factors. -/
theorem normNumer_factor (d h : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    (normNumer d h b (k + 2) : ℤ_[2]) =
      2 ^ (k + 3) * (o (k + 2) + h) *
        (2 ^ (k + 1) * (o (k + 2) + h) - 3 ^ ones b 0 (k + 2) * o 0) := by
  have hs := sc_affine o b horb (k + 2)
  have he : (sc b (k + 2) : ℤ_[2]) =
      2 ^ (k + 2) * o (k + 2) - 3 ^ ones b 0 (k + 2) * o 0 := by
    linear_combination -hs
  simp only [normNumer, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_mul, Int.cast_ofNat]
  rw [he, ← hroot, pow_mul', pow_add (2 : ℤ_[2]) k 2,
    pow_add (2 : ℤ_[2]) k 3, pow_add (2 : ℤ_[2]) k 1]
  ring

theorem normNumer_dvd (d h : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    (2 : ℤ) ^ (k + 3) ∣ normNumer d h b (k + 2) := by
  apply int_dvd_of_padic
  rw [normNumer_factor d h o b horb hroot k]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

theorem normCarry_cast (d h : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    (normCarry d h b (k + 2) : ℤ_[2]) = (o (k + 2) + h) *
      (2 ^ (k + 1) * (o (k + 2) + h) - 3 ^ ones b 0 (k + 2) * o 0) := by
  have he := Int.mul_ediv_cancel' (normNumer_dvd d h o b horb hroot k)
  have hc := congrArg (Int.cast : ℤ → ℤ_[2]) he
  push_cast at hc
  rw [normNumer_factor d h o b horb hroot k] at hc
  apply mul_left_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℤ_[2]) ≠ 0))
  simpa only [normCarry, show k + 2 + 1 = k + 3 by omega, mul_assoc] using hc

theorem root_norm_one (d : ℤ) (hd : Odd d) (x : ℤ_[2]) (hx : x ^ 2 = d) :
    ‖x‖ = 1 := by
  have hh := congrArg norm hx
  rw [norm_pow, norm_int_eq_one_of_odd hd] at hh
  nlinarith [norm_nonneg x]

/-- The other conjugate factor is always a unit after time two. -/
theorem conjugate_factor_norm (d h : ℤ) (hd : Odd d)
    (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    ‖2 ^ (k + 1) * (o (k + 2) + h) - 3 ^ ones b 0 (k + 2) * o 0‖ = 1 := by
  have hunit : ‖(3 : ℤ_[2]) ^ ones b 0 (k + 2) * o 0‖ = 1 := by
    rw [norm_mul, norm_three_pow, root_norm_one d hd _ hroot, one_mul]
  have hsmall : ‖(2 : ℤ_[2]) ^ (k + 1) * (o (k + 2) + h)‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    refine ⟨2 ^ k * (o (k + 2) + h), ?_⟩
    rw [pow_succ]
    ring
  rw [sub_eq_add_neg, PadicInt.norm_add_eq_max_of_ne]
  · rw [norm_neg, hunit, max_eq_right hsmall.le]
  · rw [norm_neg, hunit]
    exact ne_of_lt hsmall

/-- The two integral norm carries recover the exact 2-adic sizes of the two run centers. -/
@[blueprint (title := "Original quadratic norm carries preserve the run-center valuation")]
theorem norm_normCarry (d h : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    ‖(normCarry d h b (k + 2) : ℤ_[2])‖ = ‖o (k + 2) + h‖ := by
  rw [normCarry_cast d h o b horb hroot k, norm_mul,
    conjugate_factor_norm d h hd o b hroot k, mul_one]

/-- A zero step has an odd shifted center; a one step has an odd unshifted center. -/
theorem norm_opposite_center (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (n : ℕ) :
    (b n = false → ‖o n + 1‖ = 1) ∧ (b n = true → ‖o n‖ = 1) := by
  have hhalf : ∀ z : ℤ_[2], ‖2 * z‖ < 1 := fun z => by
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact ⟨z, rfl⟩
  constructor
  · intro hb
    have hs := horb n
    simp only [hb, Bool.false_eq_true, if_false] at hs
    have hlt : ‖o n‖ < 1 := hs ▸ hhalf (o (n + 1))
    rw [PadicInt.norm_add_eq_max_of_ne (by simpa using ne_of_lt hlt), norm_one,
      max_eq_right hlt.le]
  · intro hb
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp ?_)
    intro hlt
    have hm : ‖(3 : ℤ_[2]) * o n‖ < 1 := by
      have h3 := norm_three_pow 1
      simp only [pow_one] at h3
      rwa [norm_mul, h3, one_mul]
    have hs := horb n
    simp only [hb, if_true] at hs
    have hh : ‖(3 : ℤ_[2]) * o n + 1‖ = 1 := by
      rw [PadicInt.norm_add_eq_max_of_ne (by simpa using ne_of_lt hm), norm_one,
        max_eq_right hm.le]
    have := hhalf (o (n + 1))
    rw [hs, hh] at this
    exact lt_irrefl _ this

theorem orbit_zero_run (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (n L : ℕ)
    (hrun : ∀ j < L, b (n + j) = false) :
    2 ^ L * o (n + L) = o n := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (fun j hj => hrun j (by omega))
    have hs := horb (n + L)
    simp only [hrun L (by omega), Bool.false_eq_true, if_false] at hs
    rw [show n + (L + 1) = n + L + 1 by omega, pow_succ, mul_assoc, hs, ih]

theorem orbit_one_run (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (n L : ℕ)
    (hrun : ∀ j < L, b (n + j) = true) :
    2 ^ L * (o (n + L) + 1) = 3 ^ L * (o n + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (fun j hj => hrun j (by omega))
    have hs := horb (n + L)
    simp only [hrun L (by omega), if_true] at hs
    rw [show n + (L + 1) = n + L + 1 by omega, pow_succ, pow_succ]
    linear_combination (2 : ℤ_[2]) ^ L * hs + 3 * ih

/-- At a completed constant run the corresponding original norm carry has
exactly that run length as its dyadic valuation, including both bits. -/
@[blueprint (title := "Original quadratic norm valuation equals the complete parity-run length")]
theorem normCarry_run_length (d : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k L : ℕ) (a : Bool) (hrun : ∀ j < L, b (k + 2 + j) = a)
    (hend : b (k + 2 + L) = !a) :
    ‖(normCarry d (a.toNat : ℤ) b (k + 2) : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ L := by
  rw [norm_normCarry d _ hd o b horb hroot k]
  cases a
  · simp only [Bool.toNat_false, Nat.cast_zero, Int.cast_zero, add_zero]
    have hh := congrArg norm (orbit_zero_run o b horb (k + 2) L hrun)
    rw [norm_mul, CollatzSubspace.norm_two_pow',
      (norm_opposite_center o b horb _).2 hend, mul_one] at hh
    exact hh.symm
  · simp only [Bool.toNat_true, Nat.cast_one, Int.cast_one]
    have hh := congrArg norm (orbit_one_run o b horb (k + 2) L hrun)
    rw [norm_mul, norm_mul, CollatzSubspace.norm_two_pow', norm_three_pow,
      (norm_opposite_center o b horb _).1 hend, mul_one, one_mul] at hh
    exact hh.symm

/-- On an irrational original orbit these full residuals never vanish. This does
not assert nonvanishing of the coefficient-truncated convolution carry. -/
@[blueprint (title := "Original quadratic norm carries never vanish on irrational orbits")]
theorem normCarry_ne_zero (d h : ℤ) (hd : Odd d) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (hirr : ¬ CollatzRational.IsRat (o 0)) (k : ℕ) : normCarry d h b (k + 2) ≠ 0 := by
  intro hz
  have hn := norm_normCarry d h hd o b horb hroot k
  rw [hz, Int.cast_zero, norm_zero, eq_comm, norm_eq_zero] at hn
  apply hirr
  refine ⟨3 ^ ones b 0 (k + 2), -2 ^ (k + 2) * h - sc b (k + 2), by positivity, ?_⟩
  have hs := sc_affine o b horb (k + 2)
  push_cast
  linear_combination -hs + (2 : ℤ_[2]) ^ (k + 2) * hn

/-- The original sqrt(17) case has both exact run valuations and no zero norm carry. -/
@[blueprint (title := "Both sqrt(17) itineraries have nonzero original norm carries with exact run valuation")]
theorem sqrt_seventeen_run_norm (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = 17)
    (k L : ℕ) (a : Bool) (hrun : ∀ j < L, b (k + 2 + j) = a)
    (hend : b (k + 2 + L) = !a) :
    normCarry 17 (a.toNat : ℤ) b (k + 2) ≠ 0 ∧
    ‖(normCarry 17 (a.toNat : ℤ) b (k + 2) : ℤ_[2])‖ = ((2 : ℝ)⁻¹) ^ L := by
  exact ⟨normCarry_ne_zero 17 _ (by decide) o b horb hroot
    (CollatzRational.not_isRat_of_sq_eq_seventeen hroot) k,
    normCarry_run_length 17 (by decide) o b horb hroot k L a hrun hend⟩

theorem normNumer_zero_step (d : ℤ) (b : ℕ → Bool) (n : ℕ) (hb : b n = false) :
    normNumer d 0 b (n + 1) = normNumer d 0 b n := by
  simp [normNumer, sc, ones_zero_succ, hb]

theorem normNumer_one_step (d : ℤ) (b : ℕ → Bool) (n : ℕ) (hb : b n = true) :
    normNumer d 1 b (n + 1) = 9 * normNumer d 1 b n := by
  simp only [normNumer, sc, hb, if_true, ones_zero_succ, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]
  simp only [Nat.mul_add, pow_add, pow_succ]
  ring

/-- Along a zero step, the original unshifted norm carry halves exactly. -/
theorem normCarry_zero_step (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k : ℕ) (hb : b (k + 2) = false) :
    2 * normCarry d 0 b (k + 3) = normCarry d 0 b (k + 2) := by
  have hcur := Int.mul_ediv_cancel' (normNumer_dvd d 0 o b horb hroot k)
  have hnext := Int.mul_ediv_cancel' (normNumer_dvd d 0 o b horb hroot (k + 1))
  change 2 ^ (k + 3) * normCarry d 0 b (k + 2) = normNumer d 0 b (k + 2) at hcur
  change 2 ^ (k + 4) * normCarry d 0 b (k + 3) = normNumer d 0 b (k + 3) at hnext
  rw [show k + 3 = (k + 2) + 1 by omega, normNumer_zero_step d b (k + 2) hb] at hnext
  rw [show k + 4 = (k + 3) + 1 by omega, pow_succ] at hnext
  apply mul_left_cancel₀ (pow_ne_zero (k + 3) (by norm_num : (2 : ℤ) ≠ 0))
  linear_combination hnext - hcur

/-- Along a one step, the original shifted norm carry scales by exactly 9/2. -/
theorem normCarry_one_step (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k : ℕ) (hb : b (k + 2) = true) :
    2 * normCarry d 1 b (k + 3) = 9 * normCarry d 1 b (k + 2) := by
  have hcur := Int.mul_ediv_cancel' (normNumer_dvd d 1 o b horb hroot k)
  have hnext := Int.mul_ediv_cancel' (normNumer_dvd d 1 o b horb hroot (k + 1))
  change 2 ^ (k + 3) * normCarry d 1 b (k + 2) = normNumer d 1 b (k + 2) at hcur
  change 2 ^ (k + 4) * normCarry d 1 b (k + 3) = normNumer d 1 b (k + 3) at hnext
  rw [show k + 3 = (k + 2) + 1 by omega, normNumer_one_step d b (k + 2) hb] at hnext
  rw [show k + 4 = (k + 3) + 1 by omega, pow_succ] at hnext
  apply mul_left_cancel₀ (pow_ne_zero (k + 3) (by norm_num : (2 : ℤ) ≠ 0))
  linear_combination hnext - 9 * hcur

/-- A whole zero run preserves its unshifted carry after multiplying by its exact dyadic length. -/
theorem normCarry_zero_run (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k L : ℕ) (hrun : ∀ j < L, b (k + 2 + j) = false) :
    2 ^ L * normCarry d 0 b (k + 2 + L) = normCarry d 0 b (k + 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (fun j hj => hrun j (by omega))
    have hb : b (k + L + 2) = false := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun L (by omega)
    have hs := normCarry_zero_step d o b horb hroot (k + L) hb
    have hs' : 2 * normCarry d 0 b (k + 2 + (L + 1)) = normCarry d 0 b (k + 2 + L) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    rw [pow_succ]
    linear_combination (2 : ℤ) ^ L * hs' + ih

/-- A whole one run retains exactly the factor `9^L`; the odd depth is not reset. -/
@[blueprint (title := "Original quadratic run jumps retain the full dyadic and ternary factors")]
theorem normCarry_one_run (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k L : ℕ) (hrun : ∀ j < L, b (k + 2 + j) = true) :
    2 ^ L * normCarry d 1 b (k + 2 + L) = 9 ^ L * normCarry d 1 b (k + 2) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih := ih (fun j hj => hrun j (by omega))
    have hb : b (k + L + 2) = true := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrun L (by omega)
    have hs := normCarry_one_step d o b horb hroot (k + L) hb
    have hs' : 2 * normCarry d 1 b (k + 2 + (L + 1)) = 9 * normCarry d 1 b (k + 2 + L) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    rw [pow_succ, pow_succ]
    linear_combination (2 : ℤ) ^ L * hs' + 9 * ih

/-- Every nonempty odd history has a numerator prime to three. -/
theorem sc_coprime_three (b : ℕ → Bool) (n : ℕ) (ht : 0 < ones b 0 n) :
    Nat.Coprime (sc b n) 3 := by
  induction n with
  | zero => simp [ones_self] at ht
  | succ n ih =>
    cases hb : b n
    · simp only [ones_zero_succ, hb, Bool.false_eq_true, if_false, add_zero] at ht
      simpa [sc, hb] using ih ht
    · simp only [sc, hb, if_true, Nat.coprime_mul_left_add_left]
      exact (by decide : Nat.Coprime 2 3).pow_left n

theorem normNumer_not_dvd_three (d : ℤ) (b : ℕ → Bool) (n : ℕ)
    (ht : 0 < ones b 0 n) : ¬ (3 : ℤ) ∣ normNumer d 0 b n := by
  have hp : Prime (3 : ℤ) := by norm_num
  have hsc : ¬ (3 : ℤ) ∣ (sc b n : ℤ) := by
    exact_mod_cast (Nat.prime_three.coprime_iff_not_dvd.mp (sc_coprime_three b n ht).symm)
  have hpow : (3 : ℤ) ∣ 3 ^ (2 * ones b 0 n) := dvd_pow_self _ (by omega)
  intro h
  have hh := dvd_add h (dvd_mul_of_dvd_right hpow d)
  simp only [normNumer, zero_mul, add_zero, sub_add_cancel] at hh
  exact hsc (hp.dvd_of_dvd_pow hh)

theorem den_div_three_pow (a : ℤ) (m : ℕ) (ha : ¬ (3 : ℤ) ∣ a) :
    ((a : ℚ) / 3 ^ m).den = 3 ^ m := by
  have hcop : Nat.Coprime a.natAbs (3 ^ m : ℤ).natAbs := by
    rw [Int.natAbs_pow]
    change Nat.Coprime a.natAbs (3 ^ m)
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    exact ha (Int.natCast_dvd.mpr h)
  have hh := Rat.den_div_eq_of_coprime (by positivity : (0 : ℤ) < 3 ^ m) hcop
  push_cast at hh
  exact_mod_cast hh

/-- Even at actual quadratic run boundaries, dyadic normalization leaves the
full denominator `3^(2*t)`, where `t` counts odd steps, not runs. -/
@[blueprint (title := "Original quadratic norm carries retain the full odd-depth denominator")]
theorem normCarry_ternary_den (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d)
    (k : ℕ) (ht : 0 < ones b 0 (k + 2)) :
    ((normCarry d 0 b (k + 2) : ℚ) / 3 ^ (2 * ones b 0 (k + 2))).den =
      3 ^ (2 * ones b 0 (k + 2)) := by
  apply den_div_three_pow
  intro h
  apply normNumer_not_dvd_three d b (k + 2) ht
  have he := Int.mul_ediv_cancel' (normNumer_dvd d 0 o b horb hroot k)
  change 2 ^ (k + 3) * normCarry d 0 b (k + 2) = normNumer d 0 b (k + 2) at he
  rw [← he]
  exact dvd_mul_of_dvd_right h _

/-- Switching centers adds the original affine numerator and its exact dyadic offset. -/
@[blueprint (title := "The two original quadratic norm carries retain the affine coupling")]
theorem normCarry_center_difference (d : ℤ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hroot : o 0 ^ 2 = d) (k : ℕ) :
    normCarry d 1 b (k + 2) - normCarry d 0 b (k + 2) = sc b (k + 2) + 2 ^ (k + 1) := by
  apply Int.cast_injective (α := ℤ_[2])
  push_cast
  rw [normCarry_cast d 1 o b horb hroot k, normCarry_cast d 0 o b horb hroot k]
  have hs := sc_affine o b horb (k + 2)
  rw [show k + 2 = (k + 1) + 1 by omega, pow_succ] at hs
  push_cast
  linear_combination hs

/-- The geometric marginal control fails the fixed original sqrt(17) congruence already at time 3. -/
theorem geometric_norm_obstruction :
    ¬ (2 : ℤ) ^ 4 ∣ normNumer 17 0 CollatzTransitionBalanced.geometric 3 := by
  decide +kernel

/-- This only excludes sqrt(17) as the original seed of the geometric itinerary;
it makes no claim about other annihilators. -/
theorem not_sqrt_seventeen_geometric (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o CollatzTransitionBalanced.geometric) : o 0 ^ 2 ≠ 17 := by
  intro hroot
  exact geometric_norm_obstruction (normNumer_dvd 17 0 o _ horb hroot 1)

/-- A rational periodic control also has the norm/run relation: at time two its
one-centered carry is 2, corresponding to its one-step run of ones. -/
theorem periodic_norm_control :
    normCarry 1 1 (fun n => decide (n % 2 = 0)) 2 = 2 := by
  decide +kernel

end NormalNumbers.ConjugateDrift.CollatzOriginalNorm
