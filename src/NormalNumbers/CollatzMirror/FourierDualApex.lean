/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Deep points of the dual walk have well-defined, separated apexes (integrality)

Lane G, lap 3.  Ingredient (3) of the plan for `DeepDecay` (`FourierDualWalk.lean`).

Along the dual walk started at a phase `θ` (the signed fractional part of an admissible point),
the phase at the lattice point `(a, b)` of the forward cone is the exact real `θ 9^a 2^b`
reduced mod `1` (`cosW_eq_cosF`).  A point is *deep* (at tolerance `η`) when
`θ 9^a 2^b = K + δ` with `K ∈ ℤ \ {0}` and `|δ| ≤ η`.  Its **apex** is
`(a - v₉(K), b - v₂(K))`, `v₉ = ⌊v₃/2⌋`: going back by `9^{v₉(K)} 2^{v₂(K)}` keeps the phase an
integer plus a smaller error, and no further.

This file replaces Tao's Lemma 7.4 (black set = separated triangles) inside the forward cone by
integrality:

* `deep_forward`: if `(a + A, b + B)` is deep with integer `K'` and `(9^A 2^B + 1) η < 1`, then
  `K' = 9^A 2^B K`;
* `deep_corner`: if `(a, b + C)` and `(a + A, b)` are deep (integers `K₁`, `K₂`) and
  `(9^A + 2^C) η < 1`, then `9^A K₁ = 2^C K₂` (both reach the corner `(a + A, b + C)`);
* `apex_eq_of_forward`, `apex_eq_of_corner`: in both cases the apexes coincide.

So two deep points with different apexes are far apart: `9^{|Δa|} 2^{|Δb|} ≥ 1/η - 1` (one in
the forward cone of the other) or `max(9^{|Δa|}, 2^{|Δb|}) ≥ 1/(2η)` (`apex_far`).  With
`η = ε e^{-s'}`, apexes of depth-`s'` points are `≳ s'/2` apart in potential.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

/-- The phase of the dual walk at the lattice point `(a, b)` of the forward cone of `θ`. -/
noncomputable def conePhase (θ : ℝ) (a b : ℕ) : ℝ := θ * 9 ^ a * 2 ^ b

/-- `(a, b)` is deep at tolerance `η`, with integer part `K ≠ 0`. -/
def DeepAt (θ η : ℝ) (a b : ℕ) (K : ℤ) : Prop :=
  K ≠ 0 ∧ |conePhase θ a b - K| ≤ η

/-- An integer of absolute value less than `1` vanishes (real form). -/
theorem int_eq_zero_of_abs_lt_one {k : ℤ} (h : |(k : ℝ)| < 1) : k = 0 := by
  have h' : |k| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp h'

theorem conePhase_add (θ : ℝ) (a b A B : ℕ) :
    conePhase θ (a + A) (b + B) = 9 ^ A * 2 ^ B * conePhase θ a b := by
  unfold conePhase
  rw [pow_add, pow_add]
  ring

/-- **Forward cone**: the integer part is multiplied by `9^A 2^B`. -/
theorem deep_forward {θ η : ℝ} {a b A B : ℕ} {K K' : ℤ} (h1 : DeepAt θ η a b K)
    (h2 : DeepAt θ η (a + A) (b + B) K') (hη : ((9 : ℝ) ^ A * 2 ^ B + 1) * η < 1) :
    K' = 9 ^ A * 2 ^ B * K := by
  have hk := int_eq_zero_of_abs_lt_one (k := K' - 9 ^ A * 2 ^ B * K) ?_
  · linarith
  have e : ((K' - 9 ^ A * 2 ^ B * K : ℤ) : ℝ) =
      -(conePhase θ (a + A) (b + B) - K') + 9 ^ A * 2 ^ B * (conePhase θ a b - K) := by
    rw [conePhase_add]
    push_cast
    ring
  rw [e]
  have hp : (0 : ℝ) ≤ 9 ^ A * 2 ^ B := by positivity
  calc |-(conePhase θ (a + A) (b + B) - K') + 9 ^ A * 2 ^ B * (conePhase θ a b - K)|
      ≤ |conePhase θ (a + A) (b + B) - K'| + 9 ^ A * 2 ^ B * |conePhase θ a b - K| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_nonneg hp]
    _ ≤ η + 9 ^ A * 2 ^ B * η := by
        gcongr
        · exact h2.2
        · exact h1.2
    _ = ((9 : ℝ) ^ A * 2 ^ B + 1) * η := by ring
    _ < 1 := hη

/-- **Corner**: two deep points reaching a common corner have proportional integer parts. -/
theorem deep_corner {θ η : ℝ} {a b A C : ℕ} {K₁ K₂ : ℤ} (h1 : DeepAt θ η a (b + C) K₁)
    (h2 : DeepAt θ η (a + A) b K₂) (hη : ((9 : ℝ) ^ A + 2 ^ C) * η < 1) :
    9 ^ A * K₁ = 2 ^ C * K₂ := by
  have hk := int_eq_zero_of_abs_lt_one (k := 9 ^ A * K₁ - 2 ^ C * K₂) ?_
  · linarith
  have hc : 9 ^ A * conePhase θ a (b + C) = 2 ^ C * conePhase θ (a + A) b := by
    unfold conePhase
    rw [pow_add, pow_add]
    ring
  have e : ((9 ^ A * K₁ - 2 ^ C * K₂ : ℤ) : ℝ) =
      -(9 ^ A * (conePhase θ a (b + C) - K₁)) + 2 ^ C * (conePhase θ (a + A) b - K₂) := by
    push_cast
    linear_combination hc
  rw [e]
  have hp9 : (0 : ℝ) ≤ 9 ^ A := by positivity
  have hp2 : (0 : ℝ) ≤ 2 ^ C := by positivity
  calc |-(9 ^ A * (conePhase θ a (b + C) - K₁)) + 2 ^ C * (conePhase θ (a + A) b - K₂)|
      ≤ 9 ^ A * |conePhase θ a (b + C) - K₁| + 2 ^ C * |conePhase θ (a + A) b - K₂| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hp9, abs_of_nonneg hp2]
    _ ≤ 9 ^ A * η + 2 ^ C * η := by
        gcongr
        · exact h1.2
        · exact h2.2
    _ = ((9 : ℝ) ^ A + 2 ^ C) * η := by ring
    _ < 1 := hη

/-- The `9`-adic valuation used for apexes: `⌊v₃(K)/2⌋`. -/
noncomputable def v9 (K : ℤ) : ℕ := padicValInt 3 K / 2

/-- The `2`-adic valuation used for apexes. -/
noncomputable def v2 (K : ℤ) : ℕ := padicValInt 2 K

/-- The apex of a deep point `(a, b)` with integer part `K`. -/
noncomputable def apex (a b : ℕ) (K : ℤ) : ℤ × ℤ := ((a : ℤ) - v9 K, (b : ℤ) - v2 K)

theorem padicValInt_three_pow_mul {A B : ℕ} {K : ℤ} (hK : K ≠ 0) :
    padicValInt 3 (9 ^ A * 2 ^ B * K) = 2 * A + padicValInt 3 K := by
  have h9 : (9 : ℤ) ^ A ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℤ) ^ B ≠ 0 := pow_ne_zero _ (by norm_num)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValInt.mul (mul_ne_zero h9 h2) hK, padicValInt.mul h9 h2]
  have e9 : padicValInt 3 ((9 : ℤ) ^ A) = 2 * A := by
    rw [show (9 : ℤ) ^ A = ((3 ^ (2 * A) : ℕ) : ℤ) by rw [Nat.cast_pow, pow_mul]; norm_num,
      padicValInt.of_nat, padicValNat.prime_pow]
  have e2 : padicValInt 3 ((2 : ℤ) ^ B) = 0 := by
    rw [padicValInt.eq_zero_of_not_dvd]
    intro h
    have := Int.Prime.dvd_pow' Nat.prime_three h
    norm_num at this
  rw [e9, e2, add_zero]

theorem padicValInt_two_pow_mul {A B : ℕ} {K : ℤ} (hK : K ≠ 0) :
    padicValInt 2 (9 ^ A * 2 ^ B * K) = B + padicValInt 2 K := by
  have h9 : (9 : ℤ) ^ A ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℤ) ^ B ≠ 0 := pow_ne_zero _ (by norm_num)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul (mul_ne_zero h9 h2) hK, padicValInt.mul h9 h2]
  have e9 : padicValInt 2 ((9 : ℤ) ^ A) = 0 := by
    rw [padicValInt.eq_zero_of_not_dvd]
    intro h
    have := Int.Prime.dvd_pow' Nat.prime_two h
    norm_num at this
  have e2 : padicValInt 2 ((2 : ℤ) ^ B) = B := by
    rw [show (2 : ℤ) ^ B = ((2 ^ B : ℕ) : ℤ) by norm_num, padicValInt.of_nat,
      padicValNat.prime_pow]
  rw [e9, e2, zero_add]

/-- **Apexes agree along the forward cone.** -/
theorem apex_eq_of_forward {θ η : ℝ} {a b A B : ℕ} {K K' : ℤ} (h1 : DeepAt θ η a b K)
    (h2 : DeepAt θ η (a + A) (b + B) K') (hη : ((9 : ℝ) ^ A * 2 ^ B + 1) * η < 1) :
    apex (a + A) (b + B) K' = apex a b K := by
  have hK' := deep_forward h1 h2 hη
  subst hK'
  have : (2 * A + padicValInt 3 K) / 2 = A + padicValInt 3 K / 2 := by omega
  unfold apex v9 v2
  rw [padicValInt_three_pow_mul h1.1, padicValInt_two_pow_mul h1.1, this]
  simp only [Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- **Apexes agree through a common corner.** -/
theorem apex_eq_of_corner {θ η : ℝ} {a b A C : ℕ} {K₁ K₂ : ℤ} (h1 : DeepAt θ η a (b + C) K₁)
    (h2 : DeepAt θ η (a + A) b K₂) (hη : ((9 : ℝ) ^ A + 2 ^ C) * η < 1) :
    apex a (b + C) K₁ = apex (a + A) b K₂ := by
  have hrel := deep_corner h1 h2 hη
  have hrel' : (9 : ℤ) ^ A * 2 ^ 0 * K₁ = 9 ^ 0 * 2 ^ C * K₂ := by simpa using hrel
  have e3 := padicValInt_three_pow_mul (A := A) (B := 0) h1.1
  have e3' := padicValInt_three_pow_mul (A := 0) (B := C) h2.1
  have e2 := padicValInt_two_pow_mul (A := A) (B := 0) h1.1
  have e2' := padicValInt_two_pow_mul (A := 0) (B := C) h2.1
  rw [hrel'] at e3 e2
  rw [e3'] at e3
  rw [e2'] at e2
  unfold apex v9 v2
  have h3 : padicValInt 3 K₂ / 2 = A + padicValInt 3 K₁ / 2 := by omega
  rw [h3, show padicValInt 2 K₁ = C + padicValInt 2 K₂ by omega]
  simp only [Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- **Separation**: deep points with different apexes are far apart.  If `(a₂, b₂)` lies to
the right of `(a₁, b₁)` (`a₁ ≤ a₂`), then either it lies in the forward cone and
`9^{a₂-a₁} 2^{b₂-b₁} ≥ 1/η - 1`, or below it and `max(9^{a₂-a₁}, 2^{b₁-b₂}) ≥ 1/(2η)`. -/
theorem apex_far {θ η : ℝ} {a₁ b₁ a₂ b₂ : ℕ} {K₁ K₂ : ℤ}
    (h1 : DeepAt θ η a₁ b₁ K₁) (h2 : DeepAt θ η a₂ b₂ K₂) (ha : a₁ ≤ a₂)
    (hne : apex a₁ b₁ K₁ ≠ apex a₂ b₂ K₂) :
    (b₁ ≤ b₂ ∧ 1 ≤ ((9 : ℝ) ^ (a₂ - a₁) * 2 ^ (b₂ - b₁) + 1) * η) ∨
      (b₂ < b₁ ∧ 1 ≤ ((9 : ℝ) ^ (a₂ - a₁) + 2 ^ (b₁ - b₂)) * η) := by
  rcases le_or_gt b₁ b₂ with hb | hb
  · left
    refine ⟨hb, ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨A, rfl⟩ : ∃ A, a₂ = a₁ + A := ⟨a₂ - a₁, by omega⟩
    obtain ⟨B, rfl⟩ : ∃ B, b₂ = b₁ + B := ⟨b₂ - b₁, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hlt
    exact hne (apex_eq_of_forward h1 h2 hlt).symm
  · right
    refine ⟨hb, ?_⟩
    by_contra hlt
    push_neg at hlt
    obtain ⟨A, rfl⟩ : ∃ A, a₂ = a₁ + A := ⟨a₂ - a₁, by omega⟩
    obtain ⟨C, rfl⟩ : ∃ C, b₁ = b₂ + C := ⟨b₁ - b₂, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hlt
    exact hne (apex_eq_of_corner h1 h2 hlt)

end NormalNumbers.ConjecturePoolCollatzFourier
