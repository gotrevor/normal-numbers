/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ShellDiscrepancy
import NormalNumbers.SqrtTwoRoutes.SieveEulerFloor
import NormalNumbers.SqrtTwoRoutes.CantorAssembly

/-!
# Rough Good numerators on polynomially long shells, from the `P = 1` tent mass

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).
The composition: `ShellDiscrepancy.shell_discrepancy` (unconditional,
explicit) supplies every divisor discrepancy that `SieveEulerFloor.survivors` tests.

* `prod_lt`, `prod_odd`: a product of at most `t` odd primes `≤ 2^a` is odd and `< 2^(a t + 1)`.
* `shell_survivors` (UNCONDITIONAL): for any set `P` of odd primes `≤ 2^a`, `2a ≤ 2^b`,
  `t = 8b + 1`, and `L ≥ Lof (a t + 1) m s`, the tent weight of the subset sums whose numerator
  `y` has no prime factor in `P` is at least `A₁/(2 (2a)^4) - 2^L 2^-s 2^(a t)`, where
  `A₁ = Σ_S wT(2^-(m+3)) (F_S/√2)` is the `P = 1` tent mass.
* `shell_rough_good`: if moreover `c 2^L ≤ A₁` and `2^(a t) 2^-s < c/(2 (2a)^4)`, some
  `S ⊆ range L` gives a `Good m` pair `(F_S, y)` with `y` free of the primes in `P`.

**POSITIVE (kernel).**  `shell_survivors` is unconditional; `shell_rough_good` is CONDITIONAL on the
weighted `P = 1` input `c 2^L ≤ A₁` at the chosen `L` (not bounded here; compare
`CantorAssembly.TentMass`, named OPEN).  Weight: with `a = 4m` every odd prime below `4^(2m)` is
sieved, `b = ⌈log₂ 8m⌉`, `t = 8b + 1`, and `s ≈ a t + log₂(1/c) + 4 log₂ 8m`, so the shell length
is `Lof` CUBIC in `a t + m + s`, i.e. `O((m log m + log(1/c))^3)`, against `2Rm + 2` for
`RoughHeads.RoughCount`.  The `P = 1` mass at such shells and any linear shell remain open.
-/

namespace NormalNumbers.SqrtTwoRoutes.ShellSieve

open Finset

theorem prod_lt (T : Finset ℕ) (a t : ℕ) (hs : ∀ p ∈ T, p ≤ 2 ^ a) (hT : T.card ≤ t) :
    ∏ p ∈ T, p < 2 ^ (a * t + 1) := by
  calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, 2 ^ a := prod_le_prod' hs
    _ = 2 ^ (a * T.card) := by rw [prod_const, ← pow_mul]
    _ ≤ 2 ^ (a * t) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hT)
    _ < 2 ^ (a * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem prod_odd (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime) (hodd : ∀ p ∈ T, p ≠ 2) :
    Odd (∏ p ∈ T, p) :=
  prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
    fun p hp' => (hp p hp').odd_of_ne_two (hodd p hp')

open Classical in
/-- **Unconditional shell sieve inequality.** -/
theorem shell_survivors (m a b s L : ℕ) (P : Finset ℕ) (ha : 0 < a) (hb : 2 * a ≤ 2 ^ b)
    (hp : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) (hs : ∀ p ∈ P, p ≤ 2 ^ a)
    (hL : ShellDiscrepancy.Lof (a * (8 * b + 1) + 1) m s ≤ L) :
    (∑ S ∈ (range L).powerset,
        CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2)) /
        (2 * (2 * (a : ℝ)) ^ 4) - 2 ^ L * (1 / 2 : ℝ) ^ s * 2 ^ (a * (8 * b + 1)) ≤
      ∑ S ∈ (range L).powerset,
        if ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) then
          CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) else 0 := by
  set X := (range L).powerset with hX
  set F : Finset ℕ → ℕ := fun S => ∑ i ∈ S, (4 : ℕ) ^ i with hF
  set v : Finset ℕ → ℝ := fun S => CantorTent.wT ((1 / 2) ^ (m + 3)) ((F S : ℝ) / √2) with hv
  set g : Finset ℕ → ℕ := fun S => CantorTent.yOf (F S) with hg
  set W : ℕ → ℝ := fun x => ∑ S ∈ X.filter (fun S => g S = x), v S with hW
  have hv0 : ∀ S, 0 ≤ v S := fun S => CantorTent.wT_nonneg _ _
  have hA : ∀ T : Finset ℕ, SieveBridge.A (X.image g) W T =
      ∑ S ∈ X, if ∀ p ∈ T, p ∣ g S then v S else 0 := fun T => CantorTent.A_image X g v T
  have hA0 : SieveBridge.A (X.image g) W ∅ = ∑ S ∈ X, v S := by rw [hA]; simp
  set ε : ℝ := 2 ^ L * (1 / 2 : ℝ) ^ s with hε
  have herr : ∀ T ∈ P.powerset.filter (fun T => T.card ≤ 8 * b + 1),
      |SieveBridge.A (X.image g) W T - SieveBridge.A (X.image g) W ∅ / ∏ p ∈ T, (p : ℝ)| ≤ ε := by
    intro T hT
    obtain ⟨hTP, hTt⟩ := mem_filter.1 hT
    have hTP' := mem_powerset.1 hTP
    have hTp : ∀ p ∈ T, p.Prime := fun p hp' => hp p (hTP' hp')
    have hd := prod_odd T hTp fun p hp' => hodd p (hTP' hp')
    have hdl := prod_lt T a (8 * b + 1) (fun p hp' => hs p (hTP' hp')) hTt
    have hdisc := ShellDiscrepancy.shell_discrepancy (a * (8 * b + 1) + 1) m s (∏ p ∈ T, p) L hd
      hdl hL
    rw [hA, hA0]
    have e1 : (∑ S ∈ X, if ∀ p ∈ T, p ∣ g S then v S else 0) =
        ∑ S ∈ X, if ∏ p ∈ T, p ∣ g S then v S else 0 :=
      sum_congr rfl fun S _ => by rw [if_congr (CantorTent.all_dvd_iff_prod T hTp (g S)) rfl rfl]
    have e2 : (∏ p ∈ T, (p : ℝ)) = ((∏ p ∈ T, p : ℕ) : ℝ) := by push_cast; rfl
    rw [e1, e2]
    exact hdisc
  have hsurv := SieveEulerFloor.survivors (X.image g) P W
    (fun x _ => sum_nonneg fun S _ => hv0 S) a b ha hb hp hs ε (by positivity) herr
  rw [hA0] at hsurv
  have hfib := CantorAssembly.sum_image_fiber X g v (fun x => ∀ p ∈ P, ¬ p ∣ x)
  have e3 : (∑ x ∈ X.image g, if ∀ p ∈ P, ¬ p ∣ x then W x else 0) =
      ∑ S ∈ X, if ∀ p ∈ P, ¬ p ∣ g S then v S else 0 := hfib
  rw [e3] at hsurv
  exact hsurv

open Classical in
/-- **A rough `Good m` pair on an explicit polynomial shell**, conditional on the `P = 1` tent
mass `c 2^L ≤ A₁`. -/
theorem shell_rough_good (m a b s L : ℕ) (P : Finset ℕ) (ha : 0 < a) (hb : 2 * a ≤ 2 ^ b)
    (hp : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, p ≠ 2) (hs : ∀ p ∈ P, p ≤ 2 ^ a)
    (hL : ShellDiscrepancy.Lof (a * (8 * b + 1) + 1) m s ≤ L) (c : ℝ)
    (hmass : c * 2 ^ L ≤ ∑ S ∈ (range L).powerset,
      CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2))
    (hc : 2 ^ (a * (8 * b + 1)) * (1 / 2 : ℝ) ^ s < c / (2 * (2 * (a : ℝ)) ^ 4)) :
    ∃ S ∈ (range L).powerset,
      AllPhasePell.Good m (∑ i ∈ S, (4 : ℕ) ^ i, CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)) ∧
        ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) := by
  have hsv := shell_survivors m a b s L P ha hb hp hodd hs hL
  have hK : (0 : ℝ) < 2 * (2 * (a : ℝ)) ^ 4 := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have hpos : 0 < ∑ S ∈ (range L).powerset,
      (if ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) then
        CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) else 0) := by
    refine lt_of_lt_of_le ?_ hsv
    have h1 : c * 2 ^ L / (2 * (2 * (a : ℝ)) ^ 4) ≤
        (∑ S ∈ (range L).powerset,
          CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2)) /
          (2 * (2 * (a : ℝ)) ^ 4) := div_le_div_of_nonneg_right hmass hK.le
    have h2 : 2 ^ L * (1 / 2 : ℝ) ^ s * 2 ^ (a * (8 * b + 1)) <
        c * 2 ^ L / (2 * (2 * (a : ℝ)) ^ 4) := by
      have := mul_lt_mul_of_pos_left hc h2L
      calc 2 ^ L * (1 / 2 : ℝ) ^ s * 2 ^ (a * (8 * b + 1)) =
            2 ^ L * (2 ^ (a * (8 * b + 1)) * (1 / 2 : ℝ) ^ s) := by ring
        _ < 2 ^ L * (c / (2 * (2 * (a : ℝ)) ^ 4)) := this
        _ = c * 2 ^ L / (2 * (2 * (a : ℝ)) ^ 4) := by ring
    linarith
  obtain ⟨S, hS, hSpos⟩ : ∃ S ∈ (range L).powerset, 0 <
      (if ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i) then
        CantorTent.wT ((1 / 2) ^ (m + 3)) (((∑ i ∈ S, (4 : ℕ) ^ i : ℕ) : ℝ) / √2) else 0) := by
    by_contra hne
    push Not at hne
    exact absurd hpos (not_lt.2 (sum_nonpos hne))
  by_cases hrough : ∀ p ∈ P, ¬ p ∣ CantorTent.yOf (∑ i ∈ S, (4 : ℕ) ^ i)
  · rw [if_pos hrough] at hSpos
    exact ⟨S, hS, CantorTent.good_of_tent_pos m S hSpos, hrough⟩
  · rw [if_neg hrough] at hSpos
    exact absurd hSpos (lt_irrefl 0)

end NormalNumbers.SqrtTwoRoutes.ShellSieve
