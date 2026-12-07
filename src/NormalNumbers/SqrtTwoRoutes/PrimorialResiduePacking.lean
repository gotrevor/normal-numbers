/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.LongShell
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Totient

/-!
# Too few subsets to hit every reduced residue of the full primorial

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

* `packing`: any labeling of the subsets of `range U` covers at most `2^U` reduced residues.
* `primorial_floor`: `φ(oddPrimorial (2m)) ≥ 2^(m·m)`, from `m` disjoint Bertrand intervals
  `(2^(m+i), 2^(m+i+1)]` inside `[3, 4^(2m))`, each prime contributing `p - 1 ≥ 2^m`.
* `shell_shortfall`, `some_residue_missed`: for `m ≥ 2R + 3`, at the `RoughCount` shell length
  `2Rm + 2` some reduced class mod `oddPrimorial (2m)` is missed by EVERY integer labeling.

**OBSTRUCTION (kernel), to a method only.**  The per-residue-arc count of `LongShell` /
`SplitShell` (one arc per reduced class) cannot reach `RoughHeads.RoughCount` at any Fourier
quality.  No contradiction to `RoughCount` itself: rough survivors may concentrate in few classes.
-/

namespace NormalNumbers.SqrtTwoRoutes.PrimorialResiduePacking


open Finset NormalNumbers.SqrtTwoRoutes.LongShell

/-- One numerator per subset can represent at most 2^U reduced residues. -/
theorem packing {P U : ℕ} (label : Finset ℕ → ℕ)
    (covers : ∀ r < P, P.Coprime r → ∃ S ⊆ range U, label S % P = r) :
    P.totient ≤ 2^U := by
  rw [Nat.totient_eq_card_coprime]
  have hsub : (range P).filter (P.Coprime ·) ⊆ (range U).powerset.image (fun S => label S % P) := by
    intro r hr
    obtain ⟨hr,hcop⟩ := mem_filter.mp hr
    obtain ⟨S,hS,he⟩ := covers r (mem_range.mp hr) hcop
    exact mem_image.mpr ⟨S,mem_powerset.mpr hS,he⟩
  simpa using (card_le_card hsub).trans card_image_le

private theorem totient_prime_product (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction with
  | empty => simp
  | insert p S hnot ih =>
    have pp := hp p (mem_insert_self _ _)
    have hpS : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hn : ¬ p ∣ ∏ q ∈ S, q := by
      intro hd
      obtain ⟨q,hq,hdq⟩ := (pp.prime.dvd_finsetProd_iff id).mp hd
      have he : p = q := (Nat.prime_dvd_prime_iff_eq pp (hpS q hq)).mp hdq
      exact hnot (he ▸ hq)
    rw [prod_insert hnot, prod_insert hnot, Nat.totient_mul_of_prime_of_not_dvd pp hn, ih hpS]

/-- The primorial used for the rough shell has at least 2^(m*m) reduced
residues, using only m disjoint Bertrand intervals inside its prime range. -/
theorem primorial_floor (m : ℕ) (hm : 1 ≤ m) : 2^(m*m) ≤ (oddPrimorial (2*m)).totient := by
  classical
  choose p hp hlo hhi using fun i : ℕ =>
    Nat.exists_prime_lt_and_le_two_mul (2^(m+i)) (by positivity)
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (hhi i)
      (by simpa only [← Nat.add_assoc, pow_succ, Nat.mul_comm 2] using hlo (i+1))
  let A := (range (4^(2*m))).filter (fun q => Nat.Prime q ∧ q ≠ 2)
  have hsubset : (range m).image p ⊆ A := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have hi' := mem_range.mp hi
    have ub : p i ≤ 2^(m+i+1) := by simpa [pow_succ, Nat.mul_comm] using hhi i
    have h4 : 4^(2*m) = 2^(4*m) := by rw [show 4=2^2 by decide, ← pow_mul]; congr 1; omega
    have hb : 2^(m+i+1) < 2^(4*m) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hl : 2^1 ≤ 2^(m+i) := Nat.pow_le_pow_right (by decide) (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (h4 ▸ ub.trans_lt hb),hp i,by have := hlo i; omega⟩
  change 2^(m*m) ≤ (∏ q ∈ A, q).totient
  rw [totient_prime_product A (fun q hq => (mem_filter.mp hq).2.1)]
  calc
    2^(m*m) = ∏ _i ∈ range m, (2^m) := by simp [pow_mul]
    _ ≤ ∏ i ∈ range m, (p i-1) := by
      apply prod_le_prod'
      intro i _
      have h : 2^m ≤ 2^(m+i) := Nat.pow_le_pow_right (by decide) (by omega)
      have := hlo i
      omega
    _ = ∏ q ∈ (range m).image p, (q-1) := by rw [prod_image hmono.injective.injOn]
    _ ≤ ∏ q ∈ A, (q-1) := prod_le_prod_of_subset_of_one_le' hsubset
      fun q hq _ => by have := (mem_filter.mp hq).2.1.two_le; omega

theorem shell_shortfall (R m : ℕ) (hm : 2*R+3 ≤ m) :
    2^(2*R*m+2) < (oddPrimorial (2*m)).totient := by
  apply lt_of_lt_of_le _ (primorial_floor m (by omega))
  apply Nat.pow_lt_pow_right (by decide)
  nlinarith [Nat.mul_le_mul_right m hm]

/-- At the requested linear length, even using every binary subset cannot
cover all reduced residue classes of the full primorial. -/
theorem some_residue_missed (R m : ℕ) (hm : 2*R+3 ≤ m) (label : Finset ℕ → ℕ) :
    ∃ r < oddPrimorial (2*m), (oddPrimorial (2*m)).Coprime r ∧
      ∀ S ⊆ range (2*R*m+2), label S % oddPrimorial (2*m) ≠ r := by
  classical
  by_contra! h
  exact (not_le_of_gt (shell_shortfall R m hm)) (packing label h)

end NormalNumbers.SqrtTwoRoutes.PrimorialResiduePacking
