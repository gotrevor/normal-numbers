/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Factorization.Defs

/-!
# `padicValNat` API bridge (v4.36 port shim)

Mathlib (2026-10-28) restated the `padicValNat` lemma API in terms of `multiplicity`
(`padicValNat p n = multiplicity p n` is `Nat.padicValNat_def`), leaving the old names as
deprecated aliases of the `multiplicity` statements.  Proofs in this repo were written against the
old `padicValNat`-valued statements.  This module restores those statements, under their old
names, inside the `NormalNumbers` namespace, where they shadow the deprecated root aliases.
Each is proved from the new API through `Nat.padicValNat_def`; nothing here is new mathematics,
and the statements are copied from mathlib v4.33.1.

Statements adapted from Mathlib (Apache-2.0), v4.33.1:
`Mathlib/NumberTheory/Padics/PadicVal/Defs.lean`, `Mathlib/NumberTheory/Padics/PadicVal/Basic.lean`,
`Mathlib/NumberTheory/Multiplicity.lean`, and `Mathlib/Data/Nat/Factorization/Defs.lean`.
-/

open Nat

namespace NormalNumbers

section PadicValNatBridge

variable {p : ℕ}

theorem pow_padicValNat_dvd {n : ℕ} : p ^ padicValNat p n ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p n

@[simp] theorem padicValNat_zero_right (p : ℕ) : padicValNat p 0 = 0 := by
  simp [Nat.padicValNat_def]

@[simp] theorem padicValNat_one_right (p : ℕ) : padicValNat p 1 = 0 := by
  simp [Nat.padicValNat_def]

@[simp] theorem padicValNat_base_mul {p n : ℕ} (hp : 1 < p) (hn : n ≠ 0) :
    padicValNat p (p * n) = padicValNat p n + 1 := by
  simp only [Nat.padicValNat_def]; exact multiplicity_base_mul hp hn

@[simp] theorem padicValNat_base {p : ℕ} (hp : 1 < p) : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_self hp

@[simp] theorem padicValNat_self [Fact p.Prime] : padicValNat p p = 1 := by
  rw [Nat.padicValNat_def]; exact Nat.Prime.multiplicity_self

theorem one_le_padicValNat_of_dvd {n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) (div : p ∣ n) :
    1 ≤ padicValNat p n := by
  rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd hn div

theorem padicValNat_dvd_iff_le [hp : Fact p.Prime] {a n : ℕ} (ha : a ≠ 0) :
    p ^ n ∣ a ↔ n ≤ padicValNat p a := by
  rw [Nat.padicValNat_def]; exact multiplicity_dvd_iff_le ha

theorem padicValNat_eq_emultiplicity [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    padicValNat p n = emultiplicity p n := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_emultiplicity hn

theorem pow_succ_padicValNat_not_dvd {n : ℕ} [hp : Fact p.Prime] (hn : n ≠ 0) :
    ¬p ^ (padicValNat p n + 1) ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd hn

theorem padicValNat_factorial {n b : ℕ} [hp : Fact p.Prime] (hnb : log p n < b) :
    padicValNat p (n !) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  rw [Nat.padicValNat_def]; exact multiplicity_factorial hnb

lemma padicValNat_le_nat_log (n : ℕ) : padicValNat p n ≤ Nat.log p n := by
  rw [Nat.padicValNat_def]; exact multiplicity_le_nat_log n

theorem padicValNat_factorial_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p n.factorial ≤ n := by
  rw [Nat.padicValNat_def]; exact multiplicity_factorial_le p n

theorem sub_one_mul_padicValNat_factorial (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p (n !) = n - (p.digits n).sum := by
  rw [Nat.padicValNat_def]; exact Nat.Prime.sub_one_mul_multiplicity_factorial hp.out

/-- The old `Nat.factorization_def` (`padicValNat`-valued).  Not named `Nat.factorization_def`
here: a `NormalNumbers.Nat` namespace would capture `open Nat` inside `NormalNumbers`. -/
theorem factorization_def_padic (n : ℕ) {p : ℕ} (pp : p.Prime) :
    n.factorization p = padicValNat p n := by
  rw [Nat.padicValNat_def]; exact Nat.factorization_def n pp

namespace padicValNat

theorem self (hp : 1 < p) : padicValNat p p = 1 := padicValNat_base hp

theorem eq_zero_of_not_dvd {n : ℕ} (h : ¬p ∣ n) : padicValNat p n = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd h

@[simp] theorem eq_zero_iff {n : ℕ} : padicValNat p n = 0 ↔ p = 1 ∨ n = 0 ∨ ¬p ∣ n := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_eq_zero_iff

variable {a b : ℕ} [hp : Fact p.Prime]

/-- A rewrite lemma for `padicValNat p (a * b)` with conditions `a ≠ 0`, `b ≠ 0`. -/
protected theorem mul : a ≠ 0 → b ≠ 0 → padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  intro ha hb
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_mul ha hb

@[simp] protected theorem pow (a n : ℕ) : padicValNat p (a ^ n) = n * padicValNat p a := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow a n

protected theorem prime_pow (n : ℕ) : padicValNat p (p ^ n) = n := by
  rw [Nat.padicValNat_def]; exact Nat.multiplicity_prime_pow n

end padicValNat

namespace padicValNat

variable {x y : ℕ}

theorem pow_two_sub_pow (hyx : y < x) (hxy : 2 ∣ x - y) (hx : ¬2 ∣ x) {n : ℕ} (hn : n ≠ 0)
    (hneven : Even n) :
    padicValNat 2 (x ^ n - y ^ n) + 1 =
      padicValNat 2 (x + y) + padicValNat 2 (x - y) + padicValNat 2 n := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow_two_sub_pow hyx hxy hx hn hneven

theorem pow_two_sub_one {x n : ℕ} (h1x : 1 < x) (hx : ¬2 ∣ x) (hn : n ≠ 0) (hneven : Even n) :
    padicValNat 2 (x ^ n - 1) + 1 = padicValNat 2 (x + 1) +
    padicValNat 2 (x - 1) + padicValNat 2 n := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow_two_sub_one h1x hx hn hneven

lemma pow_two_sub_one_ge {n : ℕ} (h1x : 1 < x) (hx : ¬2 ∣ x) (hn : n ≠ 0) (hneven : Even n) :
    padicValNat 2 n + 2 ≤ padicValNat 2 (x ^ n - 1) := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow_two_sub_one_ge h1x hx hn hneven

variable {p : ℕ} [hp : Fact p.Prime] (hp1 : Odd p)
include hp hp1

theorem pow_sub_pow (hyx : y < x) (hxy : p ∣ x - y) (hx : ¬p ∣ x) {n : ℕ} (hn : n ≠ 0) :
    padicValNat p (x ^ n - y ^ n) = padicValNat p (x - y) + padicValNat p n := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow_sub_pow hp1 hyx hxy hx hn

theorem pow_add_pow (hxy : p ∣ x + y) (hx : ¬p ∣ x) {n : ℕ} (hn : Odd n) :
    padicValNat p (x ^ n + y ^ n) = padicValNat p (x + y) + padicValNat p n := by
  simp only [Nat.padicValNat_def]; exact Nat.multiplicity_pow_add_pow hp1 hxy hx hn

end padicValNat

namespace padicValInt

/-- The `p`-adic value of a natural is its `p`-adic value as an integer (old statement). -/
theorem of_nat {p n : ℕ} : padicValInt p n = padicValNat p n := by
  rw [Nat.padicValNat_def]; exact _root_.padicValInt.of_nat

end padicValInt

namespace padicValRat

/-- The `p`-adic value of a natural as a rational (old statement). -/
theorem of_nat {p n : ℕ} : padicValRat p n = padicValNat p n := by
  rw [Nat.padicValNat_def]; exact _root_.padicValRat.of_nat

end padicValRat

end PadicValNatBridge

end NormalNumbers
