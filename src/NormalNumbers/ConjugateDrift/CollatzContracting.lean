/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzRational
import NormalNumbers.ConjugateDrift.CollatzStammer

/-!
# Contracting itineraries: the periodicity conjecture on a class of parity sequences

`CollatzRational.PeriodicityConjecture` says the `3x + 1` orbit of a rational 2-adic integer
repeats.  Here it is proved for every rational whose itinerary is *block-contracting*: every
prefix extends to a concatenation of words `β` of bounded length with `3 ^ (ones of β) < 2 ^ |β|`.

* `Blocky L w` : the word `w` is a concatenation of blocks of length `≤ L`, each contracting.
* `affine_int` : `2 ^ k * a k = 3 ^ t * a 0 + D * c` with `c ≤ 4 ^ k` for an integer `3x + D` orbit.
* `abs_le_of_blocky` : along a blocky word the integer orbit stays below `3 ^ L * M + 4 ^ L * |D|`
  (it returns below `M` at every block boundary).
* `BlockCover b L` : every prefix of `b` extends to a blocky word.
* `eventually_periodic_of_blockCover` : an integer `3x + D` orbit (`D` odd) with a block-covered
  itinerary has an eventually periodic itinerary.
* `periodic_of_rational_of_blockCover`, `not_injective_of_rational_of_blockCover` : the same for a
  rational 2-adic integer under `3x + 1`: **the periodicity conjecture holds on block-covered
  itineraries**.  Contrapositive (`not_isRat_of_blockCover`): a block-covered itinerary that is
  not eventually periodic belongs to an irrational 2-adic integer.

**Weight.**  The mechanism is the classical one (a contracting orbit is bounded, a bounded integer
orbit repeats); what is recorded is its exact combinatorial hypothesis, in the form the Sturmian
applications need (`CollatzFibonacciRational.lean`).  Nothing here bounds an orbit whose itinerary
has ones-density above `log 2 / log 3`: that is the divergence half of Collatz.
-/

namespace NormalNumbers.ConjugateDrift.CollatzContracting

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational

/-- `w` is a concatenation of blocks of length at most `L`, each *contracting*:
`3 ^ (number of ones) < 2 ^ length`. -/
inductive Blocky (L : ℕ) : List Bool → Prop
  | nil : Blocky L []
  | cons (β w : List Bool) : β.length ≤ L → 3 ^ β.count true < 2 ^ β.length → Blocky L w →
      Blocky L (β ++ w)

theorem Blocky.single {L : ℕ} (β : List Bool) (h1 : β.length ≤ L)
    (h2 : 3 ^ β.count true < 2 ^ β.length) : Blocky L β := by
  simpa using Blocky.cons β [] h1 h2 Blocky.nil

theorem Blocky.append {L : ℕ} {w₁ w₂ : List Bool} (h₁ : Blocky L w₁) (h₂ : Blocky L w₂) :
    Blocky L (w₁ ++ w₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons β w hβ hc _ ih => rw [List.append_assoc]; exact Blocky.cons β _ hβ hc ih

/-- Integer affine form of `k` steps of `3x + D`: `2 ^ k * a k = 3 ^ t * a 0 + D * c` with `t` the
number of odd steps and `0 ≤ c ≤ 4 ^ k`. -/
theorem affine_int (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b) (k : ℕ) :
    ∃ c : ℕ, c ≤ 4 ^ k ∧ 2 ^ k * a k = 3 ^ ones b 0 k * a 0 + D * c := by
  induction k with
  | zero => exact ⟨0, by simp, by simp [ones_self]⟩
  | succ k ih =>
    obtain ⟨c, hc, he⟩ := ih
    have hs := horb k
    rw [ones_succ b (Nat.zero_le k)]
    cases hb : b k
    · refine ⟨c, hc.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)), ?_⟩
      simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      rw [pow_succ, mul_assoc, hs]; exact he
    · refine ⟨3 * c + 2 ^ k, ?_, ?_⟩
      · have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
        rw [pow_succ]; omega
      · simp only [hb, if_true] at hs ⊢
        rw [pow_succ, mul_assoc, hs, pow_succ]; push_cast; linear_combination 3 * he

/-- Crude bound inside a block: `|a k| ≤ 3 ^ L * |a 0| + 4 ^ L * |D|` for `k ≤ L`. -/
theorem abs_le_interior (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    {k L : ℕ} (hk : k ≤ L) : |a k| ≤ 3 ^ L * |a 0| + 4 ^ L * |D| := by
  obtain ⟨c, hc, he⟩ := affine_int D a b horb k
  have ht : ones b 0 k ≤ k := by
    unfold ones
    calc _ ≤ (Finset.Ico 0 k).card := Finset.card_filter_le _ _
      _ = k := by simp
  have h1 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h3 : (3 : ℤ) ^ ones b 0 k ≤ 3 ^ L := pow_le_pow_right₀ (by norm_num) (ht.trans hk)
  have h4 : (c : ℤ) ≤ 4 ^ L := by
    have : c ≤ 4 ^ L := hc.trans (Nat.pow_le_pow_right (by norm_num) hk)
    exact_mod_cast this
  calc |a k| ≤ 2 ^ k * |a k| := le_mul_of_one_le_left (abs_nonneg _) h1
    _ = |2 ^ k * a k| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)]
    _ = |3 ^ ones b 0 k * a 0 + D * c| := by rw [he]
    _ ≤ |3 ^ ones b 0 k * a 0| + |D * c| := abs_add_le _ _
    _ = 3 ^ ones b 0 k * |a 0| + (c : ℤ) * |D| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ ones b 0 k),
          abs_of_nonneg (Int.natCast_nonneg c), mul_comm |D|]
    _ ≤ 3 ^ L * |a 0| + 4 ^ L * |D| := by gcongr

/-- At the end of a contracting block the orbit is back below `M`. -/
theorem abs_le_block_end (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    {k L : ℕ} (hk : k ≤ L) (hcontr : 3 ^ ones b 0 k < 2 ^ k) {M : ℤ} (hM : 4 ^ L * |D| ≤ M)
    (h0 : |a 0| ≤ M) : |a k| ≤ M := by
  obtain ⟨c, hc, he⟩ := affine_int D a b horb k
  have h4 : (c : ℤ) ≤ 4 ^ L := by
    have : c ≤ 4 ^ L := hc.trans (Nat.pow_le_pow_right (by norm_num) hk)
    exact_mod_cast this
  have h3 : (3 : ℤ) ^ ones b 0 k + 1 ≤ 2 ^ k := by exact_mod_cast hcontr
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
  have hmul : 2 ^ k * |a k| ≤ 2 ^ k * M := by
    calc 2 ^ k * |a k| = |2 ^ k * a k| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k)]
      _ = |3 ^ ones b 0 k * a 0 + D * c| := by rw [he]
      _ ≤ |3 ^ ones b 0 k * a 0| + |D * c| := abs_add_le _ _
      _ = 3 ^ ones b 0 k * |a 0| + (c : ℤ) * |D| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 3 ^ ones b 0 k),
            abs_of_nonneg (Int.natCast_nonneg c), mul_comm |D|]
      _ ≤ 3 ^ ones b 0 k * M + 4 ^ L * |D| := by gcongr
      _ ≤ 3 ^ ones b 0 k * M + M := by linarith
      _ = (3 ^ ones b 0 k + 1) * M := by ring
      _ ≤ 2 ^ k * M := by gcongr
  exact le_of_mul_le_mul_left hmul (by positivity)

theorem ones_eq_count_range (b : ℕ → Bool) (n : ℕ) : ones b 0 n = ((List.range n).map b).count true := by
  induction n with
  | zero => simp [ones_self]
  | succ n ih =>
    rw [ones_succ b (Nat.zero_le n), ih, List.range_succ, List.map_append, List.count_append]
    cases hb : b n <;> simp [hb]

/-- If `b` reads the word `β ++ w` then its first `|β|` letters contain `β.count true` ones. -/
theorem ones_of_agree (b : ℕ → Bool) (β w : List Bool)
    (hb : ∀ i < (β ++ w).length, b i = (β ++ w).getD i false) :
    ones b 0 β.length = β.count true := by
  rw [ones_eq_count_range]
  congr 1
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [hb m (by simp; omega), List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2]

/-- **Along a blocky word the integer orbit is bounded**, by a constant depending only on the
start, `D` and the block length. -/
theorem abs_le_of_blocky (D : ℤ) (L : ℕ) (M : ℤ) (hM : 4 ^ L * |D| ≤ M) {w : List Bool}
    (hw : Blocky L w) : ∀ (a : ℕ → ℤ) (b : ℕ → Bool), IsOrbit (3 : ℤ) D a b →
      (∀ i < w.length, b i = w.getD i false) → |a 0| ≤ M →
      ∀ k ≤ w.length, |a k| ≤ 3 ^ L * M + 4 ^ L * |D| := by
  induction hw with
  | nil =>
    intro a b _ _ h0 k hk
    obtain rfl : k = 0 := by simpa using hk
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h0
    have h3 : (1 : ℤ) ≤ 3 ^ L := one_le_pow₀ (by norm_num)
    have h4 : 0 ≤ (4 : ℤ) ^ L * |D| := by positivity
    nlinarith
  | cons β w hβ hc _ ih =>
    intro a b horb hb h0 k hk
    rcases Nat.le_total k β.length with hkβ | hkβ
    · have h3 : (0 : ℤ) ≤ 3 ^ L := by positivity
      have := abs_le_interior D a b horb (hkβ.trans hβ)
      nlinarith
    · have hend : |a β.length| ≤ M :=
        abs_le_block_end D a b horb hβ (by rw [ones_of_agree b β w hb]; exact hc) hM h0
      have horb' : IsOrbit (3 : ℤ) D (fun j => a (β.length + j)) (fun j => b (β.length + j)) :=
        fun k => horb (β.length + k)
      have hb' : ∀ i < w.length, b (β.length + i) = w.getD i false := by
        intro i hi
        rw [hb (β.length + i) (by simp; omega),
          List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have := ih (fun j => a (β.length + j)) (fun j => b (β.length + j)) horb' hb'
        (by simpa using hend) (k - β.length) (by simp at hk; omega)
      simpa [Nat.add_sub_cancel' hkβ] using this

/-- Every prefix of `b` extends to a concatenation of contracting blocks of length `≤ L`. -/
def BlockCover (b : ℕ → Bool) (L : ℕ) : Prop :=
  ∀ k : ℕ, ∃ w : List Bool, Blocky L w ∧ k ≤ w.length ∧ ∀ i < w.length, b i = w.getD i false

/-- A block-covered itinerary keeps every integer `3x + D` orbit bounded. -/
theorem bounded_of_blockCover (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    (L : ℕ) (hcov : BlockCover b L) : ∃ B : ℤ, ∀ k, |a k| ≤ B := by
  refine ⟨3 ^ L * max |a 0| (4 ^ L * |D|) + 4 ^ L * |D|, fun k => ?_⟩
  obtain ⟨w, hw, hk, hb⟩ := hcov k
  exact abs_le_of_blocky D L _ (le_max_right _ _) hw a b horb hb (le_max_left _ _) k hk

/-- A bounded integer sequence is not injective. -/
theorem not_injective_of_bounded (a : ℕ → ℤ) (B : ℤ) (hB : ∀ k, |a k| ≤ B) : ¬ Injective a := by
  intro hinj
  have hfin : (Set.Icc (-B) B).Finite := Set.finite_Icc _ _
  have hsub : Set.range a ⊆ Set.Icc (-B) B := by
    rintro _ ⟨k, rfl⟩
    exact abs_le.mp (hB k)
  exact Set.infinite_range_of_injective hinj (hfin.subset hsub)

/-- **Integer form.**  An integer `3x + D` orbit (`D` odd) with a block-covered itinerary repeats,
and its itinerary is eventually periodic. -/
theorem eventually_periodic_of_blockCover (D : ℤ) (hD : Odd D) (a : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) D a b) (L : ℕ) (hcov : BlockCover b L) :
    ¬ Injective a ∧ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  obtain ⟨B, hB⟩ := bounded_of_blockCover D a b horb L hcov
  have hni := not_injective_of_bounded a B hB
  exact ⟨hni, itinerary_periodic_of_not_injective 3 D (by decide) hD a b horb hni⟩

/-- **The periodicity conjecture on block-covered itineraries, orbit form.**  A rational 2-adic
integer whose `3x + 1` itinerary is block-covered has a repeating orbit. -/
@[blueprint (title := "Periodicity conjecture holds on block-contracting 3x+1 itineraries")]
theorem not_injective_of_rational_of_blockCover (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hrat : IsRat (o 0)) (L : ℕ) (hcov : BlockCover b L) :
    ¬ Injective o := by
  obtain ⟨D, C, hD, hDC⟩ := hrat.exists_odd
  obtain ⟨a, -, haD, ha⟩ := exists_int_orbit 3 1 o b (by simpa using horb) D C hDC
  have ha' : IsOrbit (3 : ℤ) D a b := by simpa using ha
  intro hinj
  refine (eventually_periodic_of_blockCover D hD a b ha' L hcov).1 fun i j hij => hinj ?_
  have hu : IsUnit (D : ℤ_[2]) := CollatzUnits.isUnit_intCast_of_odd hD
  apply hu.mul_left_cancel
  rw [haD i, haD j, hij]

/-- **Itinerary form.**  A rational 2-adic integer whose `3x + 1` itinerary is block-covered has
an eventually periodic itinerary. -/
theorem periodic_of_rational_of_blockCover (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hrat : IsRat (o 0)) (L : ℕ) (hcov : BlockCover b L) :
    ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k := by
  obtain ⟨D, C, hD, hDC⟩ := hrat.exists_odd
  obtain ⟨a, -, -, ha⟩ := exists_int_orbit 3 1 o b (by simpa using horb) D C hDC
  exact (eventually_periodic_of_blockCover D hD a b (by simpa using ha) L hcov).2

/-- Contrapositive: a block-covered, not eventually periodic itinerary belongs to an irrational
2-adic integer. -/
theorem not_isRat_of_blockCover (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (L : ℕ) (hcov : BlockCover b L)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : ¬ IsRat (o 0) :=
  fun hrat => hap (periodic_of_rational_of_blockCover o b horb hrat L hcov)

end NormalNumbers.ConjugateDrift.CollatzContracting
