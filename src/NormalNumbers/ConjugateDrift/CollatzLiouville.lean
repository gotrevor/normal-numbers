/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzHeight
import NormalNumbers.ConjugateDrift.CollatzItinerary
import NormalNumbers.ConjugateDrift.CollatzSturmian

/-!
# The Liouville rung for `3x + 1`: an unconditional floor under the stammering ladder

Every rung of the irrational half so far (`CollatzStammer.rational_of_stammers`,
`CollatzSubspace.sharpStammering_of_subspace`, `CollatzHeight.rational_of_height_stammer`) takes
Ridout's theorem or the `p`-adic Subspace Theorem as a hypothesis.  This file proves the rung that
needs no literature input: Liouville's inequality at the 2-adic place.

**Liouville, 2-adically** (`liouville_two_adic`).  Let `x ∈ ℤ₂` be an irrational root of
`P ∈ ℤ[X]`, `deg P = D`.  For integers `p`, `q` with `q` odd and `|p|, |q| ≤ H`,
`1 ≤ C H^D ‖q x - p‖₂`.  Proof: the homogenization `I = ∑ aⱼ pʲ q^{D - j}` is an integer with
`‖I‖₂ ≤ ‖q x - p‖₂` (`norm_hom_le`: `q x - p` divides `I - q^D P(x)` in `ℤ₂`) and `|I| ≤ A H^D`
(`abs_hom_le`); a nonzero integer has `|I| ‖I‖₂ ≥ 1` (`one_le_abs_mul_norm`).  If `I = 0` then
`p / q` is one of the finitely many other roots of `P` in `ℤ₂`, at distance at least `δ` from `x`.

**The rung** (`liouville_window`, `window_le_of_algebraic_irrational`).  If the `3x + 1`
itinerary of an algebraic irrational `x` of degree `D` has period `v` on the window `[u, u + ℓ)`,
then `2^{u + ℓ} ≤ C (2 · 3^{u + v})^D`, in exponents `17 (u + ℓ) ≤ 27 D (u + v) + K`: the
rational point of itinerary `U V^∞` has numerator and denominator at most `2 · 3^{u + v}`
(`abs_num_le`, `abs_den_le`) and is 2-adically within `2^{-(u + ℓ)}` of `x` (`approx_den`).  The
repetition exponent `(u + ℓ) / (u + v)` is at most `D log₂ 3`; for `D = 1` this is the bound for
rationals with a non-repeating orbit (`CollatzRationalStammer`).  So an itinerary with repetitions
beyond every such bound (`LiouvilleStammers`) belongs to a rational or a transcendental point
(`isRat_of_liouvilleStammers`).

**Effective at the crux instance** (`sqrt17_window`).  For `x² = 17` the norm form
`17 q² - p²` gives explicit constants: a window of period `v` starting at `u` in the `3x + 1`
itinerary of either square root of `17` has `u + ℓ ≤ 4 (u + v) + 6`.  In particular a run of equal
letters starting at position `u` has length at most `3 u + 10`.

**A `3x + 1` Liouville number** (`transcendental_of_lio_itinerary`,
`exists_transcendental_lio_point`).  The 2-adic integer whose odd steps are exactly at the times
`2!, 3!, 4!, …` is transcendental, with no hypothesis: the itinerary is Liouville-stammering
(`liouvilleStammers_lio`), has no two consecutive ones, hence is block-covered by `0` and `10`
(`blockCover_of_isolated`), and is not eventually periodic, so the point is irrational by
`CollatzContracting.not_isRat_of_blockCover`.  (`CollatzRationalStammer` proves the general
statement, with no block cover: `transcendental_of_liouvilleStammers`.)

**On contracting itineraries the degree is the exponent** (`window_le_of_root_contracting`).
If the itinerary is window-contracting (`CollatzHeight.WindowContracting`, e.g. block-covered), the
rational point of itinerary `U V^∞` has height `O(2^{u + v})`, as for the binary shift, and an
irrational root of `P` has `u + ℓ ≤ deg P · (u + v) + K`.  Consequences, all unconditional:
* `aeval_ne_zero_of_sturmian_itinerary`: the point whose itinerary is the characteristic Sturmian
  word with directive sequence `d` (some standard pair contracting) is not a root of any `P` with
  `deg P ≤ d_n + 1` for infinitely many `n`: its degree exceeds `1 + limsup d_n`.
* `not_quadratic_of_fibonacci_itinerary`: the Fibonacci-itinerary point (and the complement's) is
  neither rational nor quadratic.  Under Subspace + Ridout it is transcendental
  (`CollatzFibonacciRational.not_algebraic_of_fibonacci_itinerary_of_subspace`); the unconditional
  part of that statement is now "degree at least 3".
* `isRat_of_sturmian_unbounded`: unbounded directive sequence, every slope: an algebraic point
  with such an itinerary is rational.  (`CollatzRationalStammer` removes the rational case:
  transcendental.)

**Counting odd steps** (`log_floor_of_algebraic_irrational`).  A run of even steps is a window of
period 1, so the rung bounds the gaps between odd steps geometrically: among the first `B^n` steps
of an algebraic irrational at least `n` are odd and at least `n` are even.  This is the only
frequency-type statement the stammering method yields; the open node `OddStepPowerLaw` (at least
`c N^θ` odd steps) is implied by `IrrationalCollatzBorel` and is the first target beyond the
ladder.

**Ladder.**  Exponent needed on a stammer `U V^w` (ones-density `δ`): Liouville `deg x · log₂ 3`
(this file, unconditional, effective) > Ridout `2 + 2 δ log₂ 3` > Subspace `1 + δ log₂ 3` >
height-aware `1` on contracting itineraries.  Only the first is a theorem here
without hypotheses, and it is the only one whose threshold depends on the degree.

**Weight.**  Elementary.  The rung excludes only itineraries with unboundedly long repetitions
relative to their position: measure zero, zero entropy, as far from normality as possible.  It
says nothing toward `IrrationalCollatzBorel` beyond bounding repetitions linearly, and nothing
about integer orbits.  Liouville's inequality is classical; its use on `3x + 1` itineraries follows
the pattern of the stammering rungs.
-/

namespace NormalNumbers.ConjugateDrift.CollatzLiouville

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzContracting
  NormalNumbers.ConjugateDrift.CollatzHeight NormalNumbers.ConjugateDrift.CollatzSturmian

/-! ### Liouville's inequality at the 2-adic place -/

/-- A nonzero integer is not 2-adically smaller than the reciprocal of its size. -/
theorem one_le_abs_mul_norm {n : ℤ} (hn : n ≠ 0) : 1 ≤ |(n : ℝ)| * ‖(n : ℤ_[2])‖ := by
  have hne : (n : ℤ_[2]) ≠ 0 := by exact_mod_cast hn
  have hnorm := PadicInt.norm_eq_zpow_neg_valuation hne
  set k := (n : ℤ_[2]).valuation with hk
  have hdvd : ((2 : ℕ) : ℤ) ^ k ∣ n :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := 2)).mp (le_of_eq hnorm)
  have hdvd' : (2 : ℤ) ^ k ∣ n := by simpa using hdvd
  have hle : (2 : ℤ) ^ k ≤ |n| := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hdvd')
  have hle' : (2 : ℝ) ^ k ≤ |(n : ℝ)| := by exact_mod_cast hle
  have h2 : ‖(n : ℤ_[2])‖ = ((2 : ℝ) ^ k)⁻¹ := by
    rw [hnorm]; simp [zpow_neg]
  rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa using hle'

/-- The homogenization of an integer polynomial at `(p, q)`: `q ^ deg P * P (p / q)`. -/
def hom (P : Polynomial ℤ) (p q : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * p ^ j * q ^ (P.natDegree - j)

/-- The sum of the absolute values of the coefficients. -/
noncomputable def hgt (P : Polynomial ℤ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), |(P.coeff j : ℝ)|

theorem hgt_nonneg (P : Polynomial ℤ) : 0 ≤ hgt P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- At a root `x`, the homogenization is a multiple of `q x - p` in `ℤ₂`. -/
theorem norm_hom_le (P : Polynomial ℤ) (x : ℤ_[2]) (hx : Polynomial.aeval x P = 0) (p q : ℤ) :
    ‖((hom P p q : ℤ) : ℤ_[2])‖ ≤ ‖(q : ℤ_[2]) * x - p‖ := by
  set f : ℕ → ℤ_[2] := fun j =>
    (P.coeff j : ℤ_[2]) * (p : ℤ_[2]) ^ j * (q : ℤ_[2]) ^ (P.natDegree - j) with hf
  set g : ℕ → ℤ_[2] := fun j =>
    (P.coeff j : ℤ_[2]) * ((q : ℤ_[2]) * x) ^ j * (q : ℤ_[2]) ^ (P.natDegree - j) with hg
  have h0 : ∑ j ∈ Finset.range (P.natDegree + 1), g j = 0 := by
    have h1 : ∀ j ∈ Finset.range (P.natDegree + 1),
        g j = (q : ℤ_[2]) ^ P.natDegree * ((P.coeff j : ℤ_[2]) * x ^ j) := by
      intro j hj
      have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [hg]
      rw [mul_pow, ← pow_sub_mul_pow (q : ℤ_[2]) hj']
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 := hx
    rw [Polynomial.aeval_eq_sum_range] at h2
    simp only [Algebra.smul_def, eq_intCast] at h2
    rw [h2, mul_zero]
  have e1 : ((hom P p q : ℤ) : ℤ_[2]) = ∑ j ∈ Finset.range (P.natDegree + 1), f j := by
    simp only [hom, hf, Int.cast_sum, Int.cast_mul, Int.cast_pow]
  have e : ((hom P p q : ℤ) : ℤ_[2]) = ∑ j ∈ Finset.range (P.natDegree + 1), (f j - g j) := by
    rw [Finset.sum_sub_distrib, h0, sub_zero, e1]
  have hdvd : ((p : ℤ_[2]) - (q : ℤ_[2]) * x) ∣ ((hom P p q : ℤ) : ℤ_[2]) := by
    rw [e]
    refine Finset.dvd_sum fun j _ => ?_
    have : f j - g j = ((P.coeff j : ℤ_[2]) * (q : ℤ_[2]) ^ (P.natDegree - j)) *
        ((p : ℤ_[2]) ^ j - ((q : ℤ_[2]) * x) ^ j) := by
      simp only [hf, hg]; ring
    rw [this]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ j) _
  obtain ⟨G, hG⟩ := hdvd
  rw [hG, norm_mul, norm_sub_rev]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one G)

/-- Size of the homogenization. -/
theorem abs_hom_le (P : Polynomial ℤ) (p q : ℤ) (H : ℝ) (hp : |(p : ℝ)| ≤ H)
    (hq : |(q : ℝ)| ≤ H) : |((hom P p q : ℤ) : ℝ)| ≤ hgt P * H ^ P.natDegree := by
  have hH : 0 ≤ H := (abs_nonneg _).trans hp
  unfold hom hgt
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |(p : ℝ)| ^ j * |(q : ℝ)| ^ (P.natDegree - j)
      ≤ H ^ j * H ^ (P.natDegree - j) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp j)
          (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity) (by positivity)
    _ = H ^ P.natDegree := by rw [← pow_add, Nat.add_sub_cancel' hj']

/-- A finite family of positive reals has a positive lower bound. -/
theorem exists_pos_le_of_finset {α : Type*} (S : Finset α) (f : α → ℝ) (h : ∀ a ∈ S, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, δ ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨δ, hδ, hS⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    refine ⟨min δ (f a), lt_min hδ (h a (Finset.mem_insert_self a S)), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hS x hx)

/-- **Liouville's inequality at the 2-adic place, for a given polynomial.**  If `x ∈ ℤ₂` is an
irrational root of `P ∈ ℤ[X]`, `deg P ≤ D`, then `1 ≤ C H^D ‖q x - p‖₂` for `q` odd and
`|p|, |q| ≤ H`.  Effective: `C` is the coefficient sum of `P` plus the reciprocal of the distance
from `x` to the other roots of `P` in `ℤ₂`. -/
theorem liouville_of_root (x : ℤ_[2]) (P : Polynomial ℤ) (hP0 : P ≠ 0)
    (hPx : Polynomial.aeval x P = 0) (hirr : ¬ IsRat x) (D : ℕ) (hD : P.natDegree ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℤ, Odd q → ∀ H : ℝ, |(p : ℝ)| ≤ H → |(q : ℝ)| ≤ H →
      1 ≤ C * H ^ D * ‖(q : ℤ_[2]) * x - p‖ := by
  classical
  have hA0 := hgt_nonneg P
  obtain ⟨δ, hδ, hroots⟩ := exists_pos_le_of_finset ((P.aroots ℤ_[2]).toFinset.erase x)
    (fun r => ‖x - r‖)
    (fun r hr => norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hr).symm))
  have hδ' : (0 : ℝ) < 1 / δ := by positivity
  have hC : 0 < hgt P + 1 / δ := by linarith
  refine ⟨hgt P + 1 / δ, hC, fun p q hq H hpH hqH => ?_⟩
  have hq0 : q ≠ 0 := by rintro rfl; exact absurd hq (by decide)
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq0
    linarith
  have hHD : 1 ≤ H ^ P.natDegree := one_le_pow₀ hH1
  have hHD0 : 0 ≤ H ^ P.natDegree := zero_le_one.trans hHD
  have hmono : H ^ P.natDegree ≤ H ^ D := pow_le_pow_right₀ hH1 hD
  have hn0 : 0 ≤ ‖(q : ℤ_[2]) * x - p‖ := norm_nonneg _
  suffices key : 1 ≤ (hgt P + 1 / δ) * H ^ P.natDegree * ‖(q : ℤ_[2]) * x - p‖ from
    key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hC.le) hn0)
  by_cases hI : hom P p q = 0
  · -- `p / q` is a root of `P` other than `x`
    obtain ⟨w, hw⟩ := (CollatzUnits.isUnit_intCast_of_odd hq).exists_right_inv
    obtain ⟨r, hr⟩ : ∃ r : ℤ_[2], (q : ℤ_[2]) * r = p :=
      ⟨p * w, by linear_combination (p : ℤ_[2]) * hw⟩
    have hq2 : (q : ℤ_[2]) ≠ 0 := by exact_mod_cast hq0
    have hroot : Polynomial.aeval r P = 0 := by
      have h1 : (q : ℤ_[2]) ^ P.natDegree * Polynomial.aeval r P = ((hom P p q : ℤ) : ℤ_[2]) := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        simp only [hom, Int.cast_sum, Int.cast_mul, Int.cast_pow, Algebra.smul_def, eq_intCast]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hqr : (q : ℤ_[2]) ^ j * r ^ j = (p : ℤ_[2]) ^ j := by rw [← mul_pow, hr]
        rw [← pow_sub_mul_pow (q : ℤ_[2]) hj']
        linear_combination (P.coeff j : ℤ_[2]) * (q : ℤ_[2]) ^ (P.natDegree - j) * hqr
      rw [hI, Int.cast_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hq2)
    have hrx : r ≠ x := by
      intro h
      exact hirr ⟨q, p, hq0, by rw [← h]; exact hr⟩
    have hmap : P.map (algebraMap ℤ ℤ_[2]) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℤ_[2]).injective_int).mpr hP0
    have hmem : r ∈ (P.aroots ℤ_[2]).toFinset.erase x := by
      rw [Finset.mem_erase, Multiset.mem_toFinset, Polynomial.mem_aroots']
      exact ⟨hrx, hmap, hroot⟩
    have hδr : δ ≤ ‖x - r‖ := hroots r hmem
    have hnorm : ‖(q : ℤ_[2]) * x - p‖ = ‖x - r‖ := by
      rw [← hr, ← mul_sub, norm_mul, norm_int_eq_one_of_odd hq, one_mul]
    rw [hnorm]
    have hc : 1 / δ ≤ (hgt P + 1 / δ) * H ^ P.natDegree := by
      nlinarith [mul_nonneg hA0 hHD0, mul_nonneg hδ'.le (sub_nonneg.mpr hHD)]
    calc (1 : ℝ) = 1 / δ * δ := (one_div_mul_cancel hδ.ne').symm
      _ ≤ 1 / δ * ‖x - r‖ := mul_le_mul_of_nonneg_left hδr hδ'.le
      _ ≤ (hgt P + 1 / δ) * H ^ P.natDegree * ‖x - r‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  · have h1 := one_le_abs_mul_norm hI
    have h2 := abs_hom_le P p q H hpH hqH
    have h3 := norm_hom_le P x hPx p q
    calc (1 : ℝ) ≤ |((hom P p q : ℤ) : ℝ)| * ‖((hom P p q : ℤ) : ℤ_[2])‖ := h1
      _ ≤ hgt P * H ^ P.natDegree * ‖(q : ℤ_[2]) * x - p‖ :=
        mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg hA0 hHD0)
      _ ≤ (hgt P + 1 / δ) * H ^ P.natDegree * ‖(q : ℤ_[2]) * x - p‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hHD0) hn0

/-- **Liouville's inequality at the 2-adic place.**  An algebraic irrational 2-adic integer `x`
is not approximated by `p / q` (`q` odd, `|p|, |q| ≤ H`) better than `1 / (C H^D)`, `D` the degree
of any integer polynomial vanishing at `x`. -/
@[blueprint (title := "Liouville's inequality at the 2-adic place, for rational approximations with odd denominator")]
theorem liouville_two_adic (x : ℤ_[2]) (halg : IsAlgebraic ℤ x) (hirr : ¬ IsRat x) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ p q : ℤ, Odd q → ∀ H : ℝ, |(p : ℝ)| ≤ H → |(q : ℝ)| ≤ H →
      1 ≤ C * H ^ D * ‖(q : ℤ_[2]) * x - p‖ := by
  obtain ⟨P, hP0, hPx⟩ := halg
  exact ⟨P.natDegree, liouville_of_root x P hP0 hPx hirr _ le_rfl⟩

/-! ### The rational point of itinerary `U V^∞` -/

/-- The denominator of the rational point of itinerary `U V^∞`
(numerator: `CollatzHeight.num`). -/
def den (b : ℕ → Bool) (u v : ℕ) : ℤ := 3 ^ ones b 0 u * (2 ^ v - 3 ^ ones b u (u + v))

theorem odd_den (b : ℕ → Bool) (u v : ℕ) (hv : 0 < v) : Odd (den b u v) := by
  unfold den
  exact (Odd.pow (by decide)).mul
    ((Even.pow_of_ne_zero even_two hv.ne').sub_odd (Odd.pow (by decide)))

/-- `CollatzHeight.approx_num` in the form `‖q x - p‖₂ ≤ 2^{-(u + ℓ)}`. -/
theorem approx_den (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (u v ℓ : ℕ) (hvl : v ≤ ℓ) (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) :
    ‖(den b u v : ℤ_[2]) * o 0 - (num b u v : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
  have h := approx_num o b horb u v ℓ hvl hper
  have e : (den b u v : ℤ_[2]) * o 0 - (num b u v : ℤ_[2]) =
      o 0 * ((3 ^ ones b 0 u * 2 ^ v : ℤ) : ℤ_[2]) -
        o 0 * ((3 ^ (ones b 0 u + ones b u (u + v)) : ℤ) : ℤ_[2]) - (num b u v : ℤ_[2]) := by
    unfold den; push_cast; ring
  rw [e]; exact h

theorem abs_sub_le_add (a c : ℝ) : |a - c| ≤ |a| + |c| := by
  have := abs_add_le a (-c)
  rwa [abs_neg, ← sub_eq_add_neg] at this

/-- The affine constant of a window of length `k` is at most `3ᵏ - 2ᵏ` (all steps odd). -/
theorem cst_add_two_pow_le (b : ℕ → Bool) (i k : ℕ) : cst b i k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp [cst_zero]
  | succ k ih =>
    rw [cst_succ]
    have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    split_ifs <;> rw [pow_succ, pow_succ] <;> omega

theorem cst_le_three_pow (b : ℕ → Bool) (i k : ℕ) : cst b i k ≤ 3 ^ k :=
  (Nat.le_add_right _ _).trans (cst_add_two_pow_le b i k)

theorem abs_two_pow_sub_le (b : ℕ → Bool) (u v : ℕ) :
    |(2 : ℝ) ^ v - 3 ^ ones b u (u + v)| ≤ 3 ^ v :=
  abs_sub_le_of_nonneg_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) v) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (ones_le b u v))

/-- Size of the denominator: at most `3^{u + v}`. -/
theorem abs_den_le (b : ℕ → Bool) (u v : ℕ) : |(den b u v : ℝ)| ≤ 2 * 3 ^ (u + v) := by
  have htU : ones b 0 u ≤ u := by simpa using ones_le b 0 u
  have h1 : (3 : ℝ) ^ ones b 0 u ≤ 3 ^ u := pow_le_pow_right₀ (by norm_num) htU
  have h2 := abs_two_pow_sub_le b u v
  have key : (den b u v : ℝ) = (3 : ℝ) ^ ones b 0 u * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v)) := by
    unfold den; push_cast; ring
  have h4 : (0 : ℝ) < 3 ^ u * 3 ^ v := by positivity
  rw [key, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ ones b 0 u), pow_add]
  have := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 3 ^ u)
  linarith

/-- Size of the numerator: at most `2 · 3^{u + v}`. -/
theorem abs_num_le (b : ℕ → Bool) (u v : ℕ) : |(num b u v : ℝ)| ≤ 2 * 3 ^ (u + v) := by
  have hc1 : ((cst b u v : ℕ) : ℝ) ≤ 3 ^ v := by exact_mod_cast cst_le_three_pow b u v
  have hc2 : ((cst b 0 u : ℕ) : ℝ) ≤ 3 ^ u := by exact_mod_cast cst_le_three_pow b 0 u
  have h2 := abs_two_pow_sub_le b u v
  have h3 : (2 : ℝ) ^ u ≤ 3 ^ u := pow_le_pow_left₀ (by norm_num) (by norm_num) u
  have key : (num b u v : ℝ) = (2 : ℝ) ^ u * (cst b u v : ℝ) -
      (cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v)) := by
    unfold num; push_cast; ring
  rw [key]
  calc |(2 : ℝ) ^ u * (cst b u v : ℝ) - (cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v))|
      ≤ |(2 : ℝ) ^ u * (cst b u v : ℝ)| +
          |(cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v))| := abs_sub_le_add _ _
    _ ≤ 3 ^ u * 3 ^ v + 3 ^ u * 3 ^ v := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ u),
          abs_of_nonneg (Nat.cast_nonneg (cst b u v)), abs_of_nonneg (Nat.cast_nonneg (cst b 0 u))]
        exact add_le_add (mul_le_mul h3 hc1 (Nat.cast_nonneg _) (by positivity))
          (mul_le_mul hc2 h2 (abs_nonneg _) (by positivity))
    _ = 2 * 3 ^ (u + v) := by rw [pow_add]; ring

/-! ### The rung -/

/-- **The Liouville rung, height form, for a given polynomial.**  If `x` is an irrational root
of `P`, `deg P ≤ D`, every window `[u, u + ℓ)` of period `v` in its `3x + 1` itinerary satisfies
`2^{u + ℓ} ≤ C H^D`, for any `H` bounding the numerator and denominator of the rational point of
itinerary `U V^∞`. -/
theorem liouville_window_of_root (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (P : Polynomial ℤ) (hP0 : P ≠ 0)
    (hPx : Polynomial.aeval (o 0) P = 0) (hirr : ¬ IsRat (o 0)) (D : ℕ) (hD : P.natDegree ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
      ∀ H : ℝ, |(num b u v : ℝ)| ≤ H → |(den b u v : ℝ)| ≤ H →
        (2 : ℝ) ^ (u + ℓ) ≤ C * H ^ D := by
  obtain ⟨C, hC, hL⟩ := liouville_of_root (o 0) P hP0 hPx hirr D hD
  refine ⟨C, hC, fun u v ℓ hv hvl hper H hnH hdH => ?_⟩
  have h1 := hL (num b u v) (den b u v) (odd_den b u v hv) H hnH hdH
  have h2 := approx_den o b horb u v ℓ hvl hper
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hnH
  have hpos : (0 : ℝ) < 2 ^ (u + ℓ) := by positivity
  have h4 : (1 : ℝ) ≤ C * H ^ D * (2 : ℝ)⁻¹ ^ (u + ℓ) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le (pow_nonneg hH0 D)))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h4
  exact h4

/-- **The Liouville rung, height form.** -/
theorem liouville_window_height (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
      ∀ H : ℝ, |(num b u v : ℝ)| ≤ H → |(den b u v : ℝ)| ≤ H →
        (2 : ℝ) ^ (u + ℓ) ≤ C * H ^ D := by
  obtain ⟨P, hP0, hPx⟩ := halg
  exact ⟨P.natDegree, liouville_window_of_root o b horb P hP0 hPx hirr _ le_rfl⟩

/-- **The Liouville rung, with the heights `2 · 3^{u + v}`.** -/
theorem liouville_window (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
      (2 : ℝ) ^ (u + ℓ) ≤ C * (2 * 3 ^ (u + v)) ^ D := by
  obtain ⟨D, C, hC, h⟩ := liouville_window_height o b horb halg hirr
  exact ⟨D, C, hC, fun u v ℓ hv hvl hper =>
    h u v ℓ hv hvl hper _ (abs_num_le b u v) (abs_den_le b u v)⟩

theorem three_pow_seventeen_le (n : ℕ) : ((3 : ℝ) ^ n) ^ 17 ≤ (2 : ℝ) ^ (27 * n) := by
  rw [← pow_mul, mul_comm, pow_mul, pow_mul (2 : ℝ) 27]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- **The Liouville rung, in exponents: repetition exponent at most `D log₂ 3`.**  In the
`3x + 1` itinerary of an algebraic irrational 2-adic integer of degree at most `D`, a window
`[u, u + ℓ)` of period `v` has `17 (u + ℓ) ≤ 27 D (u + v) + K` (through `3¹⁷ ≤ 2²⁷`).  The bound
for rationals with a non-repeating orbit (`CollatzRationalStammer.window_exponent_of_rational`) is
the same inequality with `D = 1`. -/
@[blueprint (title := "Liouville rung: the 3x+1 itinerary of an algebraic irrational of degree D has repetition exponent at most D log2 3, unconditionally")]
theorem window_le_of_algebraic_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) :
    ∃ D K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) →
      17 * (u + ℓ) ≤ 27 * D * (u + v) + K := by
  obtain ⟨D, C, hC, h⟩ := liouville_window o b horb halg hirr
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt ((C * 2 ^ D) ^ 17) (by norm_num : (1 : ℝ) < 2)
  refine ⟨D, c, fun u v ℓ hv hvl hper => ?_⟩
  have h1 := h u v ℓ hv hvl hper
  have hC2 : (0 : ℝ) < C * 2 ^ D := mul_pos hC (by positivity)
  have e : C * ((2 : ℝ) * 3 ^ (u + v)) ^ D = C * 2 ^ D * 3 ^ ((u + v) * D) := by
    rw [mul_pow, ← pow_mul]; ring
  have h2 : (2 : ℝ) ^ (17 * (u + ℓ)) < 2 ^ (c + 27 * ((u + v) * D)) := by
    rw [pow_add (2 : ℝ) c]
    calc (2 : ℝ) ^ (17 * (u + ℓ)) = ((2 : ℝ) ^ (u + ℓ)) ^ 17 := by rw [← pow_mul, mul_comm]
      _ ≤ (C * 2 ^ D * 3 ^ ((u + v) * D)) ^ 17 :=
          pow_le_pow_left₀ (by positivity) (by rw [← e]; exact h1) 17
      _ = (C * 2 ^ D) ^ 17 * ((3 : ℝ) ^ ((u + v) * D)) ^ 17 := mul_pow _ _ _
      _ ≤ (C * 2 ^ D) ^ 17 * 2 ^ (27 * ((u + v) * D)) :=
          mul_le_mul_of_nonneg_left (three_pow_seventeen_le _) (pow_nonneg hC2.le 17)
      _ < 2 ^ c * 2 ^ (27 * ((u + v) * D)) := mul_lt_mul_of_pos_right hc (by positivity)
  have h3 : 17 * (u + ℓ) < c + 27 * ((u + v) * D) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  have e2 : 27 * ((u + v) * D) = 27 * D * (u + v) := by ring
  omega

/-- The itinerary has repetitions beyond every linear bound: for all `D`, `K` there is a window
`[u, u + ℓ)` of period `v` with `17 (u + ℓ) > 27 D (u + v) + K`. -/
def LiouvilleStammers (b : ℕ → Bool) : Prop :=
  ∀ D K : ℕ, ∃ u v ℓ : ℕ, 0 < v ∧ v ≤ ℓ ∧ (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
    27 * D * (u + v) + K < 17 * (u + ℓ)

/-- **Unconditional stammering rung.**  A Liouville-stammering `3x + 1` itinerary of an algebraic
2-adic integer belongs to a rational one.  No Ridout or Subspace hypothesis. -/
@[blueprint (title := "Unconditional rung: a Liouville-stammering 3x+1 itinerary of an algebraic 2-adic integer is that of a rational")]
theorem isRat_of_liouvilleStammers (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hst : LiouvilleStammers b) :
    IsRat (o 0) := by
  by_contra hirr
  obtain ⟨D, K, h⟩ := window_le_of_algebraic_irrational o b horb halg hirr
  obtain ⟨u, v, ℓ, hv, hvl, hper, hlt⟩ := hst D K
  exact absurd (h u v ℓ hv hvl hper) (not_le.mpr hlt)

/-- Degenerate-case verdict: an eventually periodic itinerary is Liouville-stammering, so on
those the rung returns the classical fact that the point is rational
(`CollatzComplexity.isRat_of_eventually_periodic`). -/
theorem liouvilleStammers_of_eventually_periodic (b : ℕ → Bool)
    (h : ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : LiouvilleStammers b := by
  obtain ⟨m, p, hp, hper⟩ := h
  intro D K
  exact ⟨m, p, 27 * D * (m + p) + K + p + 1, hp, by omega, fun k hk _ => hper k hk, by omega⟩

/-- Content locator: the itinerary of an algebraic irrational is never Liouville-stammering. -/
theorem not_liouvilleStammers_of_algebraic_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) :
    ¬ LiouvilleStammers b :=
  fun hst => hirr (isRat_of_liouvilleStammers o b horb halg hst)

/-- A block-covered, Liouville-stammering, not eventually periodic itinerary belongs to a
transcendental 2-adic integer.  Unconditional. -/
theorem not_algebraic_of_liouville_blockCover (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (L : ℕ) (hcov : BlockCover b L)
    (hst : LiouvilleStammers b) (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) :
    ¬ IsAlgebraic ℤ (o 0) :=
  fun halg => not_isRat_of_blockCover o b horb L hcov hap
    (isRat_of_liouvilleStammers o b horb halg hst)

/-! ### Contracting itineraries: the degree is the exponent -/

theorem one_le_of_windowContracting {b : ℕ → Bool} {K : ℕ} (hK : WindowContracting b K) :
    (1 : ℝ) ≤ K := by
  have h : 1 ≤ K := by simpa [ones_self] using (hK 0 0).1
  exact_mod_cast h

theorem abs_two_pow_sub_le_of_contracting (b : ℕ → Bool) (K : ℕ) (hK : WindowContracting b K)
    (u v : ℕ) : |(2 : ℝ) ^ v - 3 ^ ones b u (u + v)| ≤ K * 2 ^ v := by
  have hK1 := one_le_of_windowContracting hK
  have h3 : (3 : ℝ) ^ ones b u (u + v) ≤ K * 2 ^ v := by exact_mod_cast (hK u v).1
  exact abs_sub_le_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) hK1) (by positivity) h3

/-- On a window-contracting itinerary the denominator has the size of the shift's. -/
theorem abs_den_le_of_contracting (b : ℕ → Bool) (K : ℕ) (hK : WindowContracting b K)
    (u v : ℕ) : |(den b u v : ℝ)| ≤ 2 * (K : ℝ) ^ 2 * 2 ^ (u + v) := by
  have h1 : (3 : ℝ) ^ ones b 0 u ≤ K * 2 ^ u := by
    have := (hK 0 u).1
    simp only [zero_add] at this
    exact_mod_cast this
  have h2 := abs_two_pow_sub_le_of_contracting b K hK u v
  have key : (den b u v : ℝ) = (3 : ℝ) ^ ones b 0 u * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v)) := by
    unfold den; push_cast; ring
  rw [key, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ ones b 0 u)]
  have h := mul_le_mul h1 h2 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ K * 2 ^ u)
  have e : (K : ℝ) * 2 ^ u * (K * 2 ^ v) = (K : ℝ) ^ 2 * 2 ^ (u + v) := by rw [pow_add]; ring
  have h0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 * 2 ^ (u + v) := by positivity
  linarith

/-- On a window-contracting itinerary the numerator has the size of the shift's. -/
theorem abs_num_le_of_contracting (b : ℕ → Bool) (K : ℕ) (hK : WindowContracting b K)
    (u v : ℕ) : |(num b u v : ℝ)| ≤ 2 * (K : ℝ) ^ 2 * 2 ^ (u + v) := by
  have hK1 := one_le_of_windowContracting hK
  have hc1 : ((cst b u v : ℕ) : ℝ) ≤ K * 2 ^ v := by exact_mod_cast (hK u v).2
  have hc2 : ((cst b 0 u : ℕ) : ℝ) ≤ K * 2 ^ u := by exact_mod_cast (hK 0 u).2
  have h2 := abs_two_pow_sub_le_of_contracting b K hK u v
  have key : (num b u v : ℝ) = (2 : ℝ) ^ u * (cst b u v : ℝ) -
      (cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v)) := by
    unfold num; push_cast; ring
  rw [key]
  have t1 : |(2 : ℝ) ^ u * (cst b u v : ℝ)| ≤ 2 ^ u * (K * 2 ^ v) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ u),
      abs_of_nonneg (Nat.cast_nonneg (cst b u v))]
    exact mul_le_mul_of_nonneg_left hc1 (by positivity)
  have t2 : |(cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v))| ≤ K * 2 ^ u * (K * 2 ^ v) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (cst b 0 u))]
    exact mul_le_mul hc2 h2 (abs_nonneg _) (by positivity)
  have t3 := abs_sub_le_add ((2 : ℝ) ^ u * (cst b u v : ℝ))
    ((cst b 0 u : ℝ) * ((2 : ℝ) ^ v - 3 ^ ones b u (u + v)))
  have e1 : (2 : ℝ) ^ u * (K * 2 ^ v) = K * 2 ^ (u + v) := by rw [pow_add]; ring
  have e2 : (K : ℝ) * 2 ^ u * (K * 2 ^ v) = (K : ℝ) ^ 2 * 2 ^ (u + v) := by rw [pow_add]; ring
  have hKK : (K : ℝ) * 2 ^ (u + v) ≤ (K : ℝ) ^ 2 * 2 ^ (u + v) := by
    have : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  linarith

/-- **The Liouville rung on window-contracting itineraries: the degree is the exponent.**  If
`x` is an irrational root of `P`, `deg P ≤ D`, and its `3x + 1` itinerary is window-contracting,
every window `[u, u + ℓ)` of period `v` has `u + ℓ ≤ D (u + v) + K'`. -/
@[blueprint (title := "Liouville rung on contracting 3x+1 itineraries: a root of a degree-D polynomial has repetition exponent at most D")]
theorem window_le_of_root_contracting (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (P : Polynomial ℤ) (hP0 : P ≠ 0)
    (hPx : Polynomial.aeval (o 0) P = 0) (hirr : ¬ IsRat (o 0)) (D : ℕ) (hD : P.natDegree ≤ D)
    (K : ℕ) (hK : WindowContracting b K) :
    ∃ K' : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) → u + ℓ ≤ D * (u + v) + K' := by
  obtain ⟨C, hC, h⟩ := liouville_window_of_root o b horb P hP0 hPx hirr D hD
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (C * (2 * (K : ℝ) ^ 2) ^ D)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨c, fun u v ℓ hv hvl hper => ?_⟩
  have h1 := h u v ℓ hv hvl hper _ (abs_num_le_of_contracting b K hK u v)
    (abs_den_le_of_contracting b K hK u v)
  have e : (2 * (K : ℝ) ^ 2 * 2 ^ (u + v)) ^ D = (2 * (K : ℝ) ^ 2) ^ D * 2 ^ ((u + v) * D) := by
    rw [mul_pow, ← pow_mul]
  have h2 : (2 : ℝ) ^ (u + ℓ) < 2 ^ (c + (u + v) * D) := by
    rw [pow_add (2 : ℝ) c]
    calc (2 : ℝ) ^ (u + ℓ) ≤ C * (2 * (K : ℝ) ^ 2 * 2 ^ (u + v)) ^ D := h1
      _ = C * (2 * (K : ℝ) ^ 2) ^ D * 2 ^ ((u + v) * D) := by rw [e]; ring
      _ < 2 ^ c * 2 ^ ((u + v) * D) := mul_lt_mul_of_pos_right hc (by positivity)
  have h3 : u + ℓ < c + (u + v) * D :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  have e2 : (u + v) * D = D * (u + v) := mul_comm _ _
  omega

/-- **Degree of a Sturmian-itinerary point.**  Let the `3x + 1` itinerary of `x` be the
characteristic Sturmian word with directive sequence `d`, some standard pair contracting.  Then
`x` is not a root of any nonzero `P ∈ ℤ[X]` with `deg P ≤ d_{n+1} + 1` for infinitely many `n`.
Unconditional. -/
@[blueprint (title := "Unconditional: a low-slope Sturmian 3x+1 itinerary point has degree above 1 + limsup of the directive sequence")]
theorem aeval_ne_zero_of_sturmian_itinerary (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n0 : ℕ)
    (hc1 : 3 ^ (st x d n0).count true < 2 ^ (st x d n0).length)
    (hc2 : 3 ^ (pv x d n0).count true < 2 ^ (pv x d n0).length)
    (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) (P : Polynomial ℤ) (hP0 : P ≠ 0)
    (hdeg : ∀ N, ∃ n ≥ N, P.natDegree ≤ d (n + 1) + 1) : Polynomial.aeval (o 0) P ≠ 0 := by
  intro hPx
  have hirr := not_rational_of_sturmian_itinerary x d hd n0 hc1 hc2 o horb
  have hK := windowContracting_of_blockCover _ _ (blockCover_cw x d hd n0 hc1 hc2)
  obtain ⟨K', h⟩ := window_le_of_root_contracting o _ horb P hP0 hPx hirr _ le_rfl _ hK
  obtain ⟨n, hn, hdn⟩ := hdeg (K' + 2)
  have hlen0 := lt_st_length x hd n
  have hlen1 := (length_pos x d (n + 1)).1
  have hlen2 := lt_st_length x hd (n + 2)
  have hrec : (st x d (n + 2)).length =
      d (n + 1) * (st x d (n + 1)).length + (st x d n).length := st_length_succ x d (n + 1)
  have hb := h 0 (st x d (n + 1)).length
    ((st x d (n + 2)).length + (st x d (n + 1)).length - 2) hlen1 (by omega)
    (fun k _ hk => cw_period x hd n k (by omega))
  have hmul : P.natDegree * (st x d (n + 1)).length ≤
      (d (n + 1) + 1) * (st x d (n + 1)).length := Nat.mul_le_mul_right _ hdn
  have e : (d (n + 1) + 1) * (st x d (n + 1)).length =
      d (n + 1) * (st x d (n + 1)).length + (st x d (n + 1)).length := by ring
  simp only [zero_add] at hb
  omega

/-- **The Fibonacci-itinerary point is not quadratic.**  The 2-adic integer whose `3x + 1`
itinerary is the Fibonacci word, or its complement, is not a root of any nonzero integer
polynomial of degree at most `2`.  Unconditional; the Fibonacci prefixes have repetition exponent
`1 + φ > 2`. -/
@[blueprint (title := "Unconditional: the 2-adic integer with a Fibonacci 3x+1 itinerary is neither rational nor quadratic")]
theorem not_quadratic_of_fibonacci_itinerary (o : ℕ → ℤ_[2])
    (hfib : IsOrbit (3 : ℤ_[2]) 1 o CollatzFibonacci.fw ∨
      IsOrbit (3 : ℤ_[2]) 1 o (fun n => !CollatzFibonacci.fw n))
    (P : Polynomial ℤ) (hP0 : P ≠ 0) (hdeg : P.natDegree ≤ 2) :
    Polynomial.aeval (o 0) P ≠ 0 := by
  rcases hfib with h | h
  · have e : cw false (fun _ => 1) = CollatzFibonacci.fw := funext cw_fib
    rw [← e] at h
    exact aeval_ne_zero_of_sturmian_itinerary false _ (fun _ => le_rfl) 1 (by decide) (by decide)
      o h P hP0 (fun N => ⟨N, le_rfl, hdeg⟩)
  · have e : cw true (fun _ => 1) = fun n => !CollatzFibonacci.fw n := funext cw_fib_compl
    rw [← e] at h
    exact aeval_ne_zero_of_sturmian_itinerary true _ (fun _ => le_rfl) 4 (by decide) (by decide)
      o h P hP0 (fun N => ⟨N, le_rfl, hdeg⟩)

/-- A characteristic Sturmian word with unbounded directive sequence is Liouville-stammering. -/
theorem liouvilleStammers_cw (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hunb : ∀ M N : ℕ, ∃ n ≥ N, M ≤ d n) : LiouvilleStammers (cw x d) := by
  intro D K
  obtain ⟨n', hn', hdn⟩ := hunb (27 * D + K + 1) 1
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  have hlen0 := (length_pos x d n).1
  have hlen1 := (length_pos x d (n + 1)).1
  have hlen2 := lt_st_length x hd (n + 2)
  have hrec : (st x d (n + 2)).length =
      d (n + 1) * (st x d (n + 1)).length + (st x d n).length := st_length_succ x d (n + 1)
  have hmul : (27 * D + K + 1) * (st x d (n + 1)).length ≤
      d (n + 1) * (st x d (n + 1)).length := Nat.mul_le_mul_right _ hdn
  have e : (27 * D + K + 1) * (st x d (n + 1)).length =
      27 * D * (st x d (n + 1)).length + (K + 1) * (st x d (n + 1)).length := by ring
  have hK : K + 1 ≤ (K + 1) * (st x d (n + 1)).length := Nat.le_mul_of_pos_right _ hlen1
  refine ⟨0, (st x d (n + 1)).length,
    (st x d (n + 2)).length + (st x d (n + 1)).length - 2, hlen1, by omega,
    fun k _ hk => cw_period x hd n k (by omega), ?_⟩
  simp only [zero_add]
  omega

/-- **Every slope, unconditional.**  An algebraic 2-adic integer whose `3x + 1` itinerary is a
characteristic Sturmian word with unbounded directive sequence is rational. -/
theorem isRat_of_sturmian_unbounded (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hunb : ∀ M N : ℕ, ∃ n ≥ N, M ≤ d n) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) (halg : IsAlgebraic ℤ (o 0)) : IsRat (o 0) :=
  isRat_of_liouvilleStammers o _ horb halg (liouvilleStammers_cw x d hd hunb)

/-! ### The crux instance: explicit constants for `√17` -/

/-- **Effective bound at `√17`.**  In the `3x + 1` itinerary of a 2-adic square root of `17`, a
window `[u, u + ℓ)` of period `v` has `u + ℓ ≤ 4 (u + v) + 6`.  Unconditional and explicit; the
conjecture `CollatzBorel.SqrtSeventeenCollatzNormal` predicts `ℓ = O(log u)`. -/
@[blueprint (title := "Effective: a period-v window at position u in the 3x+1 itinerary of sqrt 17 has u + l <= 4(u+v) + 6")]
theorem sqrt17_window (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (h17 : o 0 ^ 2 = 17) (u v ℓ : ℕ) (hv : 0 < v) (hvl : v ≤ ℓ)
    (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) : u + ℓ ≤ 4 * (u + v) + 6 := by
  set p : ℤ := num b u v with hp
  set q : ℤ := den b u v with hq
  set H : ℝ := 2 * 3 ^ (u + v) with hH
  have hpH : |(p : ℝ)| ≤ H := abs_num_le b u v
  have hqH : |(q : ℝ)| ≤ H := abs_den_le b u v
  have hqodd : Odd q := odd_den b u v hv
  have hq0 : q ≠ 0 := by rintro h; rw [h] at hqodd; exact absurd hqodd (by decide)
  have hirr := not_isRat_of_sq_eq_seventeen h17
  have hfac : ((17 * q ^ 2 - p ^ 2 : ℤ) : ℤ_[2]) =
      ((q : ℤ_[2]) * o 0 - p) * ((q : ℤ_[2]) * o 0 + p) := by
    push_cast; linear_combination (-(q : ℤ_[2]) ^ 2) * h17
  have hI : 17 * q ^ 2 - p ^ 2 ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hfac
    rcases mul_eq_zero.mp hfac.symm with h | h
    · exact hirr ⟨q, p, hq0, sub_eq_zero.mp h⟩
    · exact hirr ⟨q, -p, hq0, by push_cast; linear_combination h⟩
  have h1 := one_le_abs_mul_norm hI
  have h2 : ‖((17 * q ^ 2 - p ^ 2 : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ)⁻¹ ^ (u + ℓ) := by
    rw [hfac, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans
      (approx_den o b horb u v ℓ hvl hper)
  have hH0 : 0 ≤ H := (abs_nonneg _).trans hpH
  have hp2 : (p : ℝ) ^ 2 ≤ H ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (p : ℝ)) hpH 2
    rwa [sq_abs] at this
  have hq2 : (q : ℝ) ^ 2 ≤ H ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (q : ℝ)) hqH 2
    rwa [sq_abs] at this
  have h3 : |((17 * q ^ 2 - p ^ 2 : ℤ) : ℝ)| ≤ 17 * H ^ 2 := by
    push_cast
    exact abs_sub_le_of_nonneg_of_le (by positivity) (by linarith) (by positivity)
      (by nlinarith [sq_nonneg H])
  have hpos : (0 : ℝ) < 2 ^ (u + ℓ) := by positivity
  have h4 : (1 : ℝ) ≤ 17 * H ^ 2 * (2 : ℝ)⁻¹ ^ (u + ℓ) :=
    h1.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos, one_mul] at h4
  have h9 : ((3 : ℝ) ^ (u + v)) ^ 2 ≤ (2 : ℝ) ^ (4 * (u + v)) := by
    rw [← pow_mul, mul_comm, pow_mul, pow_mul (2 : ℝ) 4]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hH2 : H ^ 2 ≤ 2 ^ (4 * (u + v) + 2) := by
    have e1 : H ^ 2 = 4 * ((3 : ℝ) ^ (u + v)) ^ 2 := by rw [hH]; ring
    have e2 : (2 : ℝ) ^ (4 * (u + v) + 2) = 4 * 2 ^ (4 * (u + v)) := by ring
    rw [e1, e2]
    linarith
  have h5 : (2 : ℝ) ^ (u + ℓ) < 2 ^ (5 + (4 * (u + v) + 2)) := by
    rw [pow_add (2 : ℝ) 5]
    have h17' : (17 : ℝ) < 2 ^ 5 := by norm_num
    have hpos2 : (0 : ℝ) < 2 ^ (4 * (u + v) + 2) := by positivity
    calc (2 : ℝ) ^ (u + ℓ) ≤ 17 * H ^ 2 := h4
      _ ≤ 17 * 2 ^ (4 * (u + v) + 2) := mul_le_mul_of_nonneg_left hH2 (by norm_num)
      _ < 2 ^ 5 * 2 ^ (4 * (u + v) + 2) := mul_lt_mul_of_pos_right h17' hpos2
  have h6 : u + ℓ < 5 + (4 * (u + v) + 2) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h5
  omega

/-- A run of equal letters starting at position `u` in the `3x + 1` itinerary of `√17` has
length at most `3 u + 10`. -/
theorem sqrt17_run (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (h17 : o 0 ^ 2 = 17) (u ℓ : ℕ) (hrun : ∀ k, u ≤ k → k < u + ℓ → b k = b u) :
    ℓ ≤ 3 * u + 10 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · omega
  have := sqrt17_window o b horb h17 u 1 ℓ one_pos hℓ
    (fun k hk hk' => (hrun (k + 1) (by omega) (by omega)).trans (hrun k hk (by omega)).symm)
  omega

/-! ### A count of odd steps: the logarithmic floor and the open power law -/

/-- If every window `[B^n, B^{n+1})` contains a `true`, the first `B^n` terms contain `n`. -/
theorem le_ones_pow (β : ℕ → Bool) (B : ℕ)
    (h : ∀ n, ∃ k, B ^ n ≤ k ∧ k < B ^ (n + 1) ∧ β k = true) : ∀ n, n ≤ ones β 0 (B ^ n) := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨k, hk1, hk2, hk⟩ := h n
    have hle : B ^ n ≤ B ^ (n + 1) := hk1.trans hk2.le
    have hpos : 0 < ones β (B ^ n) (B ^ (n + 1)) := by
      unfold ones
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk1, hk2⟩, hk⟩⟩
    have := ones_add β (Nat.zero_le (B ^ n)) hle
    omega

/-- **Logarithmic floor, unconditional.**  The `3x + 1` orbit of an algebraic irrational 2-adic
integer takes at least `n` odd steps and at least `n` even steps among its first `B^n` steps:
both counts are at least `log_B N`.  (The conjecture `IrrationalCollatzBorel` predicts `N / 2`.) -/
@[blueprint (title := "Unconditional floor: an algebraic irrational takes at least log_B N odd and log_B N even 3x+1 steps among the first N")]
theorem log_floor_of_algebraic_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ n, n ≤ ones b 0 (B ^ n) ∧ n ≤ ones (fun k => !b k) 0 (B ^ n) := by
  obtain ⟨D, K, h⟩ := window_le_of_algebraic_irrational o b horb halg hirr
  have key : ∀ (c : Bool) (n : ℕ), ∃ k, (27 * D + K + 2) ^ n ≤ k ∧
      k < (27 * D + K + 2) ^ (n + 1) ∧ b k = c := by
    intro c n
    by_contra hno
    have hconst : ∀ k, (27 * D + K + 2) ^ n ≤ k → k < (27 * D + K + 2) ^ (n + 1) → b k = !c := by
      intro k h1 h2
      have hne : b k ≠ c := fun hk => hno ⟨k, h1, h2, hk⟩
      cases hb : b k <;> cases c <;> simp_all
    have hBn : 1 ≤ (27 * D + K + 2) ^ n := Nat.one_le_pow _ _ (by omega)
    have e : (27 * D + K + 2) ^ (n + 1) =
        27 * D * (27 * D + K + 2) ^ n + (K + 2) * (27 * D + K + 2) ^ n := by rw [pow_succ]; ring
    have h1 : K + 2 ≤ (K + 2) * (27 * D + K + 2) ^ n := Nat.le_mul_of_pos_right _ hBn
    have h2 : 27 * D ≤ 27 * D * (27 * D + K + 2) ^ n := Nat.le_mul_of_pos_right _ hBn
    have h3 : 2 * (27 * D + K + 2) ^ n ≤ (K + 2) * (27 * D + K + 2) ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    have e3 : 27 * D * ((27 * D + K + 2) ^ n + 1) =
        27 * D * (27 * D + K + 2) ^ n + 27 * D := by ring
    have hw := h ((27 * D + K + 2) ^ n) 1 ((27 * D + K + 2) ^ (n + 1) - (27 * D + K + 2) ^ n)
      one_pos (by omega)
      (fun k hk1 hk2 => by
        rw [hconst k hk1 (by omega), hconst (k + 1) (by omega) (by omega)])
    omega
  refine ⟨27 * D + K + 2, by omega, fun n =>
    ⟨le_ones_pow b _ (key true) n, le_ones_pow _ _ (fun m => ?_) n⟩⟩
  obtain ⟨k, h1, h2, hk⟩ := key false m
  exact ⟨k, h1, h2, by simp [hk]⟩

/-- The count of the word `[1]` in the first `n` letters is the number of odd steps. -/
theorem count_one_eq_ones (b : ℕ → Bool) (n : ℕ) :
    countOccurrences [1] ((List.range n).map (bits b)) = ones b 0 n := by
  rw [countOccurrences_range_map]
  unfold ones
  rw [Nat.Ico_zero_eq_range]
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
  simp only [MatchesAt, List.length_singleton]
  constructor
  · rintro ⟨-, h1, h2⟩
    have := h2 0 (by norm_num)
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_zero, bits, List.getD_cons_zero] at this
    cases hbi : b i <;> simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, by omega, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    simp [bits, h2]

/-- **Node, now proved: a power law for the number of odd steps.**  The `3x + 1` orbit of an
algebraic irrational 2-adic integer takes at least `c N^θ` odd steps among its first `N`, for some
`θ, c > 0`.

**Status (2026-12-05, lane C lap 5): a theorem**, `CollatzCarry.oddStepPowerLaw`, with
`θ = 1/(D + 1)` for a root of an integer polynomial of degree `D`
(`CollatzCarry.count_of_algebraic`).  This statement is unchanged.  The lap-4 text below judged it
out of reach because summing the carries gives only the logarithmic floor; that computation is
right, the conclusion drawn from it was not.  Counting the *runs* of zero carry coefficients
works: across a run of `g` zeros a nonzero carry, an element of `3^{-D t} ℤ` of bounded size,
halves `g` times, so `g ≤ D t log₂ 3 + O(1)`, and there are at most `(D + 1)(t + 1)^D` nonzero
coefficients below `N` (`CollatzCarry.carry_count`).  The sign problem is removed by shifting the
orbit (`CollatzCarry.shift_coeff_pos`).  The next node up is `CollatzCarry.OddStepPositiveDensity`.
The carry theorem is now packaged on the exact nonrepeating branch as
`CollatzCarry.algebraicPowerLawDichotomy`: every algebraic orbit repeats or has power-law many odd
steps.  Irrationality is needed here only to rule out the repeating branch.

Lap-4 text, kept as a record: believed true (it follows from `IrrationalCollatzBorel` with `θ = 1`,
`oddStepPowerLaw_of_irrationalCase`).  Proved: the logarithmic
floor `log_floor_of_algebraic_irrational`, which is what repetition bounds give (a long run of even
steps is a window of period 1); the stammering rungs cannot do better, because few odd steps do
not force a run of even steps comparable to its position.

Mechanism: none verified.  Candidate: the carry count of Bailey, Borwein, Crandall and Pomerance
for sparse binary expansions of real algebraic numbers (at least `c N^{1/deg}` nonzero digits;
J. Théor. Nombres Bordeaux 16, 2004).  A web search (2026-12-05; titles and snippets only)
reports an effective version by Adamczewski and Faverjon and a
`p`-adic version by Kaneko (RIMS Kôkyûroku).  Unchecked here: the proofs, and the transfer to
Bernstein's series `x = -∑ 2^{d_i} / 3^{i + 1}`, whose terms are `S`-units rather than digits.
Paper computation (lap 4, not in Lean): in the model case where `y = -x` is a root
of a polynomial with nonnegative coefficients, the carries `σ_R = 2^{-R} ∑_{m < R} c(m) 2^m` of
`P(x) = 0` are positive elements of `3^{-D t} ℤ` (`t` the number of odd steps before `R`), and
their sum over `R ≤ N` is bounded by a constant, because the weights `3^{-(i + 1)}` are summable.
So the count closes only as `N ≤ C · 3^{D t}`: the logarithmic floor again.  A power law needs a
lower bound for the carries far above `3^{-D t}`, which the binary argument does not supply.

Both hypotheses are needed: irrationality (`not_oddStepPowerLaw_without_irrationality`, false at
`x = 0`) and algebraicity (`not_powerLaw_lio`: the transcendental point with odd steps at the
factorial times has at most `n` odd steps among its first `(n + 2)!`). -/
def OddStepPowerLaw : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ IsRat (o 0) →
    ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧ ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones b 0 N : ℝ)

/-- Edge: the irrational half of the dichotomy gives the power law with `θ = 1`, `c = 1/4`. -/
theorem oddStepPowerLaw_of_irrationalCase (h : IrrationalCollatzBorel) : OddStepPowerLaw := by
  intro o b horb halg hirr
  have hlim := h o b horb halg hirr [1] (by simp) (by simp)
  simp only [List.length_singleton, pow_one, Nat.cast_ofNat] at hlim
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / 4 < (countOccurrences [1] ((List.range n).map (bits b)) : ℝ) / n :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, 1 / 4, max N₀ 1, one_pos, by norm_num, fun N hN' => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h1 := hN₀ N ((le_max_left _ _).trans hN')
  rw [count_one_eq_ones, lt_div_iff₀ hNpos] at h1
  rw [Real.rpow_one]
  exact h1.le

/-- Degenerate-case verdict: without the irrationality hypothesis the power law is false, at the
rational point `0` (itinerary constantly even). -/
theorem not_oddStepPowerLaw_without_irrationality :
    ¬ ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧ ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones b 0 N : ℝ) := by
  intro h
  obtain ⟨θ, c, N₀, -, hc, hb⟩ := h (fun _ => 0) (fun _ => false) (fun k => by simp)
    isAlgebraic_zero
  have h1 := hb (N₀ + 1) (by omega)
  have h0 : ones (fun _ => false) 0 (N₀ + 1) = 0 := by simp [ones]
  rw [h0, Nat.cast_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos hc (Real.rpow_pos_of_pos (by positivity) θ)))

/-! ### A `3x + 1` Liouville number -/

/-- The itinerary with odd steps exactly at the times `2!, 3!, 4!, …`. -/
noncomputable def lio (k : ℕ) : Bool := by
  classical exact decide (∃ n : ℕ, k = (n + 2).factorial)

theorem lio_eq_true_iff (k : ℕ) : lio k = true ↔ ∃ n : ℕ, k = (n + 2).factorial := by
  unfold lio; simp

theorem lio_self (n : ℕ) : lio (n + 2).factorial = true := (lio_eq_true_iff _).mpr ⟨n, rfl⟩

theorem lio_between {n k : ℕ} (h1 : (n + 2).factorial < k) (h2 : k < (n + 3).factorial) :
    lio k = false := by
  rw [← Bool.not_eq_true, lio_eq_true_iff]
  rintro ⟨j, rfl⟩
  have a := (Nat.factorial_lt (by omega : 0 < n + 2)).mp h1
  have c := (Nat.factorial_lt (by omega : 0 < j + 2)).mp h2
  omega

theorem factorial_gap (n : ℕ) : (n + 2).factorial + 2 ≤ (n + 3).factorial := by
  have h := Nat.self_le_factorial (n + 2)
  have e : (n + 3).factorial = n * (n + 2).factorial + 3 * (n + 2).factorial := by
    rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ]; ring
  have := Nat.zero_le (n * (n + 2).factorial)
  omega

theorem lio_isolated (k : ℕ) (h : lio k = true) : lio (k + 1) = false := by
  obtain ⟨n, rfl⟩ := (lio_eq_true_iff k).mp h
  have := factorial_gap n
  exact lio_between (n := n) (by omega) (by omega)

theorem lio_not_eventually_periodic : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, lio (k + p) = lio k := by
  rintro ⟨m, p, hp, hper⟩
  have hF := Nat.self_le_factorial (m + p + 2)
  have e : (m + p + 3).factorial =
      (m + p) * (m + p + 2).factorial + 3 * (m + p + 2).factorial := by
    rw [show m + p + 3 = (m + p + 2) + 1 by omega, Nat.factorial_succ]; ring
  have := Nat.zero_le ((m + p) * (m + p + 2).factorial)
  have h1 := hper (m + p + 2).factorial (by omega)
  rw [lio_self, lio_between (n := m + p) (by omega) (by omega)] at h1
  exact Bool.false_ne_true h1

theorem liouvilleStammers_lio : LiouvilleStammers lio := by
  intro D K
  have hF := Nat.self_le_factorial (81 * D + K + 2)
  have hgap := factorial_gap (81 * D + K)
  have e : (81 * D + K + 3).factorial =
      27 * D * (81 * D + K + 2).factorial + 54 * D * (81 * D + K + 2).factorial +
        (K + 3) * (81 * D + K + 2).factorial := by
    rw [show 81 * D + K + 3 = (81 * D + K + 2) + 1 by omega, Nat.factorial_succ]; ring
  have hmul1 : 54 * D ≤ 54 * D * (81 * D + K + 2).factorial :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hmul2 : K + 3 ≤ (K + 3) * (81 * D + K + 2).factorial :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e2 : 27 * D * ((81 * D + K + 2).factorial + 1 + 1) =
      27 * D * (81 * D + K + 2).factorial + 54 * D := by ring
  refine ⟨(81 * D + K + 2).factorial + 1, 1,
    (81 * D + K + 3).factorial - (81 * D + K + 2).factorial - 1, one_pos, by omega,
    fun k hk hk' => ?_, by omega⟩
  rw [lio_between (n := 81 * D + K) (by omega) (by omega),
    lio_between (n := 81 * D + K) (by omega) (by omega)]

/-- An itinerary with no two consecutive odd steps is a concatenation of the contracting blocks
`0` and `10`, up to a pending final `1`. -/
theorem blocky_isolated (b : ℕ → Bool) (hiso : ∀ k, b k = true → b (k + 1) = false) (m : ℕ) :
    ∃ w : List Bool, Blocky 2 w ∧
      ((List.range m).map b = w ∨ ((List.range m).map b = w ++ [true] ∧ b m = false)) := by
  induction m with
  | zero => exact ⟨[], Blocky.nil, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨w, hw, h | ⟨h, hm⟩⟩ := ih
    · cases hb : b m
      · exact ⟨w ++ [false], hw.append (Blocky.single _ (by simp) (by decide)),
          Or.inl (by rw [List.range_succ, List.map_append, h]; simp [hb])⟩
      · exact ⟨w, hw, Or.inr ⟨by rw [List.range_succ, List.map_append, h]; simp [hb],
          hiso m hb⟩⟩
    · exact ⟨w ++ [true, false], hw.append (Blocky.single _ (by simp) (by decide)),
        Or.inl (by rw [List.range_succ, List.map_append, h]; simp [hm])⟩

/-- **No two consecutive odd steps: block-covered.**  So the periodicity conjecture holds on such
itineraries (`CollatzContracting.not_injective_of_rational_of_blockCover`). -/
theorem blockCover_of_isolated (b : ℕ → Bool) (hiso : ∀ k, b k = true → b (k + 1) = false) :
    BlockCover b 2 := by
  intro k
  obtain ⟨w, hw, h | ⟨h, hk⟩⟩ := blocky_isolated b hiso k
  · refine ⟨(List.range k).map b, by rw [h]; exact hw, by simp, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi]; simp
  · refine ⟨(List.range (k + 1)).map b, ?_, by simp, fun i hi => ?_⟩
    · have : (List.range (k + 1)).map b = w ++ [true, false] := by
        rw [List.range_succ, List.map_append, h]; simp [hk]
      rw [this]; exact hw.append (Blocky.single _ (by simp) (by decide))
    · rw [List.getD_eq_getElem _ _ hi]; simp

theorem lio_lt_two {k : ℕ} (hk : k < 2) : lio k = false := by
  rw [← Bool.not_eq_true, lio_eq_true_iff]
  rintro ⟨j, rfl⟩
  have := Nat.self_le_factorial (j + 2)
  omega

/-- The factorial itinerary has at most `n` odd steps among its first `(n + 2)!`. -/
theorem ones_lio_le (n : ℕ) : ones lio 0 (n + 2).factorial ≤ n := by
  induction n with
  | zero =>
    have h2 : (0 + 2).factorial = 2 := rfl
    have : ones lio 0 (0 + 2).factorial = 0 := by
      unfold ones
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k hk
      have hk2 : k < 2 := by rw [← h2]; exact (Finset.mem_Ico.mp hk).2
      simp [lio_lt_two hk2]
    omega
  | succ n ih =>
    have hgap := factorial_gap n
    have hsplit := ones_add lio (Nat.zero_le (n + 2).factorial)
      (show (n + 2).factorial ≤ (n + 3).factorial by omega)
    have hone : ones lio (n + 2).factorial (n + 3).factorial ≤ 1 := by
      unfold ones
      rw [Finset.card_le_one]
      have key : ∀ k, (n + 2).factorial ≤ k → k < (n + 3).factorial → lio k = true →
          k = (n + 2).factorial := by
        intro k h1 h2 h3
        by_contra hne
        rw [lio_between (n := n) (lt_of_le_of_ne h1 (Ne.symm hne)) h2] at h3
        exact Bool.false_ne_true h3
      intro a ha c hc
      rw [Finset.mem_filter, Finset.mem_Ico] at ha hc
      rw [key a ha.1.1 ha.1.2 ha.2, key c hc.1.1 hc.1.2 hc.2]
    have e : n + 1 + 2 = n + 3 := by omega
    rw [e]
    omega

theorem two_pow_le_factorial (n : ℕ) : 2 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc 2 ^ n * 2 ≤ (n + 2).factorial * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 * (n + 2).factorial := mul_comm _ _
      _ ≤ (n + 2 + 1) * (n + 2).factorial := Nat.mul_le_mul_right _ (by omega)

/-- **Known-false sibling of `OddStepPowerLaw`.**  The factorial itinerary satisfies no power law:
algebraicity cannot be dropped from the open node. -/
theorem not_powerLaw_lio : ¬ ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
    ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones lio 0 N : ℝ) := by
  rintro ⟨θ, c, N₀, hθ, hc, h⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (2 : ℝ) ^ (θ / 2) := ⟨_, rfl⟩
  have ha1 : 1 < a := by rw [ha]; exact Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, a = 1 + η := ⟨a - 1, by ring⟩
  have hη0 : 0 < η := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N₀ : ℝ) (1 / (c * η ^ 2)))
  have hnN : N₀ ≤ n := by exact_mod_cast ((le_max_left _ _).trans hn.le)
  have hn1 : 1 / (c * η ^ 2) < n := (le_max_right _ _).trans_lt hn
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn1
  have hF : n ≤ (n + 2).factorial := (Nat.le_add_right n 2).trans (Nat.self_le_factorial _)
  have h1 := h (n + 2).factorial (hnN.trans hF)
  have h2 : (ones lio 0 (n + 2).factorial : ℝ) ≤ n := by exact_mod_cast ones_lio_le n
  have eL : (a ^ n) ^ 2 = (2 : ℝ) ^ ((n : ℝ) * θ) := by
    rw [ha, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have eR : ((2 : ℝ) ^ n) ^ θ = (2 : ℝ) ^ ((n : ℝ) * θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h3 : (a ^ n) ^ 2 ≤ ((n + 2).factorial : ℝ) ^ θ := by
    rw [eL, ← eR]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast two_pow_le_factorial n) hθ.le
  have h4 : 1 + (n : ℝ) * η ≤ a ^ n := by
    rw [hη]; exact one_add_mul_le_pow (by linarith) n
  have h5 : ((n : ℝ) * η) ^ 2 ≤ (a ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h6 : c * ((n : ℝ) * η) ^ 2 ≤ n :=
    (mul_le_mul_of_nonneg_left (h5.trans h3) hc.le).trans (h1.trans h2)
  have h7 : c * η ^ 2 * n ≤ 1 := by
    have : c * η ^ 2 * n * n ≤ 1 * n := by
      linarith [h6, show c * ((n : ℝ) * η) ^ 2 = c * η ^ 2 * n * n by ring]
    exact le_of_mul_le_mul_right this hnpos
  rw [div_lt_iff₀ (by positivity)] at hn1
  linarith

/-- **A `3x + 1` Liouville number.**  The 2-adic integer whose `3x + 1` orbit takes its odd steps
exactly at the times `2!, 3!, 4!, …` is transcendental.  No hypothesis. -/
@[blueprint (title := "Unconditional: the 2-adic integer with 3x+1 odd steps exactly at the factorial times is transcendental")]
theorem transcendental_of_lio_itinerary (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o lio) :
    Transcendental ℤ (o 0) :=
  not_algebraic_of_liouville_blockCover o lio horb 2 (blockCover_of_isolated lio lio_isolated)
    liouvilleStammers_lio lio_not_eventually_periodic

/-- Non-vacuity: the point exists (and is unique, `CollatzItinerary.existsUnique_point_of_itinerary`). -/
theorem exists_transcendental_lio_point :
    ∃ o : ℕ → ℤ_[2], IsOrbit (3 : ℤ_[2]) 1 o lio ∧ Transcendental ℤ (o 0) := by
  obtain ⟨o, ho⟩ := CollatzItinerary.exists_orbit_of_itinerary lio
  exact ⟨o, ho, transcendental_of_lio_itinerary o ho⟩

end NormalNumbers.ConjugateDrift.CollatzLiouville
