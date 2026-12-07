/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzLiouville
import NormalNumbers.ConjugateDrift.CollatzComplexity

/-!
# The rational half on stammering itineraries: repetition exponent at most `log₂ 3`

`CollatzContracting` proves the periodicity conjecture on block-contracting itineraries (the orbit
is bounded).  This file proves it on the opposite kind of itinerary, at every ones-density: an
itinerary with repetitions of exponent above `log₂ 3`.

**The archimedean Liouville bound** (`int_window`).  Let `a` be an integer orbit of `3x + D` whose
parity sequence has period `v` on the window `[u, u + ℓ)`.  The points `a u` and `a (u + v)` have
the same itinerary for `ℓ - v` steps, so `2^{ℓ - v}` divides `a u - a (u + v)`
(`orbit_diff_gen`: `2ⁿ (aₙ - a'ₙ) = 3ᵗ (a₀ - a'₀)`).  Either the two points are equal, and the
orbit has entered a cycle, or `2^{ℓ - v} ≤ |a u| + |a (u + v)|`.  An integer orbit grows at most
like `(3/2)ⁿ` (`growth`), so `2^{u + ℓ} ≤ 2 · 3^{u + v} (|a 0| + |D|)`.

In exponents (`int_window_exponent`, through `3¹⁷ ≤ 2²⁷`): a non-repeating integer orbit has
`17 (u + ℓ) ≤ 27 (u + v) + K` on every window.  The repetition exponent `(u + ℓ) / (u + v)` of the
itinerary of a rational with a non-repeating orbit is at most `log₂ 3 + o(1)`.  For an algebraic
irrational of degree `D` Liouville gives `D log₂ 3`
(`CollatzLiouville.window_le_of_algebraic_irrational`, `17 (u + ℓ) ≤ 27 D (u + v) + K`): the
rational bound is the case `D = 1` of one inequality, read at the real place instead of the 2-adic
one.  The Subspace Theorem improves `D log₂ 3` to `1 + δ log₂ 3` for irrationals.

The intermediate statement `int_window_size` is the mechanism in one line: a repetition of the
parity sequence is paid for by the size of the orbit, `2^{ℓ - v} ≤ |a u| + |a (u + v)|`.  With the
pigeonhole of `CollatzComplexity` it gives `exp_large_of_linearComplexity`: a non-repeating integer
orbit whose parity sequence has at most `C n` factors of length `n` (for arbitrarily large `n`) is
at least `2^{n/C - 1}` infinitely often.

**Consequences**, all unconditional.
* `not_injective_of_rational_of_stammer`: the periodicity conjecture holds for every rational whose
  itinerary has windows with `17 (u + ℓ) - 27 (u + v)` unbounded.
* `not_isRat_of_sturmian_itinerary`: **no rational 2-adic integer has a characteristic Sturmian
  word as its `3x + 1` itinerary, at any slope** (prefix exponent at least `2`, and
  `17 · 2 > 27`).  This refutes the open node `CollatzSturmian.SturmianRationalItinerary`
  (`not_sturmianRationalItinerary`); `no_int_orbit_sturmian` is the integer form: no orbit of any
  `3x + D`, `D` odd, divergent or not, has a characteristic Sturmian parity sequence.
* `not_algebraic_of_sturmian_itinerary_of_subspace`: under Subspace + Ridout no algebraic 2-adic
  integer has a characteristic Sturmian itinerary (every slope; `CollatzSturmian` had it below the
  critical slope).
* `transcendental_of_liouvilleStammers`: a Liouville-stammering, not eventually periodic itinerary
  belongs to a transcendental 2-adic integer.  No block-cover hypothesis: Liouville's theorem for
  the `3x + 1` conjugacy, in full.  `not_algebraic_of_sturmian_unbounded`: unbounded directive
  sequence, every slope.

**Weight.**  Elementary: a congruence and a growth bound.  It covers only itineraries with long
repetitions (zero entropy), so it does not touch a divergent orbit with a generic parity sequence,
which is what the periodicity conjecture is about.  The observation that a repeated block forces a
congruence between two orbit points is standard in the `3x + 1` literature (it is how cycles are
parametrized); no source was re-read for the Sturmian consequence.
-/

namespace NormalNumbers.ConjugateDrift.CollatzRationalStammer

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzContracting
  NormalNumbers.ConjugateDrift.CollatzSturmian NormalNumbers.ConjugateDrift.CollatzLiouville

/-! ### Two orbits with a common itinerary -/

/-- `CollatzStammer.orbit_diff` for `3x + d` over any commutative ring. -/
theorem orbit_diff_gen {R : Type*} [CommRing R] (d : R) (o o' : ℕ → R) (b b' : ℕ → Bool)
    (horb : IsOrbit (3 : R) d o b) (horb' : IsOrbit (3 : R) d o' b') (n : ℕ)
    (hb : ∀ k < n, b k = b' k) :
    (2 : R) ^ n * (o n - o' n) = 3 ^ ones b 0 n * (o 0 - o' 0) := by
  induction n with
  | zero => simp [ones_self]
  | succ n ih =>
    have e := horb n; have e' := horb' n
    rw [← hb n (by omega)] at e'
    have ih := ih (fun k hk => hb k (by omega))
    rw [ones_succ b (by omega), pow_succ]
    cases hbn : b n <;> simp only [hbn, Bool.false_eq_true, if_false, if_true, add_zero,
      pow_succ] at e e' ⊢
    · linear_combination (2 : R) ^ n * (e - e') + ih
    · linear_combination (2 : R) ^ n * (e - e') + 3 * ih

/-- Two integer orbits of `3x + D` with the same itinerary for `n` steps start in the same class
modulo `2ⁿ`. -/
theorem dvd_sub_of_itinerary_eq (D : ℤ) (a a' : ℕ → ℤ) (b b' : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) D a b) (horb' : IsOrbit (3 : ℤ) D a' b') (n : ℕ)
    (hb : ∀ k < n, b k = b' k) : (2 : ℤ) ^ n ∣ a 0 - a' 0 := by
  have h := orbit_diff_gen D a a' b b' horb horb' n hb
  have hcop : IsCoprime ((2 : ℤ) ^ n) ((3 : ℤ) ^ ones b 0 n) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  exact hcop.dvd_of_dvd_mul_left ⟨a n - a' n, h.symm⟩

/-- An integer orbit of `3x + D` grows at most like `(3/2)ⁿ`. -/
theorem growth (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b) (n : ℕ) :
    2 ^ n * (|a n| + |D|) ≤ 3 ^ n * (|a 0| + |D|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := horb n
    have h2 : 2 * |a (n + 1)| ≤ 3 * |a n| + |D| := by
      have e : |2 * a (n + 1)| = 2 * |a (n + 1)| := by rw [abs_mul]; norm_num
      rw [← e, hs]
      split_ifs
      · calc |3 * a n + D| ≤ |3 * a n| + |D| := abs_add_le _ _
          _ = 3 * |a n| + |D| := by rw [abs_mul]; norm_num
      · have := abs_nonneg (a n); have := abs_nonneg D; linarith
    have hD := abs_nonneg D
    calc 2 ^ (n + 1) * (|a (n + 1)| + |D|) = 2 ^ n * (2 * |a (n + 1)| + 2 * |D|) := by ring
      _ ≤ 2 ^ n * (3 * (|a n| + |D|)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * (2 ^ n * (|a n| + |D|)) := by ring
      _ ≤ 3 * (3 ^ n * (|a 0| + |D|)) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = 3 ^ (n + 1) * (|a 0| + |D|) := by ring

/-! ### The archimedean Liouville bound -/

/-- **Repetitions are paid for by size.**  If the parity sequence of an integer orbit of `3x + D`
has period `v` on `[u, u + ℓ)`, the orbit returns (`a u = a (u + v)`) or
`2^{ℓ - v} ≤ |a u| + |a (u + v)|`. -/
@[blueprint (title := "Integer 3x+D orbits: a parity window of period v and length l forces a_u = a_(u+v) or 2^(l-v) <= |a_u| + |a_(u+v)|")]
theorem int_window_size (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    (u v ℓ : ℕ) (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) :
    a u = a (u + v) ∨ (2 : ℤ) ^ (ℓ - v) ≤ |a u| + |a (u + v)| := by
  by_cases heq : a u = a (u + v)
  · exact Or.inl heq
  right
  have hdvd : (2 : ℤ) ^ (ℓ - v) ∣ a u - a (u + v) := by
    have := dvd_sub_of_itinerary_eq D (fun k => a (u + k)) (fun k => a (u + v + k))
      (fun k => b (u + k)) (fun k => b (u + v + k))
      (fun k => by simpa [add_assoc] using horb (u + k))
      (fun k => by simpa [add_assoc] using horb (u + v + k)) (ℓ - v)
      (fun k hk => by
        have := hper (u + k) (by omega) (by omega)
        rw [← this]; congr 1; omega)
    simpa using this
  have hle : (2 : ℤ) ^ (ℓ - v) ≤ |a u - a (u + v)| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr heq)) ((dvd_abs _ _).mpr hdvd)
  have t3 : |a u - a (u + v)| ≤ |a u| + |a (u + v)| := by
    have := abs_add_le (a u) (-a (u + v))
    rwa [abs_neg, ← sub_eq_add_neg] at this
  exact hle.trans t3

/-- An integer orbit with an eventually periodic parity sequence repeats. -/
theorem not_injective_of_eventually_periodic (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) D a b) (h : ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) :
    ¬ Injective a := by
  obtain ⟨m, p, hp, hper⟩ := h
  intro hinj
  have hne : a m ≠ a (m + p) := fun h => by have := hinj h; omega
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |a m - a (m + p)| (by norm_num : (1 : ℤ) < 2)
  -- the two points share their itinerary forever, so the difference is divisible by `2ⁿ`
  have hdvd : (2 : ℤ) ^ n ∣ a m - a (m + p) := by
    have := dvd_sub_of_itinerary_eq D (fun k => a (m + k)) (fun k => a (m + p + k))
      (fun k => b (m + k)) (fun k => b (m + p + k))
      (fun k => by simpa [add_assoc] using horb (m + k))
      (fun k => by simpa [add_assoc] using horb (m + p + k)) n
      (fun k _ => by
        have := hper (m + k) (by omega)
        rw [← this]; congr 1; omega)
    simpa using this
  exact absurd (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) ((dvd_abs _ _).mpr hdvd))
    (not_le.mpr hn)

/-- **A window of period `v` in the parity sequence of an integer orbit.**  Either the orbit
returns (`a u = a (u + v)`), or `2^{u + ℓ} ≤ 2 · 3^{u + v} (|a 0| + |D|)`. -/
theorem int_window (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    (u v ℓ : ℕ) (hvl : v ≤ ℓ) (hper : ∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) :
    a u = a (u + v) ∨ (2 : ℤ) ^ (u + ℓ) ≤ 2 * 3 ^ (u + v) * (|a 0| + |D|) := by
  rcases int_window_size D a b horb u v ℓ hper with heq | hle
  · exact Or.inl heq
  right
  have hD := abs_nonneg D
  have hM : 0 ≤ |a 0| + |D| := by positivity
  have g1 := growth D a b horb u
  have g2 := growth D a b horb (u + v)
  have h23 : (2 : ℤ) ^ v ≤ 3 ^ v := pow_le_pow_left₀ (by norm_num) (by norm_num) v
  have t1 : (2 : ℤ) ^ (u + v) * |a u| ≤ 3 ^ (u + v) * (|a 0| + |D|) := by
    have h1 : (2 : ℤ) ^ u * |a u| ≤ 3 ^ u * (|a 0| + |D|) := by
      have : (0 : ℤ) ≤ 2 ^ u * |D| := by positivity
      linarith [mul_add ((2 : ℤ) ^ u) |a u| |D|]
    calc (2 : ℤ) ^ (u + v) * |a u| = 2 ^ v * (2 ^ u * |a u|) := by rw [pow_add]; ring
      _ ≤ 3 ^ v * (3 ^ u * (|a 0| + |D|)) :=
          mul_le_mul h23 h1 (by positivity) (by positivity)
      _ = 3 ^ (u + v) * (|a 0| + |D|) := by rw [pow_add]; ring
  have t2 : (2 : ℤ) ^ (u + v) * |a (u + v)| ≤ 3 ^ (u + v) * (|a 0| + |D|) := by
    have : (0 : ℤ) ≤ 2 ^ (u + v) * |D| := by positivity
    linarith [mul_add ((2 : ℤ) ^ (u + v)) |a (u + v)| |D|]
  calc (2 : ℤ) ^ (u + ℓ) = 2 ^ (u + v) * 2 ^ (ℓ - v) := by
        rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (u + v) * (|a u| + |a (u + v)|) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 ^ (u + v) * |a u| + 2 ^ (u + v) * |a (u + v)| := by ring
    _ ≤ 3 ^ (u + v) * (|a 0| + |D|) + 3 ^ (u + v) * (|a 0| + |D|) := add_le_add t1 t2
    _ = 2 * 3 ^ (u + v) * (|a 0| + |D|) := by ring

/-- **Repetition exponent at most `log₂ 3` on a non-repeating integer orbit**, through
`3¹⁷ ≤ 2²⁷`: every window `[u, u + ℓ)` of period `v` has `17 (u + ℓ) ≤ 27 (u + v) + K`. -/
@[blueprint (title := "A non-repeating integer 3x+D orbit has parity repetition exponent at most log2 3: 17(u+l) <= 27(u+v) + K")]
theorem int_window_exponent (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) D a b)
    (hinj : Injective a) :
    ∃ K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) → 17 * (u + ℓ) ≤ 27 * (u + v) + K := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) ^ 17)
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨c, fun u v ℓ hv hvl hper => ?_⟩
  rcases int_window D a b horb u v ℓ hvl hper with h | h
  · exact absurd (hinj h) (by omega)
  have hM : (0 : ℤ) ≤ |a 0| + |D| := by positivity
  have h' : (2 : ℤ) ^ (u + ℓ) ≤ (2 * (|a 0| + |D|) + 1) * 3 ^ (u + v) := by
    have : (0 : ℤ) < 3 ^ (u + v) := by positivity
    nlinarith
  have hR : (2 : ℝ) ^ (u + ℓ) ≤ ((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) * 3 ^ (u + v) := by
    exact_mod_cast h'
  have hMpos : (0 : ℝ) < ((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) := by
    have : (0 : ℤ) < 2 * (|a 0| + |D|) + 1 := by linarith
    exact_mod_cast this
  have h317 := three_pow_seventeen_le (u + v)
  have h1 : (2 : ℝ) ^ (17 * (u + ℓ)) < 2 ^ (c + 27 * (u + v)) := by
    rw [pow_add (2 : ℝ) c]
    calc (2 : ℝ) ^ (17 * (u + ℓ)) = ((2 : ℝ) ^ (u + ℓ)) ^ 17 := by rw [← pow_mul, mul_comm]
      _ ≤ (((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) * 3 ^ (u + v)) ^ 17 :=
          pow_le_pow_left₀ (by positivity) hR 17
      _ = ((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) ^ 17 * ((3 : ℝ) ^ (u + v)) ^ 17 := mul_pow _ _ _
      _ ≤ ((2 * (|a 0| + |D|) + 1 : ℤ) : ℝ) ^ 17 * 2 ^ (27 * (u + v)) :=
          mul_le_mul_of_nonneg_left h317 (by positivity)
      _ < 2 ^ c * 2 ^ (27 * (u + v)) := mul_lt_mul_of_pos_right hc (by positivity)
  have h2 : 17 * (u + ℓ) < c + 27 * (u + v) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
  omega

/-- **The same bound for a rational 2-adic integer with a non-repeating orbit.** -/
@[blueprint (title := "The 3x+1 itinerary of a rational with a non-repeating orbit has repetition exponent at most log2 3")]
theorem window_exponent_of_rational (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hrat : IsRat (o 0)) (hinj : Injective o) :
    ∃ K : ℕ, ∀ u v ℓ : ℕ, 0 < v → v ≤ ℓ →
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) → 17 * (u + ℓ) ≤ 27 * (u + v) + K := by
  obtain ⟨D, C, hD, hDC⟩ := hrat.exists_odd
  obtain ⟨a, -, haD, ha⟩ := exists_int_orbit 3 1 o b (by simpa using horb) D C hDC
  have ha' : IsOrbit (3 : ℤ) D a b := by simpa using ha
  refine int_window_exponent D a b ha' fun i j hij => hinj ?_
  have hu : IsUnit (D : ℤ_[2]) := CollatzUnits.isUnit_intCast_of_odd hD
  apply hu.mul_left_cancel
  rw [haD i, haD j, hij]

/-- An itinerary with repetitions of exponent above `log₂ 3`: windows `[u, u + ℓ)` of period `v`
with `17 (u + ℓ) - 27 (u + v)` unbounded. -/
def RationalStammers (b : ℕ → Bool) : Prop :=
  ∀ K : ℕ, ∃ u v ℓ : ℕ, 0 < v ∧ v ≤ ℓ ∧ (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
    27 * (u + v) + K < 17 * (u + ℓ)

/-- **The periodicity conjecture on stammering itineraries**, at every ones-density: a rational
2-adic integer whose `3x + 1` itinerary has repetitions of exponent above `log₂ 3` has a repeating
orbit. -/
@[blueprint (title := "Periodicity conjecture holds on 3x+1 itineraries with repetition exponent above log2 3 (unconditional, every density)")]
theorem not_injective_of_rational_of_stammer (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hrat : IsRat (o 0)) (hst : RationalStammers b) :
    ¬ Injective o := by
  intro hinj
  obtain ⟨K, h⟩ := window_exponent_of_rational o b horb hrat hinj
  obtain ⟨u, v, ℓ, hv, hvl, hper, hlt⟩ := hst K
  exact absurd (h u v ℓ hv hvl hper) (not_le.mpr hlt)

/-- Degenerate-case verdict: eventually periodic itineraries stammer, and there the theorem
returns a true statement with content (a rational with an eventually periodic itinerary does
repeat). -/
theorem rationalStammers_of_eventually_periodic (b : ℕ → Bool)
    (h : ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : RationalStammers b := by
  obtain ⟨m, p, hp, hper⟩ := h
  intro K
  exact ⟨m, p, 27 * (m + p) + K + p + 1, hp, by omega, fun k hk _ => hper k hk, by omega⟩

/-- A Liouville-stammering itinerary stammers in the rational sense. -/
theorem rationalStammers_of_liouvilleStammers (b : ℕ → Bool) (h : LiouvilleStammers b) :
    RationalStammers b := by
  intro K
  obtain ⟨u, v, ℓ, hv, hvl, hper, hlt⟩ := h 1 K
  exact ⟨u, v, ℓ, hv, hvl, hper, by omega⟩

/-- A stammering, not eventually periodic itinerary belongs to an irrational 2-adic integer. -/
theorem not_isRat_of_stammer (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hst : RationalStammers b)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : ¬ IsRat (o 0) :=
  fun hrat => not_injective_of_rational_of_stammer o b horb hrat hst
    (injective_of_aperiodic o b horb hap)

/-! ### Linear complexity forces exponential size -/

/-- **Low complexity is paid for by exponential size.**  If a non-repeating integer orbit of
`3x + D` has a parity sequence with at most `C n` factors of length `n` for arbitrarily large `n`,
then `2ⁿ ≤ (2 |a n|)^C` for arbitrarily large `n`: the orbit is at least `2^{n/C - 1}` infinitely
often.  So a divergent orbit of subexponential size has superlinear parity complexity. -/
@[blueprint (title := "A non-repeating integer 3x+D orbit with linear parity complexity is exponentially large infinitely often")]
theorem exp_large_of_linearComplexity (D : ℤ) (a : ℕ → ℤ) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ) D a b) (hinj : Injective a) (C : ℕ)
    (hC : CollatzComplexity.LinearComplexity b C) :
    ∀ N : ℕ, ∃ n, N ≤ n ∧ (2 : ℤ) ^ n ≤ (2 * |a n|) ^ C := by
  intro N
  rcases CollatzComplexity.stammers_or_periodic_of_linearComplexity b C hC with hper | hst
  · exact absurd hinj (not_injective_of_eventually_periodic D a b horb hper)
  have hD := abs_nonneg D
  have hM0 : 0 ≤ |a 0| + |D| := by positivity
  have hearly : ∀ i, i < N → 2 * |a i| ≤ 2 * 3 ^ N * (|a 0| + |D|) := by
    intro i hi
    have g := growth D a b horb i
    have h2 : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hai := abs_nonneg (a i)
    have h1 : |a i| ≤ 3 ^ i * (|a 0| + |D|) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) hai,
        mul_nonneg (show (0 : ℤ) ≤ 2 ^ i by positivity) hD]
    have h3 : (3 : ℤ) ^ i ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hi.le
    nlinarith [mul_le_mul_of_nonneg_right h3 hM0]
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt ((2 * 3 ^ N * (|a 0| + |D|)) ^ C)
    (by norm_num : (1 : ℤ) < 2)
  obtain ⟨u, v, ℓ, hN, hv, hper, hle⟩ := hst (max N N₁)
  rcases int_window_size D a b horb u v ℓ hper with h | h
  · exact absurd (hinj h) (by omega)
  have h1 : (2 : ℤ) ^ (u + v) ≤ (|a u| + |a (u + v)|) ^ C := by
    calc (2 : ℤ) ^ (u + v) ≤ 2 ^ (C * (ℓ - v)) := pow_le_pow_right₀ (by norm_num) hle
      _ = (2 ^ (ℓ - v)) ^ C := by rw [← pow_mul, mul_comm]
      _ ≤ (|a u| + |a (u + v)|) ^ C := pow_le_pow_left₀ (by positivity) h C
  rcases le_total |a u| |a (u + v)| with hmax | hmax
  · exact ⟨u + v, (le_max_left _ _).trans hN,
      h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) C)⟩
  · have h2 : (2 : ℤ) ^ (u + v) ≤ (2 * |a u|) ^ C :=
      h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) C)
    by_cases hu : N ≤ u
    · exact ⟨u, hu, (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right u v)).trans h2⟩
    · exfalso
      have h3 := hearly u (by omega)
      have h4 : (2 * |a u|) ^ C ≤ (2 * 3 ^ N * (|a 0| + |D|)) ^ C :=
        pow_le_pow_left₀ (by positivity) h3 C
      have h5 : (2 : ℤ) ^ N₁ ≤ 2 ^ (u + v) :=
        pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hN)
      linarith

/-! ### Liouville's theorem for the `3x + 1` conjugacy -/

/-- **A Liouville-stammering, not eventually periodic `3x + 1` itinerary belongs to a
transcendental 2-adic integer.**  No hypothesis on the itinerary beyond its repetitions: the
algebraic irrational case is excluded 2-adically (`CollatzLiouville.isRat_of_liouvilleStammers`),
the rational case at the real place. -/
@[blueprint (title := "Liouville's theorem for 3x+1: a Liouville-stammering aperiodic itinerary belongs to a transcendental 2-adic integer")]
theorem transcendental_of_liouvilleStammers (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hst : LiouvilleStammers b)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : Transcendental ℤ (o 0) :=
  fun halg => not_isRat_of_stammer o b horb (rationalStammers_of_liouvilleStammers b hst) hap
    (isRat_of_liouvilleStammers o b horb halg hst)

/-! ### Characteristic Sturmian words, every slope -/

/-- Every characteristic Sturmian word stammers in the rational sense: its prefix of length
`|s_{n+2}| + |s_{n+1}| - 2` has period `|s_{n+1}|`, exponent at least `2`. -/
theorem rationalStammers_cw (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    RationalStammers (cw x d) := by
  intro K
  have hlen0 := lt_st_length x hd (K + 2)
  have hlen1 := (length_pos x d (K + 2 + 1)).1
  have hrec : (st x d (K + 2 + 2)).length =
      d (K + 2 + 1) * (st x d (K + 2 + 1)).length + (st x d (K + 2)).length :=
    st_length_succ x d (K + 2 + 1)
  have hd1 : (st x d (K + 2 + 1)).length ≤ d (K + 2 + 1) * (st x d (K + 2 + 1)).length :=
    Nat.le_mul_of_pos_left _ (hd (K + 2 + 1))
  refine ⟨0, (st x d (K + 2 + 1)).length,
    (st x d (K + 2 + 2)).length + (st x d (K + 2 + 1)).length - 2, hlen1, by omega,
    fun k _ hk => cw_period x hd (K + 2) k (by omega), ?_⟩
  simp only [zero_add]
  omega

/-- **No rational 2-adic integer has a characteristic Sturmian word as its `3x + 1` itinerary.**
Every slope, unconditional. -/
@[blueprint (title := "No rational 2-adic integer has a characteristic Sturmian 3x+1 itinerary, at any slope (unconditional)")]
theorem not_isRat_of_sturmian_itinerary (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) : ¬ IsRat (o 0) :=
  not_isRat_of_stammer o _ horb (rationalStammers_cw x d hd) (cw_not_eventually_periodic x d hd)

/-- **The open node `CollatzSturmian.SturmianRationalItinerary` is false.** -/
theorem not_sturmianRationalItinerary : ¬ SturmianRationalItinerary := by
  rintro ⟨x, d, o, hd, horb, hrat⟩
  exact not_isRat_of_sturmian_itinerary x d hd o horb hrat

/-- **Integer form.**  No integer orbit of `3x + D`, `D` odd, has a characteristic Sturmian word
as its parity sequence: in particular no divergent orbit does. -/
@[blueprint (title := "No integer orbit of 3x+D (D odd) has a characteristic Sturmian parity sequence")]
theorem no_int_orbit_sturmian (D : ℤ) (hD : Odd D) (a : ℕ → ℤ) (x : Bool) (d : ℕ → ℕ)
    (hd : ∀ n, 1 ≤ d n) (horb : IsOrbit (3 : ℤ) D a (cw x d)) : False := by
  by_cases hinj : Injective a
  · obtain ⟨K, h⟩ := int_window_exponent D a _ horb hinj
    obtain ⟨u, v, ℓ, hv, hvl, hper, hlt⟩ := rationalStammers_cw x d hd K
    exact absurd (h u v ℓ hv hvl hper) (not_le.mpr hlt)
  · exact cw_not_eventually_periodic x d hd
      (itinerary_periodic_of_not_injective 3 D (by decide) hD a _ horb hinj)

/-- **Sturmian itineraries are transcendental at every slope**, under the Subspace and Ridout
hypotheses (the rational half is unconditional). -/
@[blueprint (title := "Characteristic Sturmian 3x+1 itineraries are transcendental at every slope (under Subspace + Ridout)")]
theorem not_algebraic_of_sturmian_itinerary_of_subspace (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) : ¬ IsAlgebraic ℤ (o 0) :=
  fun halg => not_isRat_of_sturmian_itinerary x d hd o horb
    (rational_of_sturmian_itinerary (CollatzSubspace.sharpStammering_of_subspace hS hR) x d hd o
      horb halg)

/-- **Unbounded directive sequence: transcendental at every slope.**  Unconditional. -/
@[blueprint (title := "Unconditional: a Sturmian 3x+1 itinerary with unbounded partial quotients belongs to a transcendental 2-adic integer, at every slope")]
theorem not_algebraic_of_sturmian_unbounded (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hunb : ∀ M N : ℕ, ∃ n ≥ N, M ≤ d n) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) : ¬ IsAlgebraic ℤ (o 0) :=
  transcendental_of_liouvilleStammers o _ horb (liouvilleStammers_cw x d hd hunb)
    (cw_not_eventually_periodic x d hd)

/-- Non-vacuity: directive sequence `1, 2, 3, …`, first letter `0`. -/
theorem exists_transcendental_sturmian_point :
    ∃ o : ℕ → ℤ_[2], IsOrbit (3 : ℤ_[2]) 1 o (cw false (fun n => n + 1)) ∧
      Transcendental ℤ (o 0) := by
  obtain ⟨o, ho⟩ := CollatzItinerary.exists_orbit_of_itinerary (cw false (fun n => n + 1))
  exact ⟨o, ho, not_algebraic_of_sturmian_unbounded false _ (fun n => Nat.le_add_left 1 n)
    (fun M N => ⟨M + N, Nat.le_add_left N M, Nat.le_succ_of_le (Nat.le_add_right M N)⟩) o ho⟩

end NormalNumbers.ConjugateDrift.CollatzRationalStammer
