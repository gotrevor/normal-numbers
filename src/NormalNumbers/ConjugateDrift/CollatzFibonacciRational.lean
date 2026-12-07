/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzContracting
import NormalNumbers.ConjugateDrift.CollatzFibonacci

/-!
# No rational 2-adic integer has the Fibonacci word as its `3x + 1` itinerary

The rational half of the Fibonacci exclusion, unconditional.
`CollatzFibonacci.rational_of_fibonacci_itinerary_of_subspace` says (under the Subspace and Ridout
hypotheses) that an algebraic 2-adic integer whose `3x + 1` itinerary is the Fibonacci word, or
its complement, is rational.  Here: no rational has either itinerary.

* `blockCover_fw`, `blockCover_fw_compl` : the Fibonacci word and its complement are
  concatenations of the blocks `s₃ = 01001` and `s₄ = 01001010` (complement: `10110`,
  `10110101`), all contracting: `3² < 2⁵`, `3³ < 2⁸`, `3³ < 2⁵`, `3⁵ < 2⁸`.
* `fibRec_eq_zero` : a bounded integer sequence with `u (k + 2) = u (k + 1) + u k` is zero.
* `fw_not_eventually_periodic` : the Fibonacci word is not eventually periodic (a period `p` with
  `c` ones makes `p F_k - c F_{k+2}` bounded).
* `not_rational_of_fibonacci_itinerary` : **unconditional**.
* `no_int_orbit_fibonacci` : no integer orbit of any `3x + D`, `D` odd, has the Fibonacci word or
  its complement as parity sequence.
* `not_algebraic_of_fibonacci_itinerary_of_subspace` : under Subspace + Ridout, no algebraic
  2-adic integer has the Fibonacci word, or its complement, as `3x + 1` itinerary.

**Weight.**  The unconditional part is an instance of the periodicity conjecture on a contracting
itinerary (`CollatzContracting`); the complement is the tight case (`1/φ = 0.618 < log 2 / log 3 =
0.631`).  The algebraic statement remains conditional on the two literature hypotheses.
-/

namespace NormalNumbers.ConjugateDrift.CollatzFibonacciRational

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzContracting
  NormalNumbers.ConjugateDrift.CollatzFibonacci

/-! ### Block decomposition -/

theorem sw_three : sw 3 = [false, true, false, false, true] := rfl

theorem sw_four : sw 4 = [false, true, false, false, true, false, true, false] := rfl

/-- Every standard word from `s₃` on is a concatenation of the contracting blocks `s₃`, `s₄`. -/
theorem blocky_sw (m : ℕ) : Blocky 8 (sw (m + 3)) ∧ Blocky 8 (sw (m + 4)) := by
  have h3 : Blocky 8 (sw 3) := Blocky.single _ (by decide) (by decide)
  have h4 : Blocky 8 (sw 4) := Blocky.single _ (by decide) (by decide)
  induction m with
  | zero => exact ⟨h3, h4⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have e : sw (m + 1 + 4) = sw (m + 4) ++ sw (m + 3) := rfl
    rw [e]
    exact ih.2.append ih.1

/-- The same for the complemented standard words. -/
theorem blocky_sw_compl (m : ℕ) : Blocky 8 ((sw (m + 3)).map (fun x => !x)) ∧
    Blocky 8 ((sw (m + 4)).map (fun x => !x)) := by
  have h3 : Blocky 8 ((sw 3).map (fun x => !x)) := Blocky.single _ (by decide) (by decide)
  have h4 : Blocky 8 ((sw 4).map (fun x => !x)) := Blocky.single _ (by decide) (by decide)
  induction m with
  | zero => exact ⟨h3, h4⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have e : sw (m + 1 + 4) = sw (m + 4) ++ sw (m + 3) := rfl
    rw [e, List.map_append]
    exact ih.2.append ih.1

theorem le_sw_length (k : ℕ) : k ≤ (sw (k + 3)).length :=
  (lt_sw_length k).le.trans (sw_prefix_of_le (by omega : k + 1 ≤ k + 3)).length_le

/-- The Fibonacci word is block-covered. -/
theorem blockCover_fw : BlockCover fw 8 := fun k =>
  ⟨sw (k + 3), (blocky_sw k).1, le_sw_length k, fun i hi => fw_eq_of_lt (k + 3) i hi⟩

/-- The complement of the Fibonacci word is block-covered. -/
theorem blockCover_fw_compl : BlockCover (fun n => !fw n) 8 := fun k =>
  ⟨(sw (k + 3)).map (fun x => !x), (blocky_sw_compl k).1, by simpa using le_sw_length k,
    fun i hi => by
      have hi' : i < (sw (k + 3)).length := by simpa using hi
      show (!fw i) = _
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map, fw_eq_of_lt (k + 3) i hi',
        List.getD_eq_getElem _ _ hi']⟩

/-! ### Bounded Fibonacci-recurrent integer sequences vanish -/

theorem fibRec_no_pos_pair (u : ℕ → ℤ) (hrec : ∀ k, u (k + 2) = u (k + 1) + u k) (B : ℤ)
    (hB : ∀ k, u k ≤ B) (k : ℕ) : ¬ (1 ≤ u k ∧ 1 ≤ u (k + 1)) := by
  rintro ⟨h0, h1⟩
  have key : ∀ j : ℕ, 1 ≤ u (k + j) ∧ (j : ℤ) + 1 ≤ u (k + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      have hr : u (k + j + 2) = u (k + j + 1) + u (k + j) := hrec (k + j)
      have e1 : u (k + (j + 1)) = u (k + j + 1) := rfl
      have e2 : u (k + (j + 1) + 1) = u (k + j + 2) := rfl
      rw [e1, e2, hr]
      push_cast
      omega
  have h2 := (key B.toNat).2
  have h3 := hB (k + B.toNat + 1)
  have h4 := Int.self_le_toNat B
  omega

/-- **A bounded integer sequence with the Fibonacci recurrence is zero.** -/
theorem fibRec_eq_zero (u : ℕ → ℤ) (hrec : ∀ k, u (k + 2) = u (k + 1) + u k) (B : ℤ)
    (hB : ∀ k, |u k| ≤ B) : ∀ k, u k = 0 := by
  have hpos := fibRec_no_pos_pair u hrec B (fun k => (le_abs_self _).trans (hB k))
  have hneg := fibRec_no_pos_pair (fun k => -u k)
    (fun k => by show -u (k + 2) = -u (k + 1) + -u k; rw [hrec]; ring) B
    (fun k => (neg_le_abs _).trans (hB k))
  have step : ∀ k, u k ≠ 0 → u (k + 1) ≠ 0 ∧ (u (k + 1)).natAbs < (u k).natAbs := by
    intro k hk
    have r0 : u (k + 2) = u (k + 1) + u k := hrec k
    have r1 : u (k + 3) = u (k + 2) + u (k + 1) := hrec (k + 1)
    have r2 : u (k + 4) = u (k + 3) + u (k + 2) := hrec (k + 2)
    have p0 : ¬ (1 ≤ u k ∧ 1 ≤ u (k + 1)) := hpos k
    have p1 : ¬ (1 ≤ u (k + 1) ∧ 1 ≤ u (k + 2)) := hpos (k + 1)
    have p2 : ¬ (1 ≤ u (k + 2) ∧ 1 ≤ u (k + 3)) := hpos (k + 2)
    have p3 : ¬ (1 ≤ u (k + 3) ∧ 1 ≤ u (k + 4)) := hpos (k + 3)
    have n0 : ¬ (1 ≤ -u k ∧ 1 ≤ -u (k + 1)) := hneg k
    have n1 : ¬ (1 ≤ -u (k + 1) ∧ 1 ≤ -u (k + 2)) := hneg (k + 1)
    have n2 : ¬ (1 ≤ -u (k + 2) ∧ 1 ≤ -u (k + 3)) := hneg (k + 2)
    have n3 : ¬ (1 ≤ -u (k + 3) ∧ 1 ≤ -u (k + 4)) := hneg (k + 3)
    omega
  intro k
  by_contra hk
  have key : ∀ j : ℕ, u (k + j) ≠ 0 ∧ (u (k + j)).natAbs + j ≤ (u k).natAbs := by
    intro j
    induction j with
    | zero => exact ⟨hk, le_rfl⟩
    | succ j ih =>
      have h := step (k + j) ih.1
      have e : u (k + (j + 1)) = u (k + j + 1) := rfl
      rw [e]
      exact ⟨h.1, by have := h.2; have := ih.2; omega⟩
  have := (key ((u k).natAbs + 1)).2
  omega

/-! ### The Fibonacci word is not eventually periodic -/

/-- **An eventually periodic sequence counts its ones linearly, up to a bounded error.**  With
period `p` from `m` on there are `c` and `B` with `|p * ones b 0 n - c * n| ≤ B` for all `n`
(`c` is the number of ones in a period). -/
theorem linear_ones_of_eventually_periodic (b : ℕ → Bool) (m p : ℕ) (hp : 0 < p)
    (hper : ∀ k ≥ m, b (k + p) = b k) :
    ∃ (c : ℕ) (B : ℤ), ∀ n, |(p : ℤ) * ones b 0 n - c * n| ≤ B := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ones b m (m + p) := ⟨_, rfl⟩
  have hwin : ∀ n, m ≤ n → ones b n (n + p) = c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hc.symm
    | succ n hn ih =>
      have h1 := ones_add b (by omega : n ≤ n + 1) (by omega : n + 1 ≤ n + p + 1)
      have h2 := ones_succ b (by omega : n ≤ n + p)
      have h3 := ones_succ b (le_refl n)
      rw [ones_self, zero_add] at h3
      rw [hper n hn] at h2
      rw [show n + 1 + p = n + p + 1 by omega]
      cases hb : b n <;> simp only [hb, if_true, if_false, Bool.false_eq_true] at h2 h3 <;> omega
  set g : ℕ → ℤ := fun n => (p : ℤ) * ones b 0 n - c * n with hg
  have hgper : ∀ n, m ≤ n → g (n + p) = g n := by
    intro n hn
    have h1 := ones_add b (Nat.zero_le n) (Nat.le_add_right n p)
    rw [hwin n hn] at h1
    simp only [hg, ← h1]
    push_cast
    ring
  have hred : ∀ n, ∃ n', n' < m + p ∧ g n = g n' := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.lt_or_ge n (m + p) with h | h
      · exact ⟨n, h, rfl⟩
      · obtain ⟨n', hn', he⟩ := ih (n - p) (by omega)
        refine ⟨n', hn', ?_⟩
        rw [← he, ← hgper (n - p) (by omega), Nat.sub_add_cancel (by omega)]
  refine ⟨c, ∑ i ∈ Finset.range (m + p), |g i|, fun n => ?_⟩
  obtain ⟨n', hn', he⟩ := hred n
  change |g n| ≤ _
  rw [he]
  exact Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 hn')

/-- **The Fibonacci word is not eventually periodic.**  If `fw (k + p) = fw k` for `k ≥ m`, with
`c` ones per period, then `p * ones fw 0 n - c * n` is bounded; at `n = F_{k+2}` it is
`p F_k - c F_{k+2}`, a bounded Fibonacci-recurrent sequence, hence zero, and `k = 0, 1` give
`c = 0`, `p = 0`. -/
theorem fw_not_eventually_periodic : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, fw (k + p) = fw k := by
  rintro ⟨m, p, hp, hper⟩
  obtain ⟨c, B, hB⟩ := linear_ones_of_eventually_periodic fw m p hp hper
  have hzero := fibRec_eq_zero (fun k => (p : ℤ) * Nat.fib k - c * Nat.fib (k + 2))
    (fun k => by
      have e1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have e2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have e3 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      simp only [show k + 2 + 2 = k + 4 from rfl, show k + 1 + 2 = k + 3 from rfl, e3, e2, e1]
      push_cast
      ring)
    B (fun k => by simpa only [ones_fw] using hB (Nat.fib (k + 2)))
  have h0 : (p : ℤ) * (0 : ℕ) - c * (1 : ℕ) = 0 := hzero 0
  have h1 : (p : ℤ) * (1 : ℕ) - c * (2 : ℕ) = 0 := hzero 1
  push_cast at h0 h1
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

/-- The complement of the Fibonacci word is not eventually periodic. -/
theorem fw_compl_not_eventually_periodic :
    ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, (!fw (k + p)) = !fw k := by
  rintro ⟨m, p, hp, hper⟩
  exact fw_not_eventually_periodic ⟨m, p, hp, fun k hk => by simpa using hper k hk⟩

/-! ### The theorems -/

/-- **No rational 2-adic integer has the Fibonacci word, or its complement, as its `3x + 1`
itinerary.**  Unconditional. -/
@[blueprint (title := "No rational 2-adic integer has a Fibonacci 3x+1 itinerary (unconditional)")]
theorem not_rational_of_fibonacci_itinerary (o : ℕ → ℤ_[2])
    (hfib : IsOrbit (3 : ℤ_[2]) 1 o fw ∨ IsOrbit (3 : ℤ_[2]) 1 o (fun n => !fw n)) :
    ¬ IsRat (o 0) := by
  rcases hfib with h | h
  · exact not_isRat_of_blockCover o fw h 8 blockCover_fw fw_not_eventually_periodic
  · exact not_isRat_of_blockCover o _ h 8 blockCover_fw_compl fw_compl_not_eventually_periodic

/-- **No integer orbit of `3x + D`, `D` odd, has the Fibonacci word or its complement as parity
sequence.**  Unconditional. -/
theorem no_int_orbit_fibonacci (D : ℤ) (hD : Odd D) (a : ℕ → ℤ)
    (hfib : IsOrbit (3 : ℤ) D a fw ∨ IsOrbit (3 : ℤ) D a (fun n => !fw n)) : False := by
  rcases hfib with h | h
  · exact fw_not_eventually_periodic (eventually_periodic_of_blockCover D hD a fw h 8
      blockCover_fw).2
  · exact fw_compl_not_eventually_periodic (eventually_periodic_of_blockCover D hD a _ h 8
      blockCover_fw_compl).2

/-- **No algebraic 2-adic integer has the Fibonacci word, or its complement, as its `3x + 1`
itinerary**, given the `p`-adic Subspace Theorem and Ridout's theorem as hypotheses.  The
irrational case is `CollatzFibonacci.rational_of_fibonacci_itinerary_of_subspace`; the rational
case is `not_rational_of_fibonacci_itinerary`. -/
@[blueprint (title := "Fibonacci 3x+1 itineraries are transcendental (under Subspace + Ridout)")]
theorem not_algebraic_of_fibonacci_itinerary_of_subspace (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (o : ℕ → ℤ_[2])
    (hfib : IsOrbit (3 : ℤ_[2]) 1 o fw ∨ IsOrbit (3 : ℤ_[2]) 1 o (fun n => !fw n)) :
    ¬ IsAlgebraic ℤ (o 0) := fun halg =>
  not_rational_of_fibonacci_itinerary o hfib
    (rational_of_fibonacci_itinerary_of_subspace hS hR o hfib halg)

end NormalNumbers.ConjugateDrift.CollatzFibonacciRational
