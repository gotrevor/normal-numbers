/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzSubspace

/-!
# The Fibonacci word is not the `3x + 1` itinerary of an algebraic irrational (under Subspace)

The sharp stammering rung (`CollatzStammer.SharpStammering`, proved from the Subspace Theorem in
`CollatzSubspace.sharpStammering_of_subspace`) applied to the first sequence on which it beats the
Ridout rung.  The Fibonacci word `f = 0100101001001⋯` (fixed point of `0 ↦ 01`, `1 ↦ 0`) begins,
for every `k`, with a word of length `F_{k+4} - 2` of period `F_{k+2}` (`fw_period`): a repetition
of exponent `→ φ² ≈ 2.618`.  Its density of `1`s is `1/φ² ≈ 0.382`, so the sharp threshold is
`1 + 0.382 log₂ 3 ≈ 1.61` (complement: `1 + 0.618 log₂ 3 ≈ 1.98`), while Ridout's threshold is
`3.21` (complement `3.96`): `experiments/conjugate_drift/fibonacci_stammer.py`.

**Result.**  `rational_of_fibonacci_itinerary`: if `SharpStammering` holds, a 2-adic integer whose
`3x + 1` itinerary is the Fibonacci word, or its complement, and which is algebraic, is rational.
With `CollatzSubspace.sharpStammering_of_subspace` the hypotheses become the Subspace and Ridout
theorems (`rational_of_fibonacci_itinerary_of_subspace`).  The Ridout rung alone does not reach
this: along the same prefixes its threshold fails by a factor `0.82` (`0.66` for the complement).

**Mechanism.**  Standard words `s₀ = 0`, `s₁ = 01`, `s_{k+2} = s_{k+1} s_k`; `|s_k| = F_{k+2}`,
`s_k` has `F_k` ones.  `s_{k+1} s_k` and `s_k s_{k+1}` differ only in their last two letters
(`sw_near_comm`), so their common prefix, of length `F_{k+4} - 2`, is a prefix both of `f` and of
`s_k s_k s_{k-1}`, which has period `|s_k|`.  The sharp inequality with `ε = 1/8` reduces, through
`3⁵ ≤ 2⁸`, to the integer inequality `45 + 45 v + 72 t ≤ 40 ℓ`.

**Weight.**  Conditional on the Subspace and Ridout hypotheses.  The rational case is not excluded
here (that would be a statement about integer orbits).
-/

namespace NormalNumbers.ConjugateDrift.CollatzFibonacci

open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer

/-- Standard words: `s₀ = 0`, `s₁ = 01`, `s_{k+2} = s_{k+1} s_k` (`false = 0`, `true = 1`). -/
def sw : ℕ → List Bool
  | 0 => [false]
  | 1 => [false, true]
  | k + 2 => sw (k + 1) ++ sw k

theorem sw_succ_succ (k : ℕ) : sw (k + 2) = sw (k + 1) ++ sw k := rfl

theorem sw_length (k : ℕ) : (sw k).length = Nat.fib (k + 2) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [sw_succ_succ, List.length_append, ih (k + 1) (by omega), ih k (by omega),
        show k + 2 + 2 = (k + 2) + 2 by rfl, Nat.fib_add_two (n := k + 2)]
      ring_nf

theorem sw_count (k : ℕ) : (sw k).count true = Nat.fib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [sw_succ_succ, List.count_append, ih (k + 1) (by omega), ih k (by omega),
        Nat.fib_add_two]
      ring

theorem sw_count_false (k : ℕ) : (sw k).count false = Nat.fib (k + 1) := by
  have h := List.count_true_add_count_false (sw k)
  rw [sw_length, sw_count, Nat.fib_add_two] at h
  omega

theorem sw_prefix_succ (k : ℕ) : sw k <+: sw (k + 1) := by
  cases k with
  | zero => exact ⟨[true], rfl⟩
  | succ k => exact ⟨sw k, rfl⟩

theorem sw_prefix_of_le {j k : ℕ} (h : j ≤ k) : sw j <+: sw k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (by omega)).trans (sw_prefix_succ k)

/-- **Near-commutation.**  `s_{k+1} s_k` and `s_k s_{k+1}` agree except for their last two
letters, which are swapped. -/
theorem sw_near_comm (k : ℕ) : ∃ (c : List Bool) (x y : Bool), x ≠ y ∧
    sw (k + 1) ++ sw k = c ++ [x, y] ∧ sw k ++ sw (k + 1) = c ++ [y, x] := by
  induction k with
  | zero => exact ⟨[false], true, false, by decide, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨c, x, y, hxy, h1, h2⟩ := ih
    refine ⟨sw (k + 1) ++ c, y, x, hxy.symm, ?_, ?_⟩
    · rw [sw_succ_succ, List.append_assoc, h2, List.append_assoc]
    · rw [sw_succ_succ, ← List.append_assoc, List.append_assoc (sw (k + 1)), h1,
        List.append_assoc]

/-- The Fibonacci word. -/
def fw (n : ℕ) : Bool := (sw (n + 1)).getD n false

theorem lt_sw_length (n : ℕ) : n < (sw (n + 1)).length := by
  rw [sw_length]
  have h1 := Nat.le_fib_add_one n
  have h2 : 0 < Nat.fib (n + 1) := Nat.fib_pos.2 (by omega)
  have h3 : Nat.fib (n + 1 + 2) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  omega

theorem getD_of_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₁.getD n false = l₂.getD n false := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- Every standard word is a prefix of the Fibonacci word. -/
theorem fw_eq_of_lt (k n : ℕ) (hn : n < (sw k).length) : fw n = (sw k).getD n false := by
  unfold fw
  rw [getD_of_prefix (sw_prefix_of_le (le_max_right k (n + 1))) (lt_sw_length n),
    getD_of_prefix (sw_prefix_of_le (le_max_left k (n + 1))) hn]

/-- A word `A A B` with `B` a prefix of `A` has period `|A|`. -/
theorem getD_period (A B : List Bool) (hB : B <+: A) (i : ℕ)
    (hi : i + A.length < (A ++ A ++ B).length) :
    (A ++ A ++ B).getD (i + A.length) false = (A ++ A ++ B).getD i false := by
  have hBA := hB.length_le
  simp only [List.length_append] at hi
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
  rcases Nat.lt_or_ge i A.length with h | h
  · rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_append_right _ _ _ _ h,
      List.getD_append _ _ _ _ (by omega)]
    exact getD_of_prefix hB (n := i - A.length) (by omega)

/-- Near-commutation with the length of the common prefix. -/
theorem sw_near_comm' (k : ℕ) : ∃ (c : List Bool) (x y : Bool),
    sw (k + 1) ++ sw k = c ++ [x, y] ∧ sw k ++ sw (k + 1) = c ++ [y, x] ∧
      c.length + 2 = Nat.fib (k + 4) := by
  obtain ⟨c, x, y, -, h1, h2⟩ := sw_near_comm k
  refine ⟨c, x, y, h1, h2, ?_⟩
  have h := congrArg List.length h1
  rw [List.length_append, List.length_append, sw_length, sw_length] at h
  have e : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := Nat.fib_add_two
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- **The prefix of length `F_{k+4} - 2` has period `F_{k+2}`.** -/
theorem fw_period (k i : ℕ) (hi : i + Nat.fib (k + 2) < Nat.fib (k + 4) - 2) :
    fw (i + Nat.fib (k + 2)) = fw i := by
  cases k with
  | zero => simp [Nat.fib] at hi
  | succ j =>
    obtain ⟨c, x, y, h1, h2, hlen⟩ := sw_near_comm' (j + 1)
    have hfc : ∀ m, m < c.length → fw m = c.getD m false := by
      intro m hm
      have hm2 : m < (sw (j + 1 + 2)).length := by
        rw [sw_succ_succ, h1]; simp; omega
      rw [fw_eq_of_lt _ m hm2, sw_succ_succ, h1, List.getD_append _ _ _ _ hm]
    have hcW : ∀ m, m < c.length →
        c.getD m false = (sw (j + 1) ++ sw (j + 1) ++ sw j).getD m false := by
      intro m hm
      have e : sw (j + 1) ++ sw (j + 1) ++ sw j = c ++ [y, x] := by
        rw [List.append_assoc, ← sw_succ_succ, h2]
      rw [e, List.getD_append _ _ _ _ hm]
    have hp : (sw (j + 1)).length = Nat.fib (j + 1 + 2) := sw_length _
    have e1 : Nat.fib (j + 1 + 4) = Nat.fib (j + 1 + 2) + Nat.fib (j + 1 + 3) := Nat.fib_add_two
    have e2 : Nat.fib (j + 1 + 3) = Nat.fib (j + 2) + Nat.fib (j + 1 + 2) := Nat.fib_add_two
    rw [hfc _ (by omega), hfc _ (by omega), hcW _ (by omega), hcW _ (by omega), ← hp]
    apply getD_period _ _ (sw_prefix_of_le (Nat.le_add_right j 1))
    simp only [List.length_append, sw_length]
    omega

theorem ones_eq_count (b : ℕ → Bool) (n : ℕ) : ones b 0 n = ((List.range n).map b).count true := by
  induction n with
  | zero => simp [ones_self]
  | succ n ih =>
    rw [ones_succ b (Nat.zero_le n), ih, List.range_succ, List.map_append, List.count_append]
    cases hb : b n <;> simp [hb]

theorem map_fw_eq (k : ℕ) : (List.range (sw k).length).map fw = sw k := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [fw_eq_of_lt k m h2, List.getD_eq_getElem _ _ h2]

/-- The first `F_{k+2}` letters of the Fibonacci word contain `F_k` ones. -/
theorem ones_fw (k : ℕ) : ones fw 0 (Nat.fib (k + 2)) = Nat.fib k := by
  rw [ones_eq_count, ← sw_length, map_fw_eq, sw_count]

theorem count_map_not (l : List Bool) : (l.map (fun x => !x)).count true = l.count false := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [List.count_cons, ih]

/-- The first `F_{k+2}` letters of the complement contain `F_{k+1}` ones. -/
theorem ones_fw_compl (k : ℕ) : ones (fun n => !fw n) 0 (Nat.fib (k + 2)) = Nat.fib (k + 1) := by
  have hmap : (List.range (sw k).length).map (fun n => !fw n) = (sw k).map (fun x => !x) := by
    conv_rhs => rw [← map_fw_eq k]
    rw [List.map_map]
    rfl
  rw [ones_eq_count, ← sw_length, hmap, count_map_not, sw_count_false]

/-- The sharp inequality at `ε = 1/8`, from the integer inequality `45 + 45 v + 72 t ≤ 40 n`
(through `3⁴⁵ ≤ 2⁷²`). -/
theorem sharp_ineq (v t n : ℕ) (h : 45 + 45 * v + 72 * t ≤ 40 * n) :
    ((2 : ℝ) * 2 ^ v * 3 ^ t) ^ ((1 : ℝ) + 1 / 8) ≤ 2 ^ n := by
  set M : ℝ := 2 * 2 ^ v * 3 ^ t with hM
  have hM0 : 0 < M := by positivity
  have h3 : (3 : ℝ) ^ 45 ≤ 2 ^ 72 := by norm_num
  have h45 : M ^ (45 : ℕ) ≤ ((2 : ℝ) ^ n) ^ (40 : ℕ) := by
    have e : M ^ (45 : ℕ) = 2 ^ (45 + 45 * v) * (3 ^ 45) ^ t := by
      rw [hM, ← pow_mul]; ring
    rw [e]
    calc (2 : ℝ) ^ (45 + 45 * v) * (3 ^ 45) ^ t ≤ 2 ^ (45 + 45 * v) * (2 ^ 72) ^ t := by gcongr
      _ = 2 ^ (45 + 45 * v + 72 * t) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (n * 40) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ n) ^ 40 := by rw [pow_mul]
  calc M ^ ((1 : ℝ) + 1 / 8) = (M ^ (45 : ℕ)) ^ ((1 : ℝ) / 40) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    _ ≤ (((2 : ℝ) ^ n) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) :=
        Real.rpow_le_rpow (by positivity) h45 (by norm_num)
    _ = 2 ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ n), ← Real.rpow_mul (by positivity)]; norm_num

/-- Stammers of the Fibonacci word, or of its complement, at the sharp threshold with
`ε = 1/8`. -/
theorem fib_sharp_stammers (b : ℕ → Bool) (t : ℕ → ℕ)
    (hb : ∀ k i, i + Nat.fib (k + 2) < Nat.fib (k + 4) - 2 → b (i + Nat.fib (k + 2)) = b i)
    (ht : ∀ k, ones b 0 (Nat.fib (k + 2)) = t k)
    (hineq : ∀ k, 5 ≤ k → 45 + 45 * Nat.fib (k + 2) + 72 * t k ≤ 40 * (Nat.fib (k + 4) - 2))
    (N : ℕ) : ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → b (k + v) = b k) ∧
      ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones b 0 (u + v)) ^ (1 + (1 : ℝ) / 8) ≤ 2 ^ (u + ℓ) := by
  refine ⟨0, Nat.fib (N + 5 + 2), Nat.fib (N + 5 + 4) - 2, ?_, Nat.fib_pos.2 (by omega),
    fun k _ hk => hb (N + 5) k (by omega), ?_⟩
  · have := Nat.le_fib_add_one (N + 5 + 2)
    have h2 := Nat.fib_lt_fib_succ (n := N + 5 + 2) (by omega)
    omega
  · simp only [zero_add]
    rw [ht]
    exact sharp_ineq _ _ _ (hineq _ (by omega))

/-- **The Fibonacci word as a `3x + 1` itinerary.**  Under the sharp stammering criterion, an
algebraic 2-adic integer whose `3x + 1` itinerary is the Fibonacci word is rational. -/
theorem rational_of_fibonacci_itinerary (hS : SharpStammering) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o fw) (halg : IsAlgebraic ℤ (o 0)) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2]) := by
  refine hS o fw horb halg (1 / 8) (by norm_num) (fun N => ?_)
  obtain ⟨u, v, ℓ, h1, h2, h3, h4⟩ := fib_sharp_stammers fw (fun k => Nat.fib k) fw_period ones_fw
    (fun k hk => by
      have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have e3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have m1 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
      have m2 : 5 ≤ Nat.fib (k + 1) := by
        have := Nat.le_fib_self (n := k + 1) (by omega); omega
      omega) N
  exact ⟨u, v, ℓ, h1, h2, h3, h4⟩

/-- The same for the complement of the Fibonacci word. -/
theorem rational_of_fibonacci_compl_itinerary (hS : SharpStammering) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o (fun n => !fw n)) (halg : IsAlgebraic ℤ (o 0)) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2]) := by
  refine hS o _ horb halg (1 / 8) (by norm_num) (fun N => ?_)
  obtain ⟨u, v, ℓ, h1, h2, h3, h4⟩ := fib_sharp_stammers (fun n => !fw n) (fun k => Nat.fib (k + 1))
    (fun k i hi => by simp only [fw_period k i hi]) ones_fw_compl
    (fun k hk => by
      have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have e3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have e4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
      have m1 : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
      have m2 : 5 ≤ Nat.fib k := Nat.le_fib_self (n := k) hk |>.trans' hk
      omega) N
  exact ⟨u, v, ℓ, h1, h2, h3, h4⟩

/-- **No algebraic irrational 2-adic integer has the Fibonacci word, or its complement, as its
`3x + 1` itinerary**, given the `p`-adic Subspace Theorem and Ridout's theorem as hypotheses. -/
@[blueprint (title := "Fibonacci 3x+1 itineraries of algebraic 2-adic integers are rational (under Subspace)")]
theorem rational_of_fibonacci_itinerary_of_subspace (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (o : ℕ → ℤ_[2]) (hfib : IsOrbit (3 : ℤ_[2]) 1 o fw ∨
      IsOrbit (3 : ℤ_[2]) 1 o (fun n => !fw n)) (halg : IsAlgebraic ℤ (o 0)) :
    ∃ D c : ℤ, D ≠ 0 ∧ (D : ℤ_[2]) * o 0 = (c : ℤ_[2]) := by
  have hSS := CollatzSubspace.sharpStammering_of_subspace hS hR
  rcases hfib with h | h
  · exact rational_of_fibonacci_itinerary hSS o h halg
  · exact rational_of_fibonacci_compl_itinerary hSS o h halg

end NormalNumbers.ConjugateDrift.CollatzFibonacci
