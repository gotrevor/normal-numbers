/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzFibonacciRational

/-!
# Characteristic Sturmian words as `3x + 1` itineraries

The Fibonacci results (`CollatzFibonacci`, `CollatzFibonacciRational`) for every characteristic
Sturmian word.  Standard pairs with directive sequence `d` (all `d n ≥ 1`) and first letter `x`:
`(s₀, s₋₁) = (x, ¬x)`, `s_{n+1} = s_n ^ (d n) s_{n-1}`; the word `cw x d` is their common limit.
(The usual convention `d₁ ≥ 0` is covered by the choice of `x`.)  The Fibonacci word is
`cw false 1`, its complement `cw true 1` (`cw_fib`, `cw_fib_compl`).

* `near_comm` : `s_n s_{n-1}` and `s_{n-1} s_n` differ only in their last two letters.
* `cw_period` : the prefix of `cw` of length `|s_{n+2}| + |s_{n+1}| - 2` has period `|s_{n+1}|`.
* `cw_not_eventually_periodic` : no characteristic Sturmian word is eventually periodic
  (`recBounded_eq_zero`: a bounded integer sequence with `u_{k+2} = d_k u_{k+1} + u_k`, `d_k ≥ 1`,
  is zero).
* `rational_of_sturmian_itinerary` : **every slope**.  Under the sharp stammering criterion
  (`CollatzStammer.SharpStammering`, a theorem under the Subspace and Ridout hypotheses), an
  algebraic 2-adic integer whose `3x + 1` itinerary is a characteristic Sturmian word is rational.
  The repetition exponent is `d_n + 1 + |s_{n-1}| / |s_n|`; it beats the sharp threshold
  `1 + δ log₂ 3 ≤ 2.59` when `d_n ≥ 2` (exponent `≥ 3`), and when `d` is eventually `1`
  (`|s_{n-1}| / |s_n| ≥ 3/5`, exponent `≥ 2.6`, through `3¹⁷ ≤ 2²⁷`).
* `not_rational_of_sturmian_itinerary` : **unconditional**, for slopes below `log 2 / log 3` in
  the combinatorial form "some standard pair `(s_n, s_{n-1})` is contracting".
* `not_algebraic_of_sturmian_itinerary_of_subspace` : both together.
* `injective_of_sturmian_itinerary_of_subspace` : at every slope, under Subspace + Ridout, an
  algebraic seed with a characteristic Sturmian itinerary is a rational with an injective orbit.
* `SturmianRationalItinerary`: some rational has a characteristic Sturmian itinerary.  An open
  node when this file was written; **refuted** unconditionally at every slope by
  `CollatzRationalStammer.not_sturmianRationalItinerary` (lap 4).
  `not_sturmianRationalItinerary_of_periodicity`: the periodicity conjecture refutes it.

**Weight.**  Conditional on the two literature hypotheses, except the rational half below the
critical slope.  Above the critical slope the rational case is a divergent integer `3x + D` orbit
with a Sturmian parity sequence, which nothing in this file excludes; `CollatzRationalStammer`
excludes it.
-/

namespace NormalNumbers.ConjugateDrift.CollatzSturmian

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzContracting

/-! ### Powers of a word -/

/-- `A` repeated `n` times. -/
def pw (A : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => A ++ pw A n

@[simp] theorem pw_zero (A : List Bool) : pw A 0 = [] := rfl

theorem pw_succ (A : List Bool) (n : ℕ) : pw A (n + 1) = A ++ pw A n := rfl

theorem pw_succ' (A : List Bool) (n : ℕ) : pw A (n + 1) = pw A n ++ A := by
  induction n with
  | zero => simp [pw]
  | succ n ih =>
    calc pw A (n + 2) = A ++ pw A (n + 1) := rfl
      _ = A ++ (pw A n ++ A) := by rw [ih]
      _ = (A ++ pw A n) ++ A := by rw [List.append_assoc]
      _ = pw A (n + 1) ++ A := rfl

theorem pw_length (A : List Bool) (n : ℕ) : (pw A n).length = n * A.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [pw_succ, List.length_append, ih]; ring

theorem pw_count (A : List Bool) (n : ℕ) : (pw A n).count true = n * A.count true := by
  induction n with
  | zero => simp
  | succ n ih => rw [pw_succ, List.count_append, ih]; ring

theorem pw_map (f : Bool → Bool) (A : List Bool) (n : ℕ) : (pw A n).map f = pw (A.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pw_succ, List.map_append, ih, pw_succ]

theorem getD_pw (A : List Bool) (n i : ℕ) (hi : i < (pw A n).length) :
    (pw A n).getD i false = A.getD (i % A.length) false := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [pw_succ] at hi ⊢
    rcases Nat.lt_or_ge i A.length with h | h
    · rw [List.getD_append _ _ _ _ h, Nat.mod_eq_of_lt h]
    · rw [List.getD_append_right _ _ _ _ h, ih _ (by simp at hi; omega), Nat.mod_eq_sub_mod h]

/-- A prefix of a power of `A` has period `|A|`. -/
theorem getD_period_of_prefix {A W : List Bool} {n : ℕ} (hW : W <+: pw A n) (i : ℕ)
    (hi : i + A.length < W.length) : W.getD (i + A.length) false = W.getD i false := by
  have hl := hW.length_le
  rw [CollatzFibonacci.getD_of_prefix hW hi, CollatzFibonacci.getD_of_prefix hW (by omega),
    getD_pw _ _ _ (by omega), getD_pw _ _ _ (by omega), Nat.add_mod_right]

theorem Blocky.pw {L : ℕ} {A : List Bool} (h : Blocky L A) (n : ℕ) : Blocky L (pw A n) := by
  induction n with
  | zero => exact Blocky.nil
  | succ n ih => exact h.append ih

/-! ### Standard pairs and the characteristic word -/

/-- Standard pairs `(s_n, s_{n-1})`: `(x, ¬x)`, then `(A, B) ↦ (A ^ (d n) B, A)`. -/
def sp (x : Bool) (d : ℕ → ℕ) : ℕ → List Bool × List Bool
  | 0 => ([x], [!x])
  | n + 1 => (pw (sp x d n).1 (d n) ++ (sp x d n).2, (sp x d n).1)

/-- The standard word `s_n`. -/
def st (x : Bool) (d : ℕ → ℕ) (n : ℕ) : List Bool := (sp x d n).1

/-- The previous standard word `s_{n-1}`. -/
def pv (x : Bool) (d : ℕ → ℕ) (n : ℕ) : List Bool := (sp x d n).2

/-- The characteristic Sturmian word with directive sequence `d` and first letter `x`. -/
def cw (x : Bool) (d : ℕ → ℕ) (n : ℕ) : Bool := (st x d n).getD n false

section

variable (x : Bool) (d : ℕ → ℕ)

theorem st_zero : st x d 0 = [x] := rfl

theorem pv_zero : pv x d 0 = [!x] := rfl

theorem st_succ (n : ℕ) : st x d (n + 1) = pw (st x d n) (d n) ++ pv x d n := rfl

theorem pv_succ (n : ℕ) : pv x d (n + 1) = st x d n := rfl

theorem length_pos (n : ℕ) : 0 < (st x d n).length ∧ 0 < (pv x d n).length := by
  induction n with
  | zero => simp [st_zero, pv_zero]
  | succ n ih =>
    rw [st_succ, pv_succ, List.length_append]
    exact ⟨by have := ih.2; omega, ih.1⟩

theorem st_length_succ (n : ℕ) :
    (st x d (n + 1)).length = d n * (st x d n).length + (pv x d n).length := by
  rw [st_succ, List.length_append, pw_length]

theorem st_count_succ (n : ℕ) :
    (st x d (n + 1)).count true = d n * (st x d n).count true + (pv x d n).count true := by
  rw [st_succ, List.count_append, pw_count]

variable {d} (hd : ∀ n, 1 ≤ d n)

include hd

theorem st_eq_append (n : ℕ) :
    st x d (n + 1) = st x d n ++ (pw (st x d n) (d n - 1) ++ pv x d n) := by
  obtain ⟨m, hm⟩ : ∃ m, d n = m + 1 := ⟨d n - 1, by have := hd n; omega⟩
  rw [st_succ, hm, pw_succ, List.append_assoc, Nat.add_sub_cancel]

theorem st_prefix_succ (n : ℕ) : st x d n <+: st x d (n + 1) :=
  ⟨_, (st_eq_append x hd n).symm⟩

theorem st_prefix_of_le {j k : ℕ} (h : j ≤ k) : st x d j <+: st x d k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact List.prefix_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact List.prefix_refl _
    · exact (ih (by omega)).trans (st_prefix_succ x hd k)

theorem st_length_add_le (n : ℕ) :
    (st x d n).length + (pv x d n).length ≤ (st x d (n + 1)).length := by
  rw [st_eq_append x hd n]
  simp only [List.length_append]
  omega

theorem lt_st_length (n : ℕ) : n < (st x d n).length := by
  induction n with
  | zero => simp [st_zero]
  | succ n ih =>
    have h1 := st_length_add_le x hd n
    have h2 := (length_pos x d n).2
    omega

/-- Every standard word is a prefix of the characteristic word. -/
theorem cw_eq_of_lt (k n : ℕ) (hn : n < (st x d k).length) :
    cw x d n = (st x d k).getD n false := by
  unfold cw
  rw [CollatzFibonacci.getD_of_prefix (st_prefix_of_le x hd (le_max_right k n))
      (lt_st_length x hd n),
    CollatzFibonacci.getD_of_prefix (st_prefix_of_le x hd (le_max_left k n)) hn]

theorem map_cw (k : ℕ) : (List.range (st x d k).length).map (cw x d) = st x d k := by
  apply List.ext_getElem (by simp)
  intro m h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [cw_eq_of_lt x hd k m h2, List.getD_eq_getElem _ _ h2]

theorem ones_cw (k : ℕ) : ones (cw x d) 0 (st x d k).length = (st x d k).count true := by
  rw [ones_eq_count_range, map_cw x hd]

omit hd in
/-- **Near-commutation.**  `s_n s_{n-1}` and `s_{n-1} s_n` agree except for their last two
letters, which are swapped. -/
theorem near_comm (n : ℕ) : ∃ (z : List Bool) (a b : Bool),
    st x d n ++ pv x d n = z ++ [a, b] ∧ pv x d n ++ st x d n = z ++ [b, a] := by
  induction n with
  | zero => exact ⟨[], x, !x, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨z, a, b, h1, h2⟩ := ih
    refine ⟨pw (st x d n) (d n) ++ z, b, a, ?_, ?_⟩
    · calc st x d (n + 1) ++ pv x d (n + 1)
          = pw (st x d n) (d n) ++ (pv x d n ++ st x d n) := by
            rw [st_succ, pv_succ, List.append_assoc]
        _ = pw (st x d n) (d n) ++ z ++ [b, a] := by rw [h2, List.append_assoc]
    · calc pv x d (n + 1) ++ st x d (n + 1)
          = pw (st x d n) (d n + 1) ++ pv x d n := by
            rw [st_succ, pv_succ, ← List.append_assoc]; rfl
        _ = pw (st x d n) (d n) ++ (st x d n ++ pv x d n) := by
            rw [pw_succ', List.append_assoc]
        _ = pw (st x d n) (d n) ++ z ++ [a, b] := by rw [h1, List.append_assoc]

theorem st_append_prefix (n : ℕ) : st x d (n + 1) ++ st x d n <+: st x d (n + 2) := by
  rw [st_eq_append x hd (n + 1), pv_succ]
  apply (List.prefix_append_right_inj _).2
  rcases Nat.eq_zero_or_pos (d (n + 1) - 1) with h | h
  · rw [h]; simp
  · obtain ⟨m, hm⟩ : ∃ m, d (n + 1) - 1 = m + 1 := ⟨d (n + 1) - 1 - 1, by omega⟩
    rw [hm, pw_succ, List.append_assoc]
    exact (st_prefix_succ x hd n).trans (List.prefix_append _ _)

/-- **The prefix of length `|s_{n+2}| + |s_{n+1}| - 2` has period `|s_{n+1}|`.** -/
theorem cw_period (n i : ℕ)
    (hi : i + (st x d (n + 1)).length + 2 < (st x d (n + 2)).length + (st x d (n + 1)).length) :
    cw x d (i + (st x d (n + 1)).length) = cw x d i := by
  obtain ⟨z, a, b, h1, h2⟩ := near_comm x (d := d) (n + 1)
  rw [pv_succ] at h1 h2
  obtain ⟨A, hA⟩ : ∃ A, A = st x d (n + 1) := ⟨_, rfl⟩
  rw [← hA] at h1 h2 hi ⊢
  obtain ⟨z', hz'⟩ : ∃ z', z' = pw A (d (n + 1)) ++ z := ⟨_, rfl⟩
  have e1 : st x d (n + 2) ++ A = z' ++ [b, a] := by
    have e : st x d (n + 2) = pw A (d (n + 1)) ++ st x d n := by rw [hA]; rfl
    rw [e, List.append_assoc, h2, ← List.append_assoc, hz']
  have hpre : z' <+: pw A (d (n + 1) + 2) := by
    obtain ⟨r, hr⟩ := st_prefix_succ x hd n
    rw [← hA] at hr
    refine ⟨[a, b] ++ r, ?_⟩
    calc z' ++ ([a, b] ++ r) = pw A (d (n + 1)) ++ ((z ++ [a, b]) ++ r) := by
          rw [hz']; simp only [List.append_assoc]
      _ = pw A (d (n + 1)) ++ (A ++ A) := by rw [← h1, List.append_assoc, hr]
      _ = pw A (d (n + 1) + 2) := by
          rw [pw_succ' A (d (n + 1) + 1), pw_succ' A (d (n + 1)), List.append_assoc]
  have hlen : z'.length + 2 = (st x d (n + 2)).length + A.length := by
    have := congrArg List.length e1
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hp : z' ++ [b, a] <+: st x d (n + 3) := by
    rw [← e1, hA]; exact st_append_prefix x hd (n + 1)
  have hcw : ∀ m, m < z'.length → cw x d m = z'.getD m false := by
    intro m hm
    have hm2 : m < (z' ++ [b, a]).length := by simp; omega
    rw [cw_eq_of_lt x hd (n + 3) m (hm2.trans_le hp.length_le),
      ← CollatzFibonacci.getD_of_prefix hp hm2, List.getD_append _ _ _ _ hm]
  rw [hcw _ (by omega), hcw _ (by omega)]
  exact getD_period_of_prefix hpre i (by omega)

end

/-! ### Complement and the Fibonacci word -/

theorem sp_not (x : Bool) (d : ℕ → ℕ) (n : ℕ) :
    st (!x) d n = (st x d n).map (fun y => !y) ∧ pv (!x) d n = (pv x d n).map (fun y => !y) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨?_, by rw [pv_succ, pv_succ, ih.1]⟩
    rw [st_succ, st_succ, List.map_append, pw_map, ih.1, ih.2]

theorem cw_not (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n : ℕ) : cw (!x) d n = !cw x d n := by
  have h := lt_st_length x hd n
  unfold cw
  rw [(sp_not x d n).1, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
    List.getD_eq_getElem _ _ h]

theorem st_fib (n : ℕ) : st false (fun _ => 1) n = CollatzFibonacci.sw n ∧
    st false (fun _ => 1) (n + 1) = CollatzFibonacci.sw (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : st false (fun _ => 1) (n + 2) =
        st false (fun _ => 1) (n + 1) ++ st false (fun _ => 1) n := by
      rw [st_succ, pv_succ]; simp [pw]
    rw [e, ih.1, ih.2]; rfl

/-- The Fibonacci word is the characteristic word of the directive sequence `1, 1, 1, …`. -/
theorem cw_fib (n : ℕ) : cw false (fun _ => 1) n = CollatzFibonacci.fw n := by
  have hd : ∀ n : ℕ, 1 ≤ (fun _ : ℕ => 1) n := fun _ => le_rfl
  have h := CollatzFibonacci.lt_sw_length n
  rw [cw_eq_of_lt false hd (n + 1) n (by rw [(st_fib (n + 1)).1]; exact h), (st_fib (n + 1)).1]
  rfl

theorem cw_fib_compl (n : ℕ) : cw true (fun _ => 1) n = !CollatzFibonacci.fw n := by
  have hd : ∀ n : ℕ, 1 ≤ (fun _ : ℕ => 1) n := fun _ => le_rfl
  rw [← cw_fib, ← cw_not false _ hd]; rfl

/-! ### Bounded sequences with a continuant recurrence vanish -/

theorem rec_no_pos_pair (u : ℕ → ℤ) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hrec : ∀ k, u (k + 2) = d k * u (k + 1) + u k) (B : ℤ) (hB : ∀ k, u k ≤ B) (k : ℕ) :
    ¬ (1 ≤ u k ∧ 1 ≤ u (k + 1)) := by
  rintro ⟨h0, h1⟩
  have key : ∀ j : ℕ, 1 ≤ u (k + j) ∧ (j : ℤ) + 1 ≤ u (k + j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ j ih =>
      have hr : u (k + j + 2) = d (k + j) * u (k + j + 1) + u (k + j) := hrec (k + j)
      have e1 : u (k + (j + 1)) = u (k + j + 1) := rfl
      have e2 : u (k + (j + 1) + 1) = u (k + j + 2) := rfl
      have hdj : (1 : ℤ) ≤ d (k + j) := by exact_mod_cast hd (k + j)
      have hmul : u (k + j + 1) ≤ d (k + j) * u (k + j + 1) :=
        le_mul_of_one_le_left (by linarith [ih.2, (Int.natCast_nonneg j)]) hdj
      rw [e1, e2, hr]
      push_cast
      constructor <;> linarith [ih.1, ih.2, (Int.natCast_nonneg j : (0 : ℤ) ≤ j)]
  have h2 := (key B.toNat).2
  have h3 := hB (k + B.toNat + 1)
  have h4 := Int.self_le_toNat B
  omega

/-- One step of the descent: after a positive term the next is negative and smaller. -/
theorem rec_step_aux (u : ℕ → ℤ) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hrec : ∀ k, u (k + 2) = d k * u (k + 1) + u k)
    (hpos : ∀ k, ¬ (1 ≤ u k ∧ 1 ≤ u (k + 1))) (hneg : ∀ k, ¬ (u k ≤ -1 ∧ u (k + 1) ≤ -1))
    (k : ℕ) (hk : 1 ≤ u k) : u (k + 1) ≤ -1 ∧ 1 ≤ u (k + 1) + u k := by
  have r0 : u (k + 2) = d k * u (k + 1) + u k := hrec k
  have r1 : u (k + 3) = d (k + 1) * u (k + 2) + u (k + 1) := hrec (k + 1)
  have r2 : u (k + 4) = d (k + 2) * u (k + 3) + u (k + 2) := hrec (k + 2)
  have d0 : (1 : ℤ) ≤ d k := by exact_mod_cast hd k
  have d1 : (1 : ℤ) ≤ d (k + 1) := by exact_mod_cast hd (k + 1)
  have d2 : (1 : ℤ) ≤ d (k + 2) := by exact_mod_cast hd (k + 2)
  have h1 : u (k + 1) ≤ 0 := by
    by_contra h
    exact hpos k ⟨hk, by omega⟩
  have h1' : u (k + 1) ≠ 0 := by
    intro h0
    have e2 : u (k + 2) = u k := by rw [r0, h0]; ring
    have e3 : u (k + 3) = d (k + 1) * u k := by rw [r1, e2, h0]; ring
    have p2 : ¬ (1 ≤ u (k + 2) ∧ 1 ≤ u (k + 3)) := hpos (k + 2)
    exact p2 ⟨by omega, by rw [e3]; nlinarith⟩
  have h1'' : u (k + 1) ≤ -1 := by omega
  have h2 : 0 ≤ u (k + 2) := by
    by_contra h
    have n1 : ¬ (u (k + 1) ≤ -1 ∧ u (k + 2) ≤ -1) := hneg (k + 1)
    exact n1 ⟨h1'', by omega⟩
  have h2' : u (k + 2) ≠ 0 := by
    intro h0
    have e3 : u (k + 3) = u (k + 1) := by rw [r1, h0]; ring
    have e4 : u (k + 4) = d (k + 2) * u (k + 1) := by rw [r2, e3, h0]; ring
    have n3 : ¬ (u (k + 3) ≤ -1 ∧ u (k + 4) ≤ -1) := hneg (k + 3)
    exact n3 ⟨by omega, by rw [e4]; nlinarith⟩
  have h3 : (d k : ℤ) * u (k + 1) ≤ u (k + 1) := by nlinarith
  exact ⟨h1'', by omega⟩

/-- **A bounded integer sequence with `u (k + 2) = d k * u (k + 1) + u k`, `d k ≥ 1`, is zero.** -/
theorem recBounded_eq_zero (u : ℕ → ℤ) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n)
    (hrec : ∀ k, u (k + 2) = d k * u (k + 1) + u k) (B : ℤ) (hB : ∀ k, |u k| ≤ B) :
    ∀ k, u k = 0 := by
  have hrec' : ∀ k, -u (k + 2) = d k * -u (k + 1) + -u k := fun k => by rw [hrec]; ring
  have hpos := rec_no_pos_pair u d hd hrec B (fun k => (le_abs_self _).trans (hB k))
  have hneg0 := rec_no_pos_pair (fun k => -u k) d hd hrec' B
    (fun k => (neg_le_abs _).trans (hB k))
  have hneg : ∀ k, ¬ (u k ≤ -1 ∧ u (k + 1) ≤ -1) := fun k h => hneg0 k ⟨by omega, by omega⟩
  have step : ∀ k, u k ≠ 0 → u (k + 1) ≠ 0 ∧ (u (k + 1)).natAbs < (u k).natAbs := by
    intro k hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have h := rec_step_aux (fun k => -u k) d hd hrec'
        (fun j hj => hneg j ⟨by omega, by omega⟩) (fun j hj => hpos j ⟨by omega, by omega⟩) k
        (by show 1 ≤ -u k; omega)
      have h1 : -u (k + 1) ≤ -1 := h.1
      have h2 : 1 ≤ -u (k + 1) + -u k := h.2
      omega
    · have h := rec_step_aux u d hd hrec hpos hneg k (by omega)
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

/-- **No characteristic Sturmian word is eventually periodic.** -/
theorem cw_not_eventually_periodic (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) :
    ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, cw x d (k + p) = cw x d k := by
  rintro ⟨m, p, hp, hper⟩
  obtain ⟨c, B, hB⟩ :=
    CollatzFibonacciRational.linear_ones_of_eventually_periodic (cw x d) m p hp hper
  have hzero := recBounded_eq_zero
    (fun k => (p : ℤ) * (st x d k).count true - c * (st x d k).length) (fun k => d (k + 1))
    (fun k => hd (k + 1))
    (fun k => by
      have e1 := st_count_succ x d (k + 1)
      have e2 := st_length_succ x d (k + 1)
      rw [pv_succ] at e1 e2
      simp only [show k + 2 = k + 1 + 1 from rfl, e1, e2]
      push_cast
      ring)
    B (fun k => by simpa only [ones_cw x hd] using hB (st x d k).length)
  have h0 := hzero 0
  have h1 := hzero 1
  have e1 := st_count_succ x d 0
  have e2 := st_length_succ x d 0
  simp only [zero_add] at e1 e2
  simp only [e1, e2, st_zero, pv_zero] at h0 h1
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  cases x <;> simp at h0 h1 <;> nlinarith

/-! ### The sharp stammering inequality -/

/-- The sharp inequality at `ε = 1 / E`, from an integer inequality through `3¹⁷ ≤ 2²⁷`. -/
theorem sharp_ineq_gen (E v t n : ℕ) (hE : 0 < E)
    (h : 17 * (E + 1) * (1 + v) + 27 * (E + 1) * t ≤ 17 * E * n) :
    ((2 : ℝ) * 2 ^ v * 3 ^ t) ^ ((1 : ℝ) + 1 / E) ≤ 2 ^ n := by
  set M : ℝ := 2 * 2 ^ v * 3 ^ t with hM
  have hM0 : 0 < M := by positivity
  have h3 : (3 : ℝ) ^ 17 ≤ 2 ^ 27 := by norm_num
  have hEr : (0 : ℝ) < E := by exact_mod_cast hE
  have hpow : M ^ (17 * (E + 1)) ≤ ((2 : ℝ) ^ n) ^ (17 * E) := by
    have e : M ^ (17 * (E + 1)) = 2 ^ (17 * (E + 1) * (1 + v)) * (3 ^ 17) ^ ((E + 1) * t) := by
      rw [hM, ← pow_mul]; ring
    rw [e]
    calc (2 : ℝ) ^ (17 * (E + 1) * (1 + v)) * (3 ^ 17) ^ ((E + 1) * t)
        ≤ 2 ^ (17 * (E + 1) * (1 + v)) * (2 ^ 27) ^ ((E + 1) * t) := by gcongr
      _ = 2 ^ (17 * (E + 1) * (1 + v) + 27 * (E + 1) * t) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ (n * (17 * E)) := pow_le_pow_right₀ (by norm_num) (by
          calc _ ≤ 17 * E * n := h
            _ = n * (17 * E) := by ring)
      _ = ((2 : ℝ) ^ n) ^ (17 * E) := by rw [pow_mul]
  calc M ^ ((1 : ℝ) + 1 / E) = (M ^ (17 * (E + 1))) ^ ((1 : ℝ) / (17 * E)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
        congr 1
        push_cast
        field_simp
    _ ≤ (((2 : ℝ) ^ n) ^ (17 * E)) ^ ((1 : ℝ) / (17 * E)) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = 2 ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ n), ← Real.rpow_mul (by positivity)]
        push_cast
        rw [mul_one_div_cancel (by positivity), Real.rpow_one]

/-- One stammer of a characteristic word at level `n + 1`, from an integer inequality on the
lengths. -/
theorem stammer_at (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n E : ℕ) (hE : 0 < E) (ε : ℝ)
    (hε : ε = 1 / (E : ℝ)) (N : ℕ) (hN : N ≤ n)
    (h2 : 2 ≤ (st x d (n + 2)).length)
    (hineq : 17 * (E + 1) * (1 + (st x d (n + 1)).length) + 27 * (E + 1) * (st x d (n + 1)).length
      ≤ 17 * E * ((st x d (n + 2)).length + (st x d (n + 1)).length - 2)) :
    ∃ u v ℓ : ℕ, N ≤ u + v ∧ 0 < v ∧
      (∀ k, u ≤ k → k + v < u + ℓ → cw x d (k + v) = cw x d k) ∧
      ((2 : ℝ) * 2 ^ (u + v) * 3 ^ ones (cw x d) 0 (u + v)) ^ (1 + ε) ≤ 2 ^ (u + ℓ) := by
  refine ⟨0, (st x d (n + 1)).length, (st x d (n + 2)).length + (st x d (n + 1)).length - 2,
    ?_, (length_pos x d (n + 1)).1, fun k _ hk => cw_period x hd n k (by omega), ?_⟩
  · have := lt_st_length x hd (n + 1); omega
  · simp only [zero_add]
    rw [ones_cw x hd, hε]
    refine sharp_ineq_gen E _ _ _ hE (le_trans ?_ hineq)
    have hc : (st x d (n + 1)).count true ≤ (st x d (n + 1)).length := List.count_le_length
    have := Nat.mul_le_mul_left (27 * (E + 1)) hc
    omega

/-! ### The theorems -/

/-- **Every slope.**  Under the sharp stammering criterion, an algebraic 2-adic integer whose
`3x + 1` itinerary is a characteristic Sturmian word is rational. -/
theorem rational_of_sturmian_itinerary (hS : SharpStammering) (x : Bool) (d : ℕ → ℕ)
    (hd : ∀ n, 1 ≤ d n) (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d))
    (halg : IsAlgebraic ℤ (o 0)) : IsRat (o 0) := by
  by_cases hinf : ∀ N, ∃ n, N ≤ n ∧ 2 ≤ d n
  · -- infinitely many partial quotients `≥ 2`: exponent `≥ 3`
    refine hS o _ horb halg (1 / 8) (by norm_num) (fun N => ?_)
    obtain ⟨m, hm, hdm⟩ := hinf (N + 4)
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hl : (st x d (n + 2)).length =
        d (n + 1) * (st x d (n + 1)).length + (st x d n).length := st_length_succ x d (n + 1)
    have h2q : 2 * (st x d (n + 1)).length ≤ d (n + 1) * (st x d (n + 1)).length :=
      Nat.mul_le_mul_right _ hdm
    have hn := lt_st_length x hd n
    have hn1 := lt_st_length x hd (n + 1)
    exact stammer_at x d hd n 8 (by norm_num) (1 / 8) (by norm_num) N (by omega) (by omega)
      (by omega)
  · -- eventually all partial quotients are `1`: exponent `≥ 2.6`
    push Not at hinf
    obtain ⟨N0, hN0⟩ := hinf
    have hone : ∀ n, N0 ≤ n → d n = 1 := fun n hn => by
      have := hN0 n hn; have := hd n; omega
    refine hS o _ horb halg (1 / 400) (by norm_num) (fun N => ?_)
    obtain ⟨i, hi⟩ : ∃ i, i = N0 + N + 120 := ⟨_, rfl⟩
    have hP : (pv x d (i + 1)).length ≤ (st x d (i + 1)).length :=
      (st_prefix_succ x hd i).length_le
    have l0 : (st x d (i + 2)).length = d (i + 1) * (st x d (i + 1)).length +
        (pv x d (i + 1)).length := st_length_succ x d (i + 1)
    have l1 : (st x d (i + 3)).length = d (i + 2) * (st x d (i + 2)).length +
        (st x d (i + 1)).length := st_length_succ x d (i + 2)
    have l2 : (st x d (i + 3 + 1)).length = d (i + 3) * (st x d (i + 3)).length +
        (st x d (i + 2)).length := st_length_succ x d (i + 3)
    have l3 : (st x d (i + 3 + 2)).length = d (i + 4) * (st x d (i + 3 + 1)).length +
        (st x d (i + 3)).length := st_length_succ x d (i + 4)
    rw [hone _ (by omega), one_mul] at l0 l1 l2 l3
    have hB := lt_st_length x hd (i + 1)
    exact stammer_at x d hd (i + 3) 400 (by norm_num) (1 / 400) (by norm_num) N (by omega)
      (by omega) (by omega)

/-- Standard words above a contracting standard pair are concatenations of its two members. -/
theorem blocky_st (x : Bool) (d : ℕ → ℕ) (n0 L : ℕ) (hL1 : (st x d n0).length ≤ L)
    (hL2 : (pv x d n0).length ≤ L)
    (hc1 : 3 ^ (st x d n0).count true < 2 ^ (st x d n0).length)
    (hc2 : 3 ^ (pv x d n0).count true < 2 ^ (pv x d n0).length) (k : ℕ) :
    Blocky L (st x d (n0 + k)) ∧ Blocky L (pv x d (n0 + k)) := by
  induction k with
  | zero => exact ⟨Blocky.single _ hL1 hc1, Blocky.single _ hL2 hc2⟩
  | succ k ih =>
    exact ⟨(Blocky.pw ih.1 _).append ih.2, ih.1⟩

/-- A characteristic word with a contracting standard pair is block-covered. -/
theorem blockCover_cw (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n0 : ℕ)
    (hc1 : 3 ^ (st x d n0).count true < 2 ^ (st x d n0).length)
    (hc2 : 3 ^ (pv x d n0).count true < 2 ^ (pv x d n0).length) :
    BlockCover (cw x d) (max (st x d n0).length (pv x d n0).length) := fun k =>
  ⟨st x d (n0 + k), (blocky_st x d n0 _ (le_max_left _ _) (le_max_right _ _) hc1 hc2 k).1,
    by have := lt_st_length x hd (n0 + k); omega,
    fun i hi => cw_eq_of_lt x hd (n0 + k) i hi⟩

/-- **Below the critical slope, unconditional.**  If some standard pair `(s_n, s_{n-1})` of the
characteristic word is contracting (`3 ^ ones < 2 ^ length` for both; equivalently the slope is
below `log 2 / log 3`), no rational 2-adic integer has that word as its `3x + 1` itinerary. -/
@[blueprint (title := "No rational has a low-slope Sturmian 3x+1 itinerary (unconditional)")]
theorem not_rational_of_sturmian_itinerary (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n0 : ℕ)
    (hc1 : 3 ^ (st x d n0).count true < 2 ^ (st x d n0).length)
    (hc2 : 3 ^ (pv x d n0).count true < 2 ^ (pv x d n0).length)
    (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) : ¬ IsRat (o 0) :=
  not_isRat_of_blockCover o _ horb _ (blockCover_cw x d hd n0 hc1 hc2)
    (cw_not_eventually_periodic x d hd)

/-- **Low-slope Sturmian itineraries are transcendental**, given the Subspace and Ridout
hypotheses: no algebraic 2-adic integer has a characteristic Sturmian word with a contracting
standard pair as its `3x + 1` itinerary. -/
@[blueprint (title := "Low-slope Sturmian 3x+1 itineraries are transcendental (under Subspace + Ridout)")]
theorem not_algebraic_of_sturmian_itinerary_of_subspace (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (n0 : ℕ)
    (hc1 : 3 ^ (st x d n0).count true < 2 ^ (st x d n0).length)
    (hc2 : 3 ^ (pv x d n0).count true < 2 ^ (pv x d n0).length)
    (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) : ¬ IsAlgebraic ℤ (o 0) :=
  fun halg => not_rational_of_sturmian_itinerary x d hd n0 hc1 hc2 o horb
    (rational_of_sturmian_itinerary (CollatzSubspace.sharpStammering_of_subspace hS hR) x d hd o
      horb halg)

/-- An orbit over `ℤ₂` with a not eventually periodic itinerary is injective. -/
theorem injective_of_aperiodic (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (hap : ¬ ∃ m p : ℕ, 0 < p ∧ ∀ k ≥ m, b (k + p) = b k) : Injective o := by
  have horb' : IsOrbit (3 : ℤ_[2]) ((1 : ℤ) : ℤ_[2]) o b := by simpa using horb
  have main : ∀ i j, i < j → o i = o j → False := by
    intro i j hlt hij
    refine hap ⟨i, j - i, by omega, fun k hk => ?_⟩
    have h := CollatzUnits.orbit_shift 1 odd_one o b horb' hij (k - i)
    have h' := (CollatzUnits.orbit_det 1 odd_one o b horb' h).1
    rw [show k + (j - i) = j + (k - i) by omega, ← h', show i + (k - i) = k by omega]
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact main i j h hij
  · exact main j i h hij.symm

/-- **Every slope, the dichotomy on Sturmian itineraries.**  Under the Subspace and Ridout
hypotheses an algebraic 2-adic integer whose `3x + 1` itinerary is a characteristic Sturmian word
is a rational with an injective (non-repeating) orbit: a counterexample to the periodicity
conjecture. -/
theorem injective_of_sturmian_itinerary_of_subspace (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) (x : Bool) (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ d n) (o : ℕ → ℤ_[2])
    (horb : IsOrbit (3 : ℤ_[2]) 1 o (cw x d)) (halg : IsAlgebraic ℤ (o 0)) :
    IsRat (o 0) ∧ Injective o :=
  ⟨rational_of_sturmian_itinerary (CollatzSubspace.sharpStammering_of_subspace hS hR) x d hd o
      horb halg,
    injective_of_aperiodic o _ horb (cw_not_eventually_periodic x d hd)⟩

/-- **Refuted** (lap 4, 2026-12-05): `CollatzRationalStammer.not_sturmianRationalItinerary`,
unconditional, every slope.  Mechanism: two points of an integer orbit with the same itinerary for
`m` steps are congruent modulo `2ᵐ`, an orbit grows at most like `(3/2)ⁿ`, so the repetition
exponent of the parity sequence is at most `log₂ 3 < 2`, and Sturmian prefixes have exponent at
least `2`.

The statement, kept as recorded in lap 3 (then an open node, believed false, no mechanism):
some rational 2-adic integer has a characteristic Sturmian word as its `3x + 1` itinerary.  It
would be a divergent integer orbit of some `3x + D` whose parity sequence is Sturmian, necessarily
of slope at least `log 2 / log 3` (`not_rational_of_sturmian_itinerary`).  The periodicity
conjecture also excludes it (`not_sturmianRationalItinerary_of_periodicity`). -/
def SturmianRationalItinerary : Prop :=
  ∃ (x : Bool) (d : ℕ → ℕ) (o : ℕ → ℤ_[2]), (∀ n, 1 ≤ d n) ∧
    IsOrbit (3 : ℤ_[2]) 1 o (cw x d) ∧ IsRat (o 0)

/-- Edge: the periodicity conjecture excludes rational Sturmian itineraries. -/
theorem not_sturmianRationalItinerary_of_periodicity (hP : PeriodicityConjecture) :
    ¬ SturmianRationalItinerary := by
  rintro ⟨x, d, o, hd, horb, hrat⟩
  exact hP o _ horb hrat (injective_of_aperiodic o _ horb (cw_not_eventually_periodic x d hd))

/-- **The Sturmian class, both hypotheses.**  Under Subspace + Ridout, an algebraic 2-adic integer
with a characteristic Sturmian `3x + 1` itinerary exists iff a rational one does. -/
theorem sturmian_algebraic_iff_rational (hS : CollatzSubspace.SubspaceTwoThree)
    (hR : RidoutTwoThree) :
    (∃ (x : Bool) (d : ℕ → ℕ) (o : ℕ → ℤ_[2]), (∀ n, 1 ≤ d n) ∧
      IsOrbit (3 : ℤ_[2]) 1 o (cw x d) ∧ IsAlgebraic ℤ (o 0)) ↔ SturmianRationalItinerary := by
  constructor
  · rintro ⟨x, d, o, hd, horb, halg⟩
    exact ⟨x, d, o, hd, horb,
      (injective_of_sturmian_itinerary_of_subspace hS hR x d hd o horb halg).1⟩
  · rintro ⟨x, d, o, hd, horb, hrat⟩
    exact ⟨x, d, o, hd, horb, isAlgebraic_of_isRat hrat⟩

end NormalNumbers.ConjugateDrift.CollatzSturmian
