/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation

/-!
# Odd multiples of fibbinary words modulo `2^k`: the exact worst case

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", dyadic-inverse audit).

The cyclic-gap argument, made discrete.  Add the alternating weights
`2^(d-1), 2^(d-3), …` one at a time to a set of multiples of an odd `v` modulo `Q = 2^d`.  Before
the step with weight `w` every point lies on the `2w` grid, so the old and the shifted copies sit
on disjoint cosets of `2w` and no residue can be far from both: the backward distance to the set
drops by `w` (`gap_core`).  After all steps every residue is within `Q - 1 - M` of `v · F` for an
alternating-position `F` of maximum `M = ⌊2^(d+1)/3⌋` (`cover_alt`).

**POSITIVE (kernel), elementary, uniform in `v`.**  `odd_fib_mul_le`: for `k ≥ 2` and every odd
`v`, some odd fibbinary `a < 2^k` has `v a mod 2^k ≤ 2^k - 1 - 4M`, `M = ⌊2^(k-1)/3⌋`, i.e. at most
`2^k` minus the largest odd fibbinary below `2^k`; `odd_fib_mul_sharp`: `v = -1` attains it, since
an odd fibbinary below `2^k` is at most `1 + 4M` (`fib_lt`: `3x < 2^(d+1)` for fibbinary `x < 2^d`).
This is the experimental `U(k)` (least odd `t > 2^k/3`) of `experiments/allphase/dyadic_inverse.py`
for every `k`.  Scope: the worst-case control for the dyadic-inverse route only.  It does not make
the multiplier a unit modulo a Newton core, gives no `11`-free suffix, and says nothing about the
typical case or about `11` in `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibCover

/-- Fibbinary as a bit condition. -/
theorem fib_iff (x : ℕ) :
    x &&& (x >>> 1) = 0 ↔ ∀ i, x.testBit i = true → x.testBit (i + 1) = false := by
  constructor
  · intro h i hi
    have := congrArg (fun y => y.testBit i) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit, hi, Bool.true_and] at this
    rwa [add_comm]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.zero_testBit]
    cases hb : x.testBit i
    · simp
    · simp [add_comm 1 i, h i hb]

theorem tb_two_mul_zero (F : ℕ) : (2 * F).testBit 0 = false := by
  simp [Nat.testBit_zero]

theorem tb_two_mul_succ (F i : ℕ) : (2 * F).testBit (i + 1) = F.testBit i := by
  rw [Nat.testBit_succ]; congr 1; omega

theorem fib_two_mul (F : ℕ) (h : F &&& (F >>> 1) = 0) : (2 * F) &&& ((2 * F) >>> 1) = 0 := by
  rw [fib_iff] at h ⊢
  intro i hi
  rcases i with _ | j
  · rw [tb_two_mul_zero] at hi; exact absurd hi (by simp)
  · rw [tb_two_mul_succ] at hi; rw [tb_two_mul_succ]; exact h j hi

theorem fib_four_mul_add_one (F : ℕ) (h : F &&& (F >>> 1) = 0) :
    (4 * F + 1) &&& ((4 * F + 1) >>> 1) = 0 := by
  have e : ∀ i, (4 * F + 1).testBit (i + 1) = (2 * F).testBit i := fun i => by
    rw [Nat.testBit_succ]; congr 1; omega
  have h2 := (fib_iff _).1 (fib_two_mul F h)
  rw [fib_iff]
  intro i hi
  rcases i with _ | j
  · rw [e, tb_two_mul_zero]
  · rw [e] at hi; rw [e]; exact h2 j hi

theorem fib_div_two (x : ℕ) (h : x &&& (x >>> 1) = 0) : (x / 2) &&& ((x / 2) >>> 1) = 0 := by
  rw [fib_iff] at h ⊢
  intro i hi
  rw [← Nat.testBit_succ] at hi ⊢
  exact h _ hi

theorem fib_odd_half_even (x : ℕ) (h : x &&& (x >>> 1) = 0) (hx : x % 2 = 1) : x / 2 % 2 = 0 := by
  have h1 := (fib_iff x).1 h 0 (by simp [Nat.testBit_zero, hx])
  rw [Nat.testBit_succ, Nat.testBit_zero] at h1
  simp only [decide_eq_false_iff_not] at h1
  omega

/-- **The largest fibbinary word.**  A fibbinary `x < 2^d` has `3x < 2^(d+1)`. -/
theorem fib_lt (d : ℕ) : ∀ x, x &&& (x >>> 1) = 0 → x < 2 ^ d → 3 * x < 2 ^ (d + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hf hx
    rcases d with _ | _ | d
    · simp at hx; subst hx; simp
    · simp at hx ⊢; omega
    · have hy := fib_div_two x hf
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · have e1 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by ring
        have e2 : 2 ^ (d + 1 + 1 + 1) = 2 * 2 ^ (d + 1 + 1) := by ring
        have := ih (d + 1) (by omega) (x / 2) hy (by omega)
        omega
      · have he := fib_odd_half_even x hf h1
        have hz := fib_div_two (x / 2) hy
        have e1 : 2 ^ (d + 1 + 1) = 4 * 2 ^ d := by ring
        have e2 : 2 ^ (d + 1 + 1 + 1) = 4 * 2 ^ (d + 1) := by ring
        have e3 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have := ih d (by omega) (x / 2 / 2) hz (by omega)
        omega

/-- **The gap step.**  If every residue lies within `B` above a point of `P`, all points of `P` lie
on the `2w` grid, `2w ∣ Q` and `v` is odd, then every residue lies within `B - w` above a point of
`P ∪ (P + v w)`. -/
theorem gap_core (Q w B v : ℤ) (hw : 0 < w) (hdQ : 2 * w ∣ Q) (hv : Odd v)
    (P : ℤ → Prop) (hP : ∀ y, P y → 2 * w ∣ y) (hIH : ∀ x, ∃ y, P y ∧ (x - y) % Q ≤ B) (x : ℤ) :
    ∃ y, (P y ∨ P (y - v * w)) ∧ (x - y) % Q ≤ B - w := by
  obtain ⟨y₁, hy₁, d₁⟩ := hIH x
  by_cases c₁ : (x - y₁) % Q ≤ B - w
  · exact ⟨y₁, Or.inl hy₁, c₁⟩
  obtain ⟨y₂, hy₂, d₂⟩ := hIH (x - v * w)
  by_cases c₂ : (x - v * w - y₂) % Q ≤ B - w
  · refine ⟨y₂ + v * w, Or.inr (by simpa using hy₂), ?_⟩
    rw [show x - (y₂ + v * w) = x - v * w - y₂ by ring]; exact c₂
  exfalso
  push Not at c₁ c₂
  -- both distances sit in a window of `w` consecutive values, yet differ by `v w mod 2w`
  have g₁ : 2 * w ∣ (x - y₁) % Q - x := by
    rw [Int.emod_def]
    rw [show x - y₁ - Q * ((x - y₁) / Q) - x = -(y₁ + Q * ((x - y₁) / Q)) by ring]
    exact (dvd_neg).2 (dvd_add (hP y₁ hy₁) (dvd_mul_of_dvd_left hdQ _))
  have g₂ : 2 * w ∣ (x - v * w - y₂) % Q - (x - v * w) := by
    rw [Int.emod_def]
    rw [show x - v * w - y₂ - Q * ((x - v * w - y₂) / Q) - (x - v * w) =
      -(y₂ + Q * ((x - v * w - y₂) / Q)) by ring]
    exact (dvd_neg).2 (dvd_add (hP y₂ hy₂) (dvd_mul_of_dvd_left hdQ _))
  obtain ⟨a, ha⟩ := g₁
  obtain ⟨b, hb⟩ := g₂
  obtain ⟨k, hk⟩ := hv
  set D := (x - y₁) % Q - (x - v * w - y₂) % Q with hD
  have hDe : D = w * (2 * (a - b + k) + 1) := by
    rw [hD]; linear_combination ha - hb + w * hk
  have hlt : -w < D ∧ D < w := by constructor <;> linarith
  rw [hDe] at hlt
  rcases le_or_gt (2 * (a - b + k) + 1) (-1) with h | h
  · nlinarith
  · have : 1 ≤ 2 * (a - b + k) + 1 := by omega
    nlinarith

/-- **Covering by alternating-position words.**  With `2Q = c · 4^n` (`c = 1`: positions
`2n-2, …, 0`; `c = 2`: positions `2n-1, …, 1`), after adding the top `j` weights every residue lies
within `Q - 1 - c Σ 4^i` above some `v c Σ_{i∈S} 4^i`. -/
theorem cover_alt (n c : ℕ) (hc : 0 < c) (Q : ℤ) (hQ : 2 * Q = c * 4 ^ n) (hn : 0 < Q)
    (v : ℤ) (hv : Odd v) :
    ∀ j ≤ n, ∀ x : ℤ, ∃ S ⊆ Finset.Ico (n - j) n,
      (x - v * c * ∑ i ∈ S, (4 : ℤ) ^ i) % Q ≤
        Q - 1 - c * ∑ i ∈ Finset.Ico (n - j) n, (4 : ℤ) ^ i := by
  intro j
  induction j with
  | zero =>
    intro _ x
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.sum_empty, mul_zero, sub_zero, Nat.sub_zero, Finset.Ico_self]
    have := Int.emod_lt_of_pos x hn
    omega
  | succ j ih =>
    intro hj x
    set i₀ := n - (j + 1) with hi₀
    have hi₀j : n - j = i₀ + 1 := by omega
    set w : ℤ := c * 4 ^ i₀ with hw
    have hw0 : 0 < w := by positivity
    have hdQ : 2 * w ∣ Q := by
      refine ⟨4 ^ j, ?_⟩
      have h4 : (4 : ℤ) ^ n = 4 ^ i₀ * 4 * 4 ^ j := by
        rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      rw [hw]; rw [h4] at hQ; linarith
    let P : ℤ → Prop := fun y => ∃ S ⊆ Finset.Ico (n - j) n, y = v * c * ∑ i ∈ S, (4 : ℤ) ^ i
    have hP : ∀ y, P y → 2 * w ∣ y := by
      rintro y ⟨S, hS, rfl⟩
      rw [mul_assoc]
      apply Dvd.dvd.mul_left
      rw [Finset.mul_sum]
      apply Finset.dvd_sum
      intro i hi
      have hi' := Finset.mem_Ico.1 (hS hi)
      refine ⟨2 * 4 ^ (i - i₀ - 1), ?_⟩
      have : (4 : ℤ) ^ i = 4 ^ i₀ * 4 * 4 ^ (i - i₀ - 1) := by
        rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      rw [this, hw]; ring
    have hIH : ∀ x, ∃ y, P y ∧ (x - y) % Q ≤ Q - 1 - c * ∑ i ∈ Finset.Ico (n - j) n, (4 : ℤ) ^ i :=
      fun x => by
        obtain ⟨S, hS, h⟩ := ih (by omega) x
        exact ⟨_, ⟨S, hS, rfl⟩, h⟩
    obtain ⟨y, hy, hd⟩ := gap_core Q w _ v hw0 hdQ hv P hP hIH x
    have hsplit : ∑ i ∈ Finset.Ico i₀ n, (4 : ℤ) ^ i =
        4 ^ i₀ + ∑ i ∈ Finset.Ico (n - j) n, (4 : ℤ) ^ i := by
      rw [hi₀j, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have hbound : Q - 1 - c * ∑ i ∈ Finset.Ico (n - j) n, (4 : ℤ) ^ i - w =
        Q - 1 - c * ∑ i ∈ Finset.Ico i₀ n, (4 : ℤ) ^ i := by
      rw [hsplit, hw]; ring
    rw [hbound] at hd
    have hsub : Finset.Ico (n - j) n ⊆ Finset.Ico i₀ n := Finset.Ico_subset_Ico (by omega) le_rfl
    rcases hy with ⟨S, hS, rfl⟩ | ⟨S, hS, hSe⟩
    · exact ⟨S, hS.trans hsub, hd⟩
    · have hni : i₀ ∉ S := fun h => by have := Finset.mem_Ico.1 (hS h); omega
      refine ⟨insert i₀ S, Finset.insert_subset (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
        (hS.trans hsub), ?_⟩
      rw [Finset.sum_insert hni]
      have : y = v * c * (4 ^ i₀ + ∑ i ∈ S, (4 : ℤ) ^ i) := by
        rw [mul_add, ← hSe, hw]; ring
      rw [← this]; exact hd

/-- The alternating-position words are fibbinary. -/
theorem fib_alt (c : ℕ) (hc : c = 1 ∨ c = 2) (S : Finset ℕ) :
    (c * ∑ i ∈ S, 4 ^ i) &&& ((c * ∑ i ∈ S, 4 ^ i) >>> 1) = 0 := by
  have h := CantorSubsetRotation.sum_four_no_pair S
  simp only at h
  rcases hc with rfl | rfl
  · simpa using h
  · exact fib_two_mul _ h

/-- `3 Σ_{i<n} 4^i = 4^n - 1`. -/
theorem geom_four (n : ℕ) : 3 * ∑ i ∈ Finset.range n, 4 ^ i + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **Every odd multiplier, every `k ≥ 2`.**  With `n = ⌈(k-2)/2⌉`, `c ∈ {1, 2}` by parity and
`M = c Σ_{i<n} 4^i = ⌊2^(k-1)/3⌋`, some odd fibbinary `a < 2^k` has `v a mod 2^k ≤ 2^k - 1 - 4M`. -/
theorem odd_fib_mul_le (n c : ℕ) (hc : c = 1 ∨ c = 2) (hn : c = 1 → 0 < n) (v : ℤ) (hv : Odd v) :
    ∃ a : ℕ, a % 2 = 1 ∧ a &&& (a >>> 1) = 0 ∧ 2 * a < 4 * c * 4 ^ n ∧
      (v * a) % (2 * c * 4 ^ n) ≤
        2 * c * 4 ^ n - 1 - 4 * c * ∑ i ∈ Finset.range n, (4 : ℤ) ^ i := by
  have hc0 : 0 < c := by rcases hc with rfl | rfl <;> norm_num
  -- the modulus `Q = c 4^n / 2` of the inner cover, an integer in both cases
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, 2 * Q = c * 4 ^ n := by
    rcases hc with rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn rfl; omega⟩
      exact ⟨2 * 4 ^ m, by rw [pow_succ]; ring⟩
    · exact ⟨4 ^ n, by ring⟩
  have hQ0 : 0 < Q := by have : (0 : ℤ) < c * 4 ^ n := by positivity
                         linarith
  have hv' : Odd (-v) := hv.neg
  obtain ⟨S, hS, hcov⟩ := cover_alt n c hc0 Q hQ hQ0 (-v) hv' n le_rfl (v / 4)
  simp only [Nat.sub_self] at hS hcov
  rw [← Finset.range_eq_Ico] at hS hcov
  set y : ℕ := ∑ i ∈ S, 4 ^ i with hy
  have hyZ : ((y : ℕ) : ℤ) = ∑ i ∈ S, (4 : ℤ) ^ i := by rw [hy]; push_cast; rfl
  refine ⟨4 * (c * y) + 1, by omega, fib_four_mul_add_one _ (fib_alt c hc S), ?_, ?_⟩
  · -- size: `y ≤ Σ_{i<n} 4^i < 4^n / 3`
    have hle : y ≤ ∑ i ∈ Finset.range n, 4 ^ i :=
      Finset.sum_le_sum_of_subset hS
    have := geom_four n
    have : c * y * 3 < c * 4 ^ n := by nlinarith
    nlinarith
  · -- `v a = 4 (v/4 + v c y) + v % 4`, and `(4X + r) mod 4Q = 4 (X mod Q) + r`
    have h4Q : (2 * c * 4 ^ n : ℤ) = 4 * Q := by linarith
    rw [h4Q]
    push_cast
    rw [← hyZ] at hcov
    have hX : v * (4 * (c * (y : ℤ)) + 1) = 4 * (v / 4 - -v * c * y) + v % 4 := by
      have := Int.mul_ediv_add_emod v 4; linear_combination -this
    rw [hX]
    have hr0 := Int.emod_nonneg v (by norm_num : (4 : ℤ) ≠ 0)
    have hr4 := Int.emod_lt_of_pos v (by norm_num : (0 : ℤ) < 4)
    set X := v / 4 - -v * c * y
    have hXm := Int.mul_ediv_add_emod X Q
    have hm0 := Int.emod_nonneg X hQ0.ne'
    have hmQ := Int.emod_lt_of_pos X hQ0
    have key : (4 * X + v % 4) % (4 * Q) = 4 * (X % Q) + v % 4 := by
      rw [show 4 * X + v % 4 = (4 * (X % Q) + v % 4) + 4 * Q * (X / Q) by
        linear_combination (-4) * hXm]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [key]
    have hM : (4 : ℤ) * c * ∑ i ∈ Finset.range n, (4 : ℤ) ^ i =
        4 * ((c : ℤ) * ∑ i ∈ Finset.range n, (4 : ℤ) ^ i) := by ring
    rw [hM]; linarith

/-- **Sharp at `v = -1`.**  An odd fibbinary `a < 2^k` is at most `1 + 4M`, so `-a mod 2^k` is at
least `2^k - 1 - 4M`. -/
theorem odd_fib_mul_sharp (n c : ℕ) (hc : c = 1 ∨ c = 2) (a : ℕ) (ha : a % 2 = 1)
    (hf : a &&& (a >>> 1) = 0) (hlt : 2 * a < 4 * c * 4 ^ n) :
    a ≤ 1 + 4 * c * ∑ i ∈ Finset.range n, 4 ^ i := by
  have hg := geom_four n
  have h2 := fib_odd_half_even a hf ha
  have hz := fib_div_two (a / 2) (fib_div_two a hf)
  rcases hc with rfl | rfl
  · -- `a / 4 < 2^(2n-1)`, so `3 (a/4) < 4^n`, so `a/4 ≤ Σ`
    rcases n with _ | n
    · simp at hlt ⊢; omega
    · have := fib_lt (2 * n + 1) (a / 2 / 2) hz (by
        rw [pow_succ, pow_mul] at *; norm_num at *; omega)
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul] at this
      norm_num at this
      omega
  · have := fib_lt (2 * n) (a / 2 / 2) hz (by rw [pow_mul]; norm_num; omega)
    rw [pow_succ, pow_mul] at this
    norm_num at this
    -- `3 (a/4) < 2 · 4^n` and `3 ∤ 2 · 4^n - 1`
    have hm : 4 ^ n % 3 = 1 := by rw [Nat.pow_mod]; simp
    omega

end NormalNumbers.SqrtTwoRoutes.FibCover
