/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JunctionCriterion
import NormalNumbers.SqrtTwoRoutes.PairWindow

/-!
# The trio `x, 3x, m x`: a `dN + C` window for `11` for every crossing `m`

Read `../../../MAZE.md`, `JunctionCriterion.lean` and `TripleWindow.lean` (the `{1, 3, 9}` trio,
sharp at `2N + 2` for `√2`).

`JunctionCriterion.local_forcing` turns a window with no `11` in `x`, `3x`, `m x` into ONE zero
run of `3x` (margins `h + 1` and `t + 1`) whenever `m` crosses the junction.  A Liouville-type
zero-run bound of degree `d` on `3x` (`PairWindow.ZeroRunBound`) then caps the window.

* `trio_window_of`: `trio_window` below with the explicit constant from a zero-run bound
  `2^v < A 2^(d u)`.
* **`trio_window`**: if `3 · (6 · 2^h) ≤ 4 · (m mod 6 · 2^h)`, `m ≤ 2^t`, `1 ≤ d` and
  `ZeroRunBound (3x) d`, there is `B > 0` such that every window `[N, N + L)` with
  `B · 2^(d N) ≤ 2^(N + L)` holds `11` in `x`, `3x` or `m x`.
* **`trio_window_linear`**: the same window as `[N, d N + C)`.
* **`algebraic_trio_window`**: for `3x` an irrational root of a nonzero integer polynomial of
  degree `d`, the window `[N, d N + C)`; **`sqrtTwo_trio_window`**: for `x = √2 − 1` (the
  fractional digits of `√2`) and every crossing `m`, the window `[N, 2N + C)`.
  `sqrtTwo_five_window`: the case `m = 5` (`h = 0`, `t = 3`).

**Weight.**  A three-way disjunction, the rank of `TripleWindow`; new are the uniformity over all
crossing multipliers (`JunctionCriterion.binary_test`) and the degree-`d` form.  `√2` alone stays
open, and `JunctionCriterion.iff_crosses` limits only this zero-run mechanism.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrioEleven

open NormalNumbers NormalNumbers.SqrtTwoRoutes Polynomial
open PairSqrtCount TriplePin PairWindow JunctionCriterion

/-- `11` starts at `i` in `x`, in `3x`, or in `m x`. -/
def TrioHit (m : ℕ) (x : ℝ) (i : ℕ) : Prop :=
  Hit x i ∨ (dg ((m : ℝ) * x) i = 1 ∧ dg ((m : ℝ) * x) (i + 1) = 1)

/-- **Trio window with explicit constant**: a zero-run bound `2^v < A · 2^(d u)` on `3x` gives
`11` in `x`, `3x` or `m x` in every `[N, N + L)` with
`max (A · 2^(d(h+1) + (t+1))) (2^(h+t+2)) · 2^(d N) ≤ 2^(N+L)`. -/
theorem trio_window_of {x A : ℝ} {d m h t : ℕ} (hit : 3 * (6 * 2 ^ h) ≤ 4 * (m % (6 * 2 ^ h)))
    (scale : m ≤ 2 ^ t) (hd : 1 ≤ d)
    (H : ∀ u v, u ≤ v → (∀ p, u ≤ p → p < v → dg (3 * x) p = 0) → (2 : ℝ) ^ v < A * 2 ^ (d * u))
    (N L : ℕ)
    (hNL : max (A * 2 ^ (d * (h + 1) + (t + 1))) (2 ^ (h + t + 2)) * 2 ^ (d * N) ≤
      (2 : ℝ) ^ (N + L)) :
    ∃ i, N ≤ i ∧ i < N + L ∧ TrioHit m x i := by
  set B : ℝ := max (A * 2 ^ (d * (h + 1) + (t + 1))) (2 ^ (h + t + 2))
  by_contra hno
  push Not at hno
  have hL : h + t + 2 ≤ L := by
    have e1 : (2 : ℝ) ^ (h + t + 2 + N) ≤ 2 ^ (N + L) := by
      calc (2 : ℝ) ^ (h + t + 2 + N) = 2 ^ (h + t + 2) * 2 ^ N := pow_add _ _ _
        _ ≤ B * 2 ^ (d * N) := by
            gcongr
            · exact le_max_right _ _
            · norm_num
            · nlinarith
        _ ≤ _ := hNL
    have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 e1
    omega
  have run : ∀ p, N + h + 1 ≤ p → p < N + L - (t + 1) → dg (3 * x) p = 0 := by
    intro p hp1 hp2
    refine local_forcing hit scale x N p (N + L) (by omega) (by omega) ?_ ?_
    · intro i hi1 hi2 hh
      exact hno i hi1 hi2 (Or.inl hh)
    · intro i hi1 hi2 hh
      exact hno i hi1 hi2 (Or.inr hh)
  have e2 := H (N + h + 1) (N + L - (t + 1)) (by omega) run
  have e3 : (2 : ℝ) ^ (N + L) < A * 2 ^ (d * (h + 1) + (t + 1)) * 2 ^ (d * N) := by
    have hs : N + L = (N + L - (t + 1)) + (t + 1) := by omega
    calc (2 : ℝ) ^ (N + L) = 2 ^ (N + L - (t + 1)) * 2 ^ (t + 1) := by rw [← pow_add, ← hs]
      _ < A * 2 ^ (d * (N + h + 1)) * 2 ^ (t + 1) := by gcongr
      _ = A * 2 ^ (d * (h + 1) + (t + 1)) * 2 ^ (d * N) := by
          rw [show d * (N + h + 1) = d * N + d * (h + 1) by ring]
          simp only [pow_add]; ring
  have e4 : A * 2 ^ (d * (h + 1) + (t + 1)) * 2 ^ (d * N) ≤ B * 2 ^ (d * N) := by
    gcongr; exact le_max_left _ _
  linarith

/-- **Trio window, general form.** -/
theorem trio_window {x : ℝ} {d m h t : ℕ} (hit : 3 * (6 * 2 ^ h) ≤ 4 * (m % (6 * 2 ^ h)))
    (scale : m ≤ 2 ^ t) (hd : 1 ≤ d) (h3 : ZeroRunBound (3 * x) d) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L, B * 2 ^ (d * N) ≤ (2 : ℝ) ^ (N + L) →
      ∃ i, N ≤ i ∧ i < N + L ∧ TrioHit m x i := by
  obtain ⟨A, hA, H⟩ := h3
  exact ⟨_, by positivity, trio_window_of hit scale hd H⟩

/-- **Trio window, linear form**: `11` in `x`, `3x` or `m x` in every `[N, d N + C)`. -/
theorem trio_window_linear {x : ℝ} {d m h t : ℕ} (hit : 3 * (6 * 2 ^ h) ≤ 4 * (m % (6 * 2 ^ h)))
    (scale : m ≤ 2 ^ t) (hd : 1 ≤ d) (h3 : ZeroRunBound (3 * x) d) :
    ∃ C : ℕ, ∀ N, ∃ i, N ≤ i ∧ i < d * N + C ∧ TrioHit m x i := by
  obtain ⟨B, hB, H⟩ := trio_window hit scale hd h3
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨C, fun N => ?_⟩
  have hs : N + ((d - 1) * N + C) = d * N + C := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  obtain ⟨i, hi1, hi2, hi3⟩ := H N ((d - 1) * N + C) (by
    rw [hs, pow_add]
    have : (0 : ℝ) < 2 ^ (d * N) := by positivity
    nlinarith)
  exact ⟨i, hi1, by omega, hi3⟩

/-- **Algebraic trio window**: `3x` an irrational root of a nonzero integer polynomial of
degree `d` gives `11` in `x`, `3x` or `m x` in every `[N, d N + C)`. -/
theorem algebraic_trio_window {x : ℝ} {m h t : ℕ} {f : ℤ[X]}
    (hit : 3 * (6 * 2 ^ h) ≤ 4 * (m % (6 * 2 ^ h))) (scale : m ≤ 2 ^ t)
    (hirr : Irrational (3 * x)) (f0 : f ≠ 0)
    (froot : eval (3 * x) (map (algebraMap ℤ ℝ) f) = 0) :
    ∃ C : ℕ, ∀ N, ∃ i, N ≤ i ∧ i < f.natDegree * N + C ∧ TrioHit m x i := by
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have hc : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    rw [hc] at froot f0
    simp only [Polynomial.map_C, eval_C] at froot
    have h1 : ((f.coeff 0 : ℤ) : ℝ) = 0 := by simpa using froot
    have : f.coeff 0 = 0 := by exact_mod_cast h1
    exact f0 (by rw [this, map_zero])
  exact trio_window_linear hit scale hd (zeroRunBound_of_root hirr f0 froot)

/-- **`√2`, every crossing multiplier**: `√2 − 1`, `3(√2 − 1)` or `m(√2 − 1)` has `11` in every
window `[N, 2N + C)`. -/
theorem sqrtTwo_trio_window {m h t : ℕ} (hit : 3 * (6 * 2 ^ h) ≤ 4 * (m % (6 * 2 ^ h)))
    (scale : m ≤ 2 ^ t) :
    ∃ C : ℕ, ∀ N, ∃ i, N ≤ i ∧ i < 2 * N + C ∧ TrioHit m (Real.sqrt 2 - 1) i := by
  have hirr : Irrational (Real.sqrt 2 - 1) := by simpa using irrational_sqrt_two.sub_intCast 1
  have hirr3 : Irrational (3 * (Real.sqrt 2 - 1)) := by
    simpa using hirr.natCast_mul (m := 3) (by norm_num)
  have z3 := zeroRunBound_of_root hirr3 (f := X ^ 2 + 6 * X - 9)
    (fun h => by have e := natDegree_three; rw [h] at e; simp at e) three_sqrtTwo_sub_three_root
  rw [natDegree_three] at z3
  exact trio_window_linear hit scale (by norm_num) z3

/-- **The trio `{1, 3, 5}` for `√2`**: `11` in every window `[N, 2N + C)`. -/
theorem sqrtTwo_five_window :
    ∃ C : ℕ, ∀ N, ∃ i, N ≤ i ∧ i < 2 * N + C ∧ TrioHit 5 (Real.sqrt 2 - 1) i :=
  sqrtTwo_trio_window (h := 0) (t := 3) (by norm_num) (by norm_num)

end NormalNumbers.SqrtTwoRoutes.TrioEleven
