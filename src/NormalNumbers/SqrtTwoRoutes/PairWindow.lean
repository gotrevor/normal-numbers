/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidRatio
import NormalNumbers.SqrtTwoRoutes.LinkGaps

/-!
# A linear window for the pair `x, 3x`

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Rigid ratios").

`RigidRatio.three_rigid` is qualitative.  This file makes it quantitative.

* `window_structure` (digits only): if neither `x` nor `3x` has `11` at any index in `[N, N + L)`,
  then for some `i₀ ∈ [N, N + L]` the digits of `x` vanish on `[N + 1, i₀)` and the digits of
  `3x` vanish on `[i₀, N + L)`.  Here `i₀` is the first late carry of `x + 2x`.  Once that carry
  is `1` it stays `1`, and the digit of `3x` is then `0`.
* `zeroRunBound_of_root`: a zero run `[u, v)` of an irrational algebraic number of degree `d`
  satisfies `2^v < A·2^(d u)` (Liouville).
* `pair_window`: so for irrational algebraic `x` of degree `d`, `x` or `3x` has `11` in every window
  `[N, N + L)` with `2^(N+L) ≥ B·2^(d²(N+1))`.
* `sqrtTwo_pair_window`: **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, 4N + C)`.**

Weight: a disjunction over the pair, with a linear window.  In a finite scan,
the largest observed ratio `(first pair-11 ≥ N − N)/N` over `10 ≤ N < 8000` is `0.15`
(`experiments/pair_window.py`, first 40000 digits); that is an observation, not a proved gap.  The single-number question for √2
(`EarlyElevenWindow`) stays open.  The Liouville input is necessary: the `11`-free number
`Σ 2^(−5^k)` breaks the `4N` window (ratio `4.1`).
-/

namespace NormalNumbers.SqrtTwoRoutes.PairWindow

open NormalNumbers NormalNumbers.Adder MultiImageRigidity TriplePin RigidRatio Polynomial

/-- **Window structure.**  No `11` in `x` or `3x` on `[N, N + L)` gives a zero run of `x`
followed by a zero run of `3x`. -/
theorem window_structure (x : ℝ) (N L : ℕ)
    (h1 : ∀ i, N ≤ i → i < N + L → ¬(dg x i = 1 ∧ dg x (i + 1) = 1))
    (h3 : ∀ i, N ≤ i → i < N + L → ¬(dg (3 * x) i = 1 ∧ dg (3 * x) (i + 1) = 1)) :
    ∃ i₀, N ≤ i₀ ∧ i₀ ≤ N + L ∧ (∀ p, N + 1 ≤ p → p < i₀ → dg x p = 0) ∧
      (∀ j, i₀ ≤ j → j < N + L → dg (3 * x) j = 0) := by
  -- zeros of `x` below any index where the carry has stayed `0`
  have zeros : ∀ i₀, i₀ ≤ N + L → (∀ j, N ≤ j → j < i₀ → c3 x j = 0) →
      ∀ p, N + 1 ≤ p → p < i₀ → dg x p = 0 := by
    intro i₀ hi₀ hc p hp1 hp2
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have colA := col_three x q
    have colB := col_three x (q + 1)
    rw [hc q (by omega) (by omega), hc (q + 1) (by omega) (by omega)] at *
    have := dg_le (3 * x) q; have := dg_le (3 * x) (q + 1)
    have := dg_le x q; have := dg_le x (q + 1); have := dg_le x (q + 1 + 1)
    have := c3_bounds x (q + 1 + 1)
    have hno := h3 q (by omega) (by omega)
    have := dg_le x (q + 1)
    by_contra hne
    exact hno ⟨by omega, by omega⟩
  by_cases hc : ∃ i, N ≤ i ∧ i < N + L ∧ c3 x i = 1
  · classical
    let i₀ := Nat.find hc
    have hi₀ : N ≤ i₀ ∧ i₀ < N + L ∧ c3 x i₀ = 1 := Nat.find_spec hc
    have hmin : ∀ j, N ≤ j → j < i₀ → c3 x j = 0 := by
      intro j hj1 hj2
      have hn := Nat.find_min hc hj2
      have := c3_bounds x j
      by_contra hne
      exact hn ⟨hj1, by omega, by omega⟩
    -- the carry stays `1` and kills the digits of `3x`
    have prop : ∀ k, i₀ + k < N + L → c3 x (i₀ + k) = 1 ∧ dg (3 * x) (i₀ + k) = 0 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have col := col_three x i₀
        have := h1 i₀ hi₀.1 hk
        have := dg_le x i₀; have := dg_le x (i₀ + 1); have := dg_le (3 * x) i₀
        have := c3_bounds x (i₀ + 1)
        simp only [Nat.add_zero]
        refine ⟨hi₀.2.2, ?_⟩
        rw [hi₀.2.2] at col
        by_contra hne
        have : dg (3 * x) i₀ = 1 := by omega
        omega
      | succ k ih =>
        intro hk
        have ⟨hck, _⟩ := ih (by omega)
        have col := col_three x (i₀ + k)
        have := h1 (i₀ + k) (by omega) (by omega)
        have := dg_le x (i₀ + k); have := dg_le x (i₀ + k + 1); have := dg_le (3 * x) (i₀ + k)
        have := c3_bounds x (i₀ + k + 1)
        rw [hck] at col
        have hc1 : c3 x (i₀ + (k + 1)) = 1 := by
          rw [show i₀ + (k + 1) = i₀ + k + 1 by ring]
          by_contra hne
          have : c3 x (i₀ + k + 1) = 0 := by omega
          rw [this] at col
          omega
        refine ⟨hc1, ?_⟩
        have col' := col_three x (i₀ + (k + 1))
        have := h1 (i₀ + (k + 1)) (by omega) hk
        have := dg_le x (i₀ + (k + 1)); have := dg_le x (i₀ + (k + 1) + 1)
        have := dg_le (3 * x) (i₀ + (k + 1))
        have := c3_bounds x (i₀ + (k + 1) + 1)
        rw [hc1] at col'
        by_contra hne
        have : dg (3 * x) (i₀ + (k + 1)) = 1 := by omega
        omega
    refine ⟨i₀, hi₀.1, by omega, zeros i₀ (by omega) hmin, fun j hj1 hj2 => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj1
    exact (prop k hj2).2
  · push Not at hc
    refine ⟨N + L, by omega, le_refl _, zeros (N + L) (le_refl _) (fun j hj1 hj2 => ?_), ?_⟩
    · have := c3_bounds x j; have := hc j hj1 hj2; omega
    · intro j hj1 hj2; omega

/-- A Liouville-type bound on the zero runs of `y`. -/
def ZeroRunBound (y : ℝ) (d : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ u v, u ≤ v → (∀ p, u ≤ p → p < v → dg y p = 0) →
    (2 : ℝ) ^ v < A * 2 ^ (d * u)

/-- **Liouville bounds zero runs** of an irrational algebraic number. -/
theorem zeroRunBound_of_root {y : ℝ} {f : ℤ[X]} (hirr : Irrational y) (f0 : f ≠ 0)
    (froot : eval y (map (algebraMap ℤ ℝ) f) = 0) : ZeroRunBound y f.natDegree := by
  obtain ⟨A, hA, hL⟩ := Liouville.exists_pos_real_of_irrational_root hirr f0 froot
  refine ⟨A, hA, fun u v huv hrun => ?_⟩
  obtain ⟨P, hP⟩ := LinkGaps.dyadic_approx_of_run (a := Int.fract y) (w := 0)
    (Int.fract_nonneg y) le_rfl huv (fun i hi1 hi2 => by
      have := hrun i hi1 hi2
      unfold dg at this
      rw [this]; simp [digitOf])
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have hb : ((2 ^ u - 1 : ℕ) : ℝ) + 1 = 2 ^ u := by
    have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
    push_cast [Nat.cast_sub this]; ring
  have h1 := hL (P + ⌊y⌋ * 2 ^ u) (2 ^ u - 1)
  rw [hb] at h1
  have happ : |y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / 2 ^ u| < 1 / 2 ^ v := by
    have : y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / 2 ^ u = (Int.fract y - 0) - P / 2 ^ u := by
      rw [Int.fract]; push_cast; field_simp; ring
    rw [this]; exact hP
  have hpow : ((2 : ℝ) ^ u) ^ f.natDegree = 2 ^ (f.natDegree * u) := by
    rw [← pow_mul, mul_comm]
  rw [hpow] at h1
  have hv : (0 : ℝ) < 2 ^ v := by positivity
  have hd : (0 : ℝ) < 2 ^ (f.natDegree * u) := by positivity
  rw [lt_div_iff₀ hv] at happ
  calc (2 : ℝ) ^ v ≤ 2 ^ (f.natDegree * u) * (|y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / 2 ^ u| * A)
        * 2 ^ v := by nlinarith
    _ < A * 2 ^ (f.natDegree * u) := by
        nlinarith [abs_nonneg (y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / 2 ^ u)]

/-- **Pair window, general form.**  If `x` and `3x` both have degree-`d` zero-run bounds, then
`x` or `3x` has `11` in every window `[N, N + L)` with `B·2^(d²(N+1)) ≤ 2^(N+L)`. -/
theorem pair_window {x : ℝ} {d : ℕ} (hx : ZeroRunBound x d) (h3 : ZeroRunBound (3 * x) d) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L, B * 2 ^ (d * d * (N + 1)) ≤ (2 : ℝ) ^ (N + L) →
      ∃ i, N ≤ i ∧ i < N + L ∧ (OccursAt 2 x [1, 1] i ∨ OccursAt 2 (3 * x) [1, 1] i) := by
  obtain ⟨A1, hA1, H1⟩ := hx
  obtain ⟨A2, hA2, H2⟩ := h3
  refine ⟨A2 * (max A1 1) ^ d, by positivity, fun N L hNL => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure x N L
    (fun i hi1 hi2 hh => (hno i hi1 hi2).1 ((occursAt_pair_iff x 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 hi2).2 ((occursAt_pair_iff (3 * x) 1 1 i).2 hh))
  -- the zero run of `x`
  have e1 : (2 : ℝ) ^ i₀ < A1 * 2 ^ (d * (N + 1)) := by
    have := H1 (N + 1) (max i₀ (N + 1)) (le_max_right _ _) (fun p hp1 hp2 =>
      hz p hp1 (by rcases le_total i₀ (N + 1) with h | h <;> simp_all; omega))
    calc (2 : ℝ) ^ i₀ ≤ 2 ^ (max i₀ (N + 1)) :=
          pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      _ < _ := this
  -- the zero run of `3x`
  have e2 : (2 : ℝ) ^ (N + L) < A2 * 2 ^ (d * i₀) := H2 i₀ (N + L) hL hz3
  have e1' : (2 : ℝ) ^ (d * i₀) ≤ (max A1 1) ^ d * 2 ^ (d * d * (N + 1)) := by
    have hle : (2 : ℝ) ^ i₀ ≤ max A1 1 * 2 ^ (d * (N + 1)) :=
      e1.le.trans (by gcongr; exact le_max_left _ _)
    calc (2 : ℝ) ^ (d * i₀) = ((2 : ℝ) ^ i₀) ^ d := by rw [← pow_mul, mul_comm]
      _ ≤ (max A1 1 * 2 ^ (d * (N + 1))) ^ d := pow_le_pow_left₀ (by positivity) hle d
      _ = (max A1 1) ^ d * 2 ^ (d * d * (N + 1)) := by
          rw [mul_pow, ← pow_mul]; ring_nf
  have : (2 : ℝ) ^ (N + L) < A2 * (max A1 1) ^ d * 2 ^ (d * d * (N + 1)) := by
    calc (2 : ℝ) ^ (N + L) < A2 * 2 ^ (d * i₀) := e2
      _ ≤ A2 * ((max A1 1) ^ d * 2 ^ (d * d * (N + 1))) := by gcongr
      _ = _ := by ring
  linarith

/-- `√2 − 1` is a root of `X² + 2X − 1`. -/
theorem sqrtTwo_sub_one_root :
    eval (Real.sqrt 2 - 1) (map (algebraMap ℤ ℝ) (X ^ 2 + 2 * X - 1 : ℤ[X])) = 0 := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X, Polynomial.map_one, Polynomial.map_ofNat, eval_sub, eval_add, eval_mul, eval_pow,
    eval_X, eval_one, eval_ofNat]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

/-- `3(√2 − 1)` is a root of `X² + 6X − 9`. -/
theorem three_sqrtTwo_sub_three_root :
    eval (3 * (Real.sqrt 2 - 1)) (map (algebraMap ℤ ℝ) (X ^ 2 + 6 * X - 9 : ℤ[X])) = 0 := by
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X, Polynomial.map_ofNat, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

theorem natDegree_one : (X ^ 2 + 2 * X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!

theorem natDegree_three : (X ^ 2 + 6 * X - 9 : ℤ[X]).natDegree = 2 := by compute_degree!

/-- **`√2 − 1` or `3(√2 − 1)` (the digits of `√18 − 1`) has `11` in every window `[N, 4N + C)`.** -/
theorem sqrtTwo_pair_window : ∃ C : ℕ, ∀ N, ∃ i, N ≤ i ∧ i < 4 * N + C ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  have hirr : Irrational (Real.sqrt 2 - 1) := by simpa using irrational_sqrt_two.sub_intCast 1
  have hirr3 : Irrational (3 * (Real.sqrt 2 - 1)) := by
    simpa using hirr.natCast_mul (m := 3) (by norm_num)
  have z1 := zeroRunBound_of_root hirr (f := X ^ 2 + 2 * X - 1)
    (fun h => by have e := natDegree_one; rw [h] at e; simp at e) sqrtTwo_sub_one_root
  have z3 := zeroRunBound_of_root hirr3 (f := X ^ 2 + 6 * X - 9)
    (fun h => by have e := natDegree_three; rw [h] at e; simp at e) three_sqrtTwo_sub_three_root
  rw [natDegree_one] at z1
  rw [natDegree_three] at z3
  obtain ⟨B, hB, H⟩ := pair_window z1 z3
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (16 * B) (by norm_num : (1 : ℝ) < 2)
  refine ⟨C + 4, fun N => ?_⟩
  obtain ⟨i, hi1, hi2, hi3⟩ := H N (3 * N + C + 4) (by
    rw [show N + (3 * N + C + 4) = 2 * 2 * (N + 1) + C by ring, pow_add]
    have : (0 : ℝ) < 2 ^ (2 * 2 * (N + 1)) := by positivity
    nlinarith)
  exact ⟨i, hi1, by omega, hi3⟩

end NormalNumbers.SqrtTwoRoutes.PairWindow

/-! ## Ridout sharpening (literature result as a hypothesis) -/

namespace NormalNumbers.SqrtTwoRoutes.PairWindow

open NormalNumbers NormalNumbers.Adder MultiImageRigidity TriplePin RigidRatio Polynomial

/-- **Ridout (1957), dyadic case**, stated as a literature hypothesis: an irrational algebraic
number has no dyadic approximations of exponent `1 + ε`.  (p-adic Roth with denominators restricted
to powers of `2` and numerators unrestricted.) -/
def RidoutDyadic : Prop :=
  ∀ y : ℝ, IsAlgebraic ℚ y → Irrational y → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ (P : ℤ) (u : ℕ), c / (2 : ℝ) ^ ((1 + ε) * u) ≤ |y - P / 2 ^ u|

/-- Zero-run bound with a real exponent `κ`. -/
def ZeroRunExp (y : ℝ) (κ : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ u v : ℕ, u ≤ v → (∀ p, u ≤ p → p < v → dg y p = 0) →
    (2 : ℝ) ^ v < A * (2 : ℝ) ^ (κ * u)

theorem zeroRunExp_of_ridout (hR : RidoutDyadic) {y : ℝ} (halg : IsAlgebraic ℚ y)
    (hirr : Irrational y) {ε : ℝ} (hε : 0 < ε) : ZeroRunExp y (1 + ε) := by
  obtain ⟨c, hc, hR⟩ := hR y halg hirr ε hε
  refine ⟨1 / c, by positivity, fun u v huv hrun => ?_⟩
  obtain ⟨P, hP⟩ := LinkGaps.dyadic_approx_of_run (a := Int.fract y) (w := 0)
    (Int.fract_nonneg y) le_rfl huv (fun i hi1 hi2 => by
      have := hrun i hi1 hi2
      unfold dg at this
      rw [this]; simp [digitOf])
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have e : y - ((P + ⌊y⌋ * 2 ^ u : ℤ) : ℝ) / 2 ^ u = (Int.fract y - 0) - P / 2 ^ u := by
    rw [Int.fract]; push_cast; field_simp; ring
  have h1 := hR (P + ⌊y⌋ * 2 ^ u) u
  rw [e] at h1
  have hlt : c / (2 : ℝ) ^ ((1 + ε) * u) < 1 / 2 ^ v := lt_of_le_of_lt h1 hP
  have hE : (0 : ℝ) < (2 : ℝ) ^ ((1 + ε) * u) := by positivity
  have hv : (0 : ℝ) < 2 ^ v := by positivity
  rw [div_lt_div_iff₀ hE hv] at hlt
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hc]
  linarith

/-- **Pair window with a real exponent `κ ≥ 0`.** -/
theorem pair_window_exp {x κ : ℝ} (hκ : 0 ≤ κ) (hx : ZeroRunExp x κ)
    (h3 : ZeroRunExp (3 * x) κ) :
    ∃ B : ℝ, 0 < B ∧ ∀ N L : ℕ, B * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1)) ≤ (2 : ℝ) ^ (N + L) →
      ∃ i, N ≤ i ∧ i < N + L ∧ (OccursAt 2 x [1, 1] i ∨ OccursAt 2 (3 * x) [1, 1] i) := by
  obtain ⟨A1, hA1, H1⟩ := hx
  obtain ⟨A2, hA2, H2⟩ := h3
  refine ⟨A2 * (max A1 1) ^ κ, by positivity, fun N L hNL => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure x N L
    (fun i hi1 hi2 hh => (hno i hi1 hi2).1 ((occursAt_pair_iff x 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 hi2).2 ((occursAt_pair_iff (3 * x) 1 1 i).2 hh))
  have e1 : (2 : ℝ) ^ i₀ < A1 * (2 : ℝ) ^ (κ * ((N + 1 : ℕ) : ℝ)) := by
    have := H1 (N + 1) (max i₀ (N + 1)) (le_max_right _ _) (fun p hp1 hp2 =>
      hz p hp1 (by rcases le_total i₀ (N + 1) with h | h <;> simp_all; omega))
    calc (2 : ℝ) ^ i₀ ≤ 2 ^ (max i₀ (N + 1)) :=
          pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
      _ < _ := this
  have e2 : (2 : ℝ) ^ (N + L) < A2 * (2 : ℝ) ^ (κ * (i₀ : ℝ)) := H2 i₀ (N + L) hL hz3
  have hle : (2 : ℝ) ^ i₀ ≤ max A1 1 * (2 : ℝ) ^ (κ * ((N : ℝ) + 1)) := by
    have := e1.le.trans (by gcongr; exact le_max_left _ _ :
      A1 * (2 : ℝ) ^ (κ * ((N + 1 : ℕ) : ℝ)) ≤ max A1 1 * (2 : ℝ) ^ (κ * ((N + 1 : ℕ) : ℝ)))
    simpa using this
  have e1' : (2 : ℝ) ^ (κ * (i₀ : ℝ)) ≤ (max A1 1) ^ κ * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1)) := by
    calc (2 : ℝ) ^ (κ * (i₀ : ℝ)) = ((2 : ℝ) ^ i₀) ^ κ := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (max A1 1 * (2 : ℝ) ^ (κ * ((N : ℝ) + 1))) ^ κ :=
          Real.rpow_le_rpow (by positivity) hle hκ
      _ = (max A1 1) ^ κ * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num)]
          ring_nf
  have : (2 : ℝ) ^ (N + L) < A2 * (max A1 1) ^ κ * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1)) := by
    calc (2 : ℝ) ^ (N + L) < A2 * (2 : ℝ) ^ (κ * (i₀ : ℝ)) := e2
      _ ≤ A2 * ((max A1 1) ^ κ * (2 : ℝ) ^ (κ * κ * ((N : ℝ) + 1))) := by gcongr
      _ = _ := by ring
  linarith

/-- **Conditional on Ridout: `√2 − 1` or `3(√2 − 1)` has `11` in every window
`[N, (1 + ε) N + C)`.** -/
theorem sqrtTwo_pair_window_ridout (hR : RidoutDyadic) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ N : ℕ, ∃ i, N ≤ i ∧ (i : ℝ) < (1 + ε) * N + C ∧
      (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  have hirr : Irrational (Real.sqrt 2 - 1) := by simpa using irrational_sqrt_two.sub_intCast 1
  have hirr3 : Irrational (3 * (Real.sqrt 2 - 1)) := by
    simpa using hirr.natCast_mul (m := 3) (by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have halg : IsAlgebraic ℚ (Real.sqrt 2 - 1) := by
    refine ⟨Polynomial.X ^ 2 + 2 * Polynomial.X - 1, fun h => ?_, ?_⟩
    · have e : (Polynomial.X ^ 2 + 2 * Polynomial.X - 1 : ℚ[X]).natDegree = 2 := by
        compute_degree!
      rw [h] at e; simp at e
    · simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_one, map_ofNat]
      nlinarith
  have halg3 : IsAlgebraic ℚ (3 * (Real.sqrt 2 - 1)) := by
    refine ⟨Polynomial.X ^ 2 + 6 * Polynomial.X - 9, fun h => ?_, ?_⟩
    · have e : (Polynomial.X ^ 2 + 6 * Polynomial.X - 9 : ℚ[X]).natDegree = 2 := by
        compute_degree!
      rw [h] at e; simp at e
    · simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
      nlinarith
  set δ : ℝ := min ε 1 / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 3 := by rw [hδ]; have := min_le_right ε 1; linarith
  have hδε : 3 * δ ≤ ε := by rw [hδ]; have := min_le_left ε 1; linarith
  obtain ⟨B, hB, H⟩ := pair_window_exp (κ := 1 + δ) (by linarith)
    (zeroRunExp_of_ridout hR halg hirr hδ0) (zeroRunExp_of_ridout hR halg3 hirr3 hδ0)
  obtain ⟨C0, hC0⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨C0 + 3, fun N => ?_⟩
  obtain ⟨i, hi1, hi2, hi3⟩ := H N (⌈ε * N⌉₊ + C0 + 2) (by
    have hk : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
    have hk2 : (1 + δ) * (1 + δ) ≤ 2 := by nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hexp : (1 + δ) * (1 + δ) * ((N : ℝ) + 1) ≤ ((N + (⌈ε * N⌉₊ + C0 + 2) : ℕ) : ℝ) - C0 := by
      push_cast
      have := Nat.le_ceil (ε * N)
      nlinarith
    calc B * (2 : ℝ) ^ ((1 + δ) * (1 + δ) * ((N : ℝ) + 1))
        ≤ 2 ^ C0 * (2 : ℝ) ^ (((N + (⌈ε * N⌉₊ + C0 + 2) : ℕ) : ℝ) - C0) := by
          gcongr
          all_goals norm_num
      _ = (2 : ℝ) ^ (N + (⌈ε * N⌉₊ + C0 + 2)) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
          field_simp)
  refine ⟨i, hi1, ?_, hi3⟩
  have : (i : ℝ) < N + ⌈ε * N⌉₊ + C0 + 2 := by exact_mod_cast (by omega : i < N + ⌈ε * N⌉₊ + C0 + 2)
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ ε * N)
  push_cast
  nlinarith

end NormalNumbers.SqrtTwoRoutes.PairWindow
