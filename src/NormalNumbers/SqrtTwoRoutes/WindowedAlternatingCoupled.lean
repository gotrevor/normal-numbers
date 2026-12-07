/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WindowedBlockCoupled
import NormalNumbers.SqrtTwoRoutes.WindowedBlockReal3

/-!
# Coupling the two periodic pieces: the alternating window `[N, 3N + 99)`

Read `WindowedAlternating.lean`, `WindowedBlockReal3.lean` and `WindowedBlockCoupled.lean`.

`WindowedAlternating.lean` caps each periodic piece (period at most `4`) separately, using the
norm `22050 Q² - A²` of one dyadic approximation `A / Q` to `y = 105√2`, so the window for the
two alternating words `010`, `101` is `[N, 4N + 110)`.  Here, exactly as in
`WindowedBlockCoupled.lean`, the approximations `A / 2^a` and `B / 2^u` coming from the two
pieces are compared.  With `H = 2^(u - a)` and `G = 2^(u - b)`, the integer `j = B - H A`
satisfies `|j| < 210 G + 210`, and the norm `Δ = 22050 · 4^u - B²` satisfies
`Δ + j² = H · (H · (22050 · 4^a - A²) - 2 A j)`.  So either `H ∣ Δ + j² ≠ 0`, which bounds `H`
by `|Δ| + j²`, or `Δ = -j²`, in which case `(B - j)(B + j) = 11025 · 2^(2u + 1)` and
`signed_zero_bound_odd` gives `|B| ≤ 22051 |j|`.  Either way the second piece ends by
`3a + 3(u - b) + O(1)` instead of `4a + O(1)`.

Scope.  Proved, with `alternatingExtraction_sixteen` as the only finite-graph input:
* `periodicOn_approx_105_any`: every piece of period in `[1, 4]`, short ones included (via the
  floor), gives `|105x - A / 2^a| < 210 / 2^b`.
* `sqrtTwo_norm_facts_105`, `sqrtTwo_coupled_j_105`: the real estimates for `y = 105√2`
  (`|Δ| 2^t < 106680 · 4^s`, `Δ ≠ 0`, `|j| < 210 · 2^(u - b) + 210`).
* `sqrtTwo_alternating_end_bound`: for two periodic pieces `[a, b)`, `[u, v)` of `√2` with
  periods in `[1, 4]` and `a ≤ b ≤ u ≤ v` (no gap hypothesis), `v ≤ 3a + 3(u - b) + 50`.
* `sqrtTwo_covers_alternating_coupled(_unconditional)`: for every `N`, one of
  `√2, 3√2, 5√2, 7√2` contains both `010` and `101` at starting positions in `[N, 3N + 99)`.

Weight.  A coefficient improvement `4 → 3` (and `110 → 99` in the constant) in an unconditional
explicit window for the alternating three-bit words `{010, 101}` in one of `√2, 3√2, 5√2, 7√2`.
It uses only the integer norm of `105√2` at two coupled scales, the same mechanism as the 2-bit
`WindowedBlockCoupled.lean`.  Nothing here concerns single streams (one fixed multiplier for all
`N`) or any other words.
-/

namespace NormalNumbers.SqrtTwoRoutes.WindowedBlock

open NormalNumbers

/-! ## A uniform approximation for every period-`≤ 4` piece -/

/-- Every periodic piece of period in `[1, 4]`, short ones included, gives a dyadic
approximation to `105x` with error `< 210 / 2^b`: a short piece (`b < a + p ≤ a + 4`) uses the
floor. -/
theorem periodicOn_approx_105_any {x : ℝ} {p a b : ℕ} (hp₁ : 1 ≤ p) (hp₄ : p ≤ 4)
    (hp : PeriodicOn x p a b) : ∃ P : ℤ, |105 * x - P / 2 ^ a| < 210 / 2 ^ b := by
  by_cases hlen : a + p ≤ b
  · exact periodicOn_approx_105 hp₁ hp₄ hlen hp
  · refine ⟨⌊105 * x * 2 ^ a⌋, ?_⟩
    have hQ : (0:ℝ) < 2 ^ a := by positivity
    have hb : (2:ℝ) ^ b < 210 * 2 ^ a := by
      have : (2:ℝ) ^ b ≤ 2 ^ (a + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add] at this
      linarith
    have h1 := Int.floor_le (105 * x * 2 ^ a)
    have h2 := Int.lt_floor_add_one (105 * x * 2 ^ a)
    have e : 105 * x - (⌊105 * x * 2 ^ a⌋ : ℝ) / 2 ^ a =
        (105 * x * 2 ^ a - ⌊105 * x * 2 ^ a⌋) / 2 ^ a := by field_simp
    rw [e, abs_div, abs_of_pos hQ, abs_of_nonneg (by linarith),
      div_lt_div_iff₀ hQ (by positivity)]
    have hf : 105 * x * 2 ^ a - ⌊105 * x * 2 ^ a⌋ < 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hf (show (0:ℝ) < 2 ^ b by positivity)]

/-! ## The real estimates for `y = 105√2` -/

/-- One dyadic approximation `C / 2^s` to `105√2` with error `< 210 / 2^t`: its norm is nonzero
and `|22050 · 4^s - C²| · 2^t < 106680 · 4^s`. -/
theorem sqrtTwo_norm_facts_105 {C : ℤ} {s t : ℕ}
    (h : |105 * Real.sqrt 2 - C / 2 ^ s| < 210 / 2 ^ t) :
    |22050 * ((2:ℤ) ^ s) ^ 2 - C ^ 2| * 2 ^ t < 106680 * ((2:ℤ) ^ s) ^ 2 ∧
    22050 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 ≠ 0 := by
  set y : ℝ := 105 * Real.sqrt 2 with hydef
  have hy₂ : y ^ 2 = 22050 := by
    norm_num [y, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy149 : y < 149 := by nlinarith
  have hi : Irrational y := by
    simpa [y] using irrational_sqrt_two.natCast_mul (m := 105) (by norm_num)
  clear_value y
  set T : ℝ := (2:ℝ) ^ s with hTdef
  have hT0 : 0 < T := by positivity
  clear_value T
  set e := y - C / T with he
  have h' : |e| * 2 ^ t < 210 := (lt_div_iff₀ (by positivity)).mp h
  have ht1 : (1:ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hid₂ : ((22050 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 : ℤ) : ℝ) = (T * e) * (T * (2 * y - e)) := by
    push_cast
    rw [← hTdef, he]
    field_simp
    linear_combination (-(T ^ 2)) * hy₂
  refine ⟨?_, ?_⟩
  · have he210 : |e| < 210 := by nlinarith [abs_nonneg e]
    have hX : |2 * y - e| ≤ 508 := by
      have := abs_sub (2 * y) e
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * y)] at this
      linarith
    have h : |((22050 * ((2:ℤ) ^ s) ^ 2 - C ^ 2 : ℤ) : ℝ)| * 2 ^ t < 106680 * T ^ 2 := by
      rw [hid₂, abs_mul, abs_mul, abs_mul, abs_of_pos hT0]
      calc T * |e| * (T * |2 * y - e|) * 2 ^ t
          = (|e| * 2 ^ t) * (T ^ 2 * |2 * y - e|) := by ring
        _ ≤ (|e| * 2 ^ t) * (T ^ 2 * 508) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ < 210 * (T ^ 2 * 508) := mul_lt_mul_of_pos_right h' (by positivity)
        _ = 106680 * T ^ 2 := by ring
    rw [hTdef] at h
    exact_mod_cast h
  · intro hh
    have hhr : 22050 * T ^ 2 - (C:ℝ) ^ 2 = 0 := by rw [hTdef]; exact_mod_cast hh
    have hmul : (y * T - C) * (y * T + C) = 0 := by nlinarith
    have hne (D : ℤ) : y ≠ (D:ℝ) / T := by
      intro hD
      apply hi
      exact ⟨(D:ℚ) / (2 ^ s : ℚ), by rw [hD, hTdef]; push_cast; ring⟩
    rcases mul_eq_zero.mp hmul with h | h
    · exact hne C ((eq_div_iff hT0.ne').2 (by linarith))
    · exact hne (-C) ((eq_div_iff hT0.ne').2 (by push_cast; linarith))

/-- Two dyadic approximations to `105√2` at the scales `2^a` and `2^u` differ by a small integer
`j = B - 2^(u - a) A`: `|j| < 210 · 2^(u - b) + 210`. -/
theorem sqrtTwo_coupled_j_105 {A B : ℤ} {a b u v : ℕ} (hau : a ≤ u) (hbu : b ≤ u) (huv : u ≤ v)
    (hA : |105 * Real.sqrt 2 - A / 2 ^ a| < 210 / 2 ^ b)
    (hB : |105 * Real.sqrt 2 - B / 2 ^ u| < 210 / 2 ^ v) :
    |B - 2 ^ (u - a) * A| < 210 * 2 ^ (u - b) + 210 := by
  set y : ℝ := 105 * Real.sqrt 2
  clear_value y
  set T : ℝ := (2:ℝ) ^ u with hTdef
  have hT0 : 0 < T := by positivity
  have hub : T = 2 ^ (u - b) * 2 ^ b := by rw [hTdef, ← pow_add]; congr 1; omega
  have hua : T = 2 ^ (u - a) * 2 ^ a := by rw [hTdef, ← pow_add]; congr 1; omega
  have huv' : T ≤ 2 ^ v := by rw [hTdef]; exact pow_le_pow_right₀ (by norm_num) huv
  clear_value T
  set e₁ := y - A / 2 ^ a with he₁
  set e₂ := y - B / T with he₂
  have hA' : |e₁| * 2 ^ b < 210 := (lt_div_iff₀ (by positivity)).mp hA
  have hB' : |e₂| * 2 ^ v < 210 := (lt_div_iff₀ (by positivity)).mp hB
  have hTe₂ : |T * e₂| < 210 := by
    rw [abs_mul, abs_of_pos hT0]
    nlinarith [abs_nonneg e₂]
  have hTe₁ : |T * e₁| < 210 * 2 ^ (u - b) := by
    rw [abs_mul, abs_of_pos hT0, hub]
    have : (0:ℝ) < 2 ^ (u - b) := by positivity
    calc 2 ^ (u - b) * 2 ^ b * |e₁| = 2 ^ (u - b) * (|e₁| * 2 ^ b) := by ring
      _ < 2 ^ (u - b) * 210 := mul_lt_mul_of_pos_left hA' this
      _ = 210 * 2 ^ (u - b) := by ring
  have hid₁ : ((B - 2 ^ (u - a) * A : ℤ) : ℝ) = T * e₁ - T * e₂ := by
    push_cast
    rw [he₁, he₂]
    field_simp
    rw [hua]
    ring
  have h : |((B - 2 ^ (u - a) * A : ℤ) : ℝ)| < 210 * 2 ^ (u - b) + 210 := by
    rw [hid₁]
    calc |T * e₁ - T * e₂| ≤ |T * e₁| + |T * e₂| := abs_sub _ _
      _ < 210 * 2 ^ (u - b) + 210 := add_lt_add hTe₁ hTe₂
  have : ((|B - 2 ^ (u - a) * A| : ℤ) : ℝ) < ((210 * 2 ^ (u - b) + 210 : ℤ) : ℝ) := by
    push_cast at h ⊢; exact h
  exact_mod_cast this

/-! ## The integer core -/

/-- The case `c = 11025` of `signed_zero_bound_odd`, used for
`22050 · 4^u = 11025 · 2^(2u + 1)`. -/
theorem signed_zero_bound_11025 {B j : ℤ} {k : ℕ} (hj : j ≠ 0)
    (h : (B - j) * (B + j) = 11025 * 2 ^ k) : |B| ≤ 22051 * |j| := by
  have := signed_zero_bound_odd (c := 11025) (by decide) hj (by exact_mod_cast h)
  norm_num at this
  exact this

/-- The signed zero case `Δ = -j²` of the alternating coupled bound, over abstract integers
(`T = H Q = 2^u`, `S = 2^(v - u)`). -/
theorem alt_case_zero {B j G H Q S Δ : ℤ} (hG1 : 1 ≤ G) (hQ1 : 1 ≤ Q) (hH0 : 0 < H)
    (hS0 : 0 < S) (hBb : |B| ≤ 22051 * |j|) (hj' : |j| + 1 ≤ 420 * G)
    (hB2 : B ^ 2 = 22050 * (H * Q) ^ 2 + j ^ 2) (hΔS : |Δ| * S < 106680 * (H * Q))
    (hΔ1 : 1 ≤ |Δ|) : H * Q * S < 2 ^ 51 * G ^ 3 * Q ^ 3 := by
  have hHQ : 0 < H * Q := by positivity
  have hT148 : 148 * (H * Q) ≤ |B| := by
    by_contra hc
    rw [not_le] at hc
    have h6 := mul_self_lt_mul_self (abs_nonneg B) hc
    nlinarith only [h6, sq_abs B, hB2, sq_nonneg j, sq_nonneg (H * Q)]
  have hTG : H * Q < 65536 * G := by linarith only [hT148, hBb, hj', hG1]
  have hSlt : S < 106680 * (H * Q) := by
    have : S ≤ |Δ| * S := le_mul_of_one_le_left hS0.le hΔ1
    linarith only [this, hΔS]
  have hGQ : 1 ≤ G * Q ^ 3 := one_le_mul_of_one_le_of_one_le hG1 (one_le_pow₀ hQ1)
  calc H * Q * S < H * Q * (106680 * (H * Q)) := mul_lt_mul_of_pos_left hSlt hHQ
    _ = 106680 * ((H * Q) * (H * Q)) := by ring
    _ ≤ 106680 * ((65536 * G) * (65536 * G)) := by
      nlinarith only [mul_self_le_mul_self hHQ.le hTG.le]
    _ ≤ 2 ^ 51 * G ^ 3 * Q ^ 3 := by
      nlinarith only [mul_le_mul_of_nonneg_left hGQ (sq_nonneg G)]

/-- The case `Δ + j² ≠ 0` of the alternating coupled bound, over abstract integers:
`H ∣ Δ + j²` has been turned into `H ≤ |Δ| + j²`. -/
theorem alt_case_nonzero {G H Q S Δ j : ℤ} (hG1 : 1 ≤ G) (hQ1 : 1 ≤ Q) (hH0 : 0 < H)
    (hS0 : 0 < S) (hHlt : H < 106680 * G * Q) (hle : H ≤ |Δ| + j ^ 2) (hΔ1 : 1 ≤ |Δ|)
    (hj2 : 1 + j ^ 2 ≤ 176400 * G ^ 2) (hΔS : |Δ| * S < 106680 * (H * Q)) :
    H * Q * S < 2 ^ 51 * G ^ 3 * Q ^ 3 := by
  have hQ0 : 0 < Q := by linarith
  have hHΔ : H ≤ 176400 * G ^ 2 * |Δ| := by
    nlinarith only [hle, mul_nonneg (sub_nonneg.mpr hΔ1) (sq_nonneg j),
      mul_le_mul_of_nonneg_left hj2 (abs_nonneg Δ)]
  have hSlt : S < 176400 * 106680 * G ^ 2 * Q := by
    have h3 : H * S < H * (176400 * 106680 * G ^ 2 * Q) := by
      nlinarith only [mul_le_mul_of_nonneg_right hHΔ hS0.le,
        mul_lt_mul_of_pos_left hΔS (by positivity : (0:ℤ) < 176400 * G ^ 2)]
    exact lt_of_mul_lt_mul_left h3 hH0.le
  have hM : (0:ℤ) < G ^ 3 * Q ^ 3 := by positivity
  calc H * Q * S = H * (Q * S) := by ring
    _ < (106680 * G * Q) * (Q * (176400 * 106680 * G ^ 2 * Q)) :=
      mul_lt_mul'' hHlt (mul_lt_mul_of_pos_left hSlt hQ0) hH0.le (by positivity)
    _ = 106680 * 176400 * 106680 * (G ^ 3 * Q ^ 3) := by ring
    _ ≤ 2 ^ 51 * G ^ 3 * Q ^ 3 := by nlinarith only [hM]

/-- The coupled bound for `105√2` in integers, with the gap `G = 2^(u - b)` kept symbolic and
the first piece capped by its own norm. -/
theorem coupled_int_bound_105 {A B : ℤ} {a b u v : ℕ} (hab : a ≤ b) (hbu : b ≤ u)
    (huv : u ≤ v) (hj : |B - 2 ^ (u - a) * A| < 210 * 2 ^ (u - b) + 210)
    (hA : |22050 * ((2:ℤ) ^ a) ^ 2 - A ^ 2| * 2 ^ b < 106680 * ((2:ℤ) ^ a) ^ 2)
    (hA0 : 22050 * ((2:ℤ) ^ a) ^ 2 - A ^ 2 ≠ 0)
    (hΔ : |22050 * ((2:ℤ) ^ u) ^ 2 - B ^ 2| * 2 ^ v < 106680 * ((2:ℤ) ^ u) ^ 2)
    (hne : 22050 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 ≠ 0) :
    v ≤ 3 * a + 3 * (u - b) + 50 := by
  have two : (1:ℤ) < 2 := by norm_num
  have hgoal : (2:ℤ) ^ (51 + 3 * (u - b) + 3 * a) =
      2 ^ 51 * ((2:ℤ) ^ (u - b)) ^ 3 * ((2:ℤ) ^ a) ^ 3 := by
    rw [pow_add, pow_add, pow_mul', pow_mul']
  suffices h : (2:ℤ) ^ v < 2 ^ (51 + 3 * (u - b) + 3 * a) by
    have := (pow_lt_pow_iff_right₀ two).mp h
    omega
  rw [hgoal]
  have hHGR : (2:ℤ) ^ (u - a) = 2 ^ (u - b) * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
  have hT : (2:ℤ) ^ u = 2 ^ (u - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hb : (2:ℤ) ^ b = 2 ^ (b - a) * 2 ^ a := by rw [← pow_add]; congr 1; omega
  have hv : (2:ℤ) ^ v = 2 ^ u * 2 ^ (v - u) := by rw [← pow_add]; congr 1; omega
  set G : ℤ := 2 ^ (u - b) with hG
  set R : ℤ := 2 ^ (b - a) with hR
  set S : ℤ := 2 ^ (v - u) with hS
  set H : ℤ := 2 ^ (u - a) with hH
  set Q : ℤ := 2 ^ a with hQ
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hG0 : 0 < G := by positivity
  have hQ0 : 0 < Q := by positivity
  have hS0 : 0 < S := by positivity
  have hH0 : 0 < H := by positivity
  -- the first piece: `R < 106680 Q`, so `H < 106680 G Q`
  have hRQ : R < 106680 * Q := by
    rw [hb] at hA
    have h3 : R * Q ≤ |22050 * Q ^ 2 - A ^ 2| * (R * Q) :=
      le_mul_of_one_le_left (by positivity) (Int.one_le_abs hA0)
    have h4 : R * Q < (106680 * Q) * Q := by linarith only [h3, hA]
    exact lt_of_mul_lt_mul_right h4 hQ0.le
  have hHlt : H < 106680 * G * Q := by
    rw [hHGR]
    linarith only [mul_lt_mul_of_pos_left hRQ hG0]
  set j := B - H * A with hjdef
  set Δ := 22050 * ((2:ℤ) ^ u) ^ 2 - B ^ 2 with hΔdef
  have hid : Δ + j ^ 2 = H * (H * (22050 * Q ^ 2 - A ^ 2) - 2 * A * j) := by
    rw [hΔdef, hjdef, hT]; ring
  -- the second scale: `|Δ| S < 106680 H Q`
  have hΔS : |Δ| * S < 106680 * (H * Q) := by
    rw [hv, hT] at hΔ
    have h3 : (H * Q) * (|Δ| * S) < (H * Q) * (106680 * (H * Q)) := by linarith only [hΔ]
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hΔ1 : 1 ≤ |Δ| := Int.one_le_abs hne
  have hj' : |j| + 1 ≤ 420 * G := by
    have := Int.add_one_le_of_lt hj
    linarith only [this, hG1]
  have hj2 : 1 + j ^ 2 ≤ 176400 * G ^ 2 := by
    have h5 := mul_self_le_mul_self (by positivity) hj'
    nlinarith only [h5, abs_nonneg j, sq_abs j]
  rw [hv, hT]
  by_cases hz : Δ + j ^ 2 = 0
  · have hj0 : j ≠ 0 := by
      intro h0; apply hne; rw [h0] at hz; simpa using hz
    have hfac : (B - j) * (B + j) = 11025 * 2 ^ (2 * u + 1) := by
      rw [show (2:ℤ) ^ (2 * u + 1) = 2 * ((2:ℤ) ^ u) ^ 2 by rw [pow_succ, pow_mul']; ring]
      linear_combination (-1 : ℤ) * hz + (-1 : ℤ) * hΔdef
    have hB2 : B ^ 2 = 22050 * (H * Q) ^ 2 + j ^ 2 := by
      rw [← hT]; linear_combination (-1 : ℤ) * hz + (-1 : ℤ) * hΔdef
    exact alt_case_zero hG1 hQ1 hH0 hS0 (signed_zero_bound_11025 hj0 hfac) hj' hB2 hΔS hΔ1
  · have hdvd : H ∣ Δ + j ^ 2 := ⟨_, hid⟩
    have hle : H ≤ |Δ| + j ^ 2 := by
      have h1 := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr hdvd)
      have h2 := abs_add_le Δ (j ^ 2)
      rw [abs_of_nonneg (sq_nonneg j)] at h2
      linarith only [h1, h2]
    exact alt_case_nonzero hG1 hQ1 hH0 hS0 hHlt hle hΔ1 hj2 hΔS

/-! ## The coupled end bound and the window `[N, 3N + 99)` -/

/-- **The coupled end bound for period-`≤ 4` pieces.**  Two periodic pieces `[a, b)`, `[u, v)`
of `√2` with periods in `[1, 4]` and `a ≤ b ≤ u ≤ v` (no gap hypothesis, short pieces allowed):
`v ≤ 3a + 3(u - b) + 50`. -/
theorem sqrtTwo_alternating_end_bound {a b u v p q : ℕ} (hab : a ≤ b) (hbu : b ≤ u)
    (huv : u ≤ v) (hp₁ : 1 ≤ p) (hp₄ : p ≤ 4) (hq₁ : 1 ≤ q) (hq₄ : q ≤ 4)
    (h₁ : PeriodicOn (Real.sqrt 2) p a b) (h₂ : PeriodicOn (Real.sqrt 2) q u v) :
    v ≤ 3 * a + 3 * (u - b) + 50 := by
  obtain ⟨A, hA⟩ := periodicOn_approx_105_any hp₁ hp₄ h₁
  obtain ⟨B, hB⟩ := periodicOn_approx_105_any hq₁ hq₄ h₂
  obtain ⟨hΔA, hneA⟩ := sqrtTwo_norm_facts_105 (s := a) (t := b) hA
  obtain ⟨hΔ, hne⟩ := sqrtTwo_norm_facts_105 (s := u) (t := v) hB
  exact coupled_int_bound_105 hab hbu huv (sqrtTwo_coupled_j_105 (by omega) hbu huv hA hB)
    hΔA hneA hΔ hne

/-- For every `N`, one of `√2, 3√2, 5√2, 7√2` contains both `010` and `101` at starting
positions in `[N, 3N + 99)`, given the finite-graph extraction with uncovered length `16`. -/
theorem sqrtTwo_covers_alternating_coupled (H : AlternatingExtraction 16) (N : ℕ) :
    CoversAlternatingThree (Real.sqrt 2) N (2 * N + 99) := by
  by_contra hbad
  obtain ⟨a, b, u, v, p, q, ha, hab, hbu, huv, hend, hlen, hp, hp', hq, hq', h₁, h₂⟩ :=
    H _ N (2 * N + 99) hbad
  have := sqrtTwo_alternating_end_bound hab hbu huv hp hp' hq hq' h₁ h₂
  omega

/-- **Unconditional, explicit, coupled.**  For every `N`, one of `√2, 3√2, 5√2, 7√2` contains
both `010` and `101` at starting positions in `[N, 3N + 99)`. -/
theorem sqrtTwo_covers_alternating_coupled_unconditional (N : ℕ) :
    CoversAlternatingThree (Real.sqrt 2) N (2 * N + 99) :=
  sqrtTwo_covers_alternating_coupled alternatingExtraction_sixteen N

end NormalNumbers.SqrtTwoRoutes.WindowedBlock
