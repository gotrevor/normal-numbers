/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindowNorm
import NormalNumbers.SqrtTwoRoutes.PairPadeNorm
import NormalNumbers.SqrtTwoRoutes.PairPadeCombined
import NormalNumbers.SqrtTwoRoutes.PairPadeEleven

/-!
# The `16N/7` pair window

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

`PairWindowNorm.endgame_seven` turns the two zero runs into the integer data of
`PairPadeNorm`: `Q = 2^u`, `H = 2^a`, `A`, `j ∈ {0, 1, 2}`, `K = 9H(2Q² − A²) − 6Aj ≥ 1` and
`K · 2^v < 45 Q² H`.  This file repeats that reduction and calls the Padé end scale
(`PairPadeNorm.end_scale_sixteen`, `V^7 < 2^399 Q^16`) instead of the third congruence.

Weight: a strictly tighter unconditional disjunction, `7N/3 → 16N/7`.  It is still a statement
about `√2 − 1` *or* `3(√2 − 1)`; it does not isolate `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairPadeWindow

open NormalNumbers MultiImageRigidity TriplePin RigidRatio PairWindow TwoFrequency PairWindowNorm

/-- **The reduction of `endgame_seven`** to the integer data of `PairPadeNorm`. -/
theorem endgame_reduce (S : ℝ) (m u a : ℕ) (A B : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hα0 : 0 < (((2:ℤ)^u : ℤ) : ℝ) * S - A) (hα1 : ((((2:ℤ)^u : ℤ) : ℝ) * S - A) * ((2:ℤ)^a : ℤ) < 1)
    (hβ0 : 0 < 3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B)
    (hβP : (3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B) * (2 : ℝ) ^ m < 1) :
    ∃ j K : ℤ, a ≤ u + 1 ∧ 0 ≤ j ∧ j ≤ 2 ∧ 1 ≤ 2*((2:ℤ)^u)^2 - A^2 ∧
      K = 9*(2:ℤ)^a*(2*((2:ℤ)^u)^2 - A^2) - 6*A*j ∧ 1 ≤ K ∧
      (2:ℤ)^u * 2^a ≤ (2 : ℤ) ^ m * 2^u * 2^a ∧
      K * ((2 : ℤ) ^ m * 2^u * 2^a) < 45 * ((2:ℤ)^u)^2 * 2^a := by
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = 2^u := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ℤ, H = 2^a := ⟨_, rfl⟩
  rw [← hQd] at hα0 hα1 hβ0 hβP
  rw [← hHd] at hα1 hβ0 hβP
  have hQ : 0 < Q := by rw [hQd]; positivity
  have hH : 0 < H := by rw [hHd]; positivity
  set P : ℝ := (2 : ℝ) ^ m with hPdef
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have har : (0 : ℝ) ≤ A := by exact_mod_cast ha0
  have hbr : (0 : ℝ) ≤ B := by exact_mod_cast hb0
  have hP0 : (0 : ℝ) < P := by linarith
  have haS : (A : ℝ) < Q * S := by linarith
  have hbS : (B : ℝ) < 3 * Q * H * S := by linarith
  -- first norm
  set n1 : ℤ := 2 * Q ^ 2 - A ^ 2 with hn1
  have hn1r : (n1 : ℝ) = ((Q : ℝ) * S - A) * (Q * S + A) := by rw [hn1]; push_cast; nlinarith
  have hn1p : 1 ≤ n1 := by
    have : (0 : ℝ) < n1 := by rw [hn1r]; positivity
    exact_mod_cast this
  have hsum1 : (Q : ℝ) * S + A < 3 * Q := by nlinarith
  have hHn1 : (H : ℝ) * n1 < 3 * Q := by
    rw [hn1r]
    calc (H : ℝ) * (((Q : ℝ) * S - A) * (Q * S + A)) = (((Q : ℝ) * S - A) * H) * (Q * S + A) := by ring
      _ < 1 * (3 * Q) := mul_lt_mul' hα1.le hsum1 (by positivity) (by norm_num)
      _ = 3 * Q := by ring
  have hH3 : (H : ℝ) < 3 * Q := by
    have : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1p
    nlinarith
  have hau : a ≤ u + 1 := by
    by_contra hc
    have h4 : (2 : ℤ) ^ (u + 2) ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4r : (2 : ℝ) ^ (u + 2) ≤ H := by rw [hHd]; exact_mod_cast h4
    rw [pow_add] at h4r
    have : (Q : ℝ) = 2 ^ u := by rw [hQd]; push_cast; rfl
    rw [this] at hH3
    have : (0 : ℝ) < 2 ^ u := by positivity
    linarith
  -- second norm and j
  set Δ : ℤ := 18 * (Q * H) ^ 2 - B ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * (Q : ℝ) * H * S - B) * (3 * Q * H * S + B) := by
    rw [hΔ]; push_cast; nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have hsum2 : 3 * (Q : ℝ) * H * S + B < 9 * Q * H := by nlinarith
  have hΔP : (Δ : ℝ) * P < 9 * Q * H := by
    rw [hΔr]
    calc (3 * (Q : ℝ) * H * S - B) * (3 * Q * H * S + B) * P
        = ((3 * (Q : ℝ) * H * S - B) * P) * (3 * Q * H * S + B) := by ring
      _ < 1 * (9 * Q * H) := mul_lt_mul' hβP.le hsum2 (by positivity) (by norm_num)
      _ = 9 * Q * H := by ring
  set j : ℤ := B - 3 * H * A with hj
  have hjr : (j : ℝ) = 3 * H * ((Q : ℝ) * S - A) - (3 * Q * H * S - B) := by rw [hj]; push_cast; ring
  have hβ1 : 3 * (Q : ℝ) * H * S - B < 1 := by nlinarith
  have hHα1 : (H : ℝ) * ((Q : ℝ) * S - A) < 1 := by linarith [mul_comm ((Q : ℝ) * S - A) (H : ℝ)]
  have hHα0 : 0 < (H : ℝ) * ((Q : ℝ) * S - A) := mul_pos hHr hα0
  have hj0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by rw [hjr]; nlinarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have hj2 : j ≤ 2 := by
    have : (j : ℝ) < 3 := by rw [hjr]; nlinarith
    have : j < (3 : ℤ) := by exact_mod_cast this
    omega
  set K : ℤ := 9 * H * n1 - 6 * A * j with hK
  have hHK : Δ + j ^ 2 = H * K := norm_K Δ B A j H Q n1 (by rw [hj]; ring) hΔ hn1
  have hK1 : 1 ≤ K := by
    have : 0 < H * K := by rw [← hHK]; nlinarith [sq_nonneg j]
    exact pos_of_mul_pos_right this hH.le
  have hjj : j ^ 2 ≤ 4 := by
    have := Int.mul_le_mul hj2 hj2 hj0 (by norm_num); rw [sq]; linarith
  have hHK5 : H * K ≤ 5 * Δ := by rw [← hHK]; linarith
  have hHK5r : (H : ℝ) * K ≤ 5 * Δ := by exact_mod_cast hHK5
  have hKV : K * ((2 : ℤ) ^ m * Q * H) < 45 * Q ^ 2 * H := by
    have hKP : (K : ℝ) * P < 45 * Q := by
      have a1 : (H : ℝ) * K * P ≤ 5 * ((Δ : ℝ) * P) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hHK5r hP0.le
      have : (H : ℝ) * (K * P) < H * (45 * Q) := by
        calc (H : ℝ) * (K * P) = H * K * P := by ring
          _ ≤ 5 * ((Δ : ℝ) * P) := a1
          _ < 5 * (9 * Q * H) := by linarith
          _ = H * (45 * Q) := by ring
      exact lt_of_mul_lt_mul_left this hHr.le
    have : (K : ℝ) * (P * Q * H) < 45 * Q ^ 2 * H := by
      have hQH : (0 : ℝ) < Q * H := by positivity
      calc (K : ℝ) * (P * Q * H) = (K * P) * (Q * H) := by ring
        _ < (45 * Q) * (Q * H) := mul_lt_mul_of_pos_right hKP hQH
        _ = 45 * Q ^ 2 * H := by ring
    rw [hPdef] at this
    exact_mod_cast this
  have hVge : Q * H ≤ (2 : ℤ) ^ m * Q * H := by
    have : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith [mul_pos hQ hH]
  rw [hQd, hHd] at hKV hVge
  exact ⟨j, K, hau, hj0, hj2, by rw [← hQd]; exact hn1p, by rw [hK, hn1, hQd, hHd], hK1, hVge, hKV⟩

/-- **Padé endgame** (`16N/7`): `endgame_reduce`, then `end_scale_sixteen`. -/
theorem endgame_sixteen (S : ℝ) (m u a : ℕ) (A B : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hα0 : 0 < (((2:ℤ)^u : ℤ) : ℝ) * S - A) (hα1 : ((((2:ℤ)^u : ℤ) : ℝ) * S - A) * ((2:ℤ)^a : ℤ) < 1)
    (hβ0 : 0 < 3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B)
    (hβP : (3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B) * (2 : ℝ) ^ m < 1) :
    ((2 : ℤ) ^ m * 2^u * 2^a) ^ 7 < 2 ^ 399 * ((2:ℤ)^u) ^ 16 := by
  obtain ⟨j, K, hau, hj0, hj2, hD, hK, hK1, hVge, hKV⟩ :=
    endgame_reduce S m u a A B hS2 hS0 ha0 hb0 hα0 hα1 hβ0 hβP
  exact PairPadeNorm.end_scale_sixteen u a A j K _ hau ha0 hj0 hj2 hD hK hK1 hVge hKV

/-- **Combined-form endgame** (`25N/11`): `endgame_reduce`, then `end_scale_twentyfive`. -/
theorem endgame_twentyfive (S : ℝ) (m u a : ℕ) (A B : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hα0 : 0 < (((2:ℤ)^u : ℤ) : ℝ) * S - A) (hα1 : ((((2:ℤ)^u : ℤ) : ℝ) * S - A) * ((2:ℤ)^a : ℤ) < 1)
    (hβ0 : 0 < 3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B)
    (hβP : (3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B) * (2 : ℝ) ^ m < 1) :
    ((2 : ℤ) ^ m * 2^u * 2^a) ^ 11 < 2 ^ 1312 * ((2:ℤ)^u) ^ 25 := by
  obtain ⟨j, K, hau, hj0, hj2, hD, hK, hK1, hVge, hKV⟩ :=
    endgame_reduce S m u a A B hS2 hS0 ha0 hb0 hα0 hα1 hβ0 hβP
  exact PairPadeCombined.end_scale_twentyfive u a A j K _ hau ha0 hj0 hj2 hD hK hK1 hVge hKV

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (16N + 421)/7)`**: the Padé
orders `[2/1]`, `[3/1]`, `[4/0]` of `√(1 − x)` at `x = HK/j²` (`PairPadeNorm`). -/
theorem sqrtTwo_pair_window_sixteen_sevenths (N : ℕ) : ∃ i, N ≤ i ∧ i < (16 * N + 421) / 7 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (16 * N + 421) / 7 := ⟨_, rfl⟩
  have h2v : 16 * N + 415 ≤ 7 * v := by omega
  by_contra hno
  push Not at hno
  rw [← hv] at hno
  set S := Real.sqrt 2 with hS
  have hS2 : S * S = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 < S := by positivity
  have hS15 : S < 3 / 2 := by nlinarith
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure (S - 1) N (v - N)
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).1 ((occursAt_pair_iff _ 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).2 ((occursAt_pair_iff _ 1 1 i).2 hh))
  -- the second zero run: `0 < β = 3·2^i₀·S − b` and `β · 2^(v − i₀) < 1`
  have r2 := zero_run_orb (3 * (S - 1)) i₀ (N + (v - N)) hL hz3
  have hβ0 := orb_pos 3 i₀ (by norm_num)
  have e3 := orb_sqrt 3 i₀
  push_cast at hβ0 e3
  rw [e3] at r2 hβ0
  set b := ⌊3 * (2 : ℝ) ^ i₀ * S⌋ with hb
  set t : ℝ := 2 ^ i₀ with ht
  have hbS : (b : ℝ) ≤ 3 * t * S := Int.floor_le _
  set Δ : ℤ := 18 * (2 ^ i₀) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * t * S - b) * (3 * t * S + b) := by
    rw [hΔ]; push_cast; rw [ht]; nlinarith
  have hb0 : (0 : ℝ) ≤ b := by
    have : (0 : ℤ) ≤ b := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast this
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have ht0 : 0 < t := by positivity
  have hpow : (2 : ℝ) ^ (N + (v - N) - i₀) * t = 2 ^ v := by
    rw [ht, ← pow_add]; congr 1; omega
  -- `Δ · 2^(v − i₀) < 9t`
  have hΔbound : (Δ : ℝ) * 2 ^ (N + (v - N) - i₀) < 9 * t := by
    rw [hΔr]
    have hp : (0 : ℝ) < 2 ^ (N + (v - N) - i₀) := by positivity
    have : 3 * t * S + b < 9 * t := by nlinarith
    nlinarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · -- `i₀ = N`: the second run alone
    have hi' : i₀ = N := by omega
    have : (2 : ℝ) ^ (N + (v - N) - i₀) < 9 * t := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith [show (0 : ℝ) < 2 ^ (N + (v - N) - i₀) by positivity]
    rw [hi', show N + (v - N) - N = (v - 2 * N) + N by omega, pow_add, ht, hi'] at this
    have : (2 : ℝ) ^ (v - 2 * N) < 9 := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have : (2 : ℝ) ^ 4 ≤ 2 ^ (v - 2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  · -- the first zero run: `0 < α = 2^u S − a`, `α · 2^(i₀ − u) < 1`
    set u := N + 1 with hu
    have r1 := zero_run_orb (S - 1) u i₀ hi (fun p hp1 hp2 => hz p hp1 hp2)
    have hα0 := orb_pos 1 u (by norm_num)
    have e1 := orb_sqrt 1 u
    push_cast at hα0 e1
    simp only [one_mul] at hα0 e1 r1
    rw [e1] at r1 hα0
    set a := ⌊(2 : ℝ) ^ u * S⌋ with ha
    set q : ℝ := 2 ^ u with hq
    set H : ℕ := 2 ^ (i₀ - u) with hH
    have hHr : ((H : ℕ) : ℝ) = 2 ^ (i₀ - u) := by rw [hH]; push_cast; rfl
    have htqH : t = q * H := by rw [ht, hq, hHr, ← pow_add]; congr 1; omega
    have haS : (a : ℝ) ≤ q * S := Int.floor_le _
    have ha0 : (0 : ℝ) ≤ a := by
      have : (0 : ℤ) ≤ a := Int.floor_nonneg.mpr (by positivity)
      exact_mod_cast this
    have hq0 : 0 < q := by positivity
    have hH0 : (0 : ℝ) < H := by rw [hHr]; positivity
    -- hand the scales to the endgame
    rw [← hS] at r1 r2 hβ0 hα0
    have hTe : (3 : ℝ) * 2 ^ u * 2 ^ (i₀ - u) * S = 3 * t * S := by
      rw [ht, mul_assoc (3 : ℝ), ← pow_add, show u + (i₀ - u) = i₀ by omega]
    have hEnd := endgame_sixteen S (N + (v - N) - i₀) u (i₀ - u) a b hS2 hS0
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul, ← pow_mul,
      ← pow_add] at hEnd
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    omega


/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (25N + 1347)/11)`**: the three
Padé forms plus the combined form `z^6 − 2(3456 j³ T³ w)²` (`PairPadeCombined`). -/
theorem sqrtTwo_pair_window_twentyfive_elevenths (N : ℕ) : ∃ i, N ≤ i ∧ i < (25 * N + 1347) / 11 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (25 * N + 1347) / 11 := ⟨_, rfl⟩
  have h2v : 25 * N + 1337 ≤ 11 * v := by omega
  by_contra hno
  push Not at hno
  rw [← hv] at hno
  set S := Real.sqrt 2 with hS
  have hS2 : S * S = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 < S := by positivity
  have hS15 : S < 3 / 2 := by nlinarith
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure (S - 1) N (v - N)
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).1 ((occursAt_pair_iff _ 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).2 ((occursAt_pair_iff _ 1 1 i).2 hh))
  -- the second zero run: `0 < β = 3·2^i₀·S − b` and `β · 2^(v − i₀) < 1`
  have r2 := zero_run_orb (3 * (S - 1)) i₀ (N + (v - N)) hL hz3
  have hβ0 := orb_pos 3 i₀ (by norm_num)
  have e3 := orb_sqrt 3 i₀
  push_cast at hβ0 e3
  rw [e3] at r2 hβ0
  set b := ⌊3 * (2 : ℝ) ^ i₀ * S⌋ with hb
  set t : ℝ := 2 ^ i₀ with ht
  have hbS : (b : ℝ) ≤ 3 * t * S := Int.floor_le _
  set Δ : ℤ := 18 * (2 ^ i₀) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * t * S - b) * (3 * t * S + b) := by
    rw [hΔ]; push_cast; rw [ht]; nlinarith
  have hb0 : (0 : ℝ) ≤ b := by
    have : (0 : ℤ) ≤ b := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast this
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have ht0 : 0 < t := by positivity
  have hpow : (2 : ℝ) ^ (N + (v - N) - i₀) * t = 2 ^ v := by
    rw [ht, ← pow_add]; congr 1; omega
  -- `Δ · 2^(v − i₀) < 9t`
  have hΔbound : (Δ : ℝ) * 2 ^ (N + (v - N) - i₀) < 9 * t := by
    rw [hΔr]
    have hp : (0 : ℝ) < 2 ^ (N + (v - N) - i₀) := by positivity
    have : 3 * t * S + b < 9 * t := by nlinarith
    nlinarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · -- `i₀ = N`: the second run alone
    have hi' : i₀ = N := by omega
    have : (2 : ℝ) ^ (N + (v - N) - i₀) < 9 * t := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith [show (0 : ℝ) < 2 ^ (N + (v - N) - i₀) by positivity]
    rw [hi', show N + (v - N) - N = (v - 2 * N) + N by omega, pow_add, ht, hi'] at this
    have : (2 : ℝ) ^ (v - 2 * N) < 9 := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have : (2 : ℝ) ^ 4 ≤ 2 ^ (v - 2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  · -- the first zero run: `0 < α = 2^u S − a`, `α · 2^(i₀ − u) < 1`
    set u := N + 1 with hu
    have r1 := zero_run_orb (S - 1) u i₀ hi (fun p hp1 hp2 => hz p hp1 hp2)
    have hα0 := orb_pos 1 u (by norm_num)
    have e1 := orb_sqrt 1 u
    push_cast at hα0 e1
    simp only [one_mul] at hα0 e1 r1
    rw [e1] at r1 hα0
    set a := ⌊(2 : ℝ) ^ u * S⌋ with ha
    set q : ℝ := 2 ^ u with hq
    set H : ℕ := 2 ^ (i₀ - u) with hH
    have hHr : ((H : ℕ) : ℝ) = 2 ^ (i₀ - u) := by rw [hH]; push_cast; rfl
    have htqH : t = q * H := by rw [ht, hq, hHr, ← pow_add]; congr 1; omega
    have haS : (a : ℝ) ≤ q * S := Int.floor_le _
    have ha0 : (0 : ℝ) ≤ a := by
      have : (0 : ℤ) ≤ a := Int.floor_nonneg.mpr (by positivity)
      exact_mod_cast this
    have hq0 : 0 < q := by positivity
    have hH0 : (0 : ℝ) < H := by rw [hHr]; positivity
    -- hand the scales to the endgame
    rw [← hS] at r1 r2 hβ0 hα0
    have hTe : (3 : ℝ) * 2 ^ u * 2 ^ (i₀ - u) * S = 3 * t * S := by
      rw [ht, mul_assoc (3 : ℝ), ← pow_add, show u + (i₀ - u) = i₀ by omega]
    have hEnd := endgame_twentyfive S (N + (v - N) - i₀) u (i₀ - u) a b hS2 hS0
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul, ← pow_mul,
      ← pow_add] at hEnd
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    omega


/-- **Six-form endgame** (`11N/5`): `endgame_reduce`, then `end_scale_eleven`. -/
theorem endgame_eleven (S : ℝ) (m u a : ℕ) (A B : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hα0 : 0 < (((2:ℤ)^u : ℤ) : ℝ) * S - A) (hα1 : ((((2:ℤ)^u : ℤ) : ℝ) * S - A) * ((2:ℤ)^a : ℤ) < 1)
    (hβ0 : 0 < 3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B)
    (hβP : (3 * (((2:ℤ)^u : ℤ) : ℝ) * ((2:ℤ)^a : ℤ) * S - B) * (2 : ℝ) ^ m < 1) :
    ((2 : ℤ) ^ m * 2^u * 2^a) ^ 5 < 2 ^ 606 * ((2:ℤ)^u) ^ 11 := by
  obtain ⟨j, K, hau, hj0, hj2, hD, hK, hK1, hVge, hKV⟩ :=
    endgame_reduce S m u a A B hS2 hS0 ha0 hb0 hα0 hα1 hβ0 hβP
  exact PairPadeEleven.end_scale_eleven u a A j K _ hau ha0 hj0 hj2 hD hK hK1 hVge hKV

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (11N + 621)/5)`**: the Padé orders
`[5/2]`, `[4/2]`, `[3/1]`, `[2/1]` plus the two bivariate forms (`PairPadeEleven`). -/
theorem sqrtTwo_pair_window_eleven_fifths (N : ℕ) : ∃ i, N ≤ i ∧ i < (11 * N + 621) / 5 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (11 * N + 621) / 5 := ⟨_, rfl⟩
  have h2v : 11 * N + 617 ≤ 5 * v := by omega
  by_contra hno
  push Not at hno
  rw [← hv] at hno
  set S := Real.sqrt 2 with hS
  have hS2 : S * S = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 < S := by positivity
  have hS15 : S < 3 / 2 := by nlinarith
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure (S - 1) N (v - N)
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).1 ((occursAt_pair_iff _ 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).2 ((occursAt_pair_iff _ 1 1 i).2 hh))
  -- the second zero run: `0 < β = 3·2^i₀·S − b` and `β · 2^(v − i₀) < 1`
  have r2 := zero_run_orb (3 * (S - 1)) i₀ (N + (v - N)) hL hz3
  have hβ0 := orb_pos 3 i₀ (by norm_num)
  have e3 := orb_sqrt 3 i₀
  push_cast at hβ0 e3
  rw [e3] at r2 hβ0
  set b := ⌊3 * (2 : ℝ) ^ i₀ * S⌋ with hb
  set t : ℝ := 2 ^ i₀ with ht
  have hbS : (b : ℝ) ≤ 3 * t * S := Int.floor_le _
  set Δ : ℤ := 18 * (2 ^ i₀) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * t * S - b) * (3 * t * S + b) := by
    rw [hΔ]; push_cast; rw [ht]; nlinarith
  have hb0 : (0 : ℝ) ≤ b := by
    have : (0 : ℤ) ≤ b := Int.floor_nonneg.mpr (by positivity)
    exact_mod_cast this
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have ht0 : 0 < t := by positivity
  have hpow : (2 : ℝ) ^ (N + (v - N) - i₀) * t = 2 ^ v := by
    rw [ht, ← pow_add]; congr 1; omega
  -- `Δ · 2^(v − i₀) < 9t`
  have hΔbound : (Δ : ℝ) * 2 ^ (N + (v - N) - i₀) < 9 * t := by
    rw [hΔr]
    have hp : (0 : ℝ) < 2 ^ (N + (v - N) - i₀) := by positivity
    have : 3 * t * S + b < 9 * t := by nlinarith
    nlinarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · -- `i₀ = N`: the second run alone
    have hi' : i₀ = N := by omega
    have : (2 : ℝ) ^ (N + (v - N) - i₀) < 9 * t := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith [show (0 : ℝ) < 2 ^ (N + (v - N) - i₀) by positivity]
    rw [hi', show N + (v - N) - N = (v - 2 * N) + N by omega, pow_add, ht, hi'] at this
    have : (2 : ℝ) ^ (v - 2 * N) < 9 := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have : (2 : ℝ) ^ 4 ≤ 2 ^ (v - 2 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at *; linarith
  · -- the first zero run: `0 < α = 2^u S − a`, `α · 2^(i₀ − u) < 1`
    set u := N + 1 with hu
    have r1 := zero_run_orb (S - 1) u i₀ hi (fun p hp1 hp2 => hz p hp1 hp2)
    have hα0 := orb_pos 1 u (by norm_num)
    have e1 := orb_sqrt 1 u
    push_cast at hα0 e1
    simp only [one_mul] at hα0 e1 r1
    rw [e1] at r1 hα0
    set a := ⌊(2 : ℝ) ^ u * S⌋ with ha
    set q : ℝ := 2 ^ u with hq
    set H : ℕ := 2 ^ (i₀ - u) with hH
    have hHr : ((H : ℕ) : ℝ) = 2 ^ (i₀ - u) := by rw [hH]; push_cast; rfl
    have htqH : t = q * H := by rw [ht, hq, hHr, ← pow_add]; congr 1; omega
    have haS : (a : ℝ) ≤ q * S := Int.floor_le _
    have ha0 : (0 : ℝ) ≤ a := by
      have : (0 : ℤ) ≤ a := Int.floor_nonneg.mpr (by positivity)
      exact_mod_cast this
    have hq0 : 0 < q := by positivity
    have hH0 : (0 : ℝ) < H := by rw [hHr]; positivity
    -- hand the scales to the endgame
    rw [← hS] at r1 r2 hβ0 hα0
    have hTe : (3 : ℝ) * 2 ^ u * 2 ^ (i₀ - u) * S = 3 * t * S := by
      rw [ht, mul_assoc (3 : ℝ), ← pow_add, show u + (i₀ - u) = i₀ by omega]
    have hEnd := endgame_eleven S (N + (v - N) - i₀) u (i₀ - u) a b hS2 hS0
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul, ← pow_mul,
      ← pow_add] at hEnd
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    omega



#print axioms sqrtTwo_pair_window_eleven_fifths

/-- The pair window with coefficient `2 + 1/d` and additive constant `C`:
`√2 − 1` or `3(√2 − 1)` has `11` in every `[N, ((2d + 1)N + C)/d)`. -/
def PairWindowBound (d C : ℕ) : Prop :=
  ∀ N : ℕ, ∃ i, N ≤ i ∧ i < ((2 * d + 1) * N + C) / d ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i)

/-- The six-form theorem in this packaging. -/
theorem pairWindowBound_five : PairWindowBound 5 621 := fun N => by
  simpa using sqrtTwo_pair_window_eleven_fifths N

/-- **Open node (the uniform question, 2026-11-23).**  Every coefficient `2 + 1/d` is reached.
As a `Prop` this already follows from the literature hypothesis `RidoutDyadic`
(`sqrtTwo_pair_window_ridout` gives `(1 + ε)N + C`), but Ridout's `C` is ineffective.  The
content sought is an explicit `C(d)` from finitely many auxiliary forms, as in
`PairPadeEleven`.  Evidence: `experiments/pair_uniform_cover.py` (generic points and resonant
rays, `δ ≥ 1/8`, no obstruction). -/
def PairWindowUniform : Prop := ∀ d : ℕ, 1 ≤ d → ∃ C, PairWindowBound d C

#print axioms pairWindowBound_five

end NormalNumbers.SqrtTwoRoutes.PairPadeWindow
