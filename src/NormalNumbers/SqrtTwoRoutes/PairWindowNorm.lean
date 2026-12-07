/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairWindow
import NormalNumbers.SqrtTwoRoutes.TwoFrequency
import NormalNumbers.SqrtTwoRoutes.PairThirdNorm

/-!
# Pair windows `[N, 3N + 11)` and `[N, (5N + 26)/2)` via norm congruences

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Pair window").

`PairWindow.sqrtTwo_pair_window` uses the two zero runs from `window_structure` separately
(Liouville twice) and gets `[N, 4N + C)`.  Here they are used jointly.  Let `u = N + 1`, let `i` be
the switch and `v` the window end, and put `Q = 2^u`, `H = 2^(i−u)`, `T = QH`, `S = √2`,
`A = ⌊QS⌋`, `B = ⌊3TS⌋`.

* Zero digits pin the lower truncations (`zero_run_orb`): `0 < QS − A < 1/H` and
  `0 < 3TS − B < 2^(i−v)`.
* Hence `j = B − 3HA ∈ {0, 1, 2}`, and `1 ≤ 2Q² − A² < 3Q/H` gives `H < 3Q`.
* `Δ = 18T² − B² ≥ 1` and `H ∣ Δ + j²`, so `H ≤ 5Δ`, while `Δ · 2^(v−i) < 9T`.
* So `2^(v−i) < 45Q` and `2^v < 135 Q³ < 2^(3N+11)`.

A second congruence bounds `H/K` and gives `[N, (5N + 26)/2)`
(`sqrtTwo_pair_window_five_halves`, via `second_dvd` and `endgame_five`).

Weight: strictly tighter unconditional disjunctions for `√2 − 1` and its triple (`4N + C` becomes
`3N + 11`, then `(5N + 26)/2`).  Still a disjunction; it does not isolate `√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairWindowNorm

open NormalNumbers MultiImageRigidity TriplePin RigidRatio PairWindow TwoFrequency

/-- **Zero digits pin the lower truncation**: digits of `x` vanishing on `[u, v)` give
`fract (2^u x) · 2^(v−u) < 1`. -/
theorem zero_run_orb (x : ℝ) (u v : ℕ) (huv : u ≤ v) (hz : ∀ p, u ≤ p → p < v → dg x p = 0) :
    orb x u * 2 ^ (v - u) < 1 := by
  have key : ∀ k, u + k ≤ v → orb x (u + k) = 2 ^ k * orb x u := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hd := dg_orb x (u + k)
      rw [hz (u + k) (by omega) (by omega)] at hd
      have hfl : ⌊2 * orb x (u + k)⌋ = 0 := by exact_mod_cast hd.symm
      rw [show u + (k + 1) = u + k + 1 by ring, orb_succ, Int.fract, hfl, ih (by omega)]
      push_cast; ring
  have h := key (v - u) (by omega)
  rw [show u + (v - u) = v by omega] at h
  have h1 : orb x v < 1 := Int.fract_lt_one _
  rw [h] at h1
  linarith [mul_comm (orb x u) ((2 : ℝ) ^ (v - u))]

/-- The orbit of `c (√2 − 1)` at `j` is the fractional part of `c 2^j √2`. -/
theorem orb_sqrt (c j : ℕ) :
    orb ((c : ℝ) * (Real.sqrt 2 - 1)) j =
      c * 2 ^ j * Real.sqrt 2 - ⌊(c : ℝ) * 2 ^ j * Real.sqrt 2⌋ := by
  unfold orb
  rw [show (2 : ℝ) ^ j * (c * (Real.sqrt 2 - 1)) = c * 2 ^ j * Real.sqrt 2 - ((c * 2 ^ j : ℕ) : ℝ) by
    push_cast; ring, Int.fract_sub_natCast]
  rfl

theorem orb_pos (c j : ℕ) (hc : c ≠ 0) : 0 < orb ((c : ℝ) * (Real.sqrt 2 - 1)) j := by
  rw [orb_sqrt]
  have hirr : Irrational ((c : ℝ) * 2 ^ j * Real.sqrt 2) := by
    have := irrational_sqrt_two.natCast_mul (m := c * 2 ^ j) (by positivity)
    push_cast at this; exact this
  have h1 := Int.floor_le ((c : ℝ) * 2 ^ j * Real.sqrt 2)
  rcases h1.lt_or_eq with h | h
  · linarith
  · exact absurd h.symm (hirr.ne_int _)

/-- **The norm congruence**: if `B = 3HA + j` then `H ∣ 18(QH)² − B² + j²`. -/
theorem norm_dvd (Δ b a j H Q : ℤ) (hb : b = 3 * H * a + j) (hΔ : Δ = 18 * (Q * H) ^ 2 - b ^ 2) :
    H ∣ Δ + j ^ 2 :=
  ⟨18 * Q ^ 2 * H - 9 * H * a ^ 2 - 6 * a * j, by subst hb; subst hΔ; ring⟩

/-- The cofactor of the first congruence: `Δ + j² = H (9 H n1 − 6 a j)` with `n1 = 2Q² − a²`. -/
theorem norm_K (Δ b a j H Q n1 : ℤ) (hb : b = 3 * H * a + j) (hΔ : Δ = 18 * (Q * H) ^ 2 - b ^ 2)
    (hn1 : n1 = 2 * Q ^ 2 - a ^ 2) : Δ + j ^ 2 = H * (9 * H * n1 - 6 * a * j) := by
  subst hb; subst hΔ; subst hn1; ring

/-- **The second congruence**: `K² + 36 j² n1 ≡ 72 j² Q² (mod H)`, so `H ∣ Q²` gives
`H ∣ K² + 36 j² n1`. -/
theorem second_dvd (K a j H Q n1 : ℤ) (hn1 : n1 = 2 * Q ^ 2 - a ^ 2)
    (hK : K = 9 * H * n1 - 6 * a * j) (hHQ : H ∣ Q ^ 2) : H ∣ K ^ 2 + 36 * j ^ 2 * n1 := by
  have e : K ^ 2 + 36 * j ^ 2 * n1 = 72 * j ^ 2 * Q ^ 2 + H * (81 * H * n1 ^ 2 - 108 * n1 * a * j) := by
    subst hK; subst hn1; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left hHQ _) (dvd_mul_right _ _)

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, 3N + 11)`.** -/
theorem sqrtTwo_pair_window_three (N : ℕ) : ∃ i, N ≤ i ∧ i < 3 * N + 11 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  by_contra hno
  push Not at hno
  set S := Real.sqrt 2 with hS
  have hS2 : S * S = 2 := Real.mul_self_sqrt (by norm_num)
  have hS0 : 0 < S := by positivity
  have hS15 : S < 3 / 2 := by nlinarith
  obtain ⟨i₀, hN, hL, hz, hz3⟩ := window_structure (S - 1) N (2 * N + 11)
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).1 ((occursAt_pair_iff _ 1 1 i).2 hh))
    (fun i hi1 hi2 hh => (hno i hi1 (by omega)).2 ((occursAt_pair_iff _ 1 1 i).2 hh))
  -- the second zero run: `0 < β = 3·2^i₀·S − b` and `β · 2^(v − i₀) < 1`
  have r2 := zero_run_orb (3 * (S - 1)) i₀ (N + (2 * N + 11)) hL hz3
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
  have hpow : (2 : ℝ) ^ (N + (2 * N + 11) - i₀) * t = 2 ^ (3 * N + 11) := by
    rw [ht, ← pow_add]; congr 1; omega
  -- `Δ · 2^(v − i₀) < 9t`
  have hΔbound : (Δ : ℝ) * 2 ^ (N + (2 * N + 11) - i₀) < 9 * t := by
    rw [hΔr]
    have hp : (0 : ℝ) < 2 ^ (N + (2 * N + 11) - i₀) := by positivity
    have : 3 * t * S + b < 9 * t := by nlinarith
    nlinarith
  rcases Nat.lt_or_ge i₀ (N + 1) with hi | hi
  · -- `i₀ = N`: the second run alone
    have hi' : i₀ = N := by omega
    have : (2 : ℝ) ^ (N + (2 * N + 11) - i₀) < 9 * t := by
      have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      nlinarith [show (0 : ℝ) < 2 ^ (N + (2 * N + 11) - i₀) by positivity]
    rw [hi', show N + (2 * N + 11) - N = N + 11 + N by omega, pow_add, ht, hi'] at this
    have : (2 : ℝ) ^ (N + 11) < 9 := by
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      nlinarith
    have : (2 : ℝ) ^ 11 ≤ 2 ^ (N + 11) := pow_le_pow_right₀ (by norm_num) (by omega)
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
    -- `H < 3q` from the norm `2q² − a² ≥ 1`
    set n1 : ℤ := 2 * (2 ^ u) ^ 2 - a ^ 2 with hn1
    have hn1r : (n1 : ℝ) = (q * S - a) * (q * S + a) := by
      rw [hn1]; push_cast; rw [hq]; nlinarith
    have hn1p : 1 ≤ n1 := by
      have : (0 : ℝ) < n1 := by rw [hn1r]; positivity
      exact_mod_cast this
    have hH3 : (H : ℝ) < 3 * q := by
      have : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1p
      rw [hn1r] at this
      rw [← hHr] at r1
      have : q * S + a < 3 * q := by nlinarith
      nlinarith
    -- `j = b − 3Ha ∈ {0, 1, 2}`
    set j : ℤ := b - 3 * H * a with hj
    have hjr : (j : ℝ) = 3 * H * (q * S - a) - (3 * t * S - b) := by
      rw [hj, htqH]; push_cast; ring
    have hβ1 : 3 * t * S - b < 1 := by
      have hP1 : (1 : ℝ) ≤ 2 ^ (N + (2 * N + 11) - i₀) := one_le_pow₀ (by norm_num)
      have := mul_le_mul_of_nonneg_left hP1 hβ0.le
      linarith
    have hHα0 : 0 < (H : ℝ) * (q * S - a) := mul_pos hH0 hα0
    have hHα1 : (H : ℝ) * (q * S - a) < 1 := by rw [← hHr] at r1; linarith [mul_comm (q * S - a) (H : ℝ)]
    have hj0 : 0 ≤ j := by
      have : (-1 : ℝ) < j := by
        rw [hjr, show 3 * (H : ℝ) * (q * S - a) = 3 * ((H : ℝ) * (q * S - a)) by ring]; linarith
      have : (-1 : ℤ) < j := by exact_mod_cast this
      omega
    have hj2 : j ≤ 2 := by
      have : (j : ℝ) < 3 := by
        rw [hjr, show 3 * (H : ℝ) * (q * S - a) = 3 * ((H : ℝ) * (q * S - a)) by ring]; linarith
      have : j < (3 : ℤ) := by exact_mod_cast this
      omega
    -- `H ∣ Δ + j²`, so `H ≤ 5Δ`
    have hT : (2 : ℤ) ^ u * (H : ℤ) = 2 ^ i₀ := by
      rw [hH]; push_cast; rw [← pow_add]; congr 1; omega
    have hdvd : (H : ℤ) ∣ Δ + j ^ 2 :=
      norm_dvd Δ b a j H (2 ^ u) (by rw [hj]; ring) (by rw [hΔ, hT])
    have hHle : (H : ℤ) ≤ 5 * Δ := by
      have hjj : j * j ≤ 2 * 2 := Int.mul_le_mul hj2 hj2 hj0 (by norm_num)
      have hj0' : 0 ≤ j * j := mul_nonneg hj0 hj0
      rw [sq] at hdvd
      have := Int.le_of_dvd (by omega) hdvd
      omega
    have hHler : (H : ℝ) ≤ 5 * Δ := by exact_mod_cast hHle
    -- `2^(v − i₀) < 45 q`, then `2^v < 135 q³`
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 ^ (N + (2 * N + 11) - i₀) := ⟨_, rfl⟩
    have hp : (0 : ℝ) < P := by rw [hP]; positivity
    rw [← hP, htqH] at hΔbound
    rw [← hP, htqH] at hpow
    have h1 : (H : ℝ) * P ≤ 5 * ((Δ : ℝ) * P) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hHler hp.le
    have h45 : P < 45 * q := by
      have : (H : ℝ) * P < H * (45 * q) := by linarith
      exact lt_of_mul_lt_mul_left this hH0.le
    have hfin : (2 : ℝ) ^ (3 * N + 11) < 135 * q ^ 3 := by
      rw [← hpow]
      have a1 : P * (q * H) < (45 * q) * (q * H) := mul_lt_mul_of_pos_right h45 (by positivity)
      have a2 : (45 * q) * (q * H) < (45 * q) * (q * (3 * q)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hH3 hq0) (by positivity)
      linarith [show (45 * q) * (q * (3 * q)) = 135 * q ^ 3 by ring]
    have e256 : (2 : ℝ) ^ (3 * N + 11) = 256 * q ^ 3 := by
      rw [hq, hu, ← pow_mul, show 3 * N + 11 = (N + 1) * 3 + 8 by ring, pow_add]; norm_num; ring
    have : (0 : ℝ) < q ^ 3 := by positivity
    linarith

/-- **Two-scale endgame** (`5N/2`).  With `0 < QS − A`, `(QS − A)H < 1`, `0 < 3QHS − B` and
`(3QHS − B)P < 1`, the first norm gives `H < 3Q`, the first congruence `HK ≤ 5Δ`, and the second
congruence (`H ∣ Q²`) gives `H² < 435 Q K²`; together `(PQH)² < 2^20 Q^5`. -/
theorem endgame_five (S P : ℝ) (Q H a b : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (hQ : 0 < Q) (hH : 0 < H) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hα0 : 0 < (Q : ℝ) * S - a) (hα1 : ((Q : ℝ) * S - a) * H < 1)
    (hβ0 : 0 < 3 * (Q : ℝ) * H * S - b) (hP1 : 1 ≤ P) (hβP : (3 * (Q : ℝ) * H * S - b) * P < 1)
    (hHQ : (H : ℝ) < 3 * Q → H ∣ Q ^ 2) :
    (P * Q * H) ^ 2 < 2 ^ 20 * (Q : ℝ) ^ 5 := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have har : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hbr : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  have hP0 : (0 : ℝ) < P := by linarith
  have haS : (a : ℝ) < Q * S := by linarith
  have hbS : (b : ℝ) < 3 * Q * H * S := by linarith
  -- first norm
  set n1 : ℤ := 2 * Q ^ 2 - a ^ 2 with hn1
  have hn1r : (n1 : ℝ) = ((Q : ℝ) * S - a) * (Q * S + a) := by rw [hn1]; push_cast; nlinarith
  have hn1p : 1 ≤ n1 := by
    have : (0 : ℝ) < n1 := by rw [hn1r]; positivity
    exact_mod_cast this
  have hsum1 : (Q : ℝ) * S + a < 3 * Q := by nlinarith
  have hHn1 : (H : ℝ) * n1 < 3 * Q := by
    rw [hn1r]
    calc (H : ℝ) * (((Q : ℝ) * S - a) * (Q * S + a)) = (((Q : ℝ) * S - a) * H) * (Q * S + a) := by ring
      _ < 1 * (3 * Q) := mul_lt_mul' hα1.le hsum1 (by positivity) (by norm_num)
      _ = 3 * Q := by ring
  have hH3 : (H : ℝ) < 3 * Q := by
    have : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1p
    nlinarith
  -- second norm and j
  set Δ : ℤ := 18 * (Q * H) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * (Q : ℝ) * H * S - b) * (3 * Q * H * S + b) := by
    rw [hΔ]; push_cast; nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have hsum2 : 3 * (Q : ℝ) * H * S + b < 9 * Q * H := by nlinarith
  have hΔP : (Δ : ℝ) * P < 9 * Q * H := by
    rw [hΔr]
    calc (3 * (Q : ℝ) * H * S - b) * (3 * Q * H * S + b) * P
        = ((3 * (Q : ℝ) * H * S - b) * P) * (3 * Q * H * S + b) := by ring
      _ < 1 * (9 * Q * H) := mul_lt_mul' hβP.le hsum2 (by positivity) (by norm_num)
      _ = 9 * Q * H := by ring
  set j : ℤ := b - 3 * H * a with hj
  have hjr : (j : ℝ) = 3 * H * ((Q : ℝ) * S - a) - (3 * Q * H * S - b) := by rw [hj]; push_cast; ring
  have hβ1 : 3 * (Q : ℝ) * H * S - b < 1 := by nlinarith
  have hHα1 : (H : ℝ) * ((Q : ℝ) * S - a) < 1 := by linarith [mul_comm ((Q : ℝ) * S - a) (H : ℝ)]
  have hHα0 : 0 < (H : ℝ) * ((Q : ℝ) * S - a) := mul_pos hHr hα0
  have hj0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by rw [hjr]; nlinarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have hj2 : j ≤ 2 := by
    have : (j : ℝ) < 3 := by rw [hjr]; nlinarith
    have : j < (3 : ℤ) := by exact_mod_cast this
    omega
  -- the two congruences
  set K : ℤ := 9 * H * n1 - 6 * a * j with hK
  have hHK : Δ + j ^ 2 = H * K := norm_K Δ b a j H Q n1 (by rw [hj]; ring) hΔ hn1
  have hK1 : 1 ≤ K := by
    have : 0 < H * K := by rw [← hHK]; nlinarith [sq_nonneg j]
    exact pos_of_mul_pos_right this hH.le
  have hdvd2 := second_dvd K a j H Q n1 hn1 hK (hHQ hH3)
  have hjj : j ^ 2 ≤ 4 := by
    have := Int.mul_le_mul hj2 hj2 hj0 (by norm_num); rw [sq]; linarith
  have hjn : j ^ 2 * n1 ≤ 4 * n1 := mul_le_mul_of_nonneg_right hjj (by omega)
  have hj2n : 0 ≤ j ^ 2 * n1 := mul_nonneg (sq_nonneg j) (by omega)
  have hH2 : H ≤ K ^ 2 + 144 * n1 := by
    have hK2 : 1 ≤ K ^ 2 := by have := Int.mul_le_mul hK1 hK1 (by norm_num) (by omega); rw [sq]; linarith
    have hpos : 0 < K ^ 2 + 36 * j ^ 2 * n1 := by
      have : 36 * j ^ 2 * n1 = 36 * (j ^ 2 * n1) := by ring
      rw [this]; linarith
    have := Int.le_of_dvd hpos hdvd2
    have : 36 * j ^ 2 * n1 = 36 * (j ^ 2 * n1) := by ring
    linarith
  have hHK5 : H * K ≤ 5 * Δ := by rw [← hHK]; linarith
  -- reals
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hH2r : (H : ℝ) ≤ (K : ℝ) ^ 2 + 144 * n1 := by exact_mod_cast hH2
  have hHK5r : (H : ℝ) * K ≤ 5 * Δ := by exact_mod_cast hHK5
  have hHsq : (H : ℝ) ^ 2 < 435 * Q * (K : ℝ) ^ 2 := by
    have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := one_le_pow₀ hKr
    have e1 : (H : ℝ) ^ 2 ≤ H * (K : ℝ) ^ 2 + 144 * ((H : ℝ) * n1) := by
      calc (H : ℝ) ^ 2 = H * H := sq _
        _ ≤ H * ((K : ℝ) ^ 2 + 144 * n1) := mul_le_mul_of_nonneg_left hH2r hHr.le
        _ = _ := by ring
    have e2 : (H : ℝ) * (K : ℝ) ^ 2 < 3 * Q * (K : ℝ) ^ 2 := mul_lt_mul_of_pos_right hH3 (by positivity)
    have e4 : 432 * (Q : ℝ) ≤ 432 * Q * (K : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hK2 (by positivity : (0 : ℝ) ≤ 432 * Q); linarith
    have e3 : 144 * ((H : ℝ) * n1) < 432 * Q * (K : ℝ) ^ 2 := by linarith
    linarith
  have hKP : (K : ℝ) * P < 45 * Q := by
    have a1 : (H : ℝ) * K * P ≤ 5 * ((Δ : ℝ) * P) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hHK5r hP0.le
    have : (H : ℝ) * (K * P) < H * (45 * Q) := by
      calc (H : ℝ) * (K * P) = H * K * P := by ring
        _ ≤ 5 * ((Δ : ℝ) * P) := a1
        _ < 5 * (9 * Q * H) := by linarith
        _ = H * (45 * Q) := by ring
    exact lt_of_mul_lt_mul_left this hHr.le
  have hKP2 : ((K : ℝ) * P) ^ 2 < (45 * Q) ^ 2 :=
    pow_lt_pow_left₀ hKP (by positivity) (by norm_num)
  have hK0 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hPH : P ^ 2 * (H : ℝ) ^ 2 < 45 ^ 2 * 435 * Q ^ 3 := by
    have b1 : ((K : ℝ) * P) ^ 2 * (H : ℝ) ^ 2 ≤ (45 * Q) ^ 2 * (H : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hKP2.le (by positivity)
    have b2 : (45 * (Q : ℝ)) ^ 2 * (H : ℝ) ^ 2 < (45 * Q) ^ 2 * (435 * Q * (K : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left hHsq (by positivity)
    have : (K : ℝ) ^ 2 * (P ^ 2 * (H : ℝ) ^ 2) < (K : ℝ) ^ 2 * (45 ^ 2 * 435 * Q ^ 3) := by
      calc (K : ℝ) ^ 2 * (P ^ 2 * (H : ℝ) ^ 2) = ((K : ℝ) * P) ^ 2 * (H : ℝ) ^ 2 := by ring
        _ ≤ (45 * Q) ^ 2 * (H : ℝ) ^ 2 := b1
        _ < (45 * Q) ^ 2 * (435 * Q * (K : ℝ) ^ 2) := b2
        _ = (K : ℝ) ^ 2 * (45 ^ 2 * 435 * Q ^ 3) := by ring
    exact lt_of_mul_lt_mul_left this hK0.le
  have e : (P * Q * H) ^ 2 = (Q : ℝ) ^ 2 * (P ^ 2 * (H : ℝ) ^ 2) := by ring
  rw [e]
  have h1 : (Q : ℝ) ^ 2 * (P ^ 2 * (H : ℝ) ^ 2) < (Q : ℝ) ^ 2 * (45 ^ 2 * 435 * Q ^ 3) :=
    mul_lt_mul_of_pos_left hPH (by positivity)
  have h2 : (Q : ℝ) ^ 2 * (45 ^ 2 * 435 * Q ^ 3) = 880875 * Q ^ 5 := by ring
  have : (0 : ℝ) < (Q : ℝ) ^ 5 := by positivity
  linarith

/-- **Three-scale endgame** (`7N/3`): as `endgame_five`, then the third congruence
(`PairThirdNorm.end_scale_cube`). -/
theorem endgame_seven (S : ℝ) (m : ℕ) (Q H a b : ℤ) (hS2 : S * S = 2) (hS0 : 0 < S)
    (hQ : 0 < Q) (hH : 0 < H) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hα0 : 0 < (Q : ℝ) * S - a) (hα1 : ((Q : ℝ) * S - a) * H < 1)
    (hβ0 : 0 < 3 * (Q : ℝ) * H * S - b) (hβP : (3 * (Q : ℝ) * H * S - b) * (2 : ℝ) ^ m < 1)
    (hH2Q : (H : ℝ) < 3 * Q → H ∣ 2 * Q) (hQ2 : 2 ∣ Q) :
    ((2 : ℤ) ^ m * Q * H) ^ 3 < 2 ^ 31 * Q ^ 7 := by
  set P : ℝ := (2 : ℝ) ^ m with hPdef
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hHQ : (H : ℝ) < 3 * Q → H ∣ Q ^ 2 := fun h => by
    have h2 : 2 * Q ∣ Q ^ 2 := by obtain ⟨c, hc⟩ := hQ2; exact ⟨c, by rw [hc]; ring⟩
    exact (hH2Q h).trans h2

  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have har : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have hbr : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  have hP0 : (0 : ℝ) < P := by linarith
  have haS : (a : ℝ) < Q * S := by linarith
  have hbS : (b : ℝ) < 3 * Q * H * S := by linarith
  -- first norm
  set n1 : ℤ := 2 * Q ^ 2 - a ^ 2 with hn1
  have hn1r : (n1 : ℝ) = ((Q : ℝ) * S - a) * (Q * S + a) := by rw [hn1]; push_cast; nlinarith
  have hn1p : 1 ≤ n1 := by
    have : (0 : ℝ) < n1 := by rw [hn1r]; positivity
    exact_mod_cast this
  have hsum1 : (Q : ℝ) * S + a < 3 * Q := by nlinarith
  have hHn1 : (H : ℝ) * n1 < 3 * Q := by
    rw [hn1r]
    calc (H : ℝ) * (((Q : ℝ) * S - a) * (Q * S + a)) = (((Q : ℝ) * S - a) * H) * (Q * S + a) := by ring
      _ < 1 * (3 * Q) := mul_lt_mul' hα1.le hsum1 (by positivity) (by norm_num)
      _ = 3 * Q := by ring
  have hH3 : (H : ℝ) < 3 * Q := by
    have : (1 : ℝ) ≤ n1 := by exact_mod_cast hn1p
    nlinarith
  -- second norm and j
  set Δ : ℤ := 18 * (Q * H) ^ 2 - b ^ 2 with hΔ
  have hΔr : (Δ : ℝ) = (3 * (Q : ℝ) * H * S - b) * (3 * Q * H * S + b) := by
    rw [hΔ]; push_cast; nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have : (0 : ℝ) < Δ := by rw [hΔr]; positivity
    exact_mod_cast this
  have hsum2 : 3 * (Q : ℝ) * H * S + b < 9 * Q * H := by nlinarith
  have hΔP : (Δ : ℝ) * P < 9 * Q * H := by
    rw [hΔr]
    calc (3 * (Q : ℝ) * H * S - b) * (3 * Q * H * S + b) * P
        = ((3 * (Q : ℝ) * H * S - b) * P) * (3 * Q * H * S + b) := by ring
      _ < 1 * (9 * Q * H) := mul_lt_mul' hβP.le hsum2 (by positivity) (by norm_num)
      _ = 9 * Q * H := by ring
  set j : ℤ := b - 3 * H * a with hj
  have hjr : (j : ℝ) = 3 * H * ((Q : ℝ) * S - a) - (3 * Q * H * S - b) := by rw [hj]; push_cast; ring
  have hβ1 : 3 * (Q : ℝ) * H * S - b < 1 := by nlinarith
  have hHα1 : (H : ℝ) * ((Q : ℝ) * S - a) < 1 := by linarith [mul_comm ((Q : ℝ) * S - a) (H : ℝ)]
  have hHα0 : 0 < (H : ℝ) * ((Q : ℝ) * S - a) := mul_pos hHr hα0
  have hj0 : 0 ≤ j := by
    have : (-1 : ℝ) < j := by rw [hjr]; nlinarith
    have : (-1 : ℤ) < j := by exact_mod_cast this
    omega
  have hj2 : j ≤ 2 := by
    have : (j : ℝ) < 3 := by rw [hjr]; nlinarith
    have : j < (3 : ℤ) := by exact_mod_cast this
    omega
  -- the two congruences
  set K : ℤ := 9 * H * n1 - 6 * a * j with hK
  have hHK : Δ + j ^ 2 = H * K := norm_K Δ b a j H Q n1 (by rw [hj]; ring) hΔ hn1
  have hK1 : 1 ≤ K := by
    have : 0 < H * K := by rw [← hHK]; nlinarith [sq_nonneg j]
    exact pos_of_mul_pos_right this hH.le
  have hdvd2 := second_dvd K a j H Q n1 hn1 hK (hHQ hH3)
  have hjj : j ^ 2 ≤ 4 := by
    have := Int.mul_le_mul hj2 hj2 hj0 (by norm_num); rw [sq]; linarith
  have hjn : j ^ 2 * n1 ≤ 4 * n1 := mul_le_mul_of_nonneg_right hjj (by omega)
  have hj2n : 0 ≤ j ^ 2 * n1 := mul_nonneg (sq_nonneg j) (by omega)
  have hH2 : H ≤ K ^ 2 + 144 * n1 := by
    have hK2 : 1 ≤ K ^ 2 := by have := Int.mul_le_mul hK1 hK1 (by norm_num) (by omega); rw [sq]; linarith
    have hpos : 0 < K ^ 2 + 36 * j ^ 2 * n1 := by
      have : 36 * j ^ 2 * n1 = 36 * (j ^ 2 * n1) := by ring
      rw [this]; linarith
    have := Int.le_of_dvd hpos hdvd2
    have : 36 * j ^ 2 * n1 = 36 * (j ^ 2 * n1) := by ring
    linarith
  have hHK5 : H * K ≤ 5 * Δ := by rw [← hHK]; linarith
  -- reals
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hH2r : (H : ℝ) ≤ (K : ℝ) ^ 2 + 144 * n1 := by exact_mod_cast hH2
  have hHK5r : (H : ℝ) * K ≤ 5 * Δ := by exact_mod_cast hHK5
  -- hand the integers to `end_scale_cube`
  obtain ⟨J, hJ⟩ := hdvd2
  obtain ⟨R, hR⟩ := hH2Q hH3
  have hJpos : 0 < J := by
    have : 0 < H * J := by rw [← hJ]; nlinarith [sq_nonneg j]
    exact pos_of_mul_pos_right this hH.le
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
  exact NormalNumbers.SqrtTwoRoutes.PairThirdNorm.end_scale_cube Q H a n1 j K J R ((2 : ℤ) ^ m * Q * H)
    hQ hH (by omega) (by omega) hJpos (by positivity) hn1 hK (by rw [← hJ]) (by rw [hR]) hjj
    (by exact_mod_cast hHn1) hKV

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (5N + 26)/2)`** (the second
norm congruence). -/
theorem sqrtTwo_pair_window_five_halves (N : ℕ) : ∃ i, N ≤ i ∧ i < (5 * N + 26) / 2 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (5 * N + 26) / 2 := ⟨_, rfl⟩
  have h2v : 5 * N + 25 ≤ 2 * v := by omega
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
    have hEnd := endgame_five S (2 ^ (N + (v - N) - i₀)) ((2 : ℤ) ^ u) ((2 : ℤ) ^ (i₀ - u)) a b hS2 hS0
      (by positivity) (by positivity) (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (one_le_pow₀ (by norm_num))
      (by push_cast; rw [hTe]; exact r2)
      (fun h => by
        push_cast at h
        have hle : i₀ - u ≤ 2 * u := by
          by_contra hc
          have h4 : (2 : ℝ) ^ (u + 2) ≤ 2 ^ (i₀ - u) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [pow_add] at h4
          have : (0 : ℝ) < 2 ^ u := by positivity
          linarith
        rw [← pow_mul, mul_comm u 2]
        exact pow_dvd_pow 2 hle)
    push_cast at hEnd
    rw [← hq, ← hHr, mul_assoc, ← htqH, hpow] at hEnd
    have hlow : (2 : ℝ) ^ 20 * q ^ 5 ≤ ((2 : ℝ) ^ v) ^ 2 := by
      rw [hq, hu, ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

/-- **`√2 − 1` or `3(√2 − 1)` has `11` in every window `[N, (7N + 40)/3)`** (the third
norm congruence). -/
theorem sqrtTwo_pair_window_seven_thirds (N : ℕ) : ∃ i, N ≤ i ∧ i < (7 * N + 40) / 3 ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i) := by
  obtain ⟨v, hv⟩ : ∃ v, v = (7 * N + 40) / 3 := ⟨_, rfl⟩
  have h2v : 7 * N + 38 ≤ 3 * v := by omega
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
    have hEnd := endgame_seven S (N + (v - N) - i₀) ((2 : ℤ) ^ u) ((2 : ℤ) ^ (i₀ - u)) a b hS2 hS0
      (by positivity) (by positivity) (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by exact_mod_cast Int.floor_nonneg.mpr (by positivity))
      (by push_cast; exact hα0)
      (by push_cast; exact r1)
      (by push_cast; rw [hTe]; exact hβ0)
      (by push_cast; rw [hTe]; exact r2)
      (fun h => by
        push_cast at h
        have hle : i₀ - u ≤ u + 1 := by
          by_contra hc
          have h4 : (2 : ℝ) ^ (u + 2) ≤ 2 ^ (i₀ - u) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [pow_add] at h4
          have : (0 : ℝ) < 2 ^ u := by positivity
          linarith
        rw [show (2 : ℤ) * 2 ^ u = 2 ^ (u + 1) by ring]
        exact pow_dvd_pow 2 hle)
      (dvd_pow_self 2 (by omega))
    rw [← pow_add, ← pow_add, show N + (v - N) - i₀ + u + (i₀ - u) = v by omega, ← pow_mul, ← pow_mul,
      ← pow_add] at hEnd
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp hEnd
    omega

/-! ## Beyond `5/2`: what is needed -/

/-- **Bennett–Bugeaud (2012), Theorem 1.2, base 2**, as a literature hypothesis: for every real
quadratic `ξ` there are effective `c, τ > 0` with `‖2^n ξ‖ > c · 2^(−(1−τ) n)` for `n ≥ 1`.
Source: M. A. Bennett, Y. Bugeaud, *Effective results for restricted rational approximation to
quadratic irrationals*, Acta Arith. 155 (2012) 259–269, Thm 1.2 (read from the paper 2026-11-23).
`τ` is effective but not explicit there; Theorem 1.4 gives small explicit exponents only for
`√(b^(2k) + 1)`. -/
def BennettBugeaudDyadic : Prop :=
  ∀ ξ : ℝ, Irrational ξ → (∃ a b c : ℤ, a ≠ 0 ∧ a * ξ ^ 2 + b * ξ + c = 0) →
    ∃ τ c : ℝ, 0 < τ ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (2 : ℝ) ^ (-(1 - τ) * n) < |(2 : ℝ) ^ n * ξ - round ((2 : ℝ) ^ n * ξ)|

/-- **Formerly open, now PROVED** (`pairWindowBelowFiveHalves`, via `7N/3`): a pair window below `5/2`.  The two congruences bound `2^v ≲ Q² · H/K`, and
`H/K ≲ √Q` is attained, at the level of sizes, in two regimes: `H ~ Q, K ~ √Q` (a first zero run
of length about `u`) and `H ~ √Q, K ~ 1`.  `BennettBugeaudDyadic` kills the first regime only:
the second needs `‖3·2^i √2‖ ~ (3·2^i)^(−2/3)`, compatible with any exponent `τ' < 1/3` for `3√2`.
So this node needs an effective `τ' > 1/3` at the second scale, or a new congruence. -/
def PairWindowBelowFiveHalves : Prop :=
  ∃ κ : ℝ, κ < 5 / 2 ∧ ∃ C : ℝ, ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < κ * N + C ∧
    (OccursAt 2 (Real.sqrt 2 - 1) [1, 1] i ∨ OccursAt 2 (3 * (Real.sqrt 2 - 1)) [1, 1] i)

/-- The `7N/3` window discharges `PairWindowBelowFiveHalves` (going below `5/2` needs no new
Diophantine input: the third congruence couples `K` to `H`). -/
theorem pairWindowBelowFiveHalves : PairWindowBelowFiveHalves := by
  refine ⟨7 / 3, by norm_num, 14, fun N => ?_⟩
  obtain ⟨i, h1, h2, h3⟩ := sqrtTwo_pair_window_seven_thirds N
  refine ⟨i, h1, ?_, h3⟩
  have : 3 * i < 7 * N + 40 := by omega
  have : (3 : ℝ) * i < 7 * N + 40 := by exact_mod_cast this
  linarith

end NormalNumbers.SqrtTwoRoutes.PairWindowNorm
