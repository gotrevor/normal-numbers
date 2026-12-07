/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import Architect
import NormalNumbers.PadicValNatBridge

/-!
# Mahler's 3/2 problem and ideal Waring: the shared integer identities

Paper source: `docs/conjecture-pool/mahler-waring.md` (pair A4 + A5 of the conjecture pool).

* `digitSum_eq` (Lemma 1): for any integer sequence `g`, the digits `d j = 2 g (j+1) − 3 g j`
  satisfy `Σ_{j<N} d j 2^j 3^(N−1−j) = 2^N g N − 3^N g 0`.  Applied to `g n = ⌊ξ (3/2)^n⌋`,
  the digits lie in `{−1, 0, 1, 2}` (`floorDigit_mem`).  At `ξ = 1` the identity is the division
  `3^N = 2^N q_N + R_N` (`digitSum_one`).  This is the finite identity only.  The two infinite
  sums `3 frac ξ = Σ d_j (2/3)^j` in ℝ and `−3 ⌊ξ⌋ = Σ d_j (2/3)^j` in ℤ₂ are the separate
  limiting argument of the paper (Lemma 1(c)), which is not formalized here.
* `run_theorem` (Theorem 3): with `m k = ⌊3^k/2^k⌋ + 1` and `u k = 2^k − 3^k mod 2^k`, if
  `3^d u k < 2^k` then `u (k+d) < 2^k ↔ 2^d ∣ m k`, and in that case `u (k+d) = 3^d u k`.
* `waringFails_iff`: ideal Waring fails at `k` (`q + R > 2^k`) iff `u k < q k`.
* Prop 2, integer part: Z-numbers and anti-Z-numbers both follow the ceiling map
  `g ↦ ⌈3g/2⌉` (`zNumber_ceilingStep`, `antiZ_ceilingStep`), with dual exclusions: no two
  consecutive odd integer parts for Z (`zNumber_not_odd_odd`), and no two consecutive even ones
  for anti-Z (`antiZ_not_even_even`).

These are self-contained: `IsZNumber` and `strongMahler_no_zNumber` live in `collatz-moonshot`,
which this repo does not depend on, so the predicates are restated here and nothing is vendored.
-/

namespace NormalNumbers.ConjecturePoolMahlerWaring

/-! ## Lemma 1: the digit identity -/

/-- The Mahler digit of an integer sequence: `d j = 2 g (j+1) − 3 g j`. -/
def digit (g : ℕ → ℤ) (j : ℕ) : ℤ := 2 * g (j + 1) - 3 * g j

/-- **Lemma 1** (telescoping).  `Σ_{j<N} d_j 2^j 3^(N−1−j) = 2^N g_N − 3^N g_0`. -/
@[blueprint (title := "Mahler digit identity: real and 2-adic sums are one integer identity")]
theorem digitSum_eq (g : ℕ → ℤ) (N : ℕ) :
    ∑ j ∈ Finset.range N, digit g j * 2 ^ j * 3 ^ (N - 1 - j) = 2 ^ N * g N - 3 ^ N * g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : ∀ j ∈ Finset.range N, digit g j * 2 ^ j * 3 ^ (N + 1 - 1 - j)
        = 3 * (digit g j * 2 ^ j * 3 ^ (N - 1 - j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have e : N + 1 - 1 - j = (N - 1 - j) + 1 := by omega
      rw [e, pow_succ]; ring
    rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ih]
    have e : N + 1 - 1 - N = 0 := by omega
    rw [e]; unfold digit; ring

/-- Integer parts of the orbit of `ξ` under `x ↦ (3/2) x`. -/
noncomputable def floorSeq (ξ : ℝ) (n : ℕ) : ℤ := ⌊ξ * (3 / 2 : ℝ) ^ n⌋

/-- The digits of a floor sequence lie in `{−1, 0, 1, 2}` (`[-1, 2]` as integers). -/
theorem floorDigit_mem (ξ : ℝ) (n : ℕ) :
    -1 ≤ digit (floorSeq ξ) n ∧ digit (floorSeq ξ) n ≤ 2 := by
  unfold digit floorSeq
  have hx : ξ * (3 / 2 : ℝ) ^ (n + 1) = ξ * (3 / 2 : ℝ) ^ n * (3 / 2) := by rw [pow_succ]; ring
  rw [hx]
  have h1 := Int.floor_le (ξ * (3 / 2 : ℝ) ^ n)
  have h2 := Int.lt_floor_add_one (ξ * (3 / 2 : ℝ) ^ n)
  have h3 := Int.floor_le (ξ * (3 / 2 : ℝ) ^ n * (3 / 2))
  have h4 := Int.lt_floor_add_one (ξ * (3 / 2 : ℝ) ^ n * (3 / 2))
  constructor
  · have : ((3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ - 2 : ℤ) : ℝ) < ((2 * ⌊ξ * (3 / 2 : ℝ) ^ n * (3 / 2)⌋ : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this; omega
  · have : ((2 * ⌊ξ * (3 / 2 : ℝ) ^ n * (3 / 2)⌋ : ℤ) : ℝ) < ((3 * ⌊ξ * (3 / 2 : ℝ) ^ n⌋ + 3 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this; omega

/-- The digit has the parity of the integer part. -/
theorem digit_parity (g : ℕ → ℤ) (n : ℕ) : (digit g n - g n) % 2 = 0 := by
  unfold digit; omega

/-- At `ξ = 1` (any integer sequence with `g 0 = 1` and `g N = 3^N / 2^N`), Lemma 1 is the
division `3^N = 2^N q_N + R_N`: the weighted digit sum is `−(3^N mod 2^N)`. -/
theorem digitSum_one (N : ℕ) :
    ∑ j ∈ Finset.range N,
        digit (fun n => ((3 ^ n / 2 ^ n : ℕ) : ℤ)) j * 2 ^ j * 3 ^ (N - 1 - j)
      = -(((3 ^ N % 2 ^ N : ℕ)) : ℤ) := by
  rw [digitSum_eq]
  simp only [pow_zero, Nat.div_one, Nat.cast_one, mul_one]
  have h := Nat.div_add_mod (3 ^ N) (2 ^ N)
  have h' : ((2 ^ N * (3 ^ N / 2 ^ N) + 3 ^ N % 2 ^ N : ℕ) : ℤ) = ((3 ^ N : ℕ) : ℤ) := by rw [h]
  push_cast at h' ⊢
  linarith

/-! ## The ξ = 1 coordinates and the run theorem -/

/-- `q k = ⌊(3/2)^k⌋`. -/
def q (k : ℕ) : ℕ := 3 ^ k / 2 ^ k

/-- `m k = q k + 1`; equal to `⌈(3/2)^k⌉` for `k ≥ 1`.  At `k = 0` it is `2`, not `⌈1⌉ = 1`;
there `u 0 = 1` and `run_theorem`'s premise `3^d u 0 < 1` is impossible. -/
def m (k : ℕ) : ℕ := q k + 1

/-- `u k = 2^k − (3^k mod 2^k)`: the distance from `3^k` up to the next multiple of `2^k`. -/
def u (k : ℕ) : ℕ := 2 ^ k - 3 ^ k % 2 ^ k

/-- `3^k + u k = 2^k m k`. -/
theorem three_pow_add_u (k : ℕ) : 3 ^ k + u k = 2 ^ k * m k := by
  unfold u m q
  have h := Nat.div_add_mod (3 ^ k) (2 ^ k)
  have hlt := Nat.mod_lt (3 ^ k) (show 2 ^ k > 0 by positivity)
  rw [Nat.mul_add, mul_one]
  generalize 3 ^ k / 2 ^ k = Q at *
  generalize 3 ^ k % 2 ^ k = R at *
  generalize 2 ^ k * Q = P at *
  generalize 3 ^ k = A at *
  omega

/-- `0 < u k ≤ 2^k`. -/
theorem u_pos_le (k : ℕ) : 0 < u k ∧ u k ≤ 2 ^ k := by
  unfold u
  have hlt := Nat.mod_lt (3 ^ k) (show 2 ^ k > 0 by positivity)
  omega

/-- Uniqueness: `u k` is the only `v ∈ (0, 2^k]` with `2^k ∣ 3^k + v`. -/
theorem u_unique {k v : ℕ} (hv : 0 < v) (hv' : v ≤ 2 ^ k) (hd : 2 ^ k ∣ 3 ^ k + v) : v = u k := by
  have h := Nat.div_add_mod (3 ^ k) (2 ^ k)
  have hlt := Nat.mod_lt (3 ^ k) (show 2 ^ k > 0 by positivity)
  have hd' : 2 ^ k ∣ 3 ^ k % 2 ^ k + v := by
    rw [← h, add_assoc] at hd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hd
  obtain ⟨c, hc⟩ := hd'
  have hB : 0 < 2 ^ k := by positivity
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · omega
    · rfl
    · nlinarith
  subst hc1
  unfold u
  omega

/-- The shear identity `u (k+d) ≡ 3^d u k (mod 2^k)`. -/
theorem u_shear (k d : ℕ) : u (k + d) ≡ 3 ^ d * u k [MOD 2 ^ k] := by
  have h1 := three_pow_add_u (k + d)
  have h2 := three_pow_add_u k
  apply Nat.ModEq.add_right_cancel' (3 ^ (k + d))
  have e1 : u (k + d) + 3 ^ (k + d) = 2 ^ k * (2 ^ d * m (k + d)) := by
    rw [add_comm, h1, pow_add, mul_assoc]
  have e2 : 3 ^ d * u k + 3 ^ (k + d) = 2 ^ k * (3 ^ d * m k) := by
    calc 3 ^ d * u k + 3 ^ (k + d) = 3 ^ d * (3 ^ k + u k) := by rw [pow_add]; ring
      _ = 3 ^ d * (2 ^ k * m k) := by rw [h2]
      _ = 2 ^ k * (3 ^ d * m k) := by ring
  rw [e1, e2]
  exact (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).trans
    (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)).symm

/-- In the run theorem's situation the depth multiplies exactly: `u (k+d) = 3^d u k`. -/
@[blueprint (title := "Run theorem: inside a run the gap triples exactly")]
theorem run_theorem_eq (k d : ℕ) (h : 3 ^ d * u k < 2 ^ k) (hm : 2 ^ d ∣ m k) :
    u (k + d) = 3 ^ d * u k := by
  obtain ⟨t, ht⟩ := hm
  have hu := (u_pos_le k).1
  symm
  apply u_unique
  · positivity
  · calc 3 ^ d * u k ≤ 2 ^ k := h.le
      _ ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · have h2 := three_pow_add_u k
    refine ⟨3 ^ d * t, ?_⟩
    calc 3 ^ (k + d) + 3 ^ d * u k = 3 ^ d * (3 ^ k + u k) := by rw [pow_add]; ring
      _ = 3 ^ d * (2 ^ k * m k) := by rw [h2]
      _ = 2 ^ (k + d) * (3 ^ d * t) := by rw [ht, pow_add]; ring

/-- **Theorem 3 (run theorem).**  If `(3/2)^k` is within `3^{-d}` below an integer
(`3^d u_k < 2^k`), then `(3/2)^{k+d}` is within `2^{-d}` below an integer (`u_{k+d} < 2^k`)
iff `2^d ∣ ⌈(3/2)^k⌉`. -/
@[blueprint (title := "Run theorem: near-integer depth propagates iff 2^d divides ceil((3/2)^k)")]
theorem run_theorem (k d : ℕ) (h : 3 ^ d * u k < 2 ^ k) :
    u (k + d) < 2 ^ k ↔ 2 ^ d ∣ m k := by
  constructor
  · intro hlt
    have hs := u_shear k d
    have heq : u (k + d) = 3 ^ d * u k := by
      unfold Nat.ModEq at hs
      rwa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt h] at hs
    have h1 := three_pow_add_u (k + d)
    have h2 := three_pow_add_u k
    have e : 2 ^ k * (2 ^ d * m (k + d)) = 2 ^ k * (3 ^ d * m k) := by
      calc 2 ^ k * (2 ^ d * m (k + d)) = 2 ^ (k + d) * m (k + d) := by rw [pow_add]; ring
        _ = 3 ^ (k + d) + u (k + d) := h1.symm
        _ = 3 ^ d * (3 ^ k + u k) := by rw [heq, pow_add]; ring
        _ = 2 ^ k * (3 ^ d * m k) := by rw [h2]; ring
    have e' := Nat.eq_of_mul_eq_mul_left (by positivity) e
    have hcop : Nat.Coprime (2 ^ d) (3 ^ d) := Nat.Coprime.pow d d (by norm_num)
    exact hcop.dvd_of_dvd_mul_left ⟨m (k + d), e'.symm⟩
  · intro hm
    rw [run_theorem_eq k d h hm]
    exact h

/-- Ideal Waring fails at `k` iff `q k + (3^k mod 2^k) > 2^k`.  (For `k ≥ 2` this is the
failure of `g(k) = 2^k + ⌊(3/2)^k⌋ − 2`; the case split is cited in `known-edges.md` row 15.) -/
def WaringFails (k : ℕ) : Prop := 2 ^ k < q k + 3 ^ k % 2 ^ k

theorem waringFails_iff (k : ℕ) : WaringFails k ↔ u k < q k := by
  unfold WaringFails u
  have hlt := Nat.mod_lt (3 ^ k) (show 2 ^ k > 0 by positivity)
  omega

/-! ## Prop 2, integer part: Z- and anti-Z-numbers follow the ceiling map -/

/-- A Z-number (Mahler 1968): `ξ > 0` and `frac(ξ (3/2)^n) < 1/2` for every `n`.
Restated from `collatz-moonshot` `Benchmark/FlattoCeiling.lean` (`IsZNumber`), same body. -/
def IsZNumber (ξ : ℝ) : Prop := 0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2) ^ n) < 1 / 2

/-- An anti-Z-number: `ξ > 0` and `frac(ξ (3/2)^n) ≥ 1/2` for every `n`. -/
def IsAntiZNumber (ξ : ℝ) : Prop := 0 < ξ ∧ ∀ n : ℕ, 1 / 2 ≤ Int.fract (ξ * (3 / 2) ^ n)

/-- `d_n = 3 frac(x_n) − 2 frac(x_{n+1})`: the real form of a single digit. -/
theorem digit_eq_fract (ξ : ℝ) (n : ℕ) :
    (digit (floorSeq ξ) n : ℝ) =
      3 * Int.fract (ξ * (3 / 2) ^ n) - 2 * Int.fract (ξ * (3 / 2) ^ (n + 1)) := by
  unfold digit floorSeq
  push_cast
  simp only [Int.fract]
  rw [pow_succ]
  ring

/-- Z-numbers follow the ceiling map: the digit equals the parity, `d_n = g_n mod 2`. -/
@[blueprint (title := "Z-numbers follow the ceiling map g ↦ ⌈3g/2⌉")]
theorem zNumber_ceilingStep {ξ : ℝ} (h : IsZNumber ξ) (n : ℕ) :
    digit (floorSeq ξ) n = floorSeq ξ n % 2 := by
  obtain ⟨-, hz⟩ := h
  have key := digit_eq_fract ξ n
  have h0 := hz n
  have h1 := hz (n + 1)
  have f0 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ n)
  have f1 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ (n + 1))
  have lo : ((-1 : ℤ) : ℝ) < (digit (floorSeq ξ) n : ℝ) := by rw [key]; push_cast; linarith
  have hi : (digit (floorSeq ξ) n : ℝ) < ((2 : ℤ) : ℝ) := by rw [key]; push_cast; linarith
  have lo' := Int.cast_lt.mp lo
  have hi' := Int.cast_lt.mp hi
  have hp := digit_parity (floorSeq ξ) n
  omega

/-- Anti-Z-numbers follow the same ceiling map. -/
@[blueprint (title := "Anti-Z-numbers follow the same ceiling map")]
theorem antiZ_ceilingStep {ξ : ℝ} (h : IsAntiZNumber ξ) (n : ℕ) :
    digit (floorSeq ξ) n = floorSeq ξ n % 2 := by
  obtain ⟨-, hz⟩ := h
  have key := digit_eq_fract ξ n
  have h0 := hz n
  have h1 := hz (n + 1)
  have f0 := Int.fract_lt_one (ξ * (3 / 2 : ℝ) ^ n)
  have f1 := Int.fract_lt_one (ξ * (3 / 2 : ℝ) ^ (n + 1))
  have lo : ((-1 : ℤ) : ℝ) < (digit (floorSeq ξ) n : ℝ) := by rw [key]; push_cast; linarith
  have hi : (digit (floorSeq ξ) n : ℝ) < ((2 : ℤ) : ℝ) := by rw [key]; push_cast; linarith
  have lo' := Int.cast_lt.mp lo
  have hi' := Int.cast_lt.mp hi
  have hp := digit_parity (floorSeq ξ) n
  omega

/-- Mahler's (13): a Z-number has no two consecutive odd integer parts. -/
theorem zNumber_not_odd_odd {ξ : ℝ} (h : IsZNumber ξ) (n : ℕ) :
    ¬ (floorSeq ξ n % 2 = 1 ∧ floorSeq ξ (n + 1) % 2 = 1) := by
  rintro ⟨ha, hb⟩
  have s0 := zNumber_ceilingStep h n
  have s1 := zNumber_ceilingStep h (n + 1)
  rw [ha] at s0
  rw [hb] at s1
  have k0 := digit_eq_fract ξ n
  have k1 := digit_eq_fract ξ (n + 1)
  rw [s0] at k0
  rw [s1] at k1
  have h0 := h.2 n
  have f2 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ (n + 1 + 1))
  push_cast at k0 k1
  linarith

/-- The dual: an anti-Z-number has no two consecutive even integer parts. -/
@[blueprint (title := "Anti-Z-numbers: no two consecutive even integer parts")]
theorem antiZ_not_even_even {ξ : ℝ} (h : IsAntiZNumber ξ) (n : ℕ) :
    ¬ (floorSeq ξ n % 2 = 0 ∧ floorSeq ξ (n + 1) % 2 = 0) := by
  rintro ⟨ha, hb⟩
  have s0 := antiZ_ceilingStep h n
  have s1 := antiZ_ceilingStep h (n + 1)
  rw [ha] at s0
  rw [hb] at s1
  have k0 := digit_eq_fract ξ n
  have k1 := digit_eq_fract ξ (n + 1)
  rw [s0] at k0
  rw [s1] at k1
  have h0 := h.2 n
  have f2 := Int.fract_lt_one (ξ * (3 / 2 : ℝ) ^ (n + 1 + 1))
  push_cast at k0 k1
  linarith

/-! ## Corollary 4: failures cluster (integer window `3^(k+d) ≤ 4^k`)

The paper's window `d ≤ k·log₃(4/3)` is exactly `k + d ≤ k·log₃ 4`, i.e. `3^(k+d) ≤ 4^k`. -/

/-- Inside the window, a failure at `k` gives the run theorem's small-gap premise. -/
theorem failure_window_gap (k d : ℕ) (hk : WaringFails k) (hwin : 3 ^ (k + d) ≤ 4 ^ k) :
    3 ^ d * u k < 2 ^ k := by
  rw [waringFails_iff] at hk
  have hq : q k * 2 ^ k ≤ 3 ^ k := Nat.div_mul_le_self _ _
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have h3d : 0 < 3 ^ d := by positivity
  have h2k : 0 < 2 ^ k := by positivity
  have h3 : 3 ^ d * u k < 3 ^ d * q k := by nlinarith
  have hc : 3 ^ d * u k * 2 ^ k < 2 ^ k * 2 ^ k := by
    calc 3 ^ d * u k * 2 ^ k < 3 ^ d * q k * 2 ^ k := by nlinarith
      _ = 3 ^ d * (q k * 2 ^ k) := by ring
      _ ≤ 3 ^ d * 3 ^ k := Nat.mul_le_mul_left _ hq
      _ = 3 ^ (k + d) := by rw [pow_add]; ring
      _ ≤ 4 ^ k := hwin
      _ = 2 ^ k * 2 ^ k := h4
  exact Nat.lt_of_mul_lt_mul_right hc

/-- Inside the window, a failure at `k + d` has gap below `2^k`. -/
theorem fail_u_lt (k d : ℕ) (hwin : 3 ^ (k + d) ≤ 4 ^ k) (hkd : WaringFails (k + d)) :
    u (k + d) < 2 ^ k := by
  rw [waringFails_iff] at hkd
  have hq : q (k + d) * 2 ^ (k + d) ≤ 3 ^ (k + d) := Nat.div_mul_le_self _ _
  have h4 : (4 : ℕ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hkk : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2k : 0 < 2 ^ k := by positivity
  have : q (k + d) * 2 ^ k ≤ 2 ^ k * 2 ^ k := by
    calc q (k + d) * 2 ^ k ≤ q (k + d) * 2 ^ (k + d) := Nat.mul_le_mul_left _ hkk
      _ ≤ 3 ^ (k + d) := hq
      _ ≤ 4 ^ k := hwin
      _ = 2 ^ k * 2 ^ k := h4
  have := Nat.le_of_mul_le_mul_right this h2k
  omega

/-- Inside a run, `m (k+i) · 2^i = 3^i · m k`. -/
theorem m_run (k i : ℕ) (h : 3 ^ i * u k < 2 ^ k) (hm : 2 ^ i ∣ m k) :
    m (k + i) * 2 ^ i = 3 ^ i * m k := by
  have heq := run_theorem_eq k i h hm
  have h1 := three_pow_add_u (k + i)
  have h2 := three_pow_add_u k
  have e : 2 ^ k * (m (k + i) * 2 ^ i) = 2 ^ k * (3 ^ i * m k) := by
    calc 2 ^ k * (m (k + i) * 2 ^ i) = 2 ^ (k + i) * m (k + i) := by rw [pow_add]; ring
      _ = 3 ^ (k + i) + u (k + i) := h1.symm
      _ = 3 ^ i * (3 ^ k + u k) := by rw [heq, pow_add]; ring
      _ = 2 ^ k * (3 ^ i * m k) := by rw [h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

/-- **Corollary 4.**  After a failure at `k`, inside the window, a failure at `k + i` (`i ≥ 1`)
happens iff `2^i ∣ ⌈(3/2)^k⌉` and `2^i u_k < ⌈(3/2)^k⌉`. -/
@[blueprint (title := "Corollary 4: Waring failures inside the window are an exact initial run")]
theorem failure_run_iff (k i : ℕ) (hi : 1 ≤ i) (hk : WaringFails k)
    (hwin : 3 ^ (k + i) ≤ 4 ^ k) :
    WaringFails (k + i) ↔ 2 ^ i ∣ m k ∧ 2 ^ i * u k < m k := by
  have hgap := failure_window_gap k i hk hwin
  have h3i : 3 ≤ 3 ^ i := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hi
  -- in a run, `m k = 2^i t`, `m (k+i) = 3^i t`, `u (k+i) = 3^i u k`
  have core : ∀ t, m k = 2 ^ i * t → (WaringFails (k + i) ↔ u k < t) := by
    intro t ht
    have hm : 2 ^ i ∣ m k := ⟨t, ht⟩
    have hmr := m_run k i hgap hm
    have heq := run_theorem_eq k i hgap hm
    have hmt : m (k + i) = 3 ^ i * t := by
      rw [ht] at hmr
      have : m (k + i) * 2 ^ i = (3 ^ i * t) * 2 ^ i := by rw [hmr]; ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) this
    rw [waringFails_iff, heq]
    have hq : q (k + i) = 3 ^ i * t - 1 := by
      have : m (k + i) = q (k + i) + 1 := rfl
      omega
    rw [hq]
    constructor
    · intro hlt
      by_contra hc
      push_neg at hc
      have : 3 ^ i * t ≤ 3 ^ i * u k := Nat.mul_le_mul_left _ hc
      omega
    · intro hlt
      have : 3 ^ i * (u k + 1) ≤ 3 ^ i * t := Nat.mul_le_mul_left _ hlt
      have e : 3 ^ i * (u k + 1) = 3 ^ i * u k + 3 ^ i := by ring
      omega
  constructor
  · intro hf
    have hlt := fail_u_lt k i hwin hf
    have hm := (run_theorem k i hgap).mp hlt
    obtain ⟨t, ht⟩ := hm
    refine ⟨⟨t, ht⟩, ?_⟩
    have := (core t ht).mp hf
    rw [ht]
    exact Nat.mul_lt_mul_of_pos_left this (by positivity)
  · rintro ⟨⟨t, ht⟩, hlt⟩
    apply (core t ht).mpr
    rw [ht] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- Two failures in one window force every index between them to fail. -/
theorem failure_cluster (k d : ℕ) (hk : WaringFails k) (hwin : 3 ^ (k + d) ≤ 4 ^ k)
    (hkd : WaringFails (k + d)) : 2 ^ d ∣ m k ∧ ∀ i ≤ d, WaringFails (k + i) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨by simp, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this; simpa using hk
  · have hd1 : 1 ≤ d := hd
    obtain ⟨hm, hlt⟩ := (failure_run_iff k d hd1 hk hwin).mp hkd
    refine ⟨hm, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0; simpa using hk
    · have hwin' : 3 ^ (k + i) ≤ 4 ^ k :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hwin
      apply (failure_run_iff k i hi0 hk hwin').mpr
      refine ⟨(pow_dvd_pow 2 hi).trans hm, ?_⟩
      have : 2 ^ i * u k ≤ 2 ^ d * u k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)
      omega

/-- **How a run ends.**  If `2^v ∥ ⌈(3/2)^k⌉` and `3^(v+1) u_k < 2^(k+v)`, the digit at
`k + v` is `2`: `2 q_{k+v+1} = 3 q_{k+v} + 2`, a non-ceiling step.  (Paper premise; the direct
proof writes `(3/2)^(k+v) = s − e` with `s = 3^v w` odd and `0 < e < 1/3`.) -/
@[blueprint (title := "A near-integer run exits through the digit 2")]
theorem run_exit (k v : ℕ) (h : 3 ^ (v + 1) * u k < 2 ^ (k + v)) (hv : 2 ^ v ∣ m k)
    (hv' : ¬ 2 ^ (v + 1) ∣ m k) : 2 * q (k + v + 1) = 3 * q (k + v) + 2 := by
  obtain ⟨w, hw⟩ := hv
  have hwodd : w % 2 = 1 := by
    by_contra hc
    apply hv'
    refine ⟨w / 2, ?_⟩
    have hw2 : w = 2 * (w / 2) := by omega
    rw [hw, pow_succ, mul_assoc, ← hw2]
  have hsodd : (3 ^ v * w) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; simp [hwodd]
  obtain ⟨a, ha⟩ : ∃ a, 3 ^ v * w = 2 * a + 1 := ⟨(3 ^ v * w) / 2, by omega⟩
  set K := k + v with hK
  have hu := (u_pos_le k).1
  have h2 := three_pow_add_u k
  -- `3^K + 3^v u = 2^K s`
  have hs : 3 ^ K + 3 ^ v * u k = 2 ^ K * (2 * a + 1) := by
    calc 3 ^ K + 3 ^ v * u k = 3 ^ v * (3 ^ k + u k) := by rw [hK, pow_add]; ring
      _ = 3 ^ v * (2 ^ k * (2 ^ v * w)) := by rw [h2, hw]
      _ = 2 ^ K * (3 ^ v * w) := by rw [hK, pow_add]; ring
      _ = 2 ^ K * (2 * a + 1) := by rw [ha]
  have h3e : 3 * (3 ^ v * u k) < 2 ^ K := by
    have : 3 ^ (v + 1) * u k = 3 * (3 ^ v * u k) := by rw [pow_succ]; ring
    omega
  have he0 : 0 < 3 ^ v * u k := Nat.mul_pos (by positivity) hu
  -- floor at K: `q K = s − 1 = 2a`
  have hqK : q K = 2 * a := by
    unfold q
    apply Nat.div_eq_of_lt_le
    · have : 2 * a * 2 ^ K + 2 ^ K = 3 ^ K + 3 ^ v * u k := by rw [hs]; ring
      omega
    · have : (2 * a + 1) * 2 ^ K = 3 ^ K + 3 ^ v * u k := by rw [hs]; ring
      omega
  -- floor at K+1: `q (K+1) = (3s − 1)/2 = 3a + 1`
  have hqK1 : q (K + 1) = 3 * a + 1 := by
    unfold q
    have e3 : 3 ^ (K + 1) + 3 * (3 ^ v * u k) = (3 * a + 1) * 2 ^ (K + 1) + 2 ^ K := by
      calc 3 ^ (K + 1) + 3 * (3 ^ v * u k) = 3 * (3 ^ K + 3 ^ v * u k) := by ring
        _ = 3 * (2 ^ K * (2 * a + 1)) := by rw [hs]
        _ = (3 * a + 1) * 2 ^ (K + 1) + 2 ^ K := by rw [pow_succ]; ring
    have e4 : (3 * a + 1 + 1) * 2 ^ (K + 1) = (3 * a + 1) * 2 ^ (K + 1) + 2 ^ K + 2 ^ K := by
      rw [pow_succ]; ring
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hqK1, hqK]
  ring

theorem run_exit_digit (k v : ℕ) (h : 3 ^ (v + 1) * u k < 2 ^ (k + v)) (hv : 2 ^ v ∣ m k)
    (hv' : ¬ 2 ^ (v + 1) ∣ m k) : digit (fun n => (q n : ℤ)) (k + v) = 2 := by
  have h := run_exit k v h hv hv'
  simp only [digit]
  omega

/-- The specialization with the stronger premise `3^(v+1) u_k < 2^k`. -/
theorem run_exit_of_lt (k v : ℕ) (h : 3 ^ (v + 1) * u k < 2 ^ k) (hv : 2 ^ v ∣ m k)
    (hv' : ¬ 2 ^ (v + 1) ∣ m k) : 2 * q (k + v + 1) = 3 * q (k + v) + 2 :=
  run_exit k v (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))) hv hv'

/-- A separating test case: `k = 14, v = 2` meets the paper premise
(`3^3 · 1159 = 31293 < 2^16`) but not the stronger one (`31293 ≥ 2^14`). -/
example : u 14 = 1159 ∧ 2 ^ 2 ∣ m 14 ∧ ¬ 2 ^ 3 ∣ m 14 ∧ 3 ^ 3 * u 14 < 2 ^ (14 + 2) ∧
    ¬ 3 ^ 3 * u 14 < 2 ^ 14 ∧ 2 * q 17 = 3 * q 16 + 2 := by
  decide

/-! ## Corollary 5: run starts are lacunary, so few runs below `X` -/

/-- `k` starts a maximal run of Waring failures. -/
def IsRunStart (k : ℕ) : Prop := WaringFails k ∧ (k = 0 ∨ ¬ WaringFails (k - 1))

/-- Successive run starts satisfy `4^k < 3^k'`, i.e. `k' > k·log₃ 4 = (1 + log₃(4/3)) k`. -/
@[blueprint (title := "Corollary 5: Waring failure runs start lacunarily, 4^k < 3^k'")]
theorem runStart_lacunary {k k' : ℕ} (hk : IsRunStart k) (hk' : IsRunStart k') (hlt : k < k') :
    4 ^ k < 3 ^ k' := by
  by_contra hc
  push_neg at hc
  obtain ⟨d, rfl⟩ : ∃ d, k' = k + d := ⟨k' - k, by omega⟩
  have hall := (failure_cluster k d hk.1 hc hk'.1).2 (d - 1) (by omega)
  rcases hk'.2 with h0 | hn
  · omega
  · apply hn
    have : k + d - 1 = k + (d - 1) := by omega
    rw [this]; exact hall

/-- The lacunarity ratio `log₃ 4 ≈ 1.262`. -/
noncomputable def runRatio : ℝ := Real.log 4 / Real.log 3

theorem runStart_pos {k : ℕ} (hk : IsRunStart k) : 1 ≤ k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    exact absurd hk.1 (by simp [WaringFails, q])
  · exact h

theorem runRatio_gt_one : 1 < runRatio := by
  unfold runRatio
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [one_lt_div h3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem runStart_lacunary_real {k k' : ℕ} (hk : IsRunStart k) (hk' : IsRunStart k')
    (hlt : k < k') : (k : ℝ) * runRatio < k' := by
  have h := runStart_lacunary hk hk' hlt
  have hr : ((4 : ℝ) ^ k) < (3 : ℝ) ^ k' := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow, Real.log_pow] at hl
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold runRatio
  rw [← mul_div_assoc, div_lt_iff₀ h3]
  exact hl

theorem runStart_geometric (s : Finset ℕ) (hs : ∀ k ∈ s, IsRunStart k) (hne : s.Nonempty) :
    (s.min' hne : ℝ) * runRatio ^ (s.card - 1) ≤ s.max' hne := by
  revert hs hne
  refine Finset.induction_on_max (motive := fun s => ∀ (hs : ∀ k ∈ s, IsRunStart k)
    (hne : s.Nonempty), (s.min' hne : ℝ) * runRatio ^ (s.card - 1) ≤ s.max' hne) s ?_ ?_
  · intro _ hne; exact absurd hne Finset.not_nonempty_empty
  · intro a t hlt ih hs hne
    by_cases ht0 : t = ∅
    · subst ht0; simp
    · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht0
      have hat : a ∉ t := fun h => lt_irrefl a (hlt a h)
      have hmaxlt : t.max' htne < a := hlt _ (t.max'_mem htne)
      have hmax : (insert a t).max' hne = a := by
        rw [Finset.max'_insert a t htne]; exact max_eq_left hmaxlt.le
      have hmin : (insert a t).min' hne = t.min' htne := by
        rw [Finset.min'_insert a t htne]
        exact min_eq_right ((t.min'_le_max' htne).trans hmaxlt.le)
      rw [hmax, hmin, Finset.card_insert_of_notMem hat]
      have ih' := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk)) htne
      have hcard : 1 ≤ t.card := Finset.card_pos.mpr htne
      have hr : 0 < runRatio := lt_trans one_pos runRatio_gt_one
      have hstep : (t.max' htne : ℝ) * runRatio < a :=
        runStart_lacunary_real (hs _ (Finset.mem_insert_of_mem (t.max'_mem htne)))
          (hs a (Finset.mem_insert_self a t)) hmaxlt
      calc (t.min' htne : ℝ) * runRatio ^ (t.card + 1 - 1)
          = (t.min' htne * runRatio ^ (t.card - 1)) * runRatio := by
            rw [show t.card + 1 - 1 = (t.card - 1) + 1 by omega, pow_succ]; ring
        _ ≤ t.max' htne * runRatio := mul_le_mul_of_nonneg_right ih' hr.le
        _ ≤ a := hstep.le

/-- **Corollary 5 (effective count).**  A set of run starts in `[k₁, X]` has at most
`1 + log(X/k₁)/log(log₃ 4)` elements (`1/log(log₃ 4) ≈ 4.30`). -/
@[blueprint (title := "Corollary 5: at most 1 + 4.30 log(X/k1) Waring failure runs below X")]
theorem runStart_count (s : Finset ℕ) (hs : ∀ k ∈ s, IsRunStart k) (hne : s.Nonempty)
    (X : ℝ) (hX : ∀ k ∈ s, (k : ℝ) ≤ X) :
    (s.card : ℝ) ≤ 1 + Real.log (X / s.min' hne) / Real.log runRatio := by
  have hg := runStart_geometric s hs hne
  have hmin1 : (1 : ℝ) ≤ s.min' hne := by exact_mod_cast runStart_pos (hs _ (s.min'_mem hne))
  have hminpos : (0 : ℝ) < s.min' hne := by linarith
  have hmaxX := hX _ (s.max'_mem hne)
  have hlogr : 0 < Real.log runRatio := Real.log_pos runRatio_gt_one
  have hr : 0 < runRatio := lt_trans one_pos runRatio_gt_one
  have hpowpos : 0 < runRatio ^ (s.card - 1) := by positivity
  have hpow : runRatio ^ (s.card - 1) ≤ X / s.min' hne := by
    rw [le_div_iff₀ hminpos]; linarith
  have hlog := Real.log_le_log hpowpos hpow
  rw [Real.log_pow] at hlog
  have hc : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 := by
    rw [Nat.cast_sub (Finset.card_pos.mpr hne)]; simp
  rw [hc] at hlog
  have : (s.card : ℝ) - 1 ≤ Real.log (X / s.min' hne) / Real.log runRatio := by
    rw [le_div_iff₀ hlogr]; exact hlog
  linarith

/-! ## Prop 2, tails: the real series -/

open Filter Topology

theorem digit_abs_le (ξ : ℝ) (n : ℕ) : |(digit (floorSeq ξ) n : ℝ)| ≤ 2 := by
  obtain ⟨h1, h2⟩ := floorDigit_mem ξ n
  have a : ((-1 : ℤ) : ℝ) ≤ (digit (floorSeq ξ) n : ℝ) := by exact_mod_cast h1
  have b : (digit (floorSeq ξ) n : ℝ) ≤ ((2 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at a b
  rw [abs_le]; constructor <;> linarith

/-- Finite tails: `Σ_{j<N} d_{m+j}(2/3)^j = 3 r_m − (2/3)^N · 3 r_{m+N}`. -/
theorem digit_partial (ξ : ℝ) (m N : ℕ) :
    ∑ j ∈ Finset.range N, (digit (floorSeq ξ) (m + j) : ℝ) * (2 / 3) ^ j
      = 3 * Int.fract (ξ * (3 / 2) ^ m) - (2 / 3) ^ N * (3 * Int.fract (ξ * (3 / 2) ^ (m + N))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, digit_eq_fract, ← add_assoc, pow_succ]
    ring

/-- The tail identity `3 frac(ξ (3/2)^m) = Σ_j d_{m+j} (2/3)^j` (paper Lemma 1(c), real place). -/
@[blueprint (title := "Real tail identity: 3 frac = sum of digits times (2/3)^j")]
theorem digit_tail_hasSum (ξ : ℝ) (m : ℕ) :
    HasSum (fun j : ℕ => (digit (floorSeq ξ) (m + j) : ℝ) * (2 / 3) ^ j)
      (3 * Int.fract (ξ * (3 / 2) ^ m)) := by
  have hgeo : Summable (fun j : ℕ => (2 / 3 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun j : ℕ => ‖(digit (floorSeq ξ) (m + j) : ℝ) * (2 / 3) ^ j‖) := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) (hgeo.mul_left 2)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < (2 / 3) ^ j)]
    exact mul_le_mul_of_nonneg_right (digit_abs_le ξ (m + j)) (by positivity)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  have hg : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N * 3) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 / 3 : ℝ) < 1)).mul_const (3 : ℝ)
  have h0 : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N * (3 * Int.fract (ξ * (3 / 2) ^ (m + N))))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) hg
    have f0 := Int.fract_nonneg (ξ * (3 / 2 : ℝ) ^ (m + N))
    have f1 := Int.fract_lt_one (ξ * (3 / 2 : ℝ) ^ (m + N))
    have hp : (0 : ℝ) < (2 / 3) ^ N := by positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp,
      abs_of_nonneg (by linarith)]
    nlinarith
  have := (tendsto_const_nhds (x := 3 * Int.fract (ξ * (3 / 2) ^ m))).sub h0
  rw [sub_zero] at this
  exact this.congr (fun N => (digit_partial ξ m N).symm)

theorem tail_parity_eq {ξ : ℝ} (hd : ∀ n, digit (floorSeq ξ) n = floorSeq ξ n % 2) (m : ℕ) :
    ∑' j : ℕ, ((floorSeq ξ (m + j) % 2 : ℤ) : ℝ) * (2 / 3) ^ j = 3 * Int.fract (ξ * (3 / 2) ^ m) := by
  rw [← (digit_tail_hasSum ξ m).tsum_eq]
  congr 1; funext j; rw [hd]

/-- Z-numbers are the positive ξ whose digits are their parities and whose parity tails stay
below `3/2`. -/
theorem isZNumber_iff_tails (ξ : ℝ) :
    IsZNumber ξ ↔ 0 < ξ ∧ (∀ n, digit (floorSeq ξ) n = floorSeq ξ n % 2) ∧
      ∀ m, ∑' j : ℕ, ((floorSeq ξ (m + j) % 2 : ℤ) : ℝ) * (2 / 3) ^ j < 3 / 2 := by
  constructor
  · intro h
    have hd := zNumber_ceilingStep h
    refine ⟨h.1, hd, fun m => ?_⟩
    rw [tail_parity_eq hd]; have := h.2 m; linarith
  · rintro ⟨hpos, hd, ht⟩
    refine ⟨hpos, fun n => ?_⟩
    have := ht n; rw [tail_parity_eq hd] at this; linarith

/-- Anti-Z-numbers: the same, with tails at least `3/2`. -/
theorem isAntiZNumber_iff_tails (ξ : ℝ) :
    IsAntiZNumber ξ ↔ 0 < ξ ∧ (∀ n, digit (floorSeq ξ) n = floorSeq ξ n % 2) ∧
      ∀ m, 3 / 2 ≤ ∑' j : ℕ, ((floorSeq ξ (m + j) % 2 : ℤ) : ℝ) * (2 / 3) ^ j := by
  constructor
  · intro h
    have hd := antiZ_ceilingStep h
    refine ⟨h.1, hd, fun m => ?_⟩
    rw [tail_parity_eq hd]; have := h.2 m; linarith
  · rintro ⟨hpos, hd, ht⟩
    refine ⟨hpos, fun n => ?_⟩
    have := ht n; rw [tail_parity_eq hd] at this; linarith

/-- The ceiling map `x ↦ ⌈3x/2⌉` on naturals. -/
def ceilMap (x : ℕ) : ℕ := (3 * x + x % 2) / 2

/-- Parities of the ceiling orbit of `g`. -/
def eps (g n : ℕ) : ℕ := ceilMap^[n] g % 2

/-- `S_m(g) = Σ_j ε_{m+j}(g) (2/3)^j`. -/
noncomputable def tailS (g m : ℕ) : ℝ := ∑' j : ℕ, (eps g (m + j) : ℝ) * (2 / 3) ^ j

/-- Mahler's candidate point `ξ*(g) = g + S_0(g)/3`. -/
noncomputable def xiStar (g : ℕ) : ℝ := g + tailS g 0 / 3

theorem two_mul_ceilMap (x : ℕ) : 2 * ceilMap x = 3 * x + x % 2 := by unfold ceilMap; omega

theorem le_ceilMap (x : ℕ) : x ≤ ceilMap x := by unfold ceilMap; omega

theorem le_iterate_ceilMap (g n : ℕ) : g ≤ ceilMap^[n] g := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_ceilMap _)

theorem eps_le_one (g n : ℕ) : eps g n ≤ 1 := by unfold eps; omega

theorem summable_eps (g m : ℕ) : Summable (fun j : ℕ => (eps g (m + j) : ℝ) * (2 / 3) ^ j) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1))
  have : (eps g (m + j) : ℝ) ≤ 1 := by exact_mod_cast eps_le_one g (m + j)
  have hp : (0 : ℝ) < (2 / 3) ^ j := by positivity
  nlinarith

theorem tailS_succ (g m : ℕ) : tailS g m = eps g m + (2 / 3) * tailS g (m + 1) := by
  unfold tailS
  rw [(summable_eps g m).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [add_zero, pow_zero, mul_one]
  congr 1
  apply tsum_congr; intro j
  rw [show m + (j + 1) = m + 1 + j by ring, pow_succ]; ring

theorem tailS_nonneg (g m : ℕ) : 0 ≤ tailS g m := tsum_nonneg (fun j => by positivity)

theorem tailS_le_three (g m : ℕ) : tailS g m ≤ 3 := by
  unfold tailS
  have hgeo := summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
  calc ∑' j : ℕ, (eps g (m + j) : ℝ) * (2 / 3) ^ j ≤ ∑' j : ℕ, (2 / 3 : ℝ) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) (summable_eps g m) hgeo
        have : (eps g (m + j) : ℝ) ≤ 1 := by exact_mod_cast eps_le_one g (m + j)
        have hp : (0 : ℝ) < (2 / 3) ^ j := by positivity
        nlinarith
    _ = 3 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Prop 2(a): a run of `L` odd ceiling iterates from `x` forces `2^L ∣ x + 1`. -/
theorem odd_run_dvd : ∀ (L x : ℕ), (∀ j < L, ceilMap^[j] x % 2 = 1) → 2 ^ L ∣ x + 1 := by
  intro L
  induction L with
  | zero => intro x _; simp
  | succ L ih =>
    intro x hx
    have hx0 : x % 2 = 1 := by simpa using hx 0 (by omega)
    have hC : ceilMap x + 1 = 3 * ((x + 1) / 2) := by unfold ceilMap; omega
    have h := ih (ceilMap x) (fun j hj => by
      have := hx (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
    rw [hC] at h
    have hcop : Nat.Coprime (2 ^ L) 3 := Nat.Coprime.pow_left L (by norm_num)
    have h' := hcop.dvd_of_dvd_mul_left h
    have e : x + 1 = 2 * ((x + 1) / 2) := by omega
    rw [e, pow_succ']
    exact Nat.mul_dvd_mul_left 2 h'

theorem exists_eps_zero (g m : ℕ) (hg : 1 ≤ g) : ∃ j, eps g (m + j) = 0 := by
  by_contra hc
  push_neg at hc
  have hy : 1 ≤ ceilMap^[m] g := hg.trans (le_iterate_ceilMap g m)
  have hall : ∀ j < ceilMap^[m] g + 1, ceilMap^[j] (ceilMap^[m] g) % 2 = 1 := by
    intro j _
    have := hc j
    unfold eps at this
    rw [add_comm, Function.iterate_add_apply] at this
    omega
  have hd := odd_run_dvd _ _ hall
  have h1 := Nat.le_of_dvd (by omega) hd
  have h2 : ceilMap^[m] g + 1 < 2 ^ (ceilMap^[m] g + 1) := Nat.lt_two_pow_self
  omega

theorem tailS_lt_three (g m : ℕ) (hg : 1 ≤ g) : tailS g m < 3 := by
  obtain ⟨j, hj⟩ := exists_eps_zero g m hg
  unfold tailS
  have hgeo := summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
  calc ∑' i : ℕ, (eps g (m + i) : ℝ) * (2 / 3) ^ i < ∑' i : ℕ, (2 / 3 : ℝ) ^ i := by
        refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ (summable_eps g m) hgeo
        · have : (eps g (m + i) : ℝ) ≤ 1 := by exact_mod_cast eps_le_one g (m + i)
          have hp : (0 : ℝ) < (2 / 3) ^ i := by positivity
          nlinarith
        · rw [hj]; simp
    _ = 3 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

theorem xiStar_mul (g n : ℕ) :
    xiStar g * (3 / 2) ^ n = (ceilMap^[n] g : ℝ) + tailS g n / 3 := by
  induction n with
  | zero => simp [xiStar]
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, Function.iterate_succ_apply', tailS_succ g n]
    have h2 : (2 : ℝ) * (ceilMap (ceilMap^[n] g) : ℝ) = 3 * (ceilMap^[n] g : ℝ) + (eps g n : ℝ) := by
      have := two_mul_ceilMap (ceilMap^[n] g)
      unfold eps
      exact_mod_cast this
    linarith

/-- If the digits are the parities and `⌊ξ⌋ = g`, the integer parts are the ceiling orbit. -/
theorem floorSeq_eq_iterate {ξ : ℝ} (hd : ∀ n, digit (floorSeq ξ) n = floorSeq ξ n % 2) (g : ℕ)
    (h0 : ⌊ξ⌋ = g) (n : ℕ) : floorSeq ξ n = ((ceilMap^[n] g : ℕ) : ℤ) := by
  induction n with
  | zero => simp [floorSeq, h0]
  | succ n ih =>
    have h := hd n
    unfold digit at h
    rw [ih] at h
    rw [Function.iterate_succ_apply']
    have h2 := two_mul_ceilMap (ceilMap^[n] g)
    have : ((2 * ceilMap (ceilMap^[n] g) : ℕ) : ℤ)
        = ((3 * ceilMap^[n] g + ceilMap^[n] g % 2 : ℕ) : ℤ) := by rw [h2]
    push_cast at this
    omega

theorem tailS_eq_fract {ξ : ℝ} (hd : ∀ n, digit (floorSeq ξ) n = floorSeq ξ n % 2) (g : ℕ)
    (h0 : ⌊ξ⌋ = g) (m : ℕ) : tailS g m = 3 * Int.fract (ξ * (3 / 2) ^ m) := by
  rw [← tail_parity_eq hd m]
  unfold tailS eps
  congr 1; funext j
  rw [floorSeq_eq_iterate hd g h0 (m + j)]
  congr 1

/-- **Prop 2(b).**  `ξ*(g)` follows the ceiling orbit of `g`, with fractional parts `S_n/3`. -/
@[blueprint (title := "Mahler's point xi*(g) follows the ceiling orbit with fractional parts S_n/3")]
theorem xiStar_orbit (g n : ℕ) (hg : 1 ≤ g) :
    ⌊xiStar g * (3 / 2) ^ n⌋ = ((ceilMap^[n] g : ℕ) : ℤ) ∧
      Int.fract (xiStar g * (3 / 2) ^ n) = tailS g n / 3 := by
  have hx := xiStar_mul g n
  have h0 := tailS_nonneg g n
  have h3 := tailS_lt_three g n hg
  have hI0 : 0 ≤ tailS g n / 3 := div_nonneg h0 (by norm_num)
  have hI1 : tailS g n / 3 < 1 := by linarith
  rw [hx]
  constructor
  · rw [Int.floor_natCast_add, Int.floor_eq_zero_iff.mpr ⟨hI0, hI1⟩, add_zero]
  · rw [Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨hI0, hI1⟩]

/-- **Prop 2(c), Mahler's (12).**  A Z-number with integer part `g ≥ 1` exists iff every tail
`S_m(g)` is below `3/2`. -/
@[blueprint (title := "Z-number in [g, g+1) iff every tail S_m(g) < 3/2 (Mahler's (12))")]
theorem exists_zNumber_iff (g : ℕ) (hg : 1 ≤ g) :
    (∃ ξ, IsZNumber ξ ∧ ⌊ξ⌋ = g) ↔ ∀ m, tailS g m < 3 / 2 := by
  constructor
  · rintro ⟨ξ, hz, hfl⟩ m
    rw [tailS_eq_fract (zNumber_ceilingStep hz) g hfl m]
    have := hz.2 m; linarith
  · intro ht
    refine ⟨xiStar g, ⟨?_, fun n => ?_⟩, ?_⟩
    · unfold xiStar
      have := tailS_nonneg g 0
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    · rw [(xiStar_orbit g n hg).2]; have := ht n; linarith
    · simpa using (xiStar_orbit g 0 hg).1

/-- **Prop 2(c), dual.**  An anti-Z-number with integer part `g ≥ 1` exists iff every tail is at
least `3/2`. -/
@[blueprint (title := "Anti-Z-number in [g, g+1) iff every tail S_m(g) ≥ 3/2")]
theorem exists_antiZNumber_iff (g : ℕ) (hg : 1 ≤ g) :
    (∃ ξ, IsAntiZNumber ξ ∧ ⌊ξ⌋ = g) ↔ ∀ m, 3 / 2 ≤ tailS g m := by
  constructor
  · rintro ⟨ξ, hz, hfl⟩ m
    rw [tailS_eq_fract (antiZ_ceilingStep hz) g hfl m]
    have := hz.2 m; linarith
  · intro ht
    refine ⟨xiStar g, ⟨?_, fun n => ?_⟩, ?_⟩
    · unfold xiStar
      have := tailS_nonneg g 0
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    · rw [(xiStar_orbit g n hg).2]; have := ht n; linarith
    · simpa using (xiStar_orbit g 0 hg).1

/-- Mahler's (11): a Z-number is the candidate point of its integer part. -/
theorem zNumber_eq_xiStar {ξ : ℝ} (h : IsZNumber ξ) : ξ = xiStar ⌊ξ⌋.toNat := by
  have hd := zNumber_ceilingStep h
  have hnn : 0 ≤ ⌊ξ⌋ := Int.floor_nonneg.mpr h.1.le
  have hfl : ⌊ξ⌋ = ((⌊ξ⌋.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hnn).symm
  have ht := tailS_eq_fract hd _ hfl 0
  unfold xiStar
  rw [ht]
  simp only [pow_zero, mul_one]
  have hc : ((⌊ξ⌋.toNat : ℕ) : ℝ) = (⌊ξ⌋ : ℝ) := by exact_mod_cast hfl.symm
  rw [hc]
  have := Int.floor_add_fract ξ
  linarith

/-! ## Prop 2(f): ceiling-following orbits stay away from the integers -/

theorem dvd_step (L y : ℕ) (h1 : 2 ^ (L + 1) ∣ 2 * y) (h2 : ¬ 2 ^ (L + 1 + 1) ∣ 2 * y) :
    2 ^ L ∣ 3 * y ∧ ¬ 2 ^ (L + 1) ∣ 3 * y := by
  have hy : 2 ^ L ∣ y := by
    rw [pow_succ'] at h1; exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  refine ⟨dvd_mul_of_dvd_right hy 3, fun h => h2 ?_⟩
  have hcop : Nat.Coprime (2 ^ (L + 1)) 3 := Nat.Coprime.pow_left _ (by norm_num)
  have := hcop.dvd_of_dvd_mul_left h
  rw [pow_succ' 2 (L + 1)]; exact Nat.mul_dvd_mul_left 2 this

/-- A run of exactly `L` odd iterates caps the tail: `S_n ≤ 3 − (2/3)^L`. -/
theorem tailS_upper (g : ℕ) : ∀ L n, 2 ^ L ∣ ceilMap^[n] g + 1 →
    ¬ 2 ^ (L + 1) ∣ ceilMap^[n] g + 1 → tailS g n ≤ 3 - (2 / 3 : ℝ) ^ L := by
  intro L
  induction L with
  | zero =>
    intro n _ h1
    have hev : eps g n = 0 := by unfold eps; simp at h1; omega
    rw [tailS_succ, hev]
    have := tailS_le_three g (n + 1)
    simp only [Nat.cast_zero, zero_add, pow_zero]
    linarith
  | succ L ih =>
    intro n h1 h2
    obtain ⟨x, hx⟩ : ∃ x, ceilMap^[n] g = x := ⟨_, rfl⟩
    rw [hx] at h1 h2
    have hodd : x % 2 = 1 := by
      have := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ L + 1)).trans h1; simp at this; omega
    have hxy : x + 1 = 2 * ((x + 1) / 2) := by omega
    have hC : ceilMap x + 1 = 3 * ((x + 1) / 2) := by unfold ceilMap; omega
    rw [hxy] at h1 h2
    obtain ⟨d1, d2⟩ := dvd_step L ((x + 1) / 2) h1 h2
    have hn1 : ceilMap^[n + 1] g + 1 = 3 * ((x + 1) / 2) := by
      rw [Function.iterate_succ_apply', hx, hC]
    have := ih (n + 1) (by rw [hn1]; exact d1) (by rw [hn1]; exact d2)
    have he : eps g n = 1 := by unfold eps; rw [hx]; exact hodd
    rw [tailS_succ, he, pow_succ]
    push_cast
    linarith

/-- A run of exactly `L` even iterates floors the tail: `S_n ≥ (2/3)^L`. -/
theorem tailS_lower (g : ℕ) : ∀ L n, 2 ^ L ∣ ceilMap^[n] g →
    ¬ 2 ^ (L + 1) ∣ ceilMap^[n] g → (2 / 3 : ℝ) ^ L ≤ tailS g n := by
  intro L
  induction L with
  | zero =>
    intro n _ h1
    have hodd : eps g n = 1 := by unfold eps; simp at h1; omega
    rw [tailS_succ, hodd]
    have := tailS_nonneg g (n + 1)
    simp only [Nat.cast_one, pow_zero]
    linarith
  | succ L ih =>
    intro n h1 h2
    obtain ⟨x, hx⟩ : ∃ x, ceilMap^[n] g = x := ⟨_, rfl⟩
    rw [hx] at h1 h2
    have hev : x % 2 = 0 := by
      have := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ L + 1)).trans h1; simp at this; omega
    have hxy : x = 2 * (x / 2) := by omega
    have hC : ceilMap x = 3 * (x / 2) := by unfold ceilMap; omega
    rw [hxy] at h1 h2
    obtain ⟨d1, d2⟩ := dvd_step L (x / 2) h1 h2
    have hn1 : ceilMap^[n + 1] g = 3 * (x / 2) := by
      rw [Function.iterate_succ_apply', hx, hC]
    have := ih (n + 1) (by rw [hn1]; exact d1) (by rw [hn1]; exact d2)
    have he : eps g n = 0 := by unfold eps; rw [hx]; exact hev
    rw [tailS_succ, he, pow_succ]
    push_cast
    linarith

theorem two_pow_rpow_neg (a : ℕ) : ((2 : ℝ) ^ a) ^ (-Real.logb 2 (3 / 2)) = (2 / 3 : ℝ) ^ a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (a : ℝ) * -Real.logb 2 (3 / 2) = Real.logb 2 (3 / 2) * (-(a : ℝ)) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
  norm_num

theorem xiStar_fract_bounds (g n : ℕ) (hg : 1 ≤ g) :
    (1 / 3) * (2 / 3 : ℝ) ^ padicValNat 2 (ceilMap^[n] g) ≤ Int.fract (xiStar g * (3 / 2) ^ n) ∧
      Int.fract (xiStar g * (3 / 2) ^ n) ≤
        1 - (1 / 3) * (2 / 3 : ℝ) ^ padicValNat 2 (ceilMap^[n] g + 1) := by
  have hx1 : 1 ≤ ceilMap^[n] g := hg.trans (le_iterate_ceilMap g n)
  rw [(xiStar_orbit g n hg).2]
  constructor
  · have := tailS_lower g (padicValNat 2 (ceilMap^[n] g)) n pow_padicValNat_dvd
      (pow_succ_padicValNat_not_dvd (by omega))
    linarith
  · have := tailS_upper g (padicValNat 2 (ceilMap^[n] g + 1)) n pow_padicValNat_dvd
      (pow_succ_padicValNat_not_dvd (by omega))
    linarith

/-- **Gap bound.**  `‖ξ*(g)(3/2)^n‖ ≥ (1/3)(g_n + 1)^(−log₂(3/2))`. -/
@[blueprint (title := "Gap bound: Mahler points stay (1/3)(g_n+1)^(-log2(3/2)) from the integers")]
theorem xiStar_gap (g n : ℕ) (hg : 1 ≤ g) :
    (1 / 3) * ((ceilMap^[n] g : ℝ) + 1) ^ (-Real.logb 2 (3 / 2)) ≤
      min (Int.fract (xiStar g * (3 / 2) ^ n)) (1 - Int.fract (xiStar g * (3 / 2) ^ n)) := by
  obtain ⟨hl, hu⟩ := xiStar_fract_bounds g n hg
  have hx1 : 1 ≤ ceilMap^[n] g := hg.trans (le_iterate_ceilMap g n)
  have ha : (2 : ℝ) ^ (padicValNat 2 (ceilMap^[n] g)) ≤ (ceilMap^[n] g : ℝ) + 1 := by
    have := Nat.le_of_dvd (by omega) (pow_padicValNat_dvd (p := 2) (n := ceilMap^[n] g))
    have : ((2 ^ padicValNat 2 (ceilMap^[n] g) : ℕ) : ℝ) ≤ (ceilMap^[n] g : ℝ) := by
      exact_mod_cast this
    push_cast at this; linarith
  have hb : (2 : ℝ) ^ (padicValNat 2 (ceilMap^[n] g + 1)) ≤ (ceilMap^[n] g : ℝ) + 1 := by
    have := Nat.le_of_dvd (by omega) (pow_padicValNat_dvd (p := 2) (n := ceilMap^[n] g + 1))
    exact_mod_cast this
  have hβ : -Real.logb 2 (3 / 2) ≤ 0 := by
    have := Real.logb_pos (b := 2) (x := 3 / 2) (by norm_num) (by norm_num); linarith
  have k1 := Real.rpow_le_rpow_of_nonpos (by positivity) ha hβ
  have k2 := Real.rpow_le_rpow_of_nonpos (by positivity) hb hβ
  rw [two_pow_rpow_neg] at k1 k2
  refine le_min ?_ ?_ <;> linarith

end NormalNumbers.ConjecturePoolMahlerWaring
