/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ThreeRunSwitch

/-!
# Two consecutive periodic runs of `√2`: slope five halves 🔀

A two-run bound with explicit constants.  Runs of `√2`
`p₁`-periodic on `[a, b₁)` and `p₂`-periodic on `[b, c)` with seam `b ≤ b₁ + s` end by
**`2c ≤ 5a + 18(p₁ + p₂ + s) + 24`** (`two_run_five_halves`), whatever `b` is.  `TwoRunSwitch`
gives `c ≤ a + b + O(m)`, which is `3a + O(m)` at the worst admissible `b ≈ 2a`; this file
removes the dependence on `b`.

Common `D = q₁ q₂`, approximants `A, U` of `D 2^x √2` at `a` and `a + k` (`run_scaled`), seam
`B = U - 2^k A` (`|B| ≤ 2^{m+1}`), norms `K₁ = A² - 2D²4^a`, `K₂ = U² - 2D²4^{a+k}`,
`kk = 2^k K₁ + 2AB`, so `K₂ = B² + 2^k kk`.  With `2a = k + r` (caps give `k ≤ 2a` once
`k, a > 2m + O(1)`), the exact identity `kk² - 4B²K₁ = 2^k (2^k K₁² + 4K₁AB + 8B²D²2^r)` holds.
* square case `kk² = 4B²K₁` (`sq_branch`): `B = 0` forces `K₂ = 0` (`norm_ne`); otherwise
  `K₁ = d²` and `sq_exception` with `4d² ≤ 2^a` (from `|K₁| 2^k ≤ 2^{2m+2+a}`) bounds
  `2^a ≤ 2^{2m+4}`;
* non-square case (`nonsq_branch`): `2^k ≤ kk² + 4B²|K₁|`, so `2k ≤ a + 4m + 7`, or
  `|kk| ≳ 2^{k/2}` and `|K₂| ≥ 2^k|kk|/2` gives `3k + 2c ≤ 4(a + k) + 4m + 7`, or `3k ≤ 4m + 7`.
Small `k` closes by `switch_bound` (the uniform-scale `TwoRunSwitch.switch_core`), small `a` by
the two caps.

**Weight.**  Elementary, unconditional; the proof splits on `u ≲ √X` versus `|k| ≳ √u`,
with explicit constants; no novelty claimed.  Two runs only: it excludes NO trio
key by itself.  It is the two-run input for the three-run slope `7/2` (not
formalized here).  `experiments/two_run_five_halves_check.py`: 844626 maximal run pairs of `√2`
below 20000 (`p ≤ 6`, seam `≤ 12`) have `2c - (5a + 18(p₁+p₂+s)) ≤ -35`; a synthetic two-run
string (terminated period-2 run) violates it 164 times (control).
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoRunFiveHalves

open NormalNumbers WindowedBlock TwoRunSwitch ThreeRunSwitch

/-- The two-run switch in the uniform error-scale form: `c ≤ a + b + 4m + 6`. -/
theorem switch_bound {a k c m D : ℕ} {A U : ℤ} (hbc : a + k ≤ c) (hD : 1 ≤ D) (hDm : D ≤ 2 ^ m)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ (a + k) ≤ 2 ^ m * 2 ^ a)
    (eU : |(U : ℝ) - D * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c ≤ 2 ^ m * 2 ^ (a + k)) :
    c ≤ a + (a + k) + 4 * m + 6 := by
  have cc := cap_of hD hDm eU
  have hBb := seam_bound (x := a) (k := k) (y := c) hbc eA eU
  have hDt : D < 2 ^ (m + 1) := lt_of_le_of_lt hDm (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have happ : |(U : ℝ) - D * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c < 2 ^ (m + 1) * 2 ^ (a + k) := by
    have : (2 : ℝ) ^ m * 2 ^ (a + k) < 2 ^ (m + 1) * 2 ^ (a + k) := by
      rw [pow_succ]
      have := pow_pos (show (0 : ℝ) < 2 by norm_num) m
      have := pow_pos (show (0 : ℝ) < 2 by norm_num) (a + k)
      nlinarith
    linarith
  have hBM : |U - 2 ^ k * A| ≤ ((2 ^ (m + 1) : ℕ) : ℤ) := by push_cast; exact hBb
  rcases switch_core (a := a) (k := k) (c := c) (t := m + 1) (M := 2 ^ (m + 1))
      (A := A) (R := U) (B := U - 2 ^ k * A) hbc hD hDt (by ring) hBM happ with h | h | h
  · omega
  · rw [show 2 * (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 3) by ring] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
    omega
  · rw [show 2 ^ (m + 1) * (3 * 2 ^ (m + 1) + 2 ^ (m + 1)) = 2 ^ (2 * m + 4) by ring] at h
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
    omega

/-- `|P| ≤ 3·2^m 2^x` gives the strict natural bound used by `sq_exception`. -/
theorem natAbs_lt {m x : ℕ} {P : ℤ} (h : |P| ≤ 3 * 2 ^ m * 2 ^ x) :
    P.natAbs < 3 * 2 ^ (m + 1) * 2 ^ x := by
  have h1 : ((P.natAbs : ℕ) : ℤ) = |P| := Int.natCast_natAbs P
  have h2 : (3 : ℤ) * 2 ^ m * 2 ^ x < 3 * 2 ^ (m + 1) * 2 ^ x := by
    rw [pow_succ]
    have := pow_pos (show (0 : ℤ) < 2 by norm_num) m
    have := pow_pos (show (0 : ℤ) < 2 by norm_num) x
    nlinarith
  have : ((P.natAbs : ℕ) : ℤ) < ((3 * 2 ^ (m + 1) * 2 ^ x : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

/-- `2^x ≤ 2^y → x ≤ y` over `ℤ`. -/
theorem exp_le {x y : ℕ} (h : (2 : ℤ) ^ x ≤ 2 ^ y) : x ≤ y := by
  have : 2 ^ x ≤ 2 ^ y := by exact_mod_cast h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- Square branch of the five-halves switch: `kk² = 4B²K₁` is impossible once `a > 2m+4`. -/
theorem sq_branch {a k m D : ℕ} {A B K1 K2 kk : ℤ} (hD : 1 ≤ D) (ha : ¬ a ≤ 2 * m + 4)
    (hAabs : |A| ≤ 3 * 2 ^ m * 2 ^ a) (hK1d : A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2 = K1)
    (hK1k : |K1| * 2 ^ k ≤ 2 ^ (2 * m + 2 + a)) (hkm : (2 : ℤ) ^ (2 * m + 4) ≤ 2 ^ k)
    (iK2 : K2 = B ^ 2 + 2 ^ k * kk) (hK2ne : K2 ≠ 0) (hZ : kk ^ 2 - 4 * B ^ 2 * K1 = 0) :
    False := by
  by_cases hB0 : B = 0
  · rw [hB0] at hZ iK2
    have : kk = 0 := by nlinarith
    rw [this] at iK2; exact hK2ne (by rw [iK2]; ring)
  have hdvd : (2 * B) ^ 2 ∣ kk ^ 2 := ⟨K1, by linear_combination hZ⟩
  obtain ⟨d, hd⟩ := (Int.pow_dvd_pow_iff (by norm_num)).1 hdvd
  have hKd : K1 = d ^ 2 := by
    have h1 : (2 * B) ^ 2 * K1 = (2 * B) ^ 2 * d ^ 2 := by rw [hd] at hZ; linear_combination -hZ
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hB0)) h1
  have hAn : A.natAbs < 3 * 2 ^ (m + 1) * 2 ^ a := natAbs_lt hAabs
  have hsq : A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2 = d ^ 2 := by rw [hK1d, hKd]
  have hdn : |d| ≤ ((d.natAbs : ℕ) : ℤ) := by rw [Int.natCast_natAbs]
  have hex := sq_exception (t := m + 1) (M := d.natAbs) hD hsq hdn hAn
  -- `4d² ≤ 2^a` because `k ≥ 2m + 4`
  have hd4 : 4 * d ^ 2 ≤ 2 ^ a := by
    rw [hKd, abs_of_nonneg (sq_nonneg d)] at hK1k
    have : d ^ 2 * 2 ^ (2 * m + 4) ≤ 2 ^ (2 * m + 2 + a) :=
      (mul_le_mul_of_nonneg_left hkm (sq_nonneg d)).trans hK1k
    have e : (2 : ℤ) ^ (2 * m + 4) = 4 * 2 ^ (2 * m + 2) := by ring
    rw [e, show (2 : ℤ) ^ (2 * m + 2 + a) = 2 ^ (2 * m + 2) * 2 ^ a by ring] at this
    have h' : 4 * d ^ 2 * 2 ^ (2 * m + 2) ≤ 2 ^ a * 2 ^ (2 * m + 2) := by
      calc 4 * d ^ 2 * 2 ^ (2 * m + 2) = d ^ 2 * (4 * 2 ^ (2 * m + 2)) := by ring
        _ ≤ 2 ^ (2 * m + 2) * 2 ^ a := this
        _ = 2 ^ a * 2 ^ (2 * m + 2) := by ring
    exact le_of_mul_le_mul_right h' (by positivity)
  have hn2 : ((d.natAbs : ℕ) : ℤ) ^ 2 = d ^ 2 := Int.natAbs_sq d
  generalize hnd : d.natAbs = n at hex hn2
  have hexZ : (2 : ℤ) ^ a ≤ n * (3 * 2 ^ (m + 1) + n) := by exact_mod_cast hex
  have h8 : (2 : ℤ) ^ a ≤ 8 * 2 ^ m * n := by
    rw [pow_succ] at hexZ
    have e : (n : ℤ) * (3 * (2 ^ m * 2) + n) = 6 * (2 ^ m * n) + (n : ℤ) ^ 2 := by ring
    rw [e] at hexZ
    linarith
  have hsq2 : (2 : ℤ) ^ a * 2 ^ a ≤ 64 * (2 ^ m * 2 ^ m) * (n : ℤ) ^ 2 := by
    have := mul_le_mul h8 h8 (by positivity) (by positivity)
    linarith [show (8 : ℤ) * 2 ^ m * n * (8 * 2 ^ m * n) = 64 * (2 ^ m * 2 ^ m) * (n : ℤ) ^ 2 by ring]
  have hfin : (2 : ℤ) ^ a * 2 ^ a ≤ 2 ^ (2 * m + 4) * 2 ^ a := by
    have h1 : 64 * (2 ^ m * 2 ^ m) * (n : ℤ) ^ 2 * 4 ≤ 64 * (2 ^ m * 2 ^ m) * 2 ^ a := by
      rw [hn2]
      have := mul_le_mul_of_nonneg_left hd4 (show (0 : ℤ) ≤ 64 * (2 ^ m * 2 ^ m) by positivity)
      linarith
    have e : (2 : ℤ) ^ (2 * m + 4) * 2 ^ a = 16 * (2 ^ m * 2 ^ m) * 2 ^ a := by ring
    rw [e]; linarith
  have := exp_le (le_of_mul_le_mul_right hfin (by positivity))
  exact ha (by omega)

/-- Non-square branch: `2^k` divides the nonzero `kk² - 4B²K₁`, three exponent outcomes. -/
theorem nonsq_branch {a k c m D r : ℕ} {A B K1 K2 kk : ℤ}
    (hZ : ¬ kk ^ 2 - 4 * B ^ 2 * K1 = 0)
    (iZ : kk ^ 2 - 4 * B ^ 2 * K1 =
      2 ^ k * (2 ^ k * K1 ^ 2 + 4 * K1 * A * B + 8 * B ^ 2 * D ^ 2 * 2 ^ r))
    (iK2 : K2 = B ^ 2 + 2 ^ k * kk) (hK2 : |K2| * 2 ^ c ≤ 2 ^ (2 * m + 2 + 2 * (a + k)))
    (hB2 : B ^ 2 ≤ 2 ^ (2 * m + 2)) (hK1k : |K1| * 2 ^ k ≤ 2 ^ (2 * m + 2 + a)) :
    2 * k ≤ 4 * m + 7 + a ∨ 3 * k + 2 * c ≤ 4 * m + 7 + 4 * (a + k) ∨ 3 * k ≤ 4 * m + 7 := by
  have hk0 : (0 : ℤ) < 2 ^ k := by positivity
  have hq0 : 2 ^ k * K1 ^ 2 + 4 * K1 * A * B + 8 * B ^ 2 * D ^ 2 * 2 ^ r ≠ 0 := by
    intro h0; apply hZ; rw [iZ, h0, mul_zero]
  have hu : (2 : ℤ) ^ k ≤ |kk ^ 2 - 4 * B ^ 2 * K1| := by
    rw [iZ, abs_mul, abs_of_pos hk0]
    exact le_mul_of_one_le_right hk0.le (Int.one_le_abs hq0)
  have hZup : |kk ^ 2 - 4 * B ^ 2 * K1| ≤ kk ^ 2 + 4 * B ^ 2 * |K1| := by
    have := abs_sub (kk ^ 2) (4 * B ^ 2 * K1)
    rw [abs_of_nonneg (sq_nonneg kk), abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 4 * B ^ 2)]
      at this
    exact this
  have hBK : 4 * B ^ 2 * |K1| * 2 ^ k ≤ 2 ^ (4 * m + 6 + a) := by
    have h1 := mul_le_mul_of_nonneg_left hK1k (show (0 : ℤ) ≤ 4 * B ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hB2 (show (0 : ℤ) ≤ 4 * 2 ^ (2 * m + 2 + a) by positivity)
    calc 4 * B ^ 2 * |K1| * 2 ^ k = 4 * B ^ 2 * (|K1| * 2 ^ k) := by ring
      _ ≤ 4 * B ^ 2 * 2 ^ (2 * m + 2 + a) := h1
      _ = B ^ 2 * (4 * 2 ^ (2 * m + 2 + a)) := by ring
      _ ≤ 2 ^ (2 * m + 2) * (4 * 2 ^ (2 * m + 2 + a)) := h2
      _ = 2 ^ (4 * m + 6 + a) := by ring
  have huu : (2 : ℤ) ^ k * 2 ^ k ≤ kk ^ 2 * 2 ^ k + 2 ^ (4 * m + 6 + a) := by
    have h1 := mul_le_mul_of_nonneg_right (hu.trans hZup) hk0.le
    calc (2 : ℤ) ^ k * 2 ^ k ≤ (kk ^ 2 + 4 * B ^ 2 * |K1|) * 2 ^ k := h1
      _ = kk ^ 2 * 2 ^ k + 4 * B ^ 2 * |K1| * 2 ^ k := by ring
      _ ≤ kk ^ 2 * 2 ^ k + 2 ^ (4 * m + 6 + a) := by linarith
  by_cases hi : (2 : ℤ) ^ k * 2 ^ k ≤ 2 * 2 ^ (4 * m + 6 + a)
  · rw [← pow_add, show 2 * 2 ^ (4 * m + 6 + a) = (2 : ℤ) ^ (4 * m + 7 + a) by ring] at hi
    have := exp_le hi
    omega
  · push Not at hi
    have hkk2 : (2 : ℤ) ^ k ≤ 2 * kk ^ 2 := by
      have : (2 : ℤ) ^ k * 2 ^ k ≤ 2 * kk ^ 2 * 2 ^ k := by linarith
      exact le_of_mul_le_mul_right this hk0
    by_cases hj : (2 : ℤ) ^ (2 * m + 3) ≤ 2 ^ k * |kk|
    · -- `|K₂| ≥ 2^k |kk| / 2`
      have hK2low : 2 ^ k * |kk| ≤ 2 * |K2| := by
        have h1 := abs_sub (2 ^ k * kk) (-(B ^ 2))
        rw [sub_neg_eq_add, abs_neg, abs_of_nonneg (sq_nonneg B), abs_mul, abs_of_pos hk0] at h1
        rw [iK2]
        have e : (2 : ℤ) ^ (2 * m + 3) = 2 * 2 ^ (2 * m + 2) := by ring
        have h2 : |2 ^ k * kk| ≤ |B ^ 2 + 2 ^ k * kk| + B ^ 2 := by
          have := abs_sub (B ^ 2 + 2 ^ k * kk) (B ^ 2)
          rw [show B ^ 2 + 2 ^ k * kk - B ^ 2 = 2 ^ k * kk by ring, abs_of_nonneg (sq_nonneg B)]
            at this
          exact this
        rw [abs_mul, abs_of_pos hk0] at h2
        linarith
      have h1 : 2 ^ k * |kk| * 2 ^ c ≤ 2 ^ (2 * m + 3 + 2 * (a + k)) := by
        have := mul_le_mul_of_nonneg_right hK2low (show (0 : ℤ) ≤ 2 ^ c by positivity)
        have e : (2 : ℤ) ^ (2 * m + 3 + 2 * (a + k)) = 2 * 2 ^ (2 * m + 2 + 2 * (a + k)) := by ring
        rw [e]; linarith
      have h2 : (2 ^ k * |kk| * 2 ^ c) * (2 ^ k * |kk| * 2 ^ c) ≤
          2 ^ (2 * m + 3 + 2 * (a + k)) * 2 ^ (2 * m + 3 + 2 * (a + k)) :=
        mul_le_mul h1 h1 (by positivity) (by positivity)
      have h3 : (2 : ℤ) ^ k * (2 ^ k * 2 ^ k * 2 ^ c * 2 ^ c) ≤
          2 * kk ^ 2 * (2 ^ k * 2 ^ k * 2 ^ c * 2 ^ c) :=
        mul_le_mul_of_nonneg_right hkk2 (by positivity)
      have h4 : (2 : ℤ) ^ (3 * k + 2 * c) ≤ 2 ^ (4 * m + 7 + 4 * (a + k)) := by
        have e1 : (2 : ℤ) ^ (3 * k + 2 * c) = 2 ^ k * (2 ^ k * 2 ^ k * 2 ^ c * 2 ^ c) := by ring
        have e2 : (2 : ℤ) ^ (4 * m + 7 + 4 * (a + k)) =
            2 * (2 ^ (2 * m + 3 + 2 * (a + k)) * 2 ^ (2 * m + 3 + 2 * (a + k))) := by ring
        have e3 : (2 ^ k * |kk| * 2 ^ c) * (2 ^ k * |kk| * 2 ^ c) =
            kk ^ 2 * (2 ^ k * 2 ^ k * 2 ^ c * 2 ^ c) := by
          rw [show kk ^ 2 = |kk| ^ 2 from (sq_abs kk).symm]; ring
        rw [e1, e2]; rw [e3] at h2; linarith
      have := exp_le h4
      omega
    · push Not at hj
      have h1 : (2 : ℤ) ^ k * 2 ^ k * kk ^ 2 < 2 ^ (2 * m + 3) * 2 ^ (2 * m + 3) := by
        have e : (2 : ℤ) ^ k * 2 ^ k * kk ^ 2 = (2 ^ k * |kk|) * (2 ^ k * |kk|) := by
          rw [show kk ^ 2 = |kk| ^ 2 from (sq_abs kk).symm]; ring
        rw [e]; exact mul_self_lt_mul_self (by positivity) hj
      have h2 : (2 : ℤ) ^ k * (2 ^ k * 2 ^ k) ≤ 2 * kk ^ 2 * (2 ^ k * 2 ^ k) :=
        mul_le_mul_of_nonneg_right hkk2 (by positivity)
      have h3 : (2 : ℤ) ^ (3 * k) ≤ 2 ^ (4 * m + 7) := by
        have e1 : (2 : ℤ) ^ (3 * k) = 2 ^ k * (2 ^ k * 2 ^ k) := by ring
        have e2 : (2 : ℤ) ^ (4 * m + 7) = 2 * (2 ^ (2 * m + 3) * 2 ^ (2 * m + 3)) := by ring
        rw [e1, e2]
        calc (2 : ℤ) ^ k * (2 ^ k * 2 ^ k) ≤ 2 * kk ^ 2 * (2 ^ k * 2 ^ k) := h2
          _ = 2 * (2 ^ k * 2 ^ k * kk ^ 2) := by ring
          _ ≤ 2 * (2 ^ (2 * m + 3) * 2 ^ (2 * m + 3)) := by linarith
      have := exp_le h3
      omega

/-- **Two runs, slope five halves** (abstract form): `2c ≤ 5a + 18m + 24`. -/
theorem five_halves_core {a k c m D : ℕ} {A U : ℤ} (hbc : a + k ≤ c) (hD : 1 ≤ D)
    (hDm : D ≤ 2 ^ m)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ (a + k) ≤ 2 ^ m * 2 ^ a)
    (eU : |(U : ℝ) - D * 2 ^ (a + k) * Real.sqrt 2| * 2 ^ c ≤ 2 ^ m * 2 ^ (a + k)) :
    2 * c ≤ 5 * a + 18 * m + 24 := by
  have cb := cap_of hD hDm eA
  have cc := cap_of hD hDm eU
  have hsw := switch_bound hbc hD hDm eA eU
  by_cases hk : k ≤ 2 * m + 3
  · omega
  by_cases ha : a ≤ 2 * m + 4
  · omega
  obtain ⟨r, hr⟩ : ∃ r, 2 * a = k + r := ⟨2 * a - k, by omega⟩
  have hBb := seam_bound (x := a) (k := k) (y := c) hbc eA eU
  have hK1 := norm_bound hDm (by omega : a ≤ a + k) eA
  have hK2 := norm_bound hDm hbc eU
  have hAabs := abs_le_of hDm (by omega : a ≤ a + k) eA
  generalize hBd : U - 2 ^ k * A = B at hBb
  have hU : U = 2 ^ k * A + B := by rw [← hBd]; ring
  have iK2 : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k)) ^ 2 =
      B ^ 2 + 2 ^ k * (2 ^ k * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) + 2 * A * B) := by
    rw [hU]; ring
  have iZ : (2 ^ k * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) + 2 * A * B) ^ 2 -
      4 * B ^ 2 * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) =
      2 ^ k * (2 ^ k * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) ^ 2 +
        4 * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) * A * B + 8 * B ^ 2 * D ^ 2 * 2 ^ r) := by
    have : (2 : ℤ) ^ a * 2 ^ a = 2 ^ k * 2 ^ r := by rw [← pow_add, ← pow_add]; congr 1; omega
    linear_combination (8 * (B : ℤ) ^ 2 * D ^ 2) * this
  have hK2ne : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k)) ^ 2 ≠ 0 := norm_ne U hD
  generalize hK1d : A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2 = K1 at hK1 iK2 iZ
  generalize hK2d : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k)) ^ 2 = K2 at hK2 iK2 hK2ne
  generalize hkkd : 2 ^ k * K1 + 2 * A * B = kk at iK2 iZ
  have hB2 : B ^ 2 ≤ 2 ^ (2 * m + 2) := by
    rw [← sq_abs, show (2 : ℤ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hBb 2
  have hK1k : |K1| * 2 ^ k ≤ 2 ^ (2 * m + 2 + a) := by
    have e : (2 : ℤ) ^ (2 * m + 2 + 2 * a) = 2 ^ (2 * m + 2 + a) * 2 ^ a := by ring
    rw [e, pow_add] at hK1
    have : |K1| * 2 ^ k * 2 ^ a ≤ 2 ^ (2 * m + 2 + a) * 2 ^ a := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have hkm : (2 : ℤ) ^ (2 * m + 4) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hZ : kk ^ 2 - 4 * B ^ 2 * K1 = 0
  · exact (sq_branch hD ha hAabs hK1d hK1k hkm iK2 hK2ne hZ).elim
  · have := nonsq_branch hZ iZ iK2 hK2 hB2 hK1k
    omega

/-- **Two periodic runs of `√2`, slope five halves**: runs `p₁`-periodic on `[a, b₁)` and
`p₂`-periodic on `[b, c)` with seam `b ≤ b₁ + s` end by `2c ≤ 5a + 18(p₁ + p₂ + s) + 24`. -/
theorem two_run_five_halves {p1 p2 a b1 b c s : ℕ} (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (h1 : a + p1 ≤ b1) (h2 : b + p2 ≤ c) (hab : a ≤ b) (hs : b ≤ b1 + s)
    (per1 : PeriodicOn (Real.sqrt 2) p1 a b1) (per2 : PeriodicOn (Real.sqrt 2) p2 b c) :
    2 * c ≤ 5 * a + 18 * (p1 + p2 + s) + 24 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  obtain ⟨P1, hP1⟩ := periodicOn_approx h1 per1
  obtain ⟨P2, hP2⟩ := periodicOn_approx h2 per2
  have e1 := approx_mul (by omega) hP1
  have e2 := approx_mul (by omega) hP2
  obtain ⟨q1, hq1r, hq1, hq1t⟩ := q_of p1 hp1
  obtain ⟨q2, hq2r, hq2, hq2t⟩ := q_of p2 hp2
  have eA := run_scaled (z := a + k) (s := s) hq1r hq2t.le hs e1
  have eU := run_scaled (z := c) (s := s) hq2r hq1t.le (by omega) e2
  rw [show q2 * q1 = q1 * q2 by ring, show p2 + p1 + s = p1 + p2 + s by ring] at eU
  have hD : 1 ≤ q1 * q2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hDm : q1 * q2 ≤ 2 ^ (p1 + p2 + s) := by
    calc q1 * q2 ≤ 2 ^ p1 * 2 ^ p2 := Nat.mul_le_mul hq1t.le hq2t.le
      _ = 2 ^ (p1 + p2) := by ring
      _ ≤ 2 ^ (p1 + p2 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact five_halves_core (by omega) hD hDm eA eU

end NormalNumbers.SqrtTwoRoutes.TwoRunFiveHalves
