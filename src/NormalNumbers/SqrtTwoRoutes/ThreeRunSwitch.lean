/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TwoRunSwitch

/-!
# Three consecutive periodic runs of `√2`: leading slope four 🔀🔀

A three-run bound with explicit constants.  Runs of `√2`
`p₁`-periodic on `[a, b₁)`, `p₂`-periodic on `[b, c₁)`, `p₃`-periodic on `[c, E)` with seams
`b ≤ b₁ + s`, `c ≤ c₁ + s` end by **`E ≤ 4a + 18(p₁ + p₂ + p₃ + s) + 32`** (`three_run_switch`).
Chaining the one-run cap three times gives `8a`; `TwoRunSwitch` alone gives `5a`.

Common `D = ∏(2^{pᵢ} - 1)`; approximants `A, U, R` of `D 2^x √2` at `a, b = a + k₁, c = b + k₂`
(`run_scaled`), seam integers `B = U - 2^{k₁} A`, `C = R - 2^{k₂} U` of size `≤ 2^{m+1}`
(`seam_bound`), norms `K₂, K₃`.  Exact identities: `K₃ - C² = 2^{k₂} V` with `V = 2^{k₂} K₂ + 2UC`,
`V - 2BC = 2^{k₂} K₂ + 2^{k₁+1} A C`, `K₂ - B² = 2^{k₁} k`.
* generic `V ≠ 2BC`: `2^{min(k₁,k₂)}` divides the nonzero `V - 2BC`, so `|K₃| ≳ 2^{k₂ + min}` and
  `E ≤ b + c - min(k₁, k₂) + O(m)`, which is `≤ 4a + O(m)` in both orders (with the switch and caps);
* exceptional `V = 2BC`: `C = 0` is impossible (`norm_ne`); `k = 0` is the square case
  (`sq_exception`, `b` bounded); otherwise `k₂ kk + 2CD 2^a √2` is tiny and Liouville (`liou`)
  gives `c ≤ 2a + O(m)` (`exc_small` for `k₂ ≤ a`, `exc_big` for `k₂ > a`, where first
  `k₂ ≤ a + 2m + 4`).

**Weight.**  Elementary, unconditional; the case `k₂ > a` uses an extra bound on the
excess `k₂ - a`; no novelty claimed.  For the trio's depth-three keys
(seams `≤ 15`, summed periods `≤ 7` per a resource count, NOT re-verified
here; so `m ≤ 22` and first entry `a ≤ N + 15`) this would give `E ≤ 4N + 488`: leading slope FOUR, but the constant is far above `+65`, so NO new key is excluded
by this file.  The strict-slope `7/2` refinement (not formalized here) is what could
make a finite bridge (`TrioIntercepts.three_cover`, `N ≤ 65536`) reach the original window.
`experiments/three_run_switch_check.py`: 5245326 run triples of `√2` below 20000 satisfy it (max
`E - 4a = 31`); a synthetic three-run string violates it (control).
-/

namespace NormalNumbers.SqrtTwoRoutes.ThreeRunSwitch

open NormalNumbers WindowedBlock TwoRunSwitch

/-- Liouville for `√2` in product form: `x = k + n√2`, `n ≠ 0`, has `|x| (|x| + 3|n|) ≥ 1`. -/
theorem liou (k n : ℤ) (hn : n ≠ 0) :
    1 ≤ |(k : ℝ) + n * Real.sqrt 2| * (|(k : ℝ) + n * Real.sqrt 2| + 3 * |(n : ℝ)|) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2a : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hne : k ^ 2 - 2 * n ^ 2 ≠ 0 := by
    intro h0
    apply norm_ne (x := 0) (D := n.natAbs) k (Int.natAbs_pos.2 hn)
    have : ((n.natAbs : ℕ) : ℤ) ^ 2 = n ^ 2 := Int.natAbs_sq n
    rw [pow_zero, one_pow, mul_one, this]; exact h0
  have h1 : (1 : ℝ) ≤ |((k ^ 2 - 2 * n ^ 2 : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    rw [← Int.cast_abs]; exact_mod_cast this
  have hfac : ((k ^ 2 - 2 * n ^ 2 : ℤ) : ℝ) =
      ((k : ℝ) + n * Real.sqrt 2) * ((k : ℝ) - n * Real.sqrt 2) := by
    push_cast; linear_combination ((n : ℝ) ^ 2) * s2
  rw [hfac, abs_mul] at h1
  have h2 : |(k : ℝ) - n * Real.sqrt 2| ≤ |(k : ℝ) + n * Real.sqrt 2| + 3 * |(n : ℝ)| := by
    have e : (k : ℝ) - n * Real.sqrt 2 = ((k : ℝ) + n * Real.sqrt 2) - 2 * Real.sqrt 2 * n := by ring
    rw [e]
    have h3 := abs_sub ((k : ℝ) + n * Real.sqrt 2) (2 * Real.sqrt 2 * n)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)] at h3
    have h4 : 2 * Real.sqrt 2 * |(n : ℝ)| ≤ 3 * |(n : ℝ)| := by
      have := abs_nonneg (n : ℝ); nlinarith
    linarith
  calc (1 : ℝ) ≤ |(k : ℝ) + n * Real.sqrt 2| * |(k : ℝ) - n * Real.sqrt 2| := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

/-- **One run, Liouville cap**: an approximation `|A - D 2^x √2| 2^y ≤ 2^m 2^x` has
`y ≤ 2x + 2m + 2`. -/
theorem cap_of {x y m D : ℕ} {A : ℤ} (hD : 1 ≤ D) (hDm : D ≤ 2 ^ m)
    (h : |(A : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ x) :
    y ≤ 2 * x + 2 * m + 2 := by
  rcases lt_or_ge y x with hyx | hyx
  · omega
  have hpos : 0 < D * 2 ^ x := by positivity
  have hl := liou A (-((D * 2 ^ x : ℕ) : ℤ)) (by omega)
  have heq : (A : ℝ) + (((-((D * 2 ^ x : ℕ) : ℤ)) : ℤ) : ℝ) * Real.sqrt 2 =
      A - D * 2 ^ x * Real.sqrt 2 := by push_cast; ring
  have hn : |((((-((D * 2 ^ x : ℕ) : ℤ)) : ℤ)) : ℝ)| = D * 2 ^ x := by
    push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [heq, hn] at hl
  generalize he : (A : ℝ) - D * 2 ^ x * Real.sqrt 2 = e at h hl
  have hy0 : (0 : ℝ) < 2 ^ y := by positivity
  have hxy : (2 : ℝ) ^ x ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hyx
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hDR : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hDm
  have hx1 : (1 : ℝ) ≤ 2 ^ x := one_le_pow₀ (by norm_num)
  have he1 : |e| ≤ 2 ^ m := by
    have : |e| * 2 ^ y ≤ 2 ^ m * 2 ^ y := h.trans (mul_le_mul_of_nonneg_left hxy hm0.le)
    exact le_of_mul_le_mul_right this hy0
  have hsum : |e| + 3 * (D * 2 ^ x) ≤ 4 * 2 ^ m * 2 ^ x := by
    have h5 := mul_le_mul_of_nonneg_right hDR (show (0 : ℝ) ≤ 2 ^ x by positivity)
    have h6 := mul_le_mul_of_nonneg_left hx1 hm0.le
    linarith
  have key : (2 : ℝ) ^ y ≤ 2 ^ (2 * x + 2 * m + 2) := by
    calc (2 : ℝ) ^ y = 1 * 2 ^ y := by ring
      _ ≤ |e| * (|e| + 3 * (D * 2 ^ x)) * 2 ^ y := mul_le_mul_of_nonneg_right hl hy0.le
      _ = (|e| * 2 ^ y) * (|e| + 3 * (D * 2 ^ x)) := by ring
      _ ≤ (2 ^ m * 2 ^ x) * (4 * 2 ^ m * 2 ^ x) :=
          mul_le_mul h hsum (by positivity) (by positivity)
      _ = 2 ^ (2 * x + 2 * m + 2) := by ring
  have : 2 ^ y ≤ 2 ^ (2 * x + 2 * m + 2) := by exact_mod_cast key
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- **The seam integer is bounded**: consecutive approximations at `x` and `x + k` differ, after
scaling, by an integer of size at most `2^{m+1}`. -/
theorem seam_bound {x k y m D : ℕ} {P Q : ℤ} (hy : x + k ≤ y)
    (h1 : |(P : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ (x + k) ≤ 2 ^ m * 2 ^ x)
    (h2 : |(Q : ℝ) - D * 2 ^ (x + k) * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ (x + k)) :
    |Q - 2 ^ k * P| ≤ 2 ^ (m + 1) := by
  have hx0 : (0 : ℝ) < 2 ^ x := by positivity
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hy0 : (0 : ℝ) < 2 ^ y := by positivity
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hpow : (2 : ℝ) ^ (x + k) = 2 ^ x * 2 ^ k := pow_add _ _ _
  have hxy : (2 : ℝ) ^ (x + k) ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hy
  generalize hp : (P : ℝ) - D * 2 ^ x * Real.sqrt 2 = p at h1
  generalize hq : (Q : ℝ) - D * 2 ^ (x + k) * Real.sqrt 2 = q at h2
  have hq1 : |q| ≤ 2 ^ m := by
    have : |q| * 2 ^ y ≤ 2 ^ m * 2 ^ y := h2.trans (mul_le_mul_of_nonneg_left hxy hm0.le)
    exact le_of_mul_le_mul_right this hy0
  have hp1 : 2 ^ k * |p| ≤ 2 ^ m := by
    rw [hpow] at h1
    have : (2 ^ k * |p|) * 2 ^ x ≤ 2 ^ m * 2 ^ x := by linarith
    exact le_of_mul_le_mul_right this hx0
  have hid : ((Q - 2 ^ k * P : ℤ) : ℝ) = q - 2 ^ k * p := by
    push_cast; rw [← hp, ← hq, hpow]; ring
  have hr : |((Q - 2 ^ k * P : ℤ) : ℝ)| ≤ 2 ^ (m + 1) := by
    rw [hid]
    have h3 := abs_sub q (2 ^ k * p)
    rw [abs_mul, abs_of_pos hk0] at h3
    rw [pow_succ]; linarith
  have : ((|Q - 2 ^ k * P| : ℤ) : ℝ) ≤ ((2 ^ (m + 1) : ℤ) : ℝ) := by
    push_cast; push_cast at hr; exact hr
  exact_mod_cast this

/-- **The norm is small at a long run**: `|P² - 2D²4^x| 2^y ≤ 2^{2m+2+2x}`. -/
theorem norm_bound {x y m D : ℕ} {P : ℤ} (hDm : D ≤ 2 ^ m) (hxy : x ≤ y)
    (h : |(P : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ x) :
    |P ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2| * 2 ^ y ≤ 2 ^ (2 * m + 2 + 2 * x) := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2a : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hy0 : (0 : ℝ) < 2 ^ y := by positivity
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hx0 : (0 : ℝ) < 2 ^ x := by positivity
  have hx1 : (1 : ℝ) ≤ 2 ^ x := one_le_pow₀ (by norm_num)
  have hxy' : (2 : ℝ) ^ x ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hxy
  have hDR : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hDm
  have hPe : (P : ℝ) = ((P : ℝ) - D * 2 ^ x * Real.sqrt 2) + D * 2 ^ x * Real.sqrt 2 := by ring
  have hK : ((P ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2 : ℤ) : ℝ) =
      ((P : ℝ) - D * 2 ^ x * Real.sqrt 2) * (((P : ℝ) - D * 2 ^ x * Real.sqrt 2) +
        2 * D * 2 ^ x * Real.sqrt 2) := by
    push_cast; linear_combination ((D : ℝ) ^ 2 * (2 ^ x) ^ 2) * s2
  generalize he : (P : ℝ) - D * 2 ^ x * Real.sqrt 2 = e at h hK
  have he1 : |e| ≤ 2 ^ m := by
    have : |e| * 2 ^ y ≤ 2 ^ m * 2 ^ y := h.trans (mul_le_mul_of_nonneg_left hxy' hm0.le)
    exact le_of_mul_le_mul_right this hy0
  have hf : |e + 2 * D * 2 ^ x * Real.sqrt 2| ≤ 4 * 2 ^ m * 2 ^ x := by
    have h1 := abs_add_le e (2 * D * 2 ^ x * Real.sqrt 2)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * D * 2 ^ x * Real.sqrt 2 by positivity)] at h1
    have hDs : (D : ℝ) * Real.sqrt 2 ≤ 3 / 2 * 2 ^ m := by
      have := mul_le_mul_of_nonneg_left s2a.le (show (0 : ℝ) ≤ D by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hDs (show (0 : ℝ) ≤ 2 * 2 ^ x by positivity)
    have h3 := mul_le_mul_of_nonneg_left hx1 hm0.le
    have e2 : 2 * (D : ℝ) * 2 ^ x * Real.sqrt 2 = 2 * 2 ^ x * (D * Real.sqrt 2) := by ring
    linarith
  have hKR : |((P ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2 : ℤ) : ℝ)| * 2 ^ y ≤ 2 ^ (2 * m + 2 + 2 * x) := by
    rw [hK, abs_mul]
    calc |e| * |e + 2 * D * 2 ^ x * Real.sqrt 2| * 2 ^ y
        = (|e| * 2 ^ y) * |e + 2 * D * 2 ^ x * Real.sqrt 2| := by ring
      _ ≤ (2 ^ m * 2 ^ x) * (4 * 2 ^ m * 2 ^ x) :=
          mul_le_mul h hf (abs_nonneg _) (by positivity)
      _ = 2 ^ (2 * m + 2 + 2 * x) := by ring
  have : ((|P ^ 2 - 2 * D ^ 2 * (2 ^ x) ^ 2| * 2 ^ y : ℤ) : ℝ) ≤
      ((2 ^ (2 * m + 2 + 2 * x) : ℤ) : ℝ) := by push_cast; push_cast at hKR; exact hKR
  exact_mod_cast this

/-- The approximant itself: `|P| ≤ 3·2^m 2^x`. -/
theorem abs_le_of {x y m D : ℕ} {P : ℤ} (hDm : D ≤ 2 ^ m) (hxy : x ≤ y)
    (h : |(P : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ x) :
    |P| ≤ 3 * 2 ^ m * 2 ^ x := by
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s2p : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have s2a : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hy0 : (0 : ℝ) < 2 ^ y := by positivity
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hx1 : (1 : ℝ) ≤ 2 ^ x := one_le_pow₀ (by norm_num)
  have hxy' : (2 : ℝ) ^ x ≤ 2 ^ y := pow_le_pow_right₀ (by norm_num) hxy
  have hDR : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hDm
  have hPe : (P : ℝ) = ((P : ℝ) - D * 2 ^ x * Real.sqrt 2) + D * 2 ^ x * Real.sqrt 2 := by ring
  generalize he : (P : ℝ) - D * 2 ^ x * Real.sqrt 2 = e at h hPe
  have he1 : |e| ≤ 2 ^ m := by
    have : |e| * 2 ^ y ≤ 2 ^ m * 2 ^ y := h.trans (mul_le_mul_of_nonneg_left hxy' hm0.le)
    exact le_of_mul_le_mul_right this hy0
  have hr : |(P : ℝ)| ≤ 3 * 2 ^ m * 2 ^ x := by
    rw [hPe]
    have h1 := abs_add_le e (D * 2 ^ x * Real.sqrt 2)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ D * 2 ^ x * Real.sqrt 2 by positivity)] at h1
    have hDs : (D : ℝ) * Real.sqrt 2 ≤ 3 / 2 * 2 ^ m := by
      have := mul_le_mul_of_nonneg_left s2a.le (show (0 : ℝ) ≤ D by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hDs (show (0 : ℝ) ≤ 2 ^ x by positivity)
    have h3 := mul_le_mul_of_nonneg_left hx1 hm0.le
    have e2 : (D : ℝ) * 2 ^ x * Real.sqrt 2 = 2 ^ x * (D * Real.sqrt 2) := by ring
    linarith
  have : ((|P| : ℤ) : ℝ) ≤ ((3 * 2 ^ m * 2 ^ x : ℤ) : ℝ) := by push_cast; exact hr
  exact_mod_cast this

/-- Exceptional branch, `k₂ ≤ a`: `k₁ + k₂ ≤ a + 4m + 7`. -/
theorem exc_small {a k1 k2 m D : ℕ} {A B C kk : ℤ} (hk2a : k2 ≤ a) (hk1 : 2 * m + 4 ≤ k1)
    (hDm : D ≤ 2 ^ m) (hD : 1 ≤ D) (hB : |B| ≤ 2 ^ (m + 1)) (hC : |C| ≤ 2 ^ (m + 1))
    (hC0 : C ≠ 0) (hid : 2 ^ k2 * (B ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 ≤ 2 ^ m) : k1 + k2 ≤ a + 4 * m + 7 := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k2 + r := ⟨a - k2, by omega⟩
  have hn0 : 2 * C * D * 2 ^ r ≠ 0 := by
    have : (0 : ℤ) < D * 2 ^ r := by positivity
    intro h; rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · norm_num at h
        · exact hC0 h
      · have : (D : ℤ) ≠ 0 := by omega
        exact this h
    · exact absurd h (by positivity)
  have hl := liou kk (2 * C * D * 2 ^ r) hn0
  have hidR : (2 : ℝ) ^ k2 * ((B : ℝ) ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0 := by
    exact_mod_cast hid
  have hBR : |(B : ℝ)| ≤ 2 ^ (m + 1) := by
    have : ((|B| : ℤ) : ℝ) ≤ ((2 ^ (m + 1) : ℤ) : ℝ) := by exact_mod_cast hB
    push_cast at this; exact this
  have hCR : |(C : ℝ)| ≤ 2 ^ (m + 1) := by
    have : ((|C| : ℤ) : ℝ) ≤ ((2 ^ (m + 1) : ℤ) : ℝ) := by exact_mod_cast hC
    push_cast at this; exact this
  have hDR : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hDm
  generalize he : (A : ℝ) - D * 2 ^ (k2 + r) * Real.sqrt 2 = e at eA
  have hx : (2 : ℝ) ^ (k1 + k2) * ((kk : ℝ) + ((2 * C * D * 2 ^ r : ℤ) : ℝ) * Real.sqrt 2) =
      -(2 ^ k2 * (B : ℝ) ^ 2) - 2 ^ (k1 + 1) * C * e := by
    push_cast
    linear_combination hidR - (2 ^ (k1 + 1) * (C : ℝ)) * he
  generalize hxd : (kk : ℝ) + ((2 * C * D * 2 ^ r : ℤ) : ℝ) * Real.sqrt 2 = x at hx hl
  have hk10 : (0 : ℝ) < 2 ^ k1 := by positivity
  have hk20 : (0 : ℝ) < 2 ^ k2 := by positivity
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hB2 : (B : ℝ) ^ 2 ≤ 2 ^ (2 * m + 2) := by
    have : (B : ℝ) ^ 2 = |(B : ℝ)| ^ 2 := (sq_abs _).symm
    rw [this, show (2 : ℝ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hBR 2
  have hCe : |(C : ℝ)| * (|e| * 2 ^ k1) ≤ 2 ^ (m + 1) * 2 ^ m :=
    mul_le_mul hCR eA (by positivity) (by positivity)
  -- `|x| 2^k₁ ≤ 2^{2m+3}`
  have hxa : |x| * 2 ^ k1 ≤ 2 ^ (2 * m + 3) := by
    have h1 : |x| * 2 ^ (k1 + k2) ≤ 2 ^ k2 * (B : ℝ) ^ 2 + 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) := by
      have h2 := congrArg abs hx
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k1 + k2))] at h2
      have h3 := abs_sub (-(2 ^ k2 * (B : ℝ) ^ 2)) (2 ^ (k1 + 1) * C * e)
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ k2 * (B : ℝ) ^ 2), abs_mul,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k1 + 1))] at h3
      rw [show (2 : ℝ) ^ (k1 + 1) = 2 * 2 ^ k1 by ring] at h2 h3
      have e2 : (2 : ℝ) * 2 ^ k1 * |(C : ℝ)| * |e| = 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) := by ring
      linarith
    have h4 : 2 ^ k2 * (B : ℝ) ^ 2 + 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) ≤ 2 ^ (2 * m + 3) * 2 ^ k2 := by
      have h5 := mul_le_mul_of_nonneg_left hB2 hk20.le
      have h6 : 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) = 2 * (|(C : ℝ)| * (|e| * 2 ^ k1)) := by ring
      have h7 : (1 : ℝ) ≤ 2 ^ k2 := one_le_pow₀ (by norm_num)
      have h8 : (2 : ℝ) ^ (m + 1) * 2 ^ m = 2 ^ (2 * m + 2) * 2⁻¹ := by
        rw [show 2 * m + 2 = (m + 1) + m + 1 by ring, pow_succ, pow_add]; ring
      have h9 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 2 ^ (2 * m + 2) by positivity)
      have e1 : (2 : ℝ) ^ (2 * m + 3) = 2 * 2 ^ (2 * m + 2) := by ring
      rw [e1]; nlinarith
    have h10 : |x| * 2 ^ k1 * 2 ^ k2 ≤ 2 ^ (2 * m + 3) * 2 ^ k2 := by
      rw [mul_assoc, ← pow_add]; linarith
    exact le_of_mul_le_mul_right h10 hk20
  have hk1R : (2 : ℝ) ^ (2 * m + 4) ≤ 2 ^ k1 := pow_le_pow_right₀ (by norm_num) hk1
  have hx1 : |x| ≤ 1 := by
    have : |x| * 2 ^ k1 ≤ 1 * 2 ^ k1 := by
      have e1 : (2 : ℝ) ^ (2 * m + 4) = 2 * 2 ^ (2 * m + 3) := by ring
      linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * m + 3)]
    exact le_of_mul_le_mul_right this hk10
  have hn : |(((2 * C * D * 2 ^ r : ℤ)) : ℝ)| ≤ 2 ^ (2 * m + 2) * 2 ^ r := by
    push_cast
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ D), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r)]
    have h1 := mul_le_mul hCR hDR (by positivity) (by positivity)
    have e1 : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 ^ (m + 1) * 2 ^ m) := by ring
    rw [e1]
    have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ r by positivity)
    nlinarith
  have hfin : (2 : ℝ) ^ k1 ≤ 2 ^ (4 * m + 7 + r) := by
    have hr1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hs : |x| + 3 * |(((2 * C * D * 2 ^ r : ℤ)) : ℝ)| ≤ 2 ^ (2 * m + 4) * 2 ^ r := by
      have e1 : (2 : ℝ) ^ (2 * m + 4) = 4 * 2 ^ (2 * m + 2) := by ring
      have := mul_le_mul_of_nonneg_left hr1 (show (0 : ℝ) ≤ 2 ^ (2 * m + 2) by positivity)
      have h1' : (1 : ℝ) ≤ 2 ^ (2 * m + 2) := one_le_pow₀ (by norm_num)
      rw [e1]; linarith
    calc (2 : ℝ) ^ k1 = 1 * 2 ^ k1 := by ring
      _ ≤ |x| * (|x| + 3 * |(((2 * C * D * 2 ^ r : ℤ)) : ℝ)|) * 2 ^ k1 :=
          mul_le_mul_of_nonneg_right hl hk10.le
      _ = (|x| * 2 ^ k1) * (|x| + 3 * |(((2 * C * D * 2 ^ r : ℤ)) : ℝ)|) := by ring
      _ ≤ 2 ^ (2 * m + 3) * (2 ^ (2 * m + 4) * 2 ^ r) :=
          mul_le_mul hxa hs (by positivity) (by positivity)
      _ = 2 ^ (4 * m + 7 + r) := by ring
  have : 2 ^ k1 ≤ 2 ^ (4 * m + 7 + r) := by exact_mod_cast hfin
  have := (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  omega

/-- Exceptional branch, `a < k₂`: `k₂ ≤ a + 2m + 4` and `k₁ ≤ 6m + 11`. -/
theorem exc_big {a k1 k2 m D : ℕ} {A B C kk : ℤ} (hk2a : a < k2) (hk1 : 2 * m + 4 ≤ k1)
    (hDm : D ≤ 2 ^ m) (hD : 1 ≤ D) (hB : |B| ≤ 2 ^ (m + 1)) (hC : |C| ≤ 2 ^ (m + 1))
    (hC0 : C ≠ 0) (hkk : kk ≠ 0) (hid : 2 ^ k2 * (B ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 ≤ 2 ^ m) (hA : |A| ≤ 3 * 2 ^ m * 2 ^ a) :
    k1 ≤ 6 * m + 11 ∧ k2 ≤ a + 2 * m + 4 := by
  -- the excess `k₂ - a` is bounded
  have hB2 : B ^ 2 ≤ 2 ^ (2 * m + 2) := by
    rw [← sq_abs, show (2 : ℤ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hB 2
  have hk1Z : (2 : ℤ) ^ (2 * m + 4) ≤ 2 ^ k1 := pow_le_pow_right₀ (by norm_num) hk1
  have hk2b : k2 ≤ a + 2 * m + 4 := by
    have hkk1 : 1 ≤ |kk| := Int.one_le_abs hkk
    have h1 : 2 ^ k1 ≤ |2 ^ k1 * kk| := by
      rw [abs_mul, abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) hkk1
    have h2 := abs_sub (B ^ 2 + 2 ^ k1 * kk) (B ^ 2)
    rw [show B ^ 2 + 2 ^ k1 * kk - B ^ 2 = 2 ^ k1 * kk by ring, abs_of_nonneg (sq_nonneg B)] at h2
    have h3 : 3 * 2 ^ k1 ≤ 4 * |B ^ 2 + 2 ^ k1 * kk| := by
      have e1 : (2 : ℤ) ^ (2 * m + 4) = 4 * 2 ^ (2 * m + 2) := by ring
      linarith
    have h4 : |2 ^ (k1 + 1) * A * C| = 2 ^ k2 * |B ^ 2 + 2 ^ k1 * kk| := by
      rw [show 2 ^ (k1 + 1) * A * C = -(2 ^ k2 * (B ^ 2 + 2 ^ k1 * kk)) by linarith, abs_neg,
        abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k2)]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (k1 + 1))] at h4
    have h5 : 3 * 2 ^ k2 * 2 ^ k1 ≤ 8 * (|A| * |C|) * 2 ^ k1 := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℤ) ≤ 2 ^ k2 by positivity)
      have e2 : (2 : ℤ) ^ (k1 + 1) = 2 * 2 ^ k1 := by ring
      rw [e2] at h4
      nlinarith
    have h6 := le_of_mul_le_mul_right h5 (by positivity : (0 : ℤ) < 2 ^ k1)
    have h7 : |A| * |C| ≤ 3 * 2 ^ m * 2 ^ a * 2 ^ (m + 1) :=
      mul_le_mul hA hC (abs_nonneg _) (by positivity)
    have h8 : (2 : ℤ) ^ k2 ≤ 2 ^ (a + 2 * m + 4) := by
      have e3 : (2 : ℤ) ^ (a + 2 * m + 4) = 8 * (2 ^ m * 2 ^ a * 2 ^ (m + 1)) := by ring
      rw [e3]; linarith
    have : 2 ^ k2 ≤ 2 ^ (a + 2 * m + 4) := by exact_mod_cast h8
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  refine ⟨?_, hk2b⟩
  obtain ⟨j, rfl⟩ : ∃ j, k2 = a + j := ⟨k2 - a, by omega⟩
  have hn0 : 2 * C * D ≠ 0 := by
    have : (D : ℤ) ≠ 0 := by omega
    exact mul_ne_zero (mul_ne_zero (by norm_num) hC0) this
  have hl := liou (2 ^ j * kk) (2 * C * D) hn0
  have hidR : (2 : ℝ) ^ (a + j) * ((B : ℝ) ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0 := by
    exact_mod_cast hid
  have hBR : |(B : ℝ)| ≤ 2 ^ (m + 1) := by
    have : ((|B| : ℤ) : ℝ) ≤ ((2 ^ (m + 1) : ℤ) : ℝ) := by exact_mod_cast hB
    push_cast at this; exact this
  have hCR : |(C : ℝ)| ≤ 2 ^ (m + 1) := by
    have : ((|C| : ℤ) : ℝ) ≤ ((2 ^ (m + 1) : ℤ) : ℝ) := by exact_mod_cast hC
    push_cast at this; exact this
  have hDR : (D : ℝ) ≤ 2 ^ m := by exact_mod_cast hDm
  generalize he : (A : ℝ) - D * 2 ^ a * Real.sqrt 2 = e at eA
  have hx : (2 : ℝ) ^ (k1 + a) * ((((2 ^ j * kk : ℤ)) : ℝ) + ((2 * C * D : ℤ) : ℝ) * Real.sqrt 2) =
      -(2 ^ (a + j) * (B : ℝ) ^ 2) - 2 * 2 ^ k1 * C * e := by
    push_cast
    linear_combination hidR - (2 ^ (k1 + 1) * (C : ℝ)) * he
  generalize hxd : (((2 ^ j * kk : ℤ)) : ℝ) + ((2 * C * D : ℤ) : ℝ) * Real.sqrt 2 = x at hx hl
  have hk10 : (0 : ℝ) < 2 ^ k1 := by positivity
  have ha0 : (0 : ℝ) < 2 ^ a := by positivity
  have hB2R : (B : ℝ) ^ 2 ≤ 2 ^ (2 * m + 2) := by
    have : (B : ℝ) ^ 2 = |(B : ℝ)| ^ 2 := (sq_abs _).symm
    rw [this, show (2 : ℝ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hBR 2
  have hCe : |(C : ℝ)| * (|e| * 2 ^ k1) ≤ 2 ^ (m + 1) * 2 ^ m :=
    mul_le_mul hCR eA (by positivity) (by positivity)
  have hxa : |x| * 2 ^ k1 ≤ 2 ^ (4 * m + 7) := by
    have h1 : |x| * 2 ^ (k1 + a) ≤ 2 ^ (a + j) * (B : ℝ) ^ 2 + 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) := by
      have h2 := congrArg abs hx
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k1 + a))] at h2
      have h3 := abs_sub (-(2 ^ (a + j) * (B : ℝ) ^ 2)) (2 * 2 ^ k1 * C * e)
      rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (a + j) * (B : ℝ) ^ 2), abs_mul,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * 2 ^ k1)] at h3
      have e2 : (2 : ℝ) * 2 ^ k1 * |(C : ℝ)| * |e| = 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) := by ring
      linarith
    have hj : j ≤ 2 * m + 4 := by omega
    have hjR : (2 : ℝ) ^ j ≤ 2 ^ (2 * m + 4) := pow_le_pow_right₀ (by norm_num) hj
    have h4 : 2 ^ (a + j) * (B : ℝ) ^ 2 + 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) ≤
        2 ^ (4 * m + 7) * 2 ^ a := by
      have h5 := mul_le_mul_of_nonneg_left hB2R (show (0 : ℝ) ≤ 2 ^ (a + j) by positivity)
      have h6 : 2 * 2 ^ k1 * (|(C : ℝ)| * |e|) = 2 * (|(C : ℝ)| * (|e| * 2 ^ k1)) := by ring
      have h7 : (2 : ℝ) ^ (a + j) * 2 ^ (2 * m + 2) ≤ 2 ^ a * 2 ^ (2 * m + 4) * 2 ^ (2 * m + 2) := by
        rw [pow_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hjR ha0.le) (by positivity)
      have h8 : (2 : ℝ) ^ (m + 1) * 2 ^ m * 2 ≤ 2 ^ a * 2 ^ (2 * m + 4) * 2 ^ (2 * m + 2) := by
        have : (1 : ℝ) ≤ 2 ^ a * 2 ^ (2 * m + 4) := one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
        have e4 : (2 : ℝ) ^ (m + 1) * 2 ^ m * 2 = 2 ^ (2 * m + 2) := by ring
        rw [e4]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (2 * m + 2)]
      have e5 : (2 : ℝ) ^ (4 * m + 7) * 2 ^ a = 2 * (2 ^ a * 2 ^ (2 * m + 4) * 2 ^ (2 * m + 2)) := by ring
      rw [e5]; linarith
    have h9 : |x| * 2 ^ k1 * 2 ^ a ≤ 2 ^ (4 * m + 7) * 2 ^ a := by
      rw [mul_assoc, ← pow_add]; linarith
    exact le_of_mul_le_mul_right h9 ha0
  have hn : |(((2 * C * D : ℤ)) : ℝ)| ≤ 2 ^ (2 * m + 2) := by
    push_cast
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ D)]
    have h1 := mul_le_mul hCR hDR (by positivity) (by positivity)
    have e1 : (2 : ℝ) ^ (2 * m + 2) = 2 * (2 ^ (m + 1) * 2 ^ m) := by ring
    rw [e1]; linarith
  have hfin : (2 : ℝ) ^ k1 ≤ 2 ^ (6 * m + 11) := by
    rcases le_or_gt |x| 1 with hx1 | hx1
    · have hs : |x| + 3 * |(((2 * C * D : ℤ)) : ℝ)| ≤ 2 ^ (2 * m + 4) := by
        have e1 : (2 : ℝ) ^ (2 * m + 4) = 4 * 2 ^ (2 * m + 2) := by ring
        have h1' : (1 : ℝ) ≤ 2 ^ (2 * m + 2) := one_le_pow₀ (by norm_num)
        rw [e1]; linarith
      calc (2 : ℝ) ^ k1 = 1 * 2 ^ k1 := by ring
        _ ≤ |x| * (|x| + 3 * |(((2 * C * D : ℤ)) : ℝ)|) * 2 ^ k1 :=
            mul_le_mul_of_nonneg_right hl hk10.le
        _ = (|x| * 2 ^ k1) * (|x| + 3 * |(((2 * C * D : ℤ)) : ℝ)|) := by ring
        _ ≤ 2 ^ (4 * m + 7) * 2 ^ (2 * m + 4) := mul_le_mul hxa hs (by positivity) (by positivity)
        _ = 2 ^ (6 * m + 11) := by ring
    · have h1 : (2 : ℝ) ^ k1 ≤ |x| * 2 ^ k1 := le_mul_of_one_le_left hk10.le hx1.le
      have h2 : (2 : ℝ) ^ (4 * m + 7) ≤ 2 ^ (6 * m + 11) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have : 2 ^ k1 ≤ 2 ^ (6 * m + 11) := by exact_mod_cast hfin
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- The generic branch of `three_core`: if `V ≠ 2BC` and `min(k₁, k₂) ≥ 2m + 5`, then
`2^{min(k₁,k₂)}` divides the nonzero `V - 2BC`, so `k₂ + min(k₁, k₂) + E ≤ 2m + 3 + 2c`. -/
theorem generic_exp {a k1 k2 E m : ℕ} {A B C U K2 K3 : ℤ}
    (hBb : |B| ≤ 2 ^ (m + 1)) (hCb : |C| ≤ 2 ^ (m + 1))
    (hK3 : |K3| * 2 ^ E ≤ 2 ^ (2 * m + 2 + 2 * (a + k1 + k2)))
    (hV : K3 - C ^ 2 = 2 ^ k2 * (2 ^ k2 * K2 + 2 * U * C))
    (hV2 : 2 ^ k2 * K2 + 2 * U * C - 2 * B * C = 2 ^ k2 * K2 + 2 ^ (k1 + 1) * A * C)
    (hVB : ¬ 2 ^ k2 * K2 + 2 * U * C = 2 * B * C) (hg : 2 * m + 5 ≤ min k1 k2) :
    k2 + min k1 k2 + E ≤ 2 * m + 3 + 2 * (a + k1 + k2) := by
  have hC2 : C ^ 2 ≤ 2 ^ (2 * m + 2) := by
    rw [← sq_abs, show (2 : ℤ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hCb 2
  obtain ⟨g, hgdef⟩ : ∃ g, g = min k1 k2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r, k1 = g + r := ⟨k1 - g, by omega⟩
  obtain ⟨r2, hr2⟩ : ∃ r, k2 = g + r := ⟨k2 - g, by omega⟩
  have hdiv : 2 ^ k2 * K2 + 2 * U * C - 2 * B * C =
      2 ^ g * (2 ^ r2 * K2 + 2 ^ (r1 + 1) * A * C) := by
    rw [hV2, hr1, hr2]; ring
  have hq0 : 2 ^ r2 * K2 + 2 ^ (r1 + 1) * A * C ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdiv; exact hVB (by linarith)
  have h1 : (2 : ℤ) ^ g ≤ |2 ^ k2 * K2 + 2 * U * C - 2 * B * C| := by
    rw [hdiv, abs_mul, abs_of_pos (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
  have hBC : |2 * B * C| ≤ 2 ^ (2 * m + 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)]
    have := mul_le_mul hBb hCb (abs_nonneg _) (by positivity)
    have e : (2 : ℤ) ^ (2 * m + 3) = 2 * (2 ^ (m + 1) * 2 ^ (m + 1)) := by ring
    rw [e]; linarith
  have hV1 : 2 ^ g - 2 ^ (2 * m + 3) ≤ |2 ^ k2 * K2 + 2 * U * C| := by
    have := abs_sub (2 ^ k2 * K2 + 2 * U * C) (2 * B * C); linarith
  have hK3low : |K3 - C ^ 2| = 2 ^ k2 * |2 ^ k2 * K2 + 2 * U * C| := by
    rw [hV, abs_mul, abs_of_pos (by positivity)]
  have hK3a : |K3 - C ^ 2| ≤ |K3| + C ^ 2 := by
    have := abs_sub K3 (C ^ 2); rwa [abs_of_nonneg (sq_nonneg C)] at this
  have hgR : (2 : ℤ) ^ (2 * m + 5) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
  have hT1 : (4 : ℤ) * (2 ^ k2 * 2 ^ (2 * m + 3)) ≤ 2 ^ k2 * 2 ^ g := by
    rw [show (4 : ℤ) * (2 ^ k2 * 2 ^ (2 * m + 3)) = 2 ^ k2 * 2 ^ (2 * m + 5) by ring]
    exact mul_le_mul_of_nonneg_left hgR (by positivity)
  have hT2 : (8 : ℤ) * 2 ^ (2 * m + 2) ≤ 2 ^ k2 * 2 ^ g := by
    have : (1 : ℤ) ≤ 2 ^ k2 := one_le_pow₀ (by norm_num)
    have e : (8 : ℤ) * 2 ^ (2 * m + 2) = 2 ^ (2 * m + 5) := by ring
    rw [e]
    calc (2 : ℤ) ^ (2 * m + 5) ≤ 2 ^ g := hgR
      _ = 1 * 2 ^ g := by ring
      _ ≤ 2 ^ k2 * 2 ^ g := mul_le_mul_of_nonneg_right this (by positivity)
  have hmul : 2 ^ k2 * (2 ^ g - 2 ^ (2 * m + 3)) ≤ 2 ^ k2 * |2 ^ k2 * K2 + 2 * U * C| :=
    mul_le_mul_of_nonneg_left hV1 (by positivity)
  rw [mul_sub] at hmul
  have hT0 : (0 : ℤ) ≤ 2 ^ k2 * 2 ^ g := by positivity
  have hK3T : (2 : ℤ) ^ k2 * 2 ^ g ≤ 2 * |K3| := by
    linarith only [hK3low, hK3a, hmul, hC2, hT1, hT2, hT0]
  have hfin : (2 : ℤ) ^ (k2 + g + E) ≤ 2 ^ (2 * m + 3 + 2 * (a + k1 + k2)) := by
    rw [pow_add, pow_add, show 2 * m + 3 + 2 * (a + k1 + k2) = (2 * m + 2 + 2 * (a + k1 + k2)) + 1
      by ring, pow_succ]
    have := mul_le_mul_of_nonneg_right hK3T (show (0 : ℤ) ≤ 2 ^ E by positivity)
    linarith
  have hfinN : 2 ^ (k2 + g + E) ≤ 2 ^ (2 * m + 3 + 2 * (a + k1 + k2)) := by exact_mod_cast hfin
  have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hfinN
  omega

/-- **Three consecutive runs, slope four** (abstract form).  Approximations of `D 2^x √2` at the
entries `a`, `b = a + k₁`, `c = b + k₂`, each good until the next entry (the last until `E`), with
error scale `2^m ≥ D`.  Then `E ≤ 4a + 18m + 32`. -/
theorem three_core {a k1 k2 E m D : ℕ} {A U R : ℤ} (hcE : a + k1 + k2 ≤ E) (hD : 1 ≤ D)
    (hDm : D ≤ 2 ^ m)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ (a + k1) ≤ 2 ^ m * 2 ^ a)
    (eU : |(U : ℝ) - D * 2 ^ (a + k1) * Real.sqrt 2| * 2 ^ (a + k1 + k2) ≤ 2 ^ m * 2 ^ (a + k1))
    (eR : |(R : ℝ) - D * 2 ^ (a + k1 + k2) * Real.sqrt 2| * 2 ^ E ≤ 2 ^ m * 2 ^ (a + k1 + k2)) :
    E ≤ 4 * a + 18 * m + 32 := by
  have cb := cap_of hD hDm eA
  have cc := cap_of hD hDm eU
  have cE := cap_of hD hDm eR
  have close1 : k1 ≤ 2 * m + 4 → E ≤ 4 * a + 18 * m + 32 := fun h => by omega
  have close2 : k2 ≤ 2 * m + 4 → E ≤ 4 * a + 18 * m + 32 := fun h => by omega
  have close3 : k1 + k2 ≤ a + 8 * m + 15 → E ≤ 4 * a + 18 * m + 32 := fun h => by omega
  have hBb := seam_bound (x := a) (k := k1) (y := a + k1 + k2) (by omega) eA eU
  have hCb := seam_bound (x := a + k1) (k := k2) (y := E) hcE eU eR
  -- the two-run switch on runs 1, 2: `c ≤ a + b + 4m + 6`
  have hsw : a + k1 + k2 ≤ a + (a + k1) + 4 * m + 6 := by
    have hDt : D < 2 ^ (m + 1) := lt_of_le_of_lt hDm (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have happ : |(U : ℝ) - D * 2 ^ (a + k1) * Real.sqrt 2| * 2 ^ (a + k1 + k2) <
        2 ^ (m + 1) * 2 ^ (a + k1) := by
      have : (2 : ℝ) ^ m * 2 ^ (a + k1) < 2 ^ (m + 1) * 2 ^ (a + k1) := by
        rw [pow_succ]
        have := pow_pos (show (0 : ℝ) < 2 by norm_num) m
        have := pow_pos (show (0 : ℝ) < 2 by norm_num) (a + k1)
        nlinarith
      linarith
    have hBM : |U - 2 ^ k1 * A| ≤ ((2 ^ (m + 1) : ℕ) : ℤ) := by push_cast; exact hBb
    rcases switch_core (a := a) (k := k1) (c := a + k1 + k2) (t := m + 1) (M := 2 ^ (m + 1))
        (A := A) (R := U) (B := U - 2 ^ k1 * A) (by omega) hD hDt (by ring) hBM happ with h | h | h
    · omega
    · rw [show 2 * (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 3) by ring] at h
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
      omega
    · rw [show 2 ^ (m + 1) * (3 * 2 ^ (m + 1) + 2 ^ (m + 1)) = 2 ^ (2 * m + 4) by ring] at h
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
      omega
  have hK3 := norm_bound hDm hcE eR
  have hUabs := abs_le_of hDm (by omega : a + k1 ≤ a + k1 + k2) eU
  have hAabs := abs_le_of hDm (by omega : a ≤ a + k1) eA
  generalize hBd : U - 2 ^ k1 * A = B at hBb
  generalize hCd : R - 2 ^ k2 * U = C at hCb
  have hU : U = 2 ^ k1 * A + B := by rw [← hBd]; ring
  have hR : R = 2 ^ k2 * U + C := by rw [← hCd]; ring
  obtain ⟨kk, hkk⟩ : ∃ kk : ℤ, kk = 2 ^ k1 * A ^ 2 + 2 * A * B - 2 * D ^ 2 * 2 ^ (2 * a + k1) :=
    ⟨_, rfl⟩
  have hK2 : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2 = B ^ 2 + 2 ^ k1 * kk := by
    rw [hkk, hU]; ring
  have hV : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2 - C ^ 2 =
      2 ^ k2 * (2 ^ k2 * (U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2) + 2 * U * C) := by
    rw [hR]; ring
  have hV2 : 2 ^ k2 * (U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2) + 2 * U * C - 2 * B * C =
      2 ^ k2 * (U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2) + 2 ^ (k1 + 1) * A * C := by
    rw [hU]; ring
  have hK2ne : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2 ≠ 0 := norm_ne U hD
  generalize hK2d : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2 = K2 at hK2 hV hV2 hK2ne
  generalize hK3d : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2 = K3 at hK3 hV
  have hC2 : C ^ 2 ≤ 2 ^ (2 * m + 2) := by
    rw [← sq_abs, show (2 : ℤ) ^ (2 * m + 2) = (2 ^ (m + 1)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _) hCb 2
  by_cases hVB : 2 ^ k2 * K2 + 2 * U * C = 2 * B * C
  · -- exceptional branch
    have hE0 : 2 ^ k2 * K2 + 2 ^ (k1 + 1) * A * C = 0 := by linarith
    by_cases hC0 : C = 0
    · exfalso
      rw [hC0, mul_zero, add_zero] at hE0
      exact hK2ne ((mul_eq_zero.1 hE0).resolve_left (by positivity))
    by_cases hkk0 : kk = 0
    · have hsq : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2 = B ^ 2 := by
        rw [hK2d, hK2, hkk0]; ring
      have hUn : U.natAbs < 3 * 2 ^ (m + 1) * 2 ^ (a + k1) := by
        have h1 : ((U.natAbs : ℕ) : ℤ) = |U| := Int.natCast_natAbs U
        have h2 : (3 : ℤ) * 2 ^ m * 2 ^ (a + k1) < 3 * 2 ^ (m + 1) * 2 ^ (a + k1) := by
          rw [pow_succ]
          have := pow_pos (show (0 : ℤ) < 2 by norm_num) m
          have := pow_pos (show (0 : ℤ) < 2 by norm_num) (a + k1)
          nlinarith
        have : ((U.natAbs : ℕ) : ℤ) < ((3 * 2 ^ (m + 1) * 2 ^ (a + k1) : ℕ) : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      have h := sq_exception (t := m + 1) (M := 2 ^ (m + 1)) hD hsq (by push_cast; exact hBb) hUn
      rw [show 2 ^ (m + 1) * (3 * 2 ^ (m + 1) + 2 ^ (m + 1)) = 2 ^ (2 * m + 4) by ring] at h
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
      exact close1 (by omega)
    by_cases hk1s : k1 ≤ 2 * m + 3
    · exact close1 (by omega)
    have hid : 2 ^ k2 * (B ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0 := by
      rw [← hK2]; exact hE0
    have eA' : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 ≤ 2 ^ m := by
      have ha0 : (0 : ℝ) < 2 ^ a := by positivity
      rw [pow_add] at eA
      have : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 * 2 ^ a ≤ 2 ^ m * 2 ^ a := by linarith
      exact le_of_mul_le_mul_right this ha0
    rcases le_or_gt k2 a with hk2a | hk2a
    · have := exc_small hk2a (by omega) hDm hD hBb hCb hC0 hid eA'
      exact close3 (by omega)
    · have := exc_big hk2a (by omega) hDm hD hBb hCb hC0 hkk0 hid eA' hAabs
      exact close3 (by omega)
  · -- generic branch: `2^{min(k₁,k₂)}` divides the nonzero `V - 2BC`
    by_cases hg : 2 * m + 5 ≤ min k1 k2
    · have := generic_exp hBb hCb hK3 hV hV2 hVB hg
      omega
    · push Not at hg
      rcases le_total k1 k2 with h | h
      · exact close1 (by omega)
      · exact close2 (by omega)

/-- One run's approximation, scaled by the other periods' factors `r ≤ 2^{t'}` and extended over
a seam `z ≤ y + s`. -/
theorem run_scaled {p x y z s t' q r : ℕ} {P : ℤ} (hq : (q : ℝ) = 2 ^ p - 1) (hr : r ≤ 2 ^ t')
    (hz : z ≤ y + s)
    (e : |((2 : ℝ) ^ p - 1) * Real.sqrt 2 * 2 ^ x - P| * 2 ^ y < 2 ^ p * 2 ^ x) :
    |((r * P : ℤ) : ℝ) - ((q * r : ℕ) : ℝ) * 2 ^ x * Real.sqrt 2| * 2 ^ z ≤
      2 ^ (p + t' + s) * 2 ^ x := by
  have hid : ((r * P : ℤ) : ℝ) - ((q * r : ℕ) : ℝ) * 2 ^ x * Real.sqrt 2 =
      -(r * (((2 : ℝ) ^ p - 1) * Real.sqrt 2 * 2 ^ x - P)) := by
    push_cast; rw [hq]; ring
  rw [hid, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r)]
  generalize hf : ((2 : ℝ) ^ p - 1) * Real.sqrt 2 * 2 ^ x - P = f at e
  have hrR : (r : ℝ) ≤ 2 ^ t' := by exact_mod_cast hr
  have hzR : (2 : ℝ) ^ z ≤ 2 ^ y * 2 ^ s := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hz
  calc (r : ℝ) * |f| * 2 ^ z ≤ r * |f| * (2 ^ y * 2 ^ s) :=
        mul_le_mul_of_nonneg_left hzR (by positivity)
    _ = r * (|f| * 2 ^ y) * 2 ^ s := by ring
    _ ≤ 2 ^ t' * (2 ^ p * 2 ^ x) * 2 ^ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul hrR e.le (by positivity) (by positivity))
          (by positivity)
    _ = 2 ^ (p + t' + s) * 2 ^ x := by ring

/-- **Three consecutive periodic runs of `√2`, slope four**: `p₁`-periodic on `[a, b₁)`,
`p₂`-periodic on `[b, c₁)`, `p₃`-periodic on `[c, E)`, seams `b ≤ b₁ + s`, `c ≤ c₁ + s`.  Then
`E ≤ 4a + 18(p₁ + p₂ + p₃ + s) + 32`. -/
theorem three_run_switch {p1 p2 p3 a b1 b c1 c E s : ℕ} (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (hp3 : 1 ≤ p3) (h1 : a + p1 ≤ b1) (h2 : b + p2 ≤ c1) (h3 : c + p3 ≤ E) (hab : a ≤ b)
    (hbc : b ≤ c) (hs1 : b ≤ b1 + s) (hs2 : c ≤ c1 + s)
    (per1 : PeriodicOn (Real.sqrt 2) p1 a b1) (per2 : PeriodicOn (Real.sqrt 2) p2 b c1)
    (per3 : PeriodicOn (Real.sqrt 2) p3 c E) :
    E ≤ 4 * a + 18 * (p1 + p2 + p3 + s) + 32 := by
  obtain ⟨k1, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  obtain ⟨k2, rfl⟩ : ∃ k, c = a + k1 + k := ⟨c - (a + k1), by omega⟩
  obtain ⟨P1, hP1⟩ := periodicOn_approx h1 per1
  obtain ⟨P2, hP2⟩ := periodicOn_approx h2 per2
  obtain ⟨P3, hP3⟩ := periodicOn_approx h3 per3
  have e1 := approx_mul (by omega) hP1
  have e2 := approx_mul (by omega) hP2
  have e3 := approx_mul (by omega) hP3
  obtain ⟨q1, hq1r, hq1, hq1t⟩ := q_of p1 hp1
  obtain ⟨q2, hq2r, hq2, hq2t⟩ := q_of p2 hp2
  obtain ⟨q3, hq3r, hq3, hq3t⟩ := q_of p3 hp3
  have r1 : q2 * q3 ≤ 2 ^ (p2 + p3) := by rw [pow_add]; exact Nat.mul_le_mul hq2t.le hq3t.le
  have r2 : q1 * q3 ≤ 2 ^ (p1 + p3) := by rw [pow_add]; exact Nat.mul_le_mul hq1t.le hq3t.le
  have r3 : q1 * q2 ≤ 2 ^ (p1 + p2) := by rw [pow_add]; exact Nat.mul_le_mul hq1t.le hq2t.le
  have eA := run_scaled (z := a + k1) (s := s) hq1r r1 hs1 e1
  have eU := run_scaled (z := a + k1 + k2) (s := s) hq2r r2 hs2 e2
  have eR := run_scaled (z := E) (s := s) hq3r r3 (by omega) e3
  rw [show q1 * (q2 * q3) = q1 * q2 * q3 by ring,
    show p1 + (p2 + p3) + s = p1 + p2 + p3 + s by ring] at eA
  rw [show q2 * (q1 * q3) = q1 * q2 * q3 by ring,
    show p2 + (p1 + p3) + s = p1 + p2 + p3 + s by ring] at eU
  rw [show q3 * (q1 * q2) = q1 * q2 * q3 by ring,
    show p3 + (p1 + p2) + s = p1 + p2 + p3 + s by ring] at eR
  have hD : 1 ≤ q1 * q2 * q3 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hDm : q1 * q2 * q3 ≤ 2 ^ (p1 + p2 + p3 + s) := by
    calc q1 * q2 * q3 ≤ 2 ^ p1 * 2 ^ p2 * 2 ^ p3 :=
          Nat.mul_le_mul (Nat.mul_le_mul hq1t.le hq2t.le) hq3t.le
      _ = 2 ^ (p1 + p2 + p3) := by ring
      _ ≤ 2 ^ (p1 + p2 + p3 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact three_core (by omega) hD hDm eA eU eR

end NormalNumbers.SqrtTwoRoutes.ThreeRunSwitch
