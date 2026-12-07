/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TwoRunFiveHalves

/-!
# Three consecutive periodic runs of `√2`: slope seven halves 🔀🔀

A three-run bound with explicit constants.  Runs of `√2`
`p₁, p₂, p₃`-periodic on `[a, b₁)`, `[b, c₁)`, `[c, E)` with seams `b ≤ b₁ + s`, `c ≤ c₁ + s` end
by **`2E ≤ 7a + 54(p₁ + p₂ + p₃ + s) + 96`** (`three_run_seven_halves`).  `ThreeRunSwitch` gave
slope four.

Notation of `ThreeRunSwitch`: `b = a + k₁`, `c = b + k₂`, seams `B, C`, norms `K₂, K₃`, and
`m = p₁ + p₂ + p₃ + s`.  Cases of `seven_core`:
* `k₁` small: switch on runs 2, 3 (`E ≤ b + c + O`) and five halves on runs 1, 2 (`TwoRunFiveHalves`);
* `k₂` small: run 2 is short, so runs 1, 3 form a two-run pair at scale `m + k₂` (`extend`,
  `weaken`) and five halves gives `2E ≤ 5a + O`;
* `k₁ ≥ k₂ + 2m + 6` (`caseI`): `R = 2^{k₁+k₂} A + W`, `W = 2^{k₂}B + C`, so
  `K₃ ≡ W² (mod 2^{k₁+k₂})` with `W² < 2^{k₁+k₂}/4`.  `K₃ = W²` is impossible by `sq_small`
  (`2^c ≤ 3MD` for `|W| ≤ M`), else `|K₃| ≥ 2^{k₁+k₂}/2` and `E ≤ a + c + 2m + 3`;
* otherwise `k₁ ≤ k₂ + O`: the generic branch of `ThreeRunSwitch` (`generic_exp`) gives
  `E ≤ a + c + O`, and its exceptional branch (`exc_small`, `exc_big`) gives `c ≤ 2a + O`, so
  `b ≤ (a + c)/2 + O` and the switch on runs 2, 3 gives `E ≤ 3.5a + O`.

`sq_small` sharpens `TwoRunSwitch.sq_exception` (whose `M²` term is too weak at `M ≈ 2^{k₂}`, so
it does NOT bound `b`): both factors of
`(R - W)(R + W) = D²2^{2c+1}` are within `M` of `|R|` and `R² ≥ 2D²4^c`.

**Weight.**  Elementary, unconditional; the square case goes through `sq_small`
and the constants are explicit; no novelty claimed.  For the trio's depth-three keys with the stated
resources (seams `≤ 15`, summed periods `≤ 7`, so `m ≤ 22`, `a ≤ N + 15`; NOT re-verified here)
it gives `E ≤ 3.5N + 695`, and with a post-cycle tail of `15` cells the window end is
`≤ 3.5N + 710 < 4N + 65` once `N ≥ 1290`, inside the range `TrioIntercepts.three_cover` already
certifies (`N ≤ 65536`).  This file excludes NO key by itself: the resource count, the reduction
of a long key-avoiding path to three periodic runs, and the paths with short or fewer cycles
are all still open.  `experiments/three_run_seven_halves_check.py`: 5245326 run triples of `√2`
below 20000 (seam `≤ 4`) satisfy it, max `2E - 7a = 62`; a synthetic three-run string violates
it 216 times (control).  `experiments/three_run_slope_probe.py` (exact hypothesis model,
`a ≤ 24`): max `E - 3.5a = 12.5`, all extremes at `a ≤ 2`; it cannot stress the worst case.
-/

namespace NormalNumbers.SqrtTwoRoutes.ThreeRunSevenHalves

open NormalNumbers WindowedBlock TwoRunSwitch ThreeRunSwitch TwoRunFiveHalves

/-- **Sharp square case**: `R² - 2D²4^c = W²` with `|W| ≤ M` forces `2^c ≤ 3MD`.  Both factors
of `(R - W)(R + W) = D² 2^{2c+1}` are within `M` of `|R|`, and one is at most `2MD²`
(`small_factor`, gcd `| 2W`), while `R² ≥ 2D²4^c`. -/
theorem sq_small {c D M : ℕ} {R W : ℤ} (hD : 1 ≤ D)
    (hKW : R ^ 2 - 2 * D ^ 2 * (2 ^ c) ^ 2 = W ^ 2) (hW : |W| ≤ M) : 2 ^ c ≤ 3 * M * D := by
  have hW0 : W ≠ 0 := by
    rintro rfl
    exact norm_ne (x := c) R hD (by rw [hKW]; ring)
  have hprod : (R - W) * (R + W) = ((D ^ 2 * 2 ^ (2 * c + 1) : ℕ) : ℤ) := by
    push_cast
    have e2 : (2 : ℤ) ^ (2 * c + 1) = 2 * (2 ^ c) ^ 2 := by ring
    rw [e2]; linear_combination hKW
  have huv : (R - W).natAbs * (R + W).natAbs = D ^ 2 * 2 ^ (2 * c + 1) := by
    rw [← Int.natAbs_mul, hprod, Int.natAbs_natCast]
  have hWn : W.natAbs ≤ M := by
    have : (W.natAbs : ℤ) = |W| := Int.natCast_natAbs W
    omega
  have hg : Nat.gcd (R - W).natAbs (R + W).natAbs ≤ 2 * M := by
    have d1 : ((Nat.gcd (R - W).natAbs (R + W).natAbs : ℕ) : ℤ) ∣ R - W :=
      Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
    have d2 : ((Nat.gcd (R - W).natAbs (R + W).natAbs : ℕ) : ℤ) ∣ R + W :=
      Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)
    have d3 := Int.natCast_dvd.1 (dvd_sub d2 d1)
    have h2W : ((R + W) - (R - W)).natAbs = 2 * W.natAbs := by
      rw [show (R + W) - (R - W) = 2 * W by ring, Int.natAbs_mul]; rfl
    rw [h2W] at d3
    have := Nat.le_of_dvd (by have := Int.natAbs_pos.2 hW0; omega) d3
    omega
  have hD2 : 0 < D ^ 2 := by positivity
  have hM1 : 1 ≤ M := le_trans (Int.natAbs_pos.2 hW0) hWn
  have hMD : M ≤ M * D ^ 2 := Nat.le_mul_of_pos_right _ hD2
  have hRle : R.natAbs ≤ 3 * M * D ^ 2 := by
    have e1 : R = (R - W) + W := by ring
    have e2 : R = (R + W) - W := by ring
    rcases small_factor hD2 huv hg with h | h
    · have := Int.natAbs_add_le (R - W) W
      rw [← e1] at this
      nlinarith
    · have := Int.natAbs_sub_le (R + W) W
      rw [← e2] at this
      nlinarith
  have hR2 : 2 * D ^ 2 * (2 ^ c) ^ 2 ≤ R.natAbs ^ 2 := by
    have h1 : ((R.natAbs : ℕ) : ℤ) ^ 2 = R ^ 2 := Int.natAbs_sq R
    have h2 : ((2 * D ^ 2 * (2 ^ c) ^ 2 : ℕ) : ℤ) ≤ ((R.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; nlinarith [sq_nonneg W]
    exact_mod_cast h2
  have h3 : R.natAbs ^ 2 ≤ (3 * M * D ^ 2) ^ 2 := Nat.pow_le_pow_left hRle 2
  have h4 : D ^ 2 * (2 ^ c) ^ 2 ≤ D ^ 2 * (3 * M * D) ^ 2 := by
    have e : (3 * M * D ^ 2) ^ 2 = D ^ 2 * (3 * M * D) ^ 2 := by ring
    have hx : 2 * D ^ 2 * (2 ^ c) ^ 2 = 2 * (D ^ 2 * (2 ^ c) ^ 2) := by ring
    calc D ^ 2 * (2 ^ c) ^ 2 ≤ 2 * (D ^ 2 * (2 ^ c) ^ 2) := by omega
      _ = 2 * D ^ 2 * (2 ^ c) ^ 2 := hx.symm
      _ ≤ R.natAbs ^ 2 := hR2
      _ ≤ (3 * M * D ^ 2) ^ 2 := h3
      _ = D ^ 2 * (3 * M * D) ^ 2 := e
  have h5 : (2 ^ c) ^ 2 ≤ (3 * M * D) ^ 2 := Nat.le_of_mul_le_mul_left h4 hD2
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h5

/-- Case `u ≫ v` (`k₁ ≥ k₂ + 2m + 6`): `K₃ ≡ W² (mod 2^{k₁+k₂})` with `W = 2^{k₂}B + C` small,
so `K₃ = W²` is impossible (`sq_small`) and otherwise `|K₃| ≥ 2^{k₁+k₂}/2`: `E ≤ a + c + 2m + 3`. -/
theorem caseI {a k1 k2 E m D : ℕ} {A B C R : ℤ} (hD : 1 ≤ D) (hDm : D ≤ 2 ^ m)
    (hI : k2 + 2 * m + 6 ≤ k1) (hBb : |B| ≤ 2 ^ (m + 1)) (hCb : |C| ≤ 2 ^ (m + 1))
    (hRW : R = 2 ^ (k1 + k2) * A + (2 ^ k2 * B + C))
    (hK3 : |R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2| * 2 ^ E ≤
      2 ^ (2 * m + 2 + 2 * (a + k1 + k2))) :
    E ≤ 2 * a + k1 + k2 + 2 * m + 3 := by
  generalize hWd : 2 ^ k2 * B + C = W at hRW
  have hW : |W| ≤ ((2 ^ (k2 + m + 2) : ℕ) : ℤ) := by
    rw [← hWd]; push_cast
    have h1 : |(2 : ℤ) ^ k2 * B| ≤ 2 ^ k2 * 2 ^ (m + 1) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left hBb (by positivity)
    have h2 := abs_add_le ((2 : ℤ) ^ k2 * B) C
    have h3 : (2 : ℤ) ^ (m + 1) ≤ 2 ^ k2 * 2 ^ (m + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have e : (2 : ℤ) ^ (k2 + m + 2) = 2 * (2 ^ k2 * 2 ^ (m + 1)) := by ring
    rw [e]; linarith
  have iK : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2 - W ^ 2 =
      2 ^ (k1 + k2) * (2 ^ (k1 + k2) * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) + 2 * A * W) := by
    rw [hRW]; ring
  by_cases hsq : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2 = W ^ 2
  · exfalso
    have h := sq_small hD hsq hW
    have h1 : 3 * 2 ^ (k2 + m + 2) * D ≤ 3 * 2 ^ (k2 + m + 2) * 2 ^ m :=
      Nat.mul_le_mul_left _ hDm
    have h2 : 3 * 2 ^ (k2 + m + 2) * 2 ^ m < 2 ^ (k2 + 2 * m + 4) := by
      have e : 2 ^ (k2 + 2 * m + 4) = 4 * (2 ^ (k2 + m + 2) * 2 ^ m) := by ring
      rw [e, show 3 * 2 ^ (k2 + m + 2) * 2 ^ m = 3 * (2 ^ (k2 + m + 2) * 2 ^ m) by ring]
      have : 0 < 2 ^ (k2 + m + 2) * 2 ^ m := by positivity
      omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h.trans h1) h2)
    omega
  · generalize hK3d : R ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1 + k2)) ^ 2 = K3 at hK3 iK hsq
    generalize hQd : 2 ^ (k1 + k2) * (A ^ 2 - 2 * D ^ 2 * (2 ^ a) ^ 2) + 2 * A * W = Q at iK
    have hQ0 : Q ≠ 0 := by
      intro h0; apply hsq; rw [h0, mul_zero] at iK; linarith
    have hT : (0 : ℤ) < 2 ^ (k1 + k2) := by positivity
    have h1 : (2 : ℤ) ^ (k1 + k2) ≤ |K3 - W ^ 2| := by
      rw [iK, abs_mul, abs_of_pos hT]
      exact le_mul_of_one_le_right hT.le (Int.one_le_abs hQ0)
    have hW2 : W ^ 2 ≤ 2 ^ (2 * k2 + 2 * m + 4) := by
      have := pow_le_pow_left₀ (abs_nonneg W) hW 2
      rw [sq_abs] at this
      push_cast at this
      rw [show (2 : ℤ) ^ (2 * k2 + 2 * m + 4) = (2 ^ (k2 + m + 2)) ^ 2 by ring]
      exact this
    have hW4 : 4 * 2 ^ (2 * k2 + 2 * m + 4) ≤ (2 : ℤ) ^ (k1 + k2) := by
      rw [show (4 : ℤ) * 2 ^ (2 * k2 + 2 * m + 4) = 2 ^ (2 * k2 + 2 * m + 6) by ring]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : |K3 - W ^ 2| ≤ |K3| + W ^ 2 := by
      have := abs_sub K3 (W ^ 2); rwa [abs_of_nonneg (sq_nonneg W)] at this
    have hK3T : (2 : ℤ) ^ (k1 + k2) ≤ 2 * |K3| := by linarith
    have hfin : (2 : ℤ) ^ (k1 + k2 + E) ≤ 2 ^ (2 * m + 3 + 2 * (a + k1 + k2)) := by
      rw [pow_add, show 2 * m + 3 + 2 * (a + k1 + k2) = (2 * m + 2 + 2 * (a + k1 + k2)) + 1
        by ring, pow_succ]
      have := mul_le_mul_of_nonneg_right hK3T (show (0 : ℤ) ≤ 2 ^ E by positivity)
      linarith
    have hfinN : 2 ^ (k1 + k2 + E) ≤ 2 ^ (2 * m + 3 + 2 * (a + k1 + k2)) := by
      exact_mod_cast hfin
    have := (Nat.pow_le_pow_iff_right (by norm_num)).1 hfinN
    omega

/-- Extend a run's approximation to a later precision: lose `2^j` in the scale. -/
theorem extend {x y j m D : ℕ} {A : ℤ}
    (h : |(A : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ x) :
    |(A : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ (y + j) ≤ 2 ^ (m + j) * 2 ^ x := by
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  rw [pow_add, pow_add]
  have := mul_le_mul_of_nonneg_right h hj.le
  linarith [this]

/-- Weaken the scale of a run's approximation. -/
theorem weaken {x y j m D : ℕ} {A : ℤ}
    (h : |(A : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ m * 2 ^ x) :
    |(A : ℝ) - D * 2 ^ x * Real.sqrt 2| * 2 ^ y ≤ 2 ^ (m + j) * 2 ^ x := by
  have : (2 : ℝ) ^ m * 2 ^ x ≤ 2 ^ (m + j) * 2 ^ x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  linarith

/-- **Three runs, slope seven halves** (abstract form): `2E ≤ 7a + 54m + 96`. -/
theorem seven_core {a k1 k2 E m D : ℕ} {A U R : ℤ} (hcE : a + k1 + k2 ≤ E) (hD : 1 ≤ D)
    (hDm : D ≤ 2 ^ m)
    (eA : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ (a + k1) ≤ 2 ^ m * 2 ^ a)
    (eU : |(U : ℝ) - D * 2 ^ (a + k1) * Real.sqrt 2| * 2 ^ (a + k1 + k2) ≤ 2 ^ m * 2 ^ (a + k1))
    (eR : |(R : ℝ) - D * 2 ^ (a + k1 + k2) * Real.sqrt 2| * 2 ^ E ≤ 2 ^ m * 2 ^ (a + k1 + k2)) :
    2 * E ≤ 7 * a + 54 * m + 96 := by
  have cb := cap_of hD hDm eA
  have cc := cap_of hD hDm eU
  have cE := cap_of hD hDm eR
  have h5 := five_halves_core (k := k1) (c := a + k1 + k2) (by omega) hD hDm eA eU
  have hsw := switch_bound (a := a + k1) (k := k2) (c := E) hcE hD hDm eU eR
  -- a short first gap: runs 2, 3 switch, and runs 1, 2 have slope five halves
  by_cases hk1 : k1 ≤ 2 * m + 4
  · omega
  -- a short second gap: merge runs 2, 3 and apply five halves to runs 1, 3
  by_cases hk2 : k2 ≤ 2 * m + 4
  · have eA' := extend (j := k2) eA
    rw [show a + k1 + k2 = a + (k1 + k2) by ring] at eA' eR
    have eR' := weaken (j := k2) eR
    have hDm' : D ≤ 2 ^ (m + k2) := hDm.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := five_halves_core (k := k1 + k2) (c := E) (by omega) hD hDm' eA' eR'
    omega
  have hBb := seam_bound (x := a) (k := k1) (y := a + k1 + k2) (by omega) eA eU
  have hCb := seam_bound (x := a + k1) (k := k2) (y := E) hcE eU eR
  have hK3 := norm_bound hDm hcE eR
  have hAabs := abs_le_of hDm (by omega : a ≤ a + k1) eA
  generalize hBd : U - 2 ^ k1 * A = B at hBb
  generalize hCd : R - 2 ^ k2 * U = C at hCb
  have hU : U = 2 ^ k1 * A + B := by rw [← hBd]; ring
  have hR : R = 2 ^ k2 * U + C := by rw [← hCd]; ring
  -- u ≫ v
  by_cases hI : k2 + 2 * m + 6 ≤ k1
  · have hRW : R = 2 ^ (k1 + k2) * A + (2 ^ k2 * B + C) := by rw [hR, hU]; ring
    have := caseI hD hDm hI hBb hCb hRW hK3
    omega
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
  by_cases hVB : 2 ^ k2 * K2 + 2 * U * C = 2 * B * C
  · -- exceptional branch: `c ≤ 2a + O(m)` and `k₁ ≤ k₂ + O(m)`, then switch on runs 2, 3
    have hE0 : 2 ^ k2 * K2 + 2 ^ (k1 + 1) * A * C = 0 := by linarith
    by_cases hC0 : C = 0
    · exfalso
      rw [hC0, mul_zero, add_zero] at hE0
      exact hK2ne ((mul_eq_zero.1 hE0).resolve_left (by positivity))
    by_cases hkk0 : kk = 0
    · exfalso
      have hsq : U ^ 2 - 2 * D ^ 2 * (2 ^ (a + k1)) ^ 2 = B ^ 2 := by
        rw [hK2d, hK2, hkk0]; ring
      have hUabs := abs_le_of hDm (by omega : a + k1 ≤ a + k1 + k2) eU
      have h := sq_exception (t := m + 1) (M := 2 ^ (m + 1)) hD hsq (by push_cast; exact hBb)
        (natAbs_lt hUabs)
      rw [show 2 ^ (m + 1) * (3 * 2 ^ (m + 1) + 2 ^ (m + 1)) = 2 ^ (2 * m + 4) by ring] at h
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 h
      omega
    have hid : 2 ^ k2 * (B ^ 2 + 2 ^ k1 * kk) + 2 ^ (k1 + 1) * A * C = 0 := by
      rw [← hK2]; exact hE0
    have eA' : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 ≤ 2 ^ m := by
      have ha0 : (0 : ℝ) < 2 ^ a := by positivity
      rw [pow_add] at eA
      have : |(A : ℝ) - D * 2 ^ a * Real.sqrt 2| * 2 ^ k1 * 2 ^ a ≤ 2 ^ m * 2 ^ a := by linarith
      exact le_of_mul_le_mul_right this ha0
    rcases le_or_gt k2 a with hk2a | hk2a
    · have := exc_small hk2a (by omega) hDm hD hBb hCb hC0 hid eA'
      omega
    · have := exc_big hk2a (by omega) hDm hD hBb hCb hC0 hkk0 hid eA' hAabs
      omega
  · -- generic branch
    have := generic_exp hBb hCb hK3 hV hV2 hVB (by omega)
    omega

/-- **Three periodic runs of `√2`, slope seven halves**: runs `p₁, p₂, p₃`-periodic on `[a, b₁)`,
`[b, c₁)`, `[c, E)` with seams `b ≤ b₁ + s`, `c ≤ c₁ + s` end by
`2E ≤ 7a + 54(p₁ + p₂ + p₃ + s) + 96`. -/
theorem three_run_seven_halves {p1 p2 p3 a b1 b c1 c E s : ℕ} (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2)
    (hp3 : 1 ≤ p3) (h1 : a + p1 ≤ b1) (h2 : b + p2 ≤ c1) (h3 : c + p3 ≤ E) (hab : a ≤ b)
    (hbc : b ≤ c) (hs1 : b ≤ b1 + s) (hs2 : c ≤ c1 + s)
    (per1 : PeriodicOn (Real.sqrt 2) p1 a b1) (per2 : PeriodicOn (Real.sqrt 2) p2 b c1)
    (per3 : PeriodicOn (Real.sqrt 2) p3 c E) :
    2 * E ≤ 7 * a + 54 * (p1 + p2 + p3 + s) + 96 := by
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
  exact seven_core (by omega) hD hDm eA eU eR

end NormalNumbers.SqrtTwoRoutes.ThreeRunSevenHalves
