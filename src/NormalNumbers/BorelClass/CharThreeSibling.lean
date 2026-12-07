/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import Architect

/-!
# The characteristic-3 sibling of the boundary-avoiding middle-third Mahler question

Read `docs/borel-class/creative-screen-lap39.md`.

Over `𝔽₃`, let `y = ∑ tⁿ` over the `n` whose ternary digits are all `0` or `1`.  Then
`y = (1 + t) y(t³)` and `y(t³) = y³` (Frobenius), so `(1 + t) y² = 1` (`cantorSeries_sq`).
Coding the coefficient `0 ↦ 2 0 2`, `1 ↦ 2 2 0` gives a series `z` with
`(1 - t³)(1 + t) z = (1 + t)(2 + 2t²) + (1 - t³)(2t - 2t²) y` (`codedSeries_linear`), hence a
quadratic over `𝔽₃(t)` (`codedSeries_quadratic`); `z` is not a rational function
(`codedSeries_irrational`).  Its coefficients avoid `1`, never have two adjacent `0`s and never
four adjacent `2`s (`coded_ne_one`, `coded_no_two_zeros`, `coded_no_four_twos`).

**Role.**  The analogue of "a quadratic irrational lies in the middle-third Cantor set with its
`×3`-orbit a fixed distance from the coarse boundaries `0, 1/3, 2/3, 1`" is TRUE in
characteristic 3.  A proof of an exit-time bound for that restricted class (as claimed in v1 of
Gilson, arXiv 2601.11799) must therefore use an input that fails in characteristic 3.
-/

namespace NormalNumbers.BorelClass.CharThreeSibling

open PowerSeries

/-- All ternary digits of `n` are `0` or `1`. -/
def Ok (n : ℕ) : Prop := ∀ d ∈ Nat.digits 3 n, d ≤ 1

instance (n : ℕ) : Decidable (Ok n) := by unfold Ok; infer_instance

theorem ok_zero : Ok 0 := by simp [Ok]

theorem ok_iff (n : ℕ) : Ok n ↔ n % 3 ≤ 1 ∧ Ok (n / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Ok]
  · unfold Ok
    rw [Nat.digits_def' (by norm_num) hn]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem ok_div {n : ℕ} (h : Ok n) : Ok (n / 3) := ((ok_iff n).mp h).2

theorem ok_div_pow {n : ℕ} (h : Ok n) (j : ℕ) : Ok (n / 3 ^ j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact ok_div ih

theorem ok_pow (K : ℕ) : Ok (3 ^ K) := by
  induction K with
  | zero => simp [Ok]
  | succ K ih =>
    rw [ok_iff, pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by norm_num)]
    exact ⟨by norm_num, ih⟩

/-- A number with leading ternary digit `2` is not `Ok`. -/
theorem not_ok_of_lead_two {K m : ℕ} (h1 : 2 * 3 ^ K ≤ m) (h2 : m < 3 ^ (K + 1)) : ¬ Ok m := by
  intro h
  have hq : m / 3 ^ K = 2 := by
    rw [pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by linarith) (by linarith)
  have := (ok_iff _).mp (ok_div_pow h K)
  rw [hq] at this
  omega

/-- The coefficients of the Cantor series. -/
def a (n : ℕ) : ZMod 3 := if Ok n then 1 else 0

noncomputable def cantorSeries : PowerSeries (ZMod 3) := PowerSeries.mk a

theorem a_eq (n : ℕ) : a n = if n % 3 = 2 then 0 else a (n / 3) := by
  unfold a
  have hi := ok_iff n
  by_cases h : n % 3 = 2
  · rw [if_pos h, if_neg]
    intro h'
    have := (hi.mp h').1
    omega
  · rw [if_neg h]
    by_cases h' : Ok (n / 3)
    · rw [if_pos (hi.mpr ⟨by omega, h'⟩), if_pos h']
    · rw [if_neg (fun h'' => h' (hi.mp h'').2), if_neg h']

theorem coeff_expand_three (f : PowerSeries (ZMod 3)) (n : ℕ) :
    coeff n (PowerSeries.expand 3 (by norm_num) f) = if 3 ∣ n then coeff (n / 3) f else 0 :=
  PowerSeries.coeff_expand _ _ _

/-- `y = (1 + t) y(t³)`. -/
theorem cantorSeries_func :
    cantorSeries = (1 + X) * PowerSeries.expand 3 (by norm_num) cantorSeries := by
  ext n
  rw [add_mul, one_mul, map_add]
  rcases n with _ | n
  · simp [cantorSeries, coeff_expand_three, a, ok_zero]
  · rw [PowerSeries.coeff_succ_X_mul, coeff_expand_three, coeff_expand_three]
    simp only [cantorSeries, coeff_mk]
    rw [a_eq (n + 1)]
    by_cases h0 : (n + 1) % 3 = 0
    · rw [if_neg (by omega), if_pos (Nat.dvd_of_mod_eq_zero h0), if_neg (by omega), add_zero]
    · by_cases h1 : (n + 1) % 3 = 1
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), zero_add,
          show (n + 1) / 3 = n / 3 by omega]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), add_zero]

/-- Frobenius: `y³ = y(t³)`. -/
theorem cantorSeries_cube :
    cantorSeries ^ 3 = PowerSeries.expand 3 (by norm_num) cantorSeries := by
  change cantorSeries ^ 3 = MvPowerSeries.expand 3 _ cantorSeries
  symm
  calc
    MvPowerSeries.expand 3 _ cantorSeries =
        MvPowerSeries.map (frobenius (ZMod 3) 3)
          (MvPowerSeries.expand 3 (by norm_num) cantorSeries) := by
      ext n
      simp
    _ = cantorSeries ^ 3 := MvPowerSeries.map_frobenius_expand 3 (by norm_num)

theorem cantorSeries_ne_zero : cantorSeries ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [cantorSeries, a, ok_zero] at this

/-- **`(1 + t) y² = 1`**: the Cantor series is a quadratic over `𝔽₃(t)`. -/
theorem cantorSeries_sq : (1 + X) * cantorSeries ^ 2 = (1 : PowerSeries (ZMod 3)) := by
  have h := cantorSeries_func
  rw [← cantorSeries_cube] at h
  have h' : cantorSeries * (1 - (1 + X) * cantorSeries ^ 2) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero]
    calc cantorSeries = (1 + X) * cantorSeries ^ 3 := h
      _ = cantorSeries * ((1 + X) * cantorSeries ^ 2) := by ring
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact absurd h0 cantorSeries_ne_zero
  · exact (sub_eq_zero.mp h1).symm

theorem a_cases (m : ℕ) : a m = 0 ∨ a m = 1 := by
  unfold a; split_ifs <;> simp

/-! ### Irrationality of the Cantor series -/

theorem coeff_poly_mul (Q : Polynomial (ZMod 3)) (n : ℕ) :
    coeff n ((Q : PowerSeries (ZMod 3)) * cantorSeries) =
      ∑ i ∈ Finset.range (n + 1), Q.coeff i * a (n - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [cantorSeries]

/-- The Cantor series is not a rational function. -/
theorem cantorSeries_irrational :
    ¬ ∃ P Q : Polynomial (ZMod 3), Q ≠ 0 ∧
      (Q : PowerSeries (ZMod 3)) * cantorSeries = (P : PowerSeries (ZMod 3)) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  set r := Q.natTrailingDegree
  set D := Q.natDegree
  set K := P.natDegree + D + 1 with hKdef
  have hrD : r ≤ D := Q.natTrailingDegree_le_natDegree
  have hK : K < 3 ^ K := Nat.lt_pow_self (by norm_num)
  have hK1 : 3 ^ K ≤ 3 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  set n := 3 ^ (K + 1) + r with hndef
  have hn' : n = 3 ^ K * 3 + r := by rw [hndef, pow_succ]
  clear_value n
  have hPn : P.natDegree < n := by omega
  have hz : ∑ i ∈ Finset.range (n + 1), Q.coeff i * a (n - i) = 0 := by
    rw [← coeff_poly_mul, hPQ, Polynomial.coeff_coe, P.coeff_eq_zero_of_natDegree_lt hPn]
  rw [Finset.sum_eq_single r] at hz
  · rw [show n - r = 3 ^ (K + 1) by omega] at hz
    unfold a at hz
    rw [if_pos (ok_pow _), mul_one] at hz
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ) hz
  · intro i hi hir
    by_cases hlow : i < r
    · rw [Q.coeff_eq_zero_of_lt_natTrailingDegree hlow, zero_mul]
    by_cases hhigh : D < i
    · rw [Q.coeff_eq_zero_of_natDegree_lt hhigh, zero_mul]
    · have hK3 : 3 ^ (K + 1) = 3 ^ K * 3 := pow_succ _ _
      have hiK : i ≤ 3 ^ K := by omega
      have hnot : ¬ Ok (n - i) := not_ok_of_lead_two (K := K) (by omega) (by omega)
      unfold a
      rw [if_neg hnot, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ### The coded series -/

/-- Coding `0 ↦ 2 0 2`, `1 ↦ 2 2 0`. -/
def zc (n : ℕ) : ZMod 3 :=
  if n % 3 = 0 then 2 else if n % 3 = 1 then 2 * a (n / 3) else 2 - 2 * a (n / 3)

noncomputable def codedSeries : PowerSeries (ZMod 3) := PowerSeries.mk zc

/-- The indicator series of the multiples of `3`. -/
noncomputable def tripleSeries : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun n => if 3 ∣ n then 1 else 0

theorem one_sub_mul_tripleSeries : (1 - X ^ 3) * tripleSeries = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [tripleSeries, coeff_mk]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    by_cases h3 : 3 ≤ n
    · rw [if_pos h3]
      by_cases hd : 3 ∣ n
      · rw [if_pos hd, if_pos (by omega)]; simp
      · rw [if_neg hd, if_neg (by omega)]; simp
    · rw [if_neg h3, if_neg (by omega)]; simp

theorem codedSeries_decomp :
    codedSeries = -(tripleSeries + X ^ 2 * tripleSeries) +
      X ^ 2 * PowerSeries.expand 3 (by norm_num) cantorSeries -
      X ^ 1 * PowerSeries.expand 3 (by norm_num) cantorSeries := by
  ext n
  simp only [map_sub, map_add, map_neg, PowerSeries.coeff_X_pow_mul', coeff_expand_three]
  simp only [codedSeries, tripleSeries, cantorSeries, coeff_mk, zc]
  have key : ∀ b : ZMod 3, (2 * b = -b) ∧ (2 - 2 * b = -1 + b) ∧ ((2 : ZMod 3) = -1) := by
    decide
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · rw [if_pos h, if_pos (Nat.dvd_of_mod_eq_zero h)]
    split_ifs <;> first | omega | simp [(key 0).2.2]
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), (key _).1]
    split_ifs <;> first | omega | (rw [show (n - 1) / 3 = n / 3 by omega]; ring)
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), (key _).2.1]
    split_ifs <;> first | omega | (rw [show (n - 2) / 3 = n / 3 by omega]; ring)

/-- **Linear relation** over `𝔽₃(t)` between the coded and the Cantor series. -/
theorem codedSeries_linear :
    (1 - X ^ 3) * (1 + X) * codedSeries =
      -((1 + X) * (1 + X ^ 2)) + (1 - X ^ 3) * (X ^ 2 - X) * cantorSeries := by
  have hS := one_sub_mul_tripleSeries
  have hE := cantorSeries_func
  rw [codedSeries_decomp]
  linear_combination (-((1 + X) * (1 + X ^ 2))) * hS - ((1 - X ^ 3) * (X ^ 2 - X)) * hE

/-- **The coded series is quadratic over `𝔽₃(t)`.** -/
theorem codedSeries_quadratic :
    (1 + X) * ((1 - X ^ 3) * (1 + X) * codedSeries + (1 + X) * (1 + X ^ 2)) ^ 2 =
      ((1 - X ^ 3) * (X ^ 2 - X) : PowerSeries (ZMod 3)) ^ 2 := by
  have hl := codedSeries_linear
  have hq := cantorSeries_sq
  linear_combination (1 + X) * ((1 - X ^ 3) * (1 + X) * codedSeries + (1 + X) * (1 + X ^ 2) +
    (1 - X ^ 3) * (X ^ 2 - X) * cantorSeries) * hl + ((1 - X ^ 3) * (X ^ 2 - X)) ^ 2 * hq

/-- The coded series is not a rational function. -/
theorem codedSeries_irrational :
    ¬ ∃ P Q : Polynomial (ZMod 3), Q ≠ 0 ∧
      (Q : PowerSeries (ZMod 3)) * codedSeries = (P : PowerSeries (ZMod 3)) := by
  rintro ⟨P, Q, hQ, hPQ⟩
  let A : Polynomial (ZMod 3) := (1 - Polynomial.X ^ 3) * (1 + Polynomial.X)
  let B : Polynomial (ZMod 3) := (1 + Polynomial.X) * (1 + Polynomial.X ^ 2)
  let c : Polynomial (ZMod 3) := (1 - Polynomial.X ^ 3) * (Polynomial.X ^ 2 - Polynomial.X)
  have hc : c ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (2 : ZMod 3)) h
    simp only [c, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at this
    revert this; decide
  apply cantorSeries_irrational
  refine ⟨A * P + Q * B, Q * c, mul_ne_zero hQ hc, ?_⟩
  have hl := codedSeries_linear
  simp only [A, B, c, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub,
    Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one]
  linear_combination (-(Q : PowerSeries (ZMod 3))) * hl +
    ((1 - X ^ 3) * (1 + X)) * hPQ

/-! ### Digits of the coded series -/

theorem zc_block (m : ℕ) : zc (3 * m) = 2 ∧ zc (3 * m + 1) = 2 * a m ∧
    zc (3 * m + 2) = 2 - 2 * a m := by
  refine ⟨?_, ?_, ?_⟩
  · simp [zc]
  · have h1 : (3 * m + 1) % 3 = 1 := by omega
    have h2 : (3 * m + 1) / 3 = m := by omega
    simp only [zc, h1, h2]; simp
  · have h1 : (3 * m + 2) % 3 = 2 := by omega
    have h2 : (3 * m + 2) / 3 = m := by omega
    simp only [zc, h1, h2]; simp

theorem zc_cases (n : ℕ) : zc n = 0 ∨ zc n = 2 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, by omega, by omega⟩
  obtain ⟨h0, h1, h2⟩ := zc_block m
  rcases a_cases m with ha | ha <;> interval_cases r <;> simp_all

/-- No two adjacent zeros (orbit away from `0` and `2/3 = 0.2000…`). -/
theorem coded_no_two_zeros (n : ℕ) : ¬ (zc n = 0 ∧ zc (n + 1) = 0) := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, by omega, by omega⟩
  obtain ⟨h0, h1, h2⟩ := zc_block m
  have h3 := (zc_block (m + 1)).1
  rw [show 3 * (m + 1) = 3 * m + 2 + 1 by ring] at h3
  rcases a_cases m with ha | ha <;> interval_cases r <;> simp_all <;> decide

/-- No four adjacent twos (orbit away from `1/3 = 0.0222…` and `1 = 0.222…`). -/
theorem coded_no_four_twos (n : ℕ) : ∃ j < 4, zc (n + j) ≠ 2 := by
  have key : ∀ m, zc (3 * m + 1) ≠ 2 ∨ zc (3 * m + 2) ≠ 2 := by
    intro m
    obtain ⟨-, h1, h2⟩ := zc_block m
    rcases a_cases m with ha | ha
    · left; rw [h1, ha]; decide
    · right; rw [h2, ha]; decide
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, by omega, by omega⟩
  interval_cases r
  · rcases key m with h | h
    · exact ⟨1, by omega, by simpa using h⟩
    · exact ⟨2, by omega, by simpa using h⟩
  · rcases key m with h | h
    · exact ⟨0, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by simpa [add_assoc] using h⟩
  · rcases key (m + 1) with h | h
    · exact ⟨2, by omega, by rw [show 3 * m + 2 + 2 = 3 * (m + 1) + 1 by ring]; exact h⟩
    · exact ⟨3, by omega, by rw [show 3 * m + 2 + 3 = 3 * (m + 1) + 2 by ring]; exact h⟩

/-- **The characteristic-3 sibling.**  Over `𝔽₃` the coded series is a root of a quadratic
over `𝔽₃(t)` with nonzero leading coefficient, is not a rational function, and its coefficients
lie in `{0, 2}` with no `00` and no `2222`: the analogue of a quadratic irrational in the
middle-third Cantor set whose `×3`-orbit stays a fixed distance from `0, 1/3, 2/3, 1`. -/
@[blueprint (title := "Char-3 sibling: a boundary-avoiding quadratic irrational in the middle-third Cantor set over F_3(t)")]
theorem charThree_boundary_sibling :
    (1 + X) * ((1 - X ^ 3) * (1 + X) * codedSeries + (1 + X) * (1 + X ^ 2)) ^ 2 =
        ((1 - X ^ 3) * (X ^ 2 - X) : PowerSeries (ZMod 3)) ^ 2 ∧
      (¬ ∃ P Q : Polynomial (ZMod 3), Q ≠ 0 ∧
        (Q : PowerSeries (ZMod 3)) * codedSeries = (P : PowerSeries (ZMod 3))) ∧
      (∀ n, coeff n codedSeries = 0 ∨ coeff n codedSeries = 2) ∧
      (∀ n, ¬ (coeff n codedSeries = 0 ∧ coeff (n + 1) codedSeries = 0)) ∧
      (∀ n, ∃ j < 4, coeff (n + j) codedSeries ≠ 2) := by
  refine ⟨codedSeries_quadratic, codedSeries_irrational, ?_, ?_, ?_⟩
  · intro n; simpa [codedSeries] using zc_cases n
  · intro n; simpa [codedSeries] using coded_no_two_zeros n
  · intro n; simpa [codedSeries] using coded_no_four_twos n

end NormalNumbers.BorelClass.CharThreeSibling
