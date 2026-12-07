/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzResetLinear

/-!
# Realizing signed reset values

The inverse reset is a two-state recurrence on the 2-adic integers. The first
bit has no q-factor; subsequent rises multiply the residual by q. Telescoping
the recurrence proves an actual `HasSum`, with a uniform dyadic error bound.
-/

namespace NormalNumbers.ConjugateDrift.CollatzResetRealization

open Finset Filter Topology Polynomial
open NormalNumbers.ConjugateDrift.CollatzRunReset
open NormalNumbers.ConjugateDrift.CollatzResetLinear
open NormalNumbers.ConjugateDrift.CollatzTransitionCarrier
open NormalNumbers.ConjugateDrift.CollatzRiseCarrier

/-- State n is the residual after bit n, together with bit n. -/
def IsResetOrbit (q : ℕ) (y : ℤ_[2]) (z : ℕ → ℤ_[2]) (b : ℕ → Bool) : Prop :=
  2 * z 0 = y - (if b 0 then 1 else 0) ∧
    ∀ n, 2 * z (n + 1) = if b n then (if b (n + 1) then z n else z n + 1)
      else (if b (n + 1) then q * z n - 1 else z n)

theorem exists_resetOrbit (q : ℕ) (hq : Odd q) (y : ℤ_[2]) :
    ∃ z b, IsResetOrbit q y z b := by
  classical
  obtain ⟨z₀, b₀, h₀⟩ := inverse_reset_step_exists 1 (by decide) y false
  have hi : 2 * z₀ = y - (if b₀ then 1 else 0) := by
    cases b₀ <;> simpa using h₀
  choose next bit hstep using fun x p => inverse_reset_step_exists q hq x p
  let s : ℕ → ℤ_[2] × Bool := fun n =>
    (fun t : ℤ_[2] × Bool => (next t.1 t.2, bit t.1 t.2))^[n] (z₀, b₀)
  refine ⟨fun n => (s n).1, fun n => (s n).2, hi, ?_⟩
  intro n
  have hs : s (n + 1) = (next (s n).1 (s n).2, bit (s n).1 (s n).2) :=
    Function.iterate_succ_apply' _ _ _
  simpa only [hs] using hstep (s n).1 (s n).2

/-- The finite identity keeps the literal transition count in the denominator. -/
theorem resetOrbit_prefix (q : ℕ) (hq : Odd q) (y : ℤ_[2])
    (z : ℕ → ℤ_[2]) (b : ℕ → Bool) (h : IsResetOrbit q y z b) (n : ℕ) :
    (y : ℚ_[2]) = (∑ e ∈ range (n + 1), (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) +
      2 ^ (n + 1) * ((q : ℚ_[2]) ^ zeroOneCount b n)⁻¹ * (z n : ℚ_[2]) := by
  have hq0 : (q : ℚ_[2]) ≠ 0 := by exact_mod_cast hq.pos.ne'
  induction n with
  | zero =>
    have hi := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) h.1
    simp only [PadicInt.coe_mul, show ((2 : ℤ_[2]) : ℚ_[2]) = 2 from rfl] at hi
    cases hb : b 0 <;>
      norm_num [resetCoeffQ, jump, zeroOneCount, hb] at hi ⊢ <;>
      linear_combination -hi
  | succ n ih =>
    have hs := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) (h.2 n)
    simp only [PadicInt.coe_mul, show ((2 : ℤ_[2]) : ℚ_[2]) = 2 from rfl] at hs
    rw [sum_range_succ, ih]
    simp only [add_assoc, add_right_inj]
    rw [resetCoeffQ, jump, zeroOneCount_succ]
    cases hb : b n <;> cases hb' : b (n + 1) <;>
      norm_num [hb, hb', rise, pow_succ] at hs ⊢ <;>
      field_simp <;> linear_combination -hs

theorem resetOrbit_error_le (q : ℕ) (hq : Odd q) (y : ℤ_[2])
    (z : ℕ → ℤ_[2]) (b : ℕ → Bool) (h : IsResetOrbit q y z b) (n : ℕ) :
    ‖(y : ℚ_[2]) - ∑ e ∈ range (n + 1), (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e‖ ≤
      ((2 : ℝ)⁻¹) ^ (n + 1) := by
  rw [resetOrbit_prefix q hq y z b h n, add_sub_cancel_left,
    norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, norm_two_padic,
    norm_natCast_odd q hq, one_pow, inv_one, mul_one]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one (z n))

@[blueprint (title := "Every inverse signed-reset orbit sums to its initial 2-adic value")]
theorem resetOrbit_hasSum (q : ℕ) (hq : Odd q) (y : ℤ_[2])
    (z : ℕ → ℤ_[2]) (b : ℕ → Bool) (h : IsResetOrbit q y z b) :
    HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]) := by
  have he : Tendsto (fun n => (y : ℚ_[2]) -
      ∑ e ∈ range (n + 1), (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (resetOrbit_error_le q hq y z b h)
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hl := (tendsto_const_nhds (x := (y : ℚ_[2]))).sub he
  simp only [sub_sub_cancel, sub_zero] at hl
  exact (summable_reset q hq b).hasSum_iff_tendsto_nat.mpr
    ((tendsto_add_atTop_iff_nat 1).mp hl)

@[blueprint (title := "Every 2-adic integer is the sum of a signed reset expansion")]
theorem exists_reset_hasSum (q : ℕ) (hq : Odd q) (y : ℤ_[2]) :
    ∃ b : ℕ → Bool,
      HasSum (fun e => (resetCoeffQ q b e : ℚ_[2]) * 2 ^ e) (y : ℚ_[2]) := by
  obtain ⟨z, b, h⟩ := exists_resetOrbit q hq y
  exact ⟨b, resetOrbit_hasSum q hq y z b h⟩

end NormalNumbers.ConjugateDrift.CollatzResetRealization
