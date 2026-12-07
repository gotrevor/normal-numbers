/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm

/-!
# Rigid connecting integers: the bracket `T` of a nested pair never vanishes 2-adically

Read `PeriodicHeightNormD.lean` (`two_blocksD`, whose `T = R·value + d·deriv = 0` branch is
`cancel_sizeD`).  Model: `experiments/menu_upper/chain_lp.py
--rigid`.

On the fixed-entry `{43, 55, 67}` path the approximant numerators are odd and the connecting
integers are fixed odd numbers (`N_j = 2^(e_j − e_{j−1}) N_{j−1} + γ_j`).  Then:

* **`bracket_ne_zero`**: if `2^x ∣ q`, `p` and `d` are odd, `a = 2^α a'` with `a'` odd and
  `α + 2 ≤ x`, then `2^r · value a b c p q + d · deriv a b p q ≠ 0` for every `r ≥ 2`.
* **`bracket_zero`**: so `T = 0` with `R = 2^r`, `r ≥ 2`, forces `2^(x−1) ∣ a`.
* `teeth`: the parity hypothesis is needed (`p = 2`, `a = 1`, `q = 4`, `r = 2`: `T = 0`).

**Weight.**  The integer step behind the `--rigid` branch of `chain_lp.py`: the `T = 0` cases of
`two_blocksD` survive only at `2^(x−1) ≤ |a|`, i.e. at depth `x ≤ log₂ H + 1`.  That model lowers
the five-block chain optimum from `17` to `15`; nothing here is a height bound yet.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidTwoAdic
open JointHeightNorm

theorem bracket_ne_zero {a a' b c p q d : ℤ} {x α r : ℕ} (hq : (2 : ℤ) ^ x ∣ q)
    (hp : Odd p) (hd : Odd d) (ha : a = 2 ^ α * a') (ha' : Odd a') (hα : α + 2 ≤ x)
    (hr : 2 ≤ r) : 2 ^ r * value a b c p q + d * JointHeightNorm.deriv a b p q ≠ 0 := by
  obtain ⟨q', rfl⟩ := hq
  subst ha
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hα
  set B : ℤ := 2 * (2 ^ j * d * b * q' + 2 ^ s * (a' * p ^ 2 + 2 ^ j * 4 * b * p * q' +
    2 ^ α * 2 ^ j * 2 ^ j * 16 * c * q' ^ 2)) + d * a' * p with hB
  have key : 2 ^ (2 + s) * value (2 ^ α * a') b c p (2 ^ (α + 2 + j) * q') +
      d * JointHeightNorm.deriv (2 ^ α * a') b p (2 ^ (α + 2 + j) * q') = 2 ^ (α + 1) * B := by
    unfold value JointHeightNorm.deriv
    simp only [hB, pow_add, pow_one]
    ring
  have odd : Odd B := by
    rw [hB]
    exact Even.add_odd (even_two_mul _) ((hd.mul ha').mul hp)
  rw [key]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (fun h => by simp [h] at odd)

/-- **A vanishing bracket at `R = 2^r`, `r ≥ 2`, puts `2^(x−1)` into `a`.** -/
theorem bracket_zero {a b c p q d : ℤ} {x r : ℕ} (ha0 : a ≠ 0) (hq : (2 : ℤ) ^ x ∣ q)
    (hp : Odd p) (hd : Odd d) (hr : 2 ≤ r) (hx : 1 ≤ x)
    (hT : 2 ^ r * value a b c p q + d * JointHeightNorm.deriv a b p q = 0) :
    (2 : ℤ) ^ (x - 1) ∣ a := by
  obtain ⟨α, a', ha, ha'⟩ : ∃ (α : ℕ) (a' : ℤ), a = 2 ^ α * a' ∧ Odd a' := by
    obtain ⟨e, n', h2, h1⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr ha0) 2 (by norm_num)
    have hn' : Odd (n' : ℤ) := by
      rw [Int.odd_coe_nat]; exact Nat.odd_iff.mpr (by omega)
    rcases Int.natAbs_eq a with h | h
    · exact ⟨e, n', by rw [h, h1]; push_cast; ring, hn'⟩
    · exact ⟨e, -n', by rw [h, h1]; push_cast; ring, hn'.neg⟩
  by_contra hn
  have hα : α + 2 ≤ x := by
    by_contra h
    apply hn
    rw [ha]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
  exact bracket_ne_zero hq hp hd ha ha' hα hr hT

/-- The parity hypothesis is needed: with `p = 2` even, `a = 1`, `q = 4` the bracket vanishes
at `r = 2`, though `2^(2−1) ∤ 1`. -/
theorem teeth : 2 ^ 2 * value 1 3 (-2) 2 4 + 1 * JointHeightNorm.deriv 1 3 2 4 = 0 ∧
    (2 : ℤ) ^ 2 ∣ 4 ∧ ¬ (2 : ℤ) ^ (2 - 1) ∣ 1 := by
  refine ⟨by norm_num [value, JointHeightNorm.deriv], by norm_num, by decide⟩

end NormalNumbers.SqrtTwoRoutes.RigidTwoAdic
