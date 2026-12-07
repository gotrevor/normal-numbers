/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseL2

/-!
# The full second moment of the dual Syracuse characteristic function

Lane G, lap 19 (paper analysis of `DualCharL2Bounded`).

`Q_n = Σ_{c < 3^{n+1}} |φ_n(c)|²` is, by Parseval on `ℤ/3^{n+1}`, `3^{n+1}` times the collision
probability of the dual orbit residue `Z mod 3^{n+1}`.  The non-units contribute exactly
`Q_{n-1}` (`dualChar_three_mul`), so `Q_n = 1 + U_0 + ⋯ + U_n` (`fullMass_eq`): the unit
second moment `U_n` is the increment of the normalized collision mass, i.e. `3^{n+1}` times the
probability of a collision mod `3^{n+1}` whose outermost valuations differ (a primitive
collision; split by the number of agreeing outermost valuations).  So `DualCharL2Bounded` says
the collision mass grows at most linearly (`fullMass_le_of_L2Bounded`); numerically
`U_n ≈ 1.22`, so `Q_n ≈ 1.22 n`, against `Q_n = 3` for the uniform law on `1 + 3ℤ` mod `3^{n+1}`
(where `Z` lives) and `Q_n = 3^{n+1}` for a point mass.
-/

namespace NormalNumbers.CollatzMirror

open Finset

/-- `Q_n = Σ_{c < 3^{n+1}} |φ_n(c)|²`. -/
noncomputable def fullMass (n : ℕ) : ℝ := ∑ c ∈ range (3 ^ (n + 1)), ‖dualChar n c‖ ^ 2

/-- Residues below `3^{n+1}` split into units and `3 ×` residues below `3^n`. -/
theorem sum_range_three_pow_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ c ∈ range (3 ^ (n + 1)), f c = ∑ c ∈ unitRes n, f c + ∑ c ∈ range (3 ^ n), f (3 * c) := by
  rw [← sum_filter_not_add_sum_filter (range (3 ^ (n + 1))) (fun c => 3 ∣ c)]
  congr 1
  have hmap : (range (3 ^ (n + 1))).filter (fun c => 3 ∣ c) =
      (range (3 ^ n)).map ⟨fun c => 3 * c, fun a b h => by simpa using h⟩ := by
    ext c
    simp only [mem_filter, mem_range, mem_map]
    constructor
    · rintro ⟨hc, ⟨d, rfl⟩⟩
      exact ⟨d, by rw [pow_succ] at hc; omega, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      show 3 * d < 3 ^ (n + 1) ∧ 3 ∣ 3 * d
      exact ⟨by rw [pow_succ]; omega, dvd_mul_right 3 d⟩
  rw [hmap, sum_map]
  rfl

/-- `Q_{n+1} = U_{n+1} + Q_n`. -/
theorem fullMass_succ (n : ℕ) : fullMass (n + 1) = unitMass (n + 1) + fullMass n := by
  unfold fullMass unitMass
  rw [sum_range_three_pow_split (n + 1)]
  congr 1
  exact sum_congr rfl (fun c _ => by rw [dualChar_three_mul])

theorem fullMass_zero : fullMass 0 = 1 + unitMass 0 := by
  unfold fullMass unitMass
  rw [sum_range_three_pow_split 0]
  simp [dualChar_zero, ex_zero']
  exact add_comm _ _

/-- **The collision mass is the cumulative unit mass.**  `Q_n = 1 + Σ_{k ≤ n} U_k`. -/
theorem fullMass_eq (n : ℕ) : fullMass n = 1 + ∑ k ∈ range (n + 1), unitMass k := by
  induction n with
  | zero => simp [fullMass_zero]
  | succ n ih => rw [fullMass_succ, ih, sum_range_succ _ (n + 1)]; ring

/-- Edge: bounded unit mass gives at most linear growth of the collision mass. -/
theorem fullMass_le_of_L2Bounded (h : DualCharL2Bounded) :
    ∃ C : ℝ, ∀ n : ℕ, fullMass n ≤ 1 + C * (n + 1) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun n => ?_⟩
  rw [fullMass_eq]
  have := sum_le_sum (s := range (n + 1)) (fun k _ => hC k)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  push_cast at this
  linarith

end NormalNumbers.CollatzMirror
