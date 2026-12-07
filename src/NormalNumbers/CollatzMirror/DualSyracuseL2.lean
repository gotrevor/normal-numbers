/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracusePow

/-!
# The unit second moment of the dual Syracuse characteristic function

Lane G, lap 18 (toward the open node
`DualCharExpDecay`).

`φ_n(c) = E e(c·dualOrbit a n / 3^{n+1})` depends on `c` only modulo `3^{n+1}`
(`dualChar_add_mul_pow`).  Its unit second moment

    U_n = Σ_{c < 3^{n+1}, 3 ∤ c} |φ_n(c)|²        (`unitMass`)

obeys the exact recursion (`unitMass_succ`)

    U_{n+1} = 3 · Σ_{c < 3^{n+1}, 3 ∤ c} |Σ_{a ≥ 1} 2^{-a} φ_n(c 2^a)|²:

the top phase `e(c/3^{n+2})` has modulus one, and the averaged function is `3^{n+1}`-periodic, so
the three lifts of each unit residue contribute equally.  Writing `c = 2^u` on the cyclic unit
group, the inner sum is the geometric shift average `P g_n`; its Fourier multiplier satisfies
`∫|P̂|² = 1/3` exactly, which is the threefold growth.  So boundedness of `U_n`
(`DualCharL2Bounded`, open) says the rotation average `P` removes on average two thirds of the
`L²` mass, i.e. the spectrum of `u ↦ φ_n(2^u)` is not concentrated near frequency `0`
(rotation-invariant mass).

Edge (`card_large_le_of_L2Bounded`): under `DualCharL2Bounded`, at most `C e^{2εn}` unit
frequencies have `|φ_n(c)| ≥ e^{-εn}`, out of `2·3^n`: exponential decay off a set of
exponentially small density whose exponent tends to the full one as `ε → 0`.
-/

namespace NormalNumbers.CollatzMirror

open Finset
open NormalNumbers.ConjecturePoolCollatzFourier

/-- `φ_n(c)` depends on `c` only modulo `3^{n+1}`. -/
theorem dualChar_add_mul_pow : ∀ n c m : ℕ, dualChar n (c + m * 3 ^ (n + 1)) = dualChar n c := by
  intro n
  induction n with
  | zero =>
    intro c m
    rw [dualChar_zero, dualChar_zero]
    have : ((c + m * 3 ^ (0 + 1) : ℕ) : ℝ) / 3 = (m : ℝ) + (c : ℝ) / 3 := by
      push_cast; ring
    rw [this, ex_nat_add]
  | succ n ih =>
    intro c m
    rw [dualChar_succ, dualChar_succ]
    congr 1
    · have : ((c + m * 3 ^ (n + 1 + 1) : ℕ) : ℝ) / 3 ^ (n + 2) = (m : ℝ) + (c : ℝ) / 3 ^ (n + 2) := by
        push_cast; field_simp; ring
      rw [this, ex_nat_add]
    · congr 1
      funext a
      have : (c + m * 3 ^ (n + 1 + 1)) * 2 ^ (a + 1) =
          c * 2 ^ (a + 1) + (3 * m * 2 ^ (a + 1)) * 3 ^ (n + 1) := by ring
      rw [this, ih]

/-- The rotation average `Σ_{a ≥ 1} 2^{-a} φ_n(c 2^a)`. -/
noncomputable def rotAvg (n c : ℕ) : ℂ :=
  ∑' a : ℕ, (1 / 2 : ℂ) ^ (a + 1) * dualChar n (c * 2 ^ (a + 1))

theorem rotAvg_add_mul_pow (n c m : ℕ) : rotAvg n (c + m * 3 ^ (n + 1)) = rotAvg n c := by
  unfold rotAvg
  congr 1
  funext a
  have : (c + m * 3 ^ (n + 1)) * 2 ^ (a + 1) = c * 2 ^ (a + 1) + (m * 2 ^ (a + 1)) * 3 ^ (n + 1) := by
    ring
  rw [this, dualChar_add_mul_pow]

theorem norm_dualChar_succ (n c : ℕ) : ‖dualChar (n + 1) c‖ = ‖rotAvg n c‖ := by
  rw [dualChar_succ, norm_mul, norm_ex, one_mul]; rfl

/-- The unit residues modulo `3^{n+1}`. -/
def unitRes (n : ℕ) : Finset ℕ := (range (3 ^ (n + 1))).filter fun c => ¬ 3 ∣ c

/-- **The unit second moment** `U_n = Σ_{3 ∤ c < 3^{n+1}} |φ_n(c)|²`. -/
noncomputable def unitMass (n : ℕ) : ℝ := ∑ c ∈ unitRes n, ‖dualChar n c‖ ^ 2

theorem unitMass_nonneg (n : ℕ) : 0 ≤ unitMass n := sum_nonneg (fun _ _ => by positivity)

/-- **The exact recursion of the unit second moment.**
`U_{n+1} = 3 Σ_{3 ∤ c < 3^{n+1}} |Σ_{a≥1} 2^{-a} φ_n(c 2^a)|²`. -/
@[blueprint (title := "Dual Syracuse unit second moment: exact recursion through the rotation average")]
theorem unitMass_succ (n : ℕ) :
    unitMass (n + 1) = 3 * ∑ c ∈ unitRes n, ‖rotAvg n c‖ ^ 2 := by
  set M := 3 ^ (n + 1) with hM
  set f : ℕ → ℝ := fun c => if 3 ∣ c then 0 else ‖rotAvg n c‖ ^ 2 with hf
  have hper : ∀ j x : ℕ, f (x + j * M) = f x := by
    intro j x
    simp only [hf, hM]
    have h3 : (3 ∣ x + j * 3 ^ (n + 1)) ↔ 3 ∣ x := by
      rw [Nat.dvd_add_left (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) j)]
    rw [rotAvg_add_mul_pow]
    simp only [h3]
  have hU : ∀ k : ℕ, ∑ c ∈ (range k).filter (fun c => ¬ 3 ∣ c), ‖rotAvg n c‖ ^ 2 =
      ∑ c ∈ range k, f c := by
    intro k
    rw [sum_filter]
    refine sum_congr rfl (fun c _ => ?_)
    simp only [hf]
    split_ifs <;> rfl
  have hL : unitMass (n + 1) = ∑ c ∈ range (3 ^ (n + 2)), f c := by
    unfold unitMass unitRes
    rw [← hU]
    refine sum_congr rfl (fun c _ => ?_)
    rw [norm_dualChar_succ]
  have hR : ∑ c ∈ unitRes n, ‖rotAvg n c‖ ^ 2 = ∑ c ∈ range M, f c := by
    unfold unitRes; rw [hU]
  rw [hL, hR]
  have h3M : 3 ^ (n + 2) = M + M + M := by rw [hM, pow_succ]; ring
  rw [h3M, sum_range_add, sum_range_add]
  have e1 : ∑ x ∈ range M, f (M + x) = ∑ x ∈ range M, f x :=
    sum_congr rfl (fun x _ => by rw [add_comm, ← hper 1 x, one_mul])
  have e2 : ∑ x ∈ range M, f (M + M + x) = ∑ x ∈ range M, f x :=
    sum_congr rfl (fun x _ => by rw [show M + M + x = x + 2 * M by ring, hper])
  rw [e1, e2]
  ring

/-- **Open conjecture (lap 18): the unit second moment of the dual Syracuse characteristic
function is bounded.**

Evidence (`experiments/collatz_mirror/dual_char_moment_probe.py`, run log `_run.txt`, column
`S2`; control: recursion vs brute force over words, residual `≤ 5e-5` at `n ≤ 3`):
`U_n = 2.000, 2.000, 1.429, 1.565, 1.289, 1.198, 1.200, 1.208, 1.220, 1.222` for `n = 0..9`.
Difficulty check.  Proved: the recursion `unitMass_succ` (`U_{n+1} = 3‖P g_n‖²`), and the trivial
`U_{n+1} ≤ 3 U_n`.  Mechanism: none.  `∫|P̂|² = 1/3` exactly, so `U_n` stays bounded iff the
spectrum of `u ↦ φ_n(2^u)` on the cyclic unit group is flat on average; by Gauss sums this
spectrum is the multiplicative Fourier transform `θ ↦ E χ_θ(Z mod 3^{n+1})` of the 3-adic law of
`Z = Σ_k 3^k 2^{S_k}`, whose additive self-similarity `Z = 1 + 3·2^b Z'` does not pass to
multiplicative characters.  Equivalently `P(Z ≡ Z' mod 3^{n+1}) = O(n/3^{n+1})` (collision
probability of two independent copies at full 3-adic dimension, with the logarithmic factor
coming from the `n + 1` levels).
Would give `card_large_le_of_L2Bounded` (exponential decay of `φ_n` off at most `C e^{2εn}` unit
frequencies).  It does not give `DualCharExpDecay`. -/
def DualCharL2Bounded : Prop := ∃ C : ℝ, ∀ n : ℕ, unitMass n ≤ C

/-- Chebyshev on the unit second moment. -/
theorem card_large_mul_sq_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (((unitRes n).filter fun c => t ≤ ‖dualChar n c‖).card : ℝ) * t ^ 2 ≤ unitMass n := by
  have hsub : (unitRes n).filter (fun c => t ≤ ‖dualChar n c‖) ⊆ unitRes n := filter_subset _ _
  calc (((unitRes n).filter fun c => t ≤ ‖dualChar n c‖).card : ℝ) * t ^ 2
      = ∑ _c ∈ (unitRes n).filter (fun c => t ≤ ‖dualChar n c‖), t ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ (unitRes n).filter (fun c => t ≤ ‖dualChar n c‖), ‖dualChar n c‖ ^ 2 := by
        refine sum_le_sum (fun c hc => ?_)
        exact pow_le_pow_left₀ ht (mem_filter.mp hc).2 2
    _ ≤ unitMass n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- **Edge: bounded unit second moment gives exponential decay off a sparse set.**  Under
`DualCharL2Bounded`, for every `ε > 0` at most `C e^{2εn}` of the `2·3^n` unit frequencies have
`|φ_n(c)| ≥ e^{-εn}`. -/
theorem card_large_le_of_L2Bounded (h : DualCharL2Bounded) : ∃ C : ℝ, ∀ ε : ℝ, ∀ n : ℕ,
    (((unitRes n).filter fun c => Real.exp (-(ε * n)) ≤ ‖dualChar n c‖).card : ℝ) ≤
      C * Real.exp (2 * ε * n) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun ε n => ?_⟩
  have h1 := card_large_mul_sq_le n (Real.exp_pos (-(ε * n))).le
  have hpos : 0 < Real.exp (-(ε * n)) ^ 2 := by positivity
  have hsq : Real.exp (-(ε * n)) ^ 2 * Real.exp (2 * ε * n) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
  have h2 : (((unitRes n).filter fun c => Real.exp (-(ε * n)) ≤ ‖dualChar n c‖).card : ℝ) =
      (((unitRes n).filter fun c => Real.exp (-(ε * n)) ≤ ‖dualChar n c‖).card : ℝ) *
        Real.exp (-(ε * n)) ^ 2 * Real.exp (2 * ε * n) := by
    rw [mul_assoc, hsq, mul_one]
  rw [h2]
  exact mul_le_mul_of_nonneg_right (h1.trans (hC n)) (Real.exp_pos _).le

end NormalNumbers.CollatzMirror
