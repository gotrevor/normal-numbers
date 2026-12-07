/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SwitchGrid
import NormalNumbers.SqrtTwoRoutes.NafTriple

/-!
# Ternary switches: one base-three digit per legal block

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

Formalized on the `SwitchGrid`
infrastructure.

A block holding three legal labels in arithmetic progression of difference `d`
(`NafTriple.triple`) is a three-way switch.  With multipliers from `SwitchGrid.approx_sqrt`
aimed at `3^t / 3^T`, every address `A < 3^T` is read off in base three.

* `signed_triple`: labels `ℓ 0, ℓ 1, ℓ 2`, legal, `ℓ s = ℓ 0 + s d`, all `≤ 4 |d|`, any sign of
  `d`.
* `switches3_of`: the ternary switch family under a block-width schedule `W` and budget `R`.
* `val3_sub`, `phase3`: phase affine in the digit vector, error `≤ Σ σ_t ε`.
* `tern_sum`: `Σ_{t<T} (A / 3^t % 3) 3^t = A % 3^T`.
* `fibCoverAt_ternary`: if `2^(m+6) ≤ 3^T` then `FibCoverAt ((2m + 2T + 21) 2^T) m` at `1/√2`.

**POSITIVE (kernel), elementary, unconditional.**  With the least such `T`
(`T ≈ (m + 6) log_3 2`), the length is `O(m 2^(0.631 m))`, against `(4m + 31) 2^(m+6)` for the
binary grid (`SwitchGrid.fibCoverAt_explicit`) and `~ 2^(11m)` for `FibCoverAt` through the
even-bit `LinearCutoff` (a stronger class, so not like-for-like).  Still
exponential.  Scope: one alphabet upgrade; three is the universal AP maximum for one block
(`NafTriple.no_four`), NOT an optimality claim for approximate grids or other methods.
-/

namespace NormalNumbers.SqrtTwoRoutes.TernaryGrid

open Finset FibCover SwitchGrid

/-- **Signed triple.**  Three legal labels with `ℓ s = ℓ 0 + s d`, all at most `4 |d|`. -/
theorem signed_triple (d : ℤ) : ∃ ℓ : ℕ → ℕ, ∀ s < 3, ℓ s &&& (ℓ s >>> 1) = 0 ∧
    (ℓ s : ℤ) = ℓ 0 + s * d ∧ ℓ s ≤ 4 * d.natAbs := by
  rcases lt_trichotomy d 0 with h | h | h
  · obtain ⟨x, h0, h1, h2, hb⟩ := NafTriple.triple d.natAbs (by omega)
    refine ⟨fun s => if s = 0 then x + 2 * d.natAbs else if s = 1 then x + d.natAbs else x,
      fun s hs => ?_⟩
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
      simp only [↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] <;>
      refine ⟨by assumption, by push_cast; rw [abs_of_neg h]; ring, by omega⟩
  · subst h
    exact ⟨fun _ => 0, fun s _ => ⟨by simp, by simp, by simp⟩⟩
  · obtain ⟨x, h0, h1, h2, hb⟩ := NafTriple.triple d.natAbs (by omega)
    refine ⟨fun s => x + s * d.natAbs, fun s hs => ?_⟩
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;>
      simp only [zero_mul, add_zero, one_mul] <;>
      refine ⟨by assumption, by push_cast [abs_of_pos h]; try ring, by omega⟩

/-- The value of a digit vector `σ`. -/
def val3 (ℓ : ℕ → ℕ → ℕ) (u : ℕ → ℕ) (T : ℕ) (σ : ℕ → ℕ) : ℕ :=
  ∑ t ∈ range T, ℓ t (σ t) * 2 ^ (u t)

/-- **The ternary switch family.**  Block `t` carries a legal triple `ℓ t 0, ℓ t 1, ℓ t 2` in
AP of difference `dd t`; every digit vector gives a fibbinary value below `2^N`, and digit `1`
of block `t` moves the phase by `c t` within `ε`, mod 1. -/
theorem switches3_of {ξ : ℝ} (c : ℕ → ℝ) {ε : ℝ} (D W R : ℕ → ℕ)
    (H : ∀ u t, ∃ d k : ℤ, d.natAbs ≤ D u ∧ |(d : ℝ) * (2 ^ u * ξ) - c t - k| ≤ ε)
    (hW : ∀ u, 4 * D u < 2 ^ W u)
    (hR : ∀ t N, N ≤ R t → N + 1 + W (N + 1) ≤ R (t + 1)) (T : ℕ) :
    ∃ (ℓ : ℕ → ℕ → ℕ) (dd : ℕ → ℤ) (u : ℕ → ℕ) (N : ℕ) (k : ℕ → ℤ), N ≤ R T ∧
      (∀ σ : ℕ → ℕ, (∀ t, σ t < 3) →
        val3 ℓ u T σ < 2 ^ N ∧ val3 ℓ u T σ &&& (val3 ℓ u T σ >>> 1) = 0) ∧
      (∀ t < T, ∀ s < 3, (ℓ t s : ℤ) = ℓ t 0 + s * dd t) ∧
      ∀ t < T, |(dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t| ≤ ε := by
  induction T with
  | zero =>
    exact ⟨fun _ _ => 0, 0, 0, 0, 0, Nat.zero_le _, fun σ _ => by simp [val3],
      fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩
  | succ T ih =>
    obtain ⟨ℓ, dd, u, N, k, hNR, hval, hap, hph⟩ := ih
    obtain ⟨d, kd, hdD, hd⟩ := H (N + 1) T
    obtain ⟨ℓ', hℓ'⟩ := signed_triple d
    have hWd : ∀ s < 3, ℓ' s < 2 ^ W (N + 1) := fun s hs => by
      have := (hℓ' s hs).2.2; have := hW (N + 1); omega
    refine ⟨fun t => if t = T then ℓ' else ℓ t, fun t => if t = T then d else dd t,
      fun t => if t = T then N + 1 else u t, N + 1 + W (N + 1),
      fun t => if t = T then kd else k t, hR T N hNR, ?_, ?_, ?_⟩
    · intro σ hσ
      have hsplit : val3 (fun t => if t = T then ℓ' else ℓ t)
          (fun t => if t = T then N + 1 else u t) (T + 1) σ =
          2 ^ (N + 1) * ℓ' (σ T) + val3 ℓ u T σ := by
        rw [val3, sum_range_succ, val3]
        simp only [↓reduceIte]
        rw [add_comm, mul_comm]
        congr 1
        apply sum_congr rfl
        intro t ht
        have : t ≠ T := by have := mem_range.mp ht; omega
        simp [this]
      rw [hsplit]
      obtain ⟨hlt, hfib⟩ := hval σ hσ
      have hz := hWd (σ T) (hσ T)
      refine ⟨?_, concat hfib (hℓ' (σ T) (hσ T)).1 hlt⟩
      rw [pow_add 2 (N + 1)]
      have : 2 ^ (N + 1) * ℓ' (σ T) + 2 ^ (N + 1) ≤ 2 ^ (N + 1) * 2 ^ W (N + 1) := by
        rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hz
      have : val3 ℓ u T σ < 2 ^ (N + 1) := lt_of_lt_of_le hlt
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    · intro t ht s hs
      by_cases htT : t = T
      · subst htT; simp only [↓reduceIte]; exact (hℓ' s hs).2.1
      · simp only [htT, if_false]; exact hap t (by omega) s hs
    · intro t ht
      by_cases htT : t = T
      · subst htT
        simp only [↓reduceIte]
        convert hd using 2; ring
      · simp only [htT, if_false]
        exact hph t (by omega)

/-- `val3 σ - val3 0` is the digit-weighted sum of the block differences. -/
theorem val3_sub (ℓ : ℕ → ℕ → ℕ) (dd : ℕ → ℤ) (u : ℕ → ℕ) (T : ℕ) (σ : ℕ → ℕ)
    (hσ : ∀ t, σ t < 3) (hap : ∀ t < T, ∀ s < 3, (ℓ t s : ℤ) = ℓ t 0 + s * dd t) :
    (val3 ℓ u T σ : ℤ) = val3 ℓ u T (fun _ => 0) +
      ∑ t ∈ range T, (σ t : ℤ) * dd t * 2 ^ (u t) := by
  rw [val3, val3]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [hap t (mem_range.mp ht) (σ t) (hσ t)]
  ring

/-- **The phase is affine in the digit vector**, error `≤ Σ σ_t ε`, mod 1. -/
theorem phase3 {ξ : ℝ} (ℓ : ℕ → ℕ → ℕ) (dd : ℕ → ℤ) (u : ℕ → ℕ) (T : ℕ) (c : ℕ → ℝ) {ε : ℝ}
    (k : ℕ → ℤ) (hε : 0 ≤ ε) (hap : ∀ t < T, ∀ s < 3, (ℓ t s : ℤ) = ℓ t 0 + s * dd t)
    (hph : ∀ t < T, |(dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t| ≤ ε) (σ : ℕ → ℕ)
    (hσ : ∀ t, σ t < 3) :
    ∃ K : ℤ, |(val3 ℓ u T σ : ℝ) * ξ - val3 ℓ u T (fun _ => 0) * ξ -
      ∑ t ∈ range T, (σ t : ℝ) * c t - K| ≤ 2 * T * ε := by
  refine ⟨∑ t ∈ range T, (σ t : ℤ) * k t, ?_⟩
  have hv : (val3 ℓ u T σ : ℝ) = val3 ℓ u T (fun _ => 0) +
      ∑ t ∈ range T, (σ t : ℝ) * dd t * 2 ^ (u t) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (val3_sub ℓ dd u T σ hσ hap)
    push_cast at this ⊢; exact this
  have : (val3 ℓ u T σ : ℝ) * ξ - val3 ℓ u T (fun _ => 0) * ξ - ∑ t ∈ range T, (σ t : ℝ) * c t -
      ((∑ t ∈ range T, (σ t : ℤ) * k t : ℤ) : ℝ) =
      ∑ t ∈ range T, (σ t : ℝ) * ((dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t) := by
    rw [hv]; push_cast
    rw [add_mul, sum_mul]
    have : ∑ t ∈ range T, (σ t : ℝ) * ((dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t) =
        ∑ t ∈ range T, (σ t : ℝ) * dd t * 2 ^ (u t) * ξ - ∑ t ∈ range T, (σ t : ℝ) * c t -
          ∑ t ∈ range T, (σ t : ℝ) * k t := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intro t _; ring
    rw [this]; ring
  rw [this]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ t ∈ range T, |(σ t : ℝ) * ((dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t)| ≤ 2 * ε := by
    intro t ht
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : (σ t : ℝ) ≤ 2 := by have := hσ t; exact_mod_cast (by omega : σ t ≤ 2)
    have := hph t (mem_range.mp ht)
    have := abs_nonneg ((dd t : ℝ) * 2 ^ (u t) * ξ - c t - k t)
    nlinarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  linarith

/-- **Base-three digits.**  `Σ_{t<T} (A / 3^t % 3) 3^t = A % 3^T`. -/
theorem tern_sum (A T : ℕ) : ∑ t ∈ range T, A / 3 ^ t % 3 * 3 ^ t = A % 3 ^ T := by
  induction T with
  | zero => simp [Nat.mod_one]
  | succ T ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.mod_mul]
    ring

private theorem pow_aux (q u : ℕ) : 4 * (4 * 4 ^ q * 2 ^ u) = 2 ^ (2 * q + u + 4) := by
  rw [pow_add, pow_add, pow_mul]; norm_num; ring

/-- **Explicit ternary fibbinary cover at `1/√2`**, elementary and unconditional: if
`2^(m+6) ≤ 3^T` then `FibCoverAt ((2m + 2T + 21) 2^T) m`.  Multipliers from
`SwitchGrid.approx_sqrt` with `Q = 2^(m+T+7)`; block `t` has width `2 q0 + u + 5`. -/
theorem fibCoverAt_ternary (m T : ℕ) (hT : 2 ^ (m + 6) ≤ 3 ^ T) :
    FibWitness.FibCoverAt ((2 * m + 2 * T + 21) * 2 ^ T) m := by
  set q0 := m + T + 7 with hq0
  set C := 2 * q0 + 7 with hC
  set Q : ℕ := 2 ^ q0
  have hQ : 0 < Q := by positivity
  set ε : ℝ := 1 / (2 * (Q + 1))
  set c : ℕ → ℝ := fun t => (3 : ℝ) ^ t / 3 ^ T
  have H : ∀ u t, ∃ d k : ℤ, d.natAbs ≤ 4 * 4 ^ q0 * 2 ^ u ∧
      |(d : ℝ) * (2 ^ u * (√2)⁻¹) - c t - k| ≤ ε := by
    intro u t
    obtain ⟨d, k, hd, he⟩ := approx_sqrt u Q hQ (c t)
    refine ⟨d, k, ?_, he⟩
    have hQ4 : (Q : ℤ) ^ 2 = 4 ^ q0 := by
      rw [show (Q : ℤ) = 2 ^ q0 by simp [Q], ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hQ4] at hd
    have : (d.natAbs : ℤ) ≤ ((4 * 4 ^ q0 * 2 ^ u : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hd
    exact_mod_cast this
  have hW : ∀ u, 4 * (4 * 4 ^ q0 * 2 ^ u) < 2 ^ (2 * q0 + u + 5) := by
    intro u
    rw [pow_aux]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hR : ∀ t N, N ≤ (2 ^ t - 1) * C →
      N + 1 + (2 * q0 + (N + 1) + 5) ≤ (2 ^ (t + 1) - 1) * C := by
    intro t N hN
    have h2 : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by
      have := Nat.one_le_two_pow (n := t); rw [pow_succ]; omega
    rw [h2]
    obtain ⟨P, hP⟩ : ∃ P, P = (2 ^ t - 1) * C := ⟨_, rfl⟩
    have : (2 * (2 ^ t - 1) + 1) * C = 2 * P + C := by rw [hP]; ring
    rw [this]; rw [← hP] at hN; omega
  obtain ⟨ℓ, dd, u, N, k, hNR, hval, hap, hph⟩ :=
    switches3_of (ξ := (√2)⁻¹) c (ε := ε) (fun u => 4 * 4 ^ q0 * 2 ^ u)
      (fun u => 2 * q0 + u + 5) (fun t => (2 ^ t - 1) * C) H hW hR T
  have hε0 : 0 ≤ ε := by positivity
  have hTε : 2 * (T : ℝ) * ε ≤ 1 / 2 ^ (m + 7) := by
    have hnat : 2 * T * 2 ^ (m + 7) ≤ 2 * (Q + 1) := by
      have h1 : T < 2 ^ T := Nat.lt_two_pow_self
      have : Q = 2 ^ T * 2 ^ (m + 7) := by
        rw [← pow_add]; show 2 ^ (m + T + 7) = _; congr 1; omega
      rw [this]
      nlinarith [Nat.one_le_two_pow (n := m + 7)]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnat
  set σ : ℕ → ℕ → ℕ := fun A t => A / 3 ^ t % 3
  have hσ : ∀ A t, σ A t < 3 := fun A t => Nat.mod_lt _ (by norm_num)
  have hcov := cover_of_grid (ξ := (√2)⁻¹) m N (3 ^ T) hT (fun A => val3 ℓ u T (σ A))
    ((val3 ℓ u T (fun _ => 0) : ℝ) * (√2)⁻¹) (fun A => hval (σ A) (hσ A)) fun A hA => by
    obtain ⟨K, hK⟩ := phase3 ℓ dd u T c k hε0 hap hph (σ A) (hσ A)
    have hsum : ∑ t ∈ range T, (σ A t : ℝ) * c t = A / ((3 ^ T : ℕ) : ℝ) := by
      have e := tern_sum A T
      rw [Nat.mod_eq_of_lt hA] at e
      simp only [c]
      have : ∑ t ∈ range T, (σ A t : ℝ) * ((3 : ℝ) ^ t / 3 ^ T) =
          ((∑ t ∈ range T, σ A t * 3 ^ t : ℕ) : ℝ) / 3 ^ T := by
        push_cast; rw [sum_div]; apply sum_congr rfl; intro t _; ring
      rw [this]; push_cast; congr 1; exact_mod_cast e
    rw [hsum] at hK
    exact ⟨A, K, hK.trans hTε⟩
  intro x
  obtain ⟨F, hF, hfib, kk, h1, h2⟩ := hcov x
  refine ⟨F, lt_of_lt_of_le hF (Nat.pow_le_pow_right (by norm_num) ?_), hfib, kk,
    by rw [div_eq_mul_inv]; exact h1, by rw [div_eq_mul_inv]; exact h2⟩
  have hN' : N ≤ (2 ^ T - 1) * C := hNR
  have hb : (2 ^ T - 1) * C ≤ C * 2 ^ T := by
    rw [mul_comm C]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hC' : C = 2 * m + 2 * T + 21 := by omega
  rw [← hC']; exact hN'.trans hb

end NormalNumbers.SqrtTwoRoutes.TernaryGrid
