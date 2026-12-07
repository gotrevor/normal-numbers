/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

/-!
# Every late cut, every fixed gap: the transfer from the Cantor sieve

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`CantorSieve m` (open here; the off-resonance sieve argument targets it): for every large `L`
and every odd `Q < 2^(4L+8)` some `Good m` pair `(F, y)` has `y < 4^L` and `y` prime to `Q`.
`slow_all_late`: then EVERY late Newton cut has a unit avoiding `11` for `ℓ + m` digits
(`AllPhasePell.approx_slow` with `L = ⌊ℓ/4⌋`).  The pieces assembling `CantorSieve m` are
`SieveBridge.sieve_bridge` (small primes), the Cantor packing (large primes) and the
off-resonant Fourier decay; this file is only the cut transfer.

**Scope.**  A fixed additive gap `m` at every late cut, not `δ ℓ`; nothing about `11` recurring.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibSieve

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell

/-- **The Cantor sieve conclusion** (open here). -/
def CantorSieve (m : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ Q : ℕ, Q % 2 = 1 → Q < 2 ^ (4 * L + 8) →
    ∃ p : ℕ × ℕ, Good m p ∧ p.2 < 4 ^ L ∧ Nat.Coprime p.2 Q

/-- **Transfer: every late cut.** -/
theorem slow_all_late (m : ℕ) (h : CantorSieve m) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + m + 1) := by
  obtain ⟨L₀, hL⟩ := h
  refine ⟨max 8 (max (8 * L₀ + 8) (4 * m + 16)), fun N hN => ?_⟩
  have h8 : 8 ≤ N := le_trans (le_max_left _ _) hN
  have hNL : 8 * L₀ + 8 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNm : 4 * m + 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hl := ell_half N (by omega)
  set ℓ := N - e N with hℓ
  obtain ⟨mlo, mhi⟩ := mantissa N (by omega)
  rw [← hℓ] at mlo mhi
  have hlo : 2 ^ ℓ < q N := by omega
  have hhi : q N < 2 ^ (ℓ + 1) := by
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
    have : (q N : ℝ) < 2 ^ (ℓ + 1) := by rw [pow_succ]; nlinarith
    exact_mod_cast this
  set L := ℓ / 4 with hLdef
  have hodd : q N % 2 = 1 := Nat.odd_iff.1 (q_odd N)
  have hQ : q N < 2 ^ (4 * L + 8) :=
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨⟨F, y⟩, ⟨hy, hfib, hlo', hgap⟩, hyL, hco⟩ := hL L (by omega) (q N) hodd hQ
  simp only at hy hfib hlo' hgap hyL hco
  have h2 : 2 ^ (m + 2) * y ≤ q N := by
    have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
    have : 2 ^ (m + 2) * y < 2 ^ (m + 2) * 2 ^ (2 * L) :=
      Nat.mul_lt_mul_of_pos_left (h4 ▸ hyL) (by positivity)
    have : 2 ^ (m + 2) * 2 ^ (2 * L) ≤ 2 ^ ℓ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hco2 : Nat.Coprime (2 * y) (q N) :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.2 (q_odd N)) hco
  exact approx_slow N m F y hy hlo' hgap hfib h2 hco2

end NormalNumbers.SqrtTwoRoutes.FibSieve
