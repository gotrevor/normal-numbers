/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseNewton
import NormalNumbers.SqrtTwoRoutes.TrinomialWords
import NormalNumbers.SqrtTwoRoutes.AllPhaseRidout

/-!
# Pell slow units at Newton cuts of `√2`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

A Pell pair `x² + 1 = 2y²` has `y√2 - x = 1/(x + y√2) > 0`.  If `k x` is fibbinary (no two
adjacent ones in binary), the unit `s = 2ky` satisfies `s/√2 = kx + k/(x + y√2)`, and at the odd
core `q = ⌊2^ℓ √2⌋` (`core_bounds`) the floor `⌊2^(ℓ+m) s/q⌋ = 2^m k x` whenever
`2^(m+1) k ≤ x` and `2^(m+2) k y ≤ q`.  So (`pell_slow`) the first `ℓ + m` digits of `s/q` are
`0…0`, the bits of `k x`, and `m` zeros: `SlowUnit (q N) (ℓ + m + 1)`.

With `b = log₂ x ≈ ℓ/2` this is a unit avoiding `11` for about `ℓ + b - log₂ k` digits.  Under
Ridout (`AllPhaseRidout.failsLate_of_ridout`) it would decide `AllPhaseFailsLate` as soon as every
late cut has a Pell numerator `x ≈ 2^(ℓ/2)` with a fibbinary multiple `k x`, `k ≤ x^(1-γ)`.
Numerically the least such `k` has `log₂ k ≈ 0.42 b` (`experiments/allphase/kmin.c`); that is
not proved.  `failsLate_of_pell` packages the reduction: `RidoutDyadic` and `PellWitnesses δ`
(every late cut has an admissible Pell pair, multiplier and gap `m ≥ δ ℓ`, the pair allowed to vary
with the cut to meet the gcd condition) give `AllPhaseFailsLate`.  A bound for every Pell numerator
would be more than needed, and no bound `k ≤ q^(1-γ)` holds for all odd moduli (the
Mersenne control, `2^b - 1` needs `k > 2^(b-2)`).

**Fixed extra length.**  `approx_slow` keeps only what `pell_slow` uses: `y√2` just
above a fibbinary `F`.  `ell_half` (`N ≤ 2ℓ`, from `τ_N < 1` and `core_tau_lower`) makes every fixed
`2^(m+2) y ≤ q N` eventually true.  `slow_fixed_gap`: given `FibApprox` (a density lemma,
open here), for each fixed `m, r` every late cut with `ω(q N) ≤ r` has `SlowUnit (q N) (ℓ + m + 1)`,
via `r + 1` pairwise coprime `y` (`coprime_family`) and a pigeonhole on the prime factors of `q N`.
No Ridout.  Witness search: `experiments/allphase/fibapprox.py`.  Control:
`experiments/allphase/pell_check.py` (429 instances, exact).
-/

namespace NormalNumbers.SqrtTwoRoutes.AllPhasePell

open NormalNumbers NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase

/-- The odd core brackets `2^ℓ √2`. -/
theorem core_bounds (N : ℕ) (hq : 2 ≤ q N) :
    (q N : ℝ) < 2 ^ (N - e N) * √2 ∧ 2 ^ (N - e N) * √2 < q N + 1 := by
  have hc := pN_core N
  have hl : 1 ≤ N - e N := by
    by_contra h0
    have : N - e N = 0 := by omega
    rw [this] at hc
    have : pN 0 = 1 := by unfold pN; norm_num
    omega
  have h7 := core_tau_lower N hl
  have hu := uN_mem (N - e N)
  constructor
  · have : 0 < uN (N - e N) := by
      by_contra h; push Not at h
      have : uN (N - e N) = 0 := le_antisymm h hu.1
      rw [this] at h7; linarith
    unfold uN at this; rw [hc] at this; linarith
  · have := lt_pN_add_one (N - e N); rw [hc] at this; exact this

/-- Bits of a fibbinary number shifted left: no two adjacent ones. -/
theorem no_adj (F m j : ℕ) (hF : F &&& (F >>> 1) = 0) (hj : 1 ≤ j) :
    ¬ ((F * 2 ^ m) / 2 ^ j % 2 = 1 ∧ (F * 2 ^ m) / 2 ^ (j - 1) % 2 = 1) := by
  rintro ⟨ha, hb⟩
  by_cases hjm : m ≤ j - 1
  · have e1 : (F * 2 ^ m) / 2 ^ j = F / 2 ^ (j - m) := by
      rw [show j = (j - m) + m by omega, pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
      congr 2; omega
    have e2 : (F * 2 ^ m) / 2 ^ (j - 1) = F / 2 ^ (j - 1 - m) := by
      rw [show j - 1 = (j - 1 - m) + m by omega, pow_add,
        Nat.mul_div_mul_right _ _ (by positivity)]
      congr 2; omega
    rw [e1] at ha; rw [e2] at hb
    have : (F &&& (F >>> 1)).testBit (j - 1 - m) = true := by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq]
      rw [show 1 + (j - 1 - m) = j - m by omega]
      simp [ha, hb]
    rw [hF] at this; simp at this
  · have : (F * 2 ^ m) / 2 ^ (j - 1) = F * 2 ^ (m - (j - 1)) := by
      rw [show m = (m - (j - 1)) + (j - 1) by omega, pow_add, ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
      congr 2; omega
    rw [this, show m - (j - 1) = (m - (j - 1) - 1) + 1 by omega, pow_succ] at hb
    rw [← mul_assoc, Nat.mul_mod_left] at hb
    omega

/-- **Pell slow unit.**  A Pell pair `x² + 1 = 2y²` and a fibbinary multiple `k x` give the unit
`s = 2ky`, whose first `ℓ + m` digits are `0…0`, the bits of `k x`, then `m` zeros. -/
theorem pell_slow (N m k x y : ℕ) (hpell : x ^ 2 + 1 = 2 * y ^ 2) (hk : 0 < k)
    (hfib : (k * x) &&& ((k * x) >>> 1) = 0) (h1 : 2 ^ (m + 1) * k ≤ x)
    (h2 : 2 ^ (m + 2) * k * y ≤ q N) (hcop : Nat.Coprime (2 * k * y) (q N)) :
    SlowUnit (q N) (N - e N + m + 1) := by
  set ℓ := N - e N
  set Q := q N
  set s := 2 * k * y
  have hx : 1 ≤ x := by
    have : k ≤ 2 ^ (m + 1) * k := Nat.le_mul_of_pos_left k (by positivity)
    omega
  have hy : 1 ≤ y := by nlinarith
  have hQ4 : 4 ≤ Q := by
    have : 4 * 1 * 1 ≤ 2 ^ (m + 2) * k * y := by
      have : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul (Nat.mul_le_mul this hk) hy
      simpa using this
    omega
  obtain ⟨hQlt0, hQgt0⟩ := core_bounds N (by omega)
  have hQlt : (Q : ℝ) < 2 ^ ℓ * √2 := hQlt0
  have hQgt : 2 ^ ℓ * √2 < (Q : ℝ) + 1 := hQgt0
  have hsQ : s < Q := by
    have : s < 2 ^ (m + 2) * k * y := by
      simp only [s]
      have : 2 < 2 ^ (m + 2) := by
        calc 2 < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hky : 0 < k * y := by positivity
      nlinarith
    omega
  refine ⟨s, Nat.mul_pos (Nat.mul_pos two_pos hk) hy, hsQ, hcop, fun v hv hocc => ?_⟩
  -- the floor
  set F := k * x
  have hs2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpellR : (x : ℝ) ^ 2 + 1 = 2 * y ^ 2 := by exact_mod_cast hpell
  set z := (y : ℝ) * √2
  have hz2 : z ^ 2 = x ^ 2 + 1 := by simp only [z]; rw [mul_pow, hsq]; linarith
  have hzx : (x : ℝ) < z := by
    have : (0 : ℝ) ≤ z := by positivity
    nlinarith
  have hz2y : z ≤ 2 * y := by
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    simp only [z]; nlinarith
  have hη : (z - x) * (z + x) = 1 := by nlinarith
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have h1R : (2 : ℝ) ^ (m + 1) * k ≤ x := by exact_mod_cast h1
  have h2R : (2 : ℝ) ^ (m + 2) * k * y ≤ Q := by exact_mod_cast h2
  have hfloor : ⌊(s : ℝ) / Q * 2 ^ (ℓ + m)⌋₊ = F * 2 ^ m := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hsR : (s : ℝ) = 2 * k * y := by simp only [s]; push_cast; ring
    have hFR : ((F * 2 ^ m : ℕ) : ℝ) = k * x * 2 ^ m := by simp only [F]; push_cast; ring
    rw [hFR, hsR, div_mul_eq_mul_div, le_div_iff₀ hQR, div_lt_iff₀ hQR, pow_add]
    -- `2ky 2^ℓ = √2 2^ℓ z`, `z = x + η`, `η = 1/(z + x)`
    have hkey : (2 : ℝ) * k * y * (2 ^ ℓ * 2 ^ m) = 2 ^ m * k * (2 ^ ℓ * √2) * z := by
      simp only [z]
      have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (-((2 : ℝ) ^ m * k * 2 ^ ℓ * y)) * h22
    rw [hkey]
    constructor
    · -- lower: `Q < 2^ℓ √2` and `x < z`
      calc (k : ℝ) * x * 2 ^ m * Q = 2 ^ m * k * Q * x := by ring
        _ ≤ 2 ^ m * k * Q * z := mul_le_mul_of_nonneg_left hzx.le (by positivity)
        _ ≤ 2 ^ m * k * (2 ^ ℓ * √2) * z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQlt.le (by positivity))
              (by positivity)
    · -- upper: `2^ℓ √2 < Q + 1`, `2^m k (z - x) < 1/4`, `2^m k x < 2^ℓ √2 / 2`
      set A := (2 : ℝ) ^ ℓ * √2
      have hA4 : 4 < A := by
        have : (4 : ℝ) ≤ Q := by exact_mod_cast hQ4
        linarith
      have hη4 : 2 ^ m * k * (z - x) < 1 / 4 := by
        have hzx' : 0 < z + x := by linarith
        have hηv : z - x = 1 / (z + x) := by field_simp; linarith
        rw [hηv]
        have : 2 ^ m * k * 2 ≤ (x : ℝ) := by rw [pow_succ] at h1R; linarith
        rw [mul_one_div, div_lt_iff₀ hzx']
        nlinarith
      have hkx : 2 ^ m * k * x * 2 < A := by
        have : (2 : ℝ) ^ (m + 2) * k * y = 2 ^ m * k * y * 4 := by rw [pow_add]; ring
        nlinarith
      have hQA : A - 1 < Q := by linarith
      have hc : (0 : ℝ) < k * x * 2 ^ m + 1 := by positivity
      have e1 := mul_lt_mul_of_pos_left hQA hc
      have e2 : 2 ^ m * k * A * z = 2 ^ m * k * x * A + A * (2 ^ m * k * (z - x)) := by ring
      have e3 := mul_lt_mul_of_pos_left hη4 (by linarith : (0 : ℝ) < A)
      have e4 : (k * x * 2 ^ m + 1 : ℝ) * (A - 1)
          = 2 ^ m * k * x * A - 2 ^ m * k * x + A - 1 := by ring
      rw [e2]
      linarith
  -- digits through `ℓ + m` are bits of `F 2^m`
  have hdig : ∀ i, i < ℓ + m →
      digitOf 2 (Int.fract ((s : ℝ) / Q)) i = F * 2 ^ m / 2 ^ (ℓ + m - 1 - i) % 2 := by
    intro i hi
    have h0 : (0 : ℝ) ≤ s / Q := by positivity
    have h1' : (s : ℝ) / Q < 1 := by
      rw [div_lt_one hQR]; exact_mod_cast hsQ
    rw [TrinomialWords.digit_of_floor _ h0 h1' (ℓ + m) i (by omega), hfloor]
  have d0 := hocc 0 (by simp)
  have d1 := hocc 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at d0 d1
  rw [hdig v (by omega)] at d0
  rw [hdig (v + 1) (by omega)] at d1
  refine no_adj F m (ℓ + m - 1 - v) hfib (by omega) ⟨?_, ?_⟩
  · exact d0
  · rw [show ℓ + m - 1 - v - 1 = ℓ + m - 1 - (v + 1) by omega]; exact d1

theorem slowUnit_mono {q L L' : ℕ} (h : SlowUnit q L) (hL : L' ≤ L) : SlowUnit q L' := by
  obtain ⟨s, h0, hs, hc, hw⟩ := h
  exact ⟨s, h0, hs, hc, fun v hv => hw v (by omega)⟩

/-- **Pell witnesses at every late cut** (open; the cut may choose its own Pell pair, multiplier
and gap).  For one fixed `δ > 0`, every late cut has a Pell pair, a fibbinary multiple `k x`,
and `m ≥ δ ℓ` meeting `pell_slow`'s hypotheses. -/
def PellWitnesses (δ : ℝ) : Prop :=
  ∃ N₀, ∀ N, N₀ ≤ N → ∃ m k x y : ℕ, x ^ 2 + 1 = 2 * y ^ 2 ∧ 0 < k ∧
    (k * x) &&& ((k * x) >>> 1) = 0 ∧ 2 ^ (m + 1) * k ≤ x ∧ 2 ^ (m + 2) * k * y ≤ q N ∧
    Nat.Coprime (2 * k * y) (q N) ∧ δ * ((N - e N : ℕ) : ℝ) ≤ m

/-- **The all-phase route fails at every late cut**, given Ridout and Pell witnesses. -/
theorem failsLate_of_pell (hR : PairWindow.RidoutDyadic) (δ : ℝ) (hδ : 0 < δ)
    (hP : PellWitnesses δ) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := hP
  refine AllPhaseRidout.failsLate_of_ridout hR δ hδ ⟨N₀, fun N hN => ?_⟩
  obtain ⟨m, k, x, y, hpell, hk, hfib, h1, h2, hcop, hm⟩ := hN₀ N hN
  refine slowUnit_mono (pell_slow N m k x y hpell hk hfib h1 h2 hcop) ?_
  apply Nat.floor_le_of_le
  push_cast
  linarith

/-- **Approximation slow unit.**  If `y √2` sits just above a fibbinary integer `F`
(`2^m (y√2 - F) < 1/4`) and `2^(m+2) y ≤ q`, the unit `2y` reads `0…0`, the bits of `F`, then
`m` zeros. -/
theorem approx_slow (N m F y : ℕ) (hy : 0 < y) (hlo : (F : ℝ) < y * √2)
    (hgap : 2 ^ m * (y * √2 - F) < 1 / 4) (hfib : F &&& (F >>> 1) = 0)
    (h2 : 2 ^ (m + 2) * y ≤ q N) (hcop : Nat.Coprime (2 * y) (q N)) :
    SlowUnit (q N) (N - e N + m + 1) := by
  set ℓ := N - e N
  set Q := q N
  set s := 2 * y
  have hQ4 : 4 ≤ Q := by
    have : 4 ≤ 2 ^ (m + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul this hy
    omega
  obtain ⟨hQlt0, hQgt0⟩ := core_bounds N (by omega)
  have hQlt : (Q : ℝ) < 2 ^ ℓ * √2 := hQlt0
  have hQgt : 2 ^ ℓ * √2 < (Q : ℝ) + 1 := hQgt0
  have hsQ : s < Q := by
    have : 2 < 2 ^ (m + 2) := by
      calc 2 < 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : s < 2 ^ (m + 2) * y := by simp only [s]; nlinarith
    omega
  refine ⟨s, by simp only [s]; omega, hsQ, hcop, fun v hv hocc => ?_⟩
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have h2R : (2 : ℝ) ^ (m + 2) * y ≤ Q := by exact_mod_cast h2
  set z := (y : ℝ) * √2
  have hz2y : z ≤ 2 * y := by
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    simp only [z]; nlinarith [(by exact_mod_cast hy : (0 : ℝ) < y)]
  have hfloor : ⌊(s : ℝ) / Q * 2 ^ (ℓ + m)⌋₊ = F * 2 ^ m := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hsR : (s : ℝ) = 2 * y := by simp only [s]; push_cast; ring
    have hFR : ((F * 2 ^ m : ℕ) : ℝ) = F * 2 ^ m := by push_cast; ring
    rw [hFR, hsR, div_mul_eq_mul_div, le_div_iff₀ hQR, div_lt_iff₀ hQR, pow_add]
    have hkey : (2 : ℝ) * y * (2 ^ ℓ * 2 ^ m) = 2 ^ m * (2 ^ ℓ * √2) * z := by
      simp only [z]
      have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (-((2 : ℝ) ^ m * 2 ^ ℓ * y)) * h22
    rw [hkey]
    constructor
    · calc (F : ℝ) * 2 ^ m * Q = 2 ^ m * Q * F := by ring
        _ ≤ 2 ^ m * Q * z := mul_le_mul_of_nonneg_left hlo.le (by positivity)
        _ ≤ 2 ^ m * (2 ^ ℓ * √2) * z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQlt.le (by positivity))
              (by positivity)
    · set A := (2 : ℝ) ^ ℓ * √2
      have hA4 : 4 < A := by
        have : (4 : ℝ) ≤ Q := by exact_mod_cast hQ4
        linarith
      have hkx : 2 ^ m * (F : ℝ) * 2 < A := by
        have : (2 : ℝ) ^ (m + 2) * y = 2 ^ m * y * 4 := by rw [pow_add]; ring
        nlinarith
      have hQA : A - 1 < Q := by linarith
      have hc : (0 : ℝ) < F * 2 ^ m + 1 := by positivity
      have e1 := mul_lt_mul_of_pos_left hQA hc
      have e2 : 2 ^ m * A * z = 2 ^ m * F * A + A * (2 ^ m * (z - F)) := by ring
      have e3 := mul_lt_mul_of_pos_left hgap (by linarith : (0 : ℝ) < A)
      have e4 : (F * 2 ^ m + 1 : ℝ) * (A - 1) = 2 ^ m * F * A - 2 ^ m * F + A - 1 := by ring
      rw [e2]
      linarith
  have hdig : ∀ i, i < ℓ + m →
      digitOf 2 (Int.fract ((s : ℝ) / Q)) i = F * 2 ^ m / 2 ^ (ℓ + m - 1 - i) % 2 := by
    intro i hi
    have h0 : (0 : ℝ) ≤ s / Q := by positivity
    have h1' : (s : ℝ) / Q < 1 := by
      rw [div_lt_one hQR]; exact_mod_cast hsQ
    rw [TrinomialWords.digit_of_floor _ h0 h1' (ℓ + m) i (by omega), hfloor]
  have d0 := hocc 0 (by simp)
  have d1 := hocc 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at d0 d1
  rw [hdig v (by omega)] at d0
  rw [hdig (v + 1) (by omega)] at d1
  refine no_adj F m (ℓ + m - 1 - v) hfib (by omega) ⟨d0, ?_⟩
  rw [show ℓ + m - 1 - v - 1 = ℓ + m - 1 - (v + 1) by omega]; exact d1

/-- `ℓ ≥ N/2`: the trailing zeros of `p` cost bits. -/
theorem ell_half (N : ℕ) (hN : 4 ≤ N) : N ≤ 2 * (N - e N) := by
  obtain ⟨h1, h2⟩ := mantissa N hN
  set ℓ := N - e N
  have hl1 : 1 ≤ ℓ := by
    by_contra h0
    have : ℓ = 0 := by omega
    rw [this] at h1 h2
    have hs : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : (q N : ℝ) < 2 := by simp at h2; linarith
    have : q N < 2 := by exact_mod_cast this
    simp at h1; omega
  have h7 := core_tau_lower N hl1
  have hu := uN_mem N
  rw [uN_core] at hu
  have hs : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hqR : (q N : ℝ) < 2 ^ (ℓ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) ℓ]
  have ht0 : 0 ≤ uN ℓ := (uN_mem ℓ).1
  have he : (0 : ℝ) < 2 ^ e N := by positivity
  have hmain : (7 : ℝ) * 2 ^ e N < 2 * q N + 1 := by
    have : 2 ^ e N * uN ℓ * (2 * q N + 1) < 1 * (2 * q N + 1) :=
      mul_lt_mul_of_pos_right hu.2 (by positivity)
    nlinarith
  have hnat : 7 * 2 ^ e N < 2 * q N + 1 := by exact_mod_cast hmain
  have hq' : q N < 2 ^ (ℓ + 1) := by exact_mod_cast hqR
  have : 2 ^ e N < 2 ^ ℓ := by
    have : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by ring
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  have := e_le N
  omega

/-- A fibbinary `F` just below `y √2`, with gap `2^m (y√2 - F) < 1/4`. -/
def Good (m : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ p.1 &&& (p.1 >>> 1) = 0 ∧ (p.1 : ℝ) < p.2 * √2 ∧ 2 ^ m * (p.2 * √2 - p.1) < 1 / 4

/-- **Fibbinary approximation** (a density lemma, open here): for every gap `m` and
modulus `P`, some `y ≡ 1 (mod P)` has `y √2` just above a fibbinary integer. -/
def FibApprox : Prop :=
  ∀ m P : ℕ, 0 < P → ∃ p : ℕ × ℕ, Good m p ∧ p.2 % P = 1 % P

theorem coprime_of_mod_one {y P : ℕ} (h : y % P = 1 % P) : Nat.Coprime y P := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec]; simp

/-- `r + 1` good pairs with pairwise coprime `y`. -/
theorem coprime_family (hA : FibApprox) (m r : ℕ) :
    ∃ g : ℕ → ℕ × ℕ, (∀ i ≤ r, Good m (g i)) ∧
      ∀ i ≤ r, ∀ j < i, Nat.Coprime (g i).2 (g j).2 := by
  induction r with
  | zero =>
    obtain ⟨p, hp, -⟩ := hA m 1 one_pos
    exact ⟨fun _ => p, fun _ _ => hp, fun i hi j hj => by omega⟩
  | succ r ih =>
    obtain ⟨g, hg, hc⟩ := ih
    set P := ∏ j ∈ Finset.range (r + 1), (g j).2
    have hP : 0 < P := Finset.prod_pos fun j hj => (hg j (by simp at hj; omega)).1
    obtain ⟨p, hp, hpm⟩ := hA m P hP
    have hcopP := coprime_of_mod_one hpm
    refine ⟨Function.update g (r + 1) p, fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases (by omega : i = r + 1 ∨ i ≤ r) with h | h
      · subst h; simpa using hp
      · rw [Function.update_of_ne (by omega)]; exact hg i h
    · rw [Function.update_of_ne (show j ≠ r + 1 by omega)]
      rcases (by omega : i = r + 1 ∨ i ≤ r) with h | h
      · subst h
        simp only [Function.update_self]
        exact hcopP.coprime_dvd_right
          (Finset.dvd_prod_of_mem (fun j => (g j).2) (Finset.mem_range.2 (by omega)))
      · rw [Function.update_of_ne (by omega)]; exact hc i h j hj

/-- **Fixed extra length, unconditionally given `FibApprox`.**  For each fixed `m` and `r`, every
late cut whose odd core has at most `r` distinct prime factors has a unit start avoiding `11` for
`ℓ + m` digits. -/
theorem slow_fixed_gap (hA : FibApprox) (m r : ℕ) :
    ∃ N₀, ∀ N, N₀ ≤ N → (q N).primeFactors.card ≤ r → SlowUnit (q N) (N - e N + m + 1) := by
  obtain ⟨g, hg, hc⟩ := coprime_family hA m r
  set Y := ∑ i ∈ Finset.range (r + 1), (g i).2
  set t := m + 2 + Y
  refine ⟨max 4 (2 * t), fun N hN hω => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNt : 2 * t ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N hN4
  have hm := (mantissa N hN4).1
  have hqt : 2 ^ t ≤ q N := by
    have : 2 ^ t ≤ 2 ^ (N - e N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsize : ∀ i ≤ r, 2 ^ (m + 2) * (g i).2 ≤ q N := by
    intro i hi
    have hyY : (g i).2 ≤ Y :=
      Finset.single_le_sum (f := fun i => (g i).2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    have : (g i).2 < 2 ^ Y := lt_of_le_of_lt hyY Nat.lt_two_pow_self
    calc 2 ^ (m + 2) * (g i).2 ≤ 2 ^ (m + 2) * 2 ^ Y := Nat.mul_le_mul_left _ this.le
      _ = 2 ^ t := by rw [← pow_add]
      _ ≤ q N := hqt
  -- pigeonhole: some `y_i` is prime to `q N`
  have hq0 : q N ≠ 0 := (q_pos N).ne'
  obtain ⟨i, hi, hcop⟩ : ∃ i ≤ r, Nat.Coprime (g i).2 (q N) := by
    by_contra hall
    push Not at hall
    set φ : ℕ → ℕ := fun i => Nat.minFac (Nat.gcd (g i).2 (q N))
    have hφ : ∀ i ∈ Finset.range (r + 1), φ i ∈ (q N).primeFactors := by
      intro i hi
      have hi' : i ≤ r := by simp at hi; omega
      have hne : Nat.gcd (g i).2 (q N) ≠ 1 := hall i hi'
      exact Nat.mem_primeFactors.2 ⟨Nat.minFac_prime hne,
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _), hq0⟩
    have hinj : Set.InjOn φ (Finset.range (r + 1)) := by
      intro i hi j hj hij
      by_contra hne
      have hi' : i ≤ r := by simp at hi; omega
      have hj' : j ≤ r := by simp at hj; omega
      have hpi := Nat.minFac_prime (hall i hi')
      have hdi : φ i ∣ (g i).2 := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hdj : φ i ∣ (g j).2 := hij ▸ (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hcop : Nat.Coprime (g i).2 (g j).2 := by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact (hc j hj' i h).symm
        · exact hc i hi' j h
      exact hpi.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hdi hdj)
    have := Finset.card_le_card_of_injOn φ hφ hinj
    simp at this; omega
  obtain ⟨hy, hfib, hlo, hgap⟩ := hg i hi
  have hcop2 : Nat.Coprime (2 * (g i).2) (q N) :=
    Nat.Coprime.mul_left (Nat.coprime_two_left.2 (q_odd N)) hcop
  exact approx_slow N m (g i).1 (g i).2 hy hlo hgap hfib (hsize i hi) hcop2

end NormalNumbers.SqrtTwoRoutes.AllPhasePell
