/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.NewtonRemainder
import NormalNumbers.SqrtTwoRoutes.RigidRatio

/-!
# All-phase Newton certificates at dyadic cuts of `√2`: a partial obstruction

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

The question and its rigorous failure family.  At the cut `N`,
`p = ⌊2^N √2⌋ = 2^e q` with `q` odd, `τ = 2^N √2 - p`, `K = N + 1 + e`, `ℓ = N - e`.  One Newton
step gives the rational `x' = (p² + 2·4^N) / (2^(N+1) p)`, whose digits after position `K` are a
doubling orbit modulo `q`.  A *denominator-only all-phase certificate* for `11` with `C` digits asks
that `x'` and `√2` agree through position `K + C` and that every unit start `s / q` show `11`
within its first `C` digits; it would force `11` in `√2` whatever the phase.

* `shadow_bound`: `x' - √2 = τ² / (2^K q)` (`newton_excess`), so a common prefix through `K + C`
  forces `2^C τ² < q`.
* `mantissa`: for `N ≥ 4`, `4/3 · 2^ℓ < q ≤ √2 · 2^ℓ`.
* `one_div_q_late`: the unit `1/q` has digits `0^ℓ 1 0 1 …`, so `11` cannot start before `ℓ + 2`.
* `allPhase_obstruction`: hence any certificate has `16 τ² < √2` (`τ < 2^(1/4)/4 ≈ 0.297`), and
  `allPhase_fails_of_one`: none exists at any cut `N ≥ 4` followed by the digit `1` (`τ ≥ 1/2`),
  infinitely many cuts (`allPhase_fails_infinitely`).

The odd core: `pN_core`, `q = ⌊2^ℓ √2⌋`, and `τ_N = 2^e τ_ℓ` (`uN_core`).  Since
`q` is odd, `E = 2·4^ℓ - q² ≡ 7 (mod 8)` (`core_norm`), so `τ_ℓ (2q + 1) > 7` (`core_tau_lower`) and
`odd_core_ceiling`: `49·2^(C+2e) < q (2q+1)²`; `cubic_ceiling`: `C + 2e < 3ℓ` at `N ≥ 4`.  The
valuation costs bits.  So `fails_of_slowUnit`: one unit start avoiding `11` for `3ℓ` digits
kills the cut, and the crux `AllPhaseFailsLate` reduces to that denominator statement.

**PARTIAL OBSTRUCTION (kernel).**  Failure at every late cut is not proved: at cuts with small `τ`
the trivial unit `1/q` does not decide it, and numerically (`experiments/allphase/cover.py`) the
covering time is about `3.2 log₂ q`, against a certified length `< log₂ q + O(1) + 2 log₂(1/τ)`.
-/

namespace NormalNumbers.SqrtTwoRoutes.AllPhase

open NormalNumbers.SqrtTwoRoutes.Newton

/-- The `2`-adic valuation of `p = ⌊2^N √2⌋`. -/
def e (N : ℕ) : ℕ := (pN N).factorization 2

/-- The odd part `q` of `p`. -/
def q (N : ℕ) : ℕ := pN N / 2 ^ e N

/-- The Newton rational `x' = (p² + 2·4^N) / (2^(N+1) p)`. -/
noncomputable def xN (N : ℕ) : ℝ := ((pN N : ℝ) ^ 2 + 2 * 4 ^ N) / (2 ^ (N + 1) * pN N)

/-- A common binary prefix of `x'` and `√2` through position `K + C`, `K = N + 1 + e`. -/
def Certified (N C : ℕ) : Prop :=
  ⌊(2 : ℝ) ^ (N + 1 + e N + C) * xN N⌋ = ⌊(2 : ℝ) ^ (N + 1 + e N + C) * √2⌋

/-- Every unit start `s / q` shows `w` within its first `C` digits. -/
def AllPhaseCert (q C : ℕ) (w : List ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → s < q → Nat.Coprime s q → ∃ v, v + w.length ≤ C ∧ OccursAt 2 ((s : ℝ) / q) w v

theorem pN_eq (N : ℕ) : pN N = 2 ^ e N * q N := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

theorem q_pos (N : ℕ) : 0 < q N :=
  Nat.ordCompl_pos 2 (Nat.pos_iff_ne_zero.1 (pN_pos N))

/-! ## The shadow -/

/-- **Newton excess.**  `x' - √2 = τ² / (2^(N+1) p)`. -/
theorem newton_excess (N : ℕ) : xN N - √2 = uN N ^ 2 / (2 ^ (N + 1) * pN N) := by
  have hp : (0 : ℝ) < pN N := by exact_mod_cast pN_pos N
  unfold xN uN
  have h4 : (4 : ℝ) ^ N = (2 ^ N) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, pow_succ]
  field_simp
  have := sqrt_two_sq
  linear_combination (-((2 : ℝ) ^ N) ^ 2) * this

/-- **The shadow is short.**  A common prefix through `K + C` forces `2^C τ² < q`. -/
theorem shadow_bound (N C : ℕ) (h : Certified N C) : 2 ^ C * uN N ^ 2 < q N := by
  have hp : (0 : ℝ) < pN N := by exact_mod_cast pN_pos N
  have hq : (0 : ℝ) < q N := by exact_mod_cast q_pos N
  have hpq : (pN N : ℝ) = 2 ^ e N * q N := by exact_mod_cast pN_eq N
  set A := (2 : ℝ) ^ (N + 1 + e N + C)
  have hA : 0 < A := by positivity
  have hex := newton_excess N
  have hle : √2 ≤ xN N := by
    have : 0 ≤ uN N ^ 2 / (2 ^ (N + 1) * pN N) := by positivity
    linarith
  -- equal floors: the two scaled values differ by less than one
  have hlt : A * xN N - A * √2 < 1 := by
    have h' : ⌊A * xN N⌋ = ⌊A * √2⌋ := h
    have h1 := Int.lt_floor_add_one (A * xN N)
    have h2 := Int.floor_le (A * √2)
    rw [h'] at h1
    linarith
  have hkey : A * (xN N - √2) = 2 ^ C * uN N ^ 2 / q N := by
    rw [hex, hpq]
    simp only [A]
    rw [pow_add, pow_add]
    field_simp
  have : 2 ^ C * uN N ^ 2 / q N < 1 := by rw [← hkey]; linarith
  rwa [div_lt_one hq] at this

/-! ## The mantissa and the unit `1/q` -/

theorem sqrt_two_gt : (1.414 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem e_le (N : ℕ) : e N ≤ N := by
  have hp : (pN N : ℝ) ≤ 2 ^ N * √2 := pN_le N
  have hs : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : (2 : ℝ) ^ e N ≤ pN N := by
    have : 2 ^ e N ≤ pN N := Nat.ordProj_le 2 (Nat.pos_iff_ne_zero.1 (pN_pos N))
    exact_mod_cast this
  by_contra hc
  push Not at hc
  have : (2 : ℝ) ^ (N + 1) ≤ 2 ^ e N := pow_le_pow_right₀ (by norm_num) hc
  rw [pow_succ] at this
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) N]

/-- **The mantissa.**  For `N ≥ 4`, `4/3 · 2^ℓ < q ≤ √2 · 2^ℓ`, `ℓ = N - e`. -/
theorem mantissa (N : ℕ) (hN : 4 ≤ N) :
    4 * 2 ^ (N - e N) < 3 * q N ∧ (q N : ℝ) ≤ √2 * 2 ^ (N - e N) := by
  have hpq : (pN N : ℝ) = 2 ^ e N * q N := by exact_mod_cast pN_eq N
  have h2N : (2 : ℝ) ^ N = 2 ^ e N * 2 ^ (N - e N) := by
    rw [← pow_add, Nat.add_sub_cancel' (e_le N)]
  have he : (0 : ℝ) < 2 ^ e N := by positivity
  have h16 : (16 : ℝ) ≤ 2 ^ N := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hN
  have hlo := lt_pN_add_one N
  have hhi := pN_le N
  have hs := sqrt_two_gt
  constructor
  · have : (4 : ℝ) * 2 ^ (N - e N) < 3 * q N := by
      have h3 : (4 : ℝ) * 2 ^ N < 3 * pN N := by nlinarith
      rw [h2N, hpq] at h3
      have : (2 : ℝ) ^ e N * (4 * 2 ^ (N - e N)) < 2 ^ e N * (3 * (q N : ℝ)) := by linarith
      exact lt_of_mul_lt_mul_left this he.le
    exact_mod_cast this
  · rw [h2N, hpq] at hhi
    have : 2 ^ e N * (q N : ℝ) ≤ 2 ^ e N * (√2 * 2 ^ (N - e N)) := by linarith
    exact le_of_mul_le_mul_left this he

theorem digit_one_div (q i : ℕ) (hq : 2 ≤ q) :
    digitOf 2 (Int.fract ((1 : ℝ) / q)) i = 2 ^ (i + 1) / q % 2 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hfr : Int.fract ((1 : ℝ) / q) = 1 / q := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  unfold digitOf
  rw [hfr]
  simp only [Nat.cast_ofNat]
  have h : (1 : ℝ) / q * 2 ^ (i + 1) = ((2 ^ (i + 1) : ℕ) : ℝ) / q := by push_cast; ring
  rw [h, Int.floor_toNat, Nat.floor_div_eq_div]

/-- **The unit `1/q` is late.**  For `N ≥ 4`, `11` does not start in `1/q` before `ℓ + 2`. -/
theorem one_div_q_late (N : ℕ) (hN : 4 ≤ N) (v : ℕ) (hv : v < N - e N + 2) :
    ¬ OccursAt 2 ((1 : ℝ) / q N) [1, 1] v := by
  obtain ⟨h1, h2⟩ := mantissa N hN
  set ℓ := N - e N
  set Q := q N
  have h2' : 5 * Q ≤ 8 * 2 ^ ℓ := by
    have hs : √2 < 1.6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have : (5 : ℝ) * Q ≤ 8 * 2 ^ ℓ := by nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) ℓ]
    exact_mod_cast this
  have hB : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hQ2 : 2 ≤ Q := by omega
  intro hocc
  have d0 := hocc 0 (by simp)
  have d1 := hocc 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at d0 d1
  rw [digit_one_div Q _ hQ2] at d0 d1
  -- the digits `0^ℓ 1 0 1`
  have small : ∀ i, i + 1 ≤ ℓ → 2 ^ (i + 1) / Q = 0 := fun i hi =>
    Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hi) (by omega))
  have hl2 : 2 ^ (ℓ + 2) / Q = 2 := by
    have e4 : 2 ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; ring
    rw [e4]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rcases (by omega : v + 1 + 1 ≤ ℓ ∨ v + 1 = ℓ ∨ v = ℓ ∨ v = ℓ + 1) with h | h | h | h
  · rw [small (v + 1) h] at d1; omega
  · rw [small v (by omega)] at d0; omega
  · rw [h, show ℓ + 1 + 1 = ℓ + 2 by omega, hl2] at d1; omega
  · rw [h, hl2] at d0; omega

/-! ## The obstruction -/

/-- **Partial obstruction.**  At a cut `N ≥ 4`, an all-phase certificate for `11` with `C` digits
forces `16 τ² < √2`, i.e. `τ < 2^(1/4)/4 ≈ 0.297`. -/
theorem allPhase_obstruction (N : ℕ) (hN : 4 ≤ N) (C : ℕ) (hcert : Certified N C)
    (hall : AllPhaseCert (q N) C [1, 1]) : 16 * uN N ^ 2 < √2 := by
  obtain ⟨h1, h2⟩ := mantissa N hN
  set ℓ := N - e N
  have hB : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hQ2 : 2 ≤ q N := by omega
  -- the unit `1` forces `C ≥ ℓ + 4`
  obtain ⟨v, hv, hocc⟩ := hall 1 one_pos (by omega) (Nat.coprime_one_left _)
  have hvl : N - e N + 2 ≤ v := by
    by_contra h; push Not at h
    exact one_div_q_late N hN v h (by simpa using hocc)
  have hC : ℓ + 4 ≤ C := by simp at hv; omega
  have hsh := shadow_bound N C hcert
  have hpow : (2 : ℝ) ^ (ℓ + 4) ≤ 2 ^ C := pow_le_pow_right₀ (by norm_num) hC
  have hu : 0 ≤ uN N ^ 2 := sq_nonneg _
  have hl : (0 : ℝ) < 2 ^ ℓ := by positivity
  have : 2 ^ ℓ * (16 * uN N ^ 2) < 2 ^ ℓ * √2 := by
    have e16 : (2 : ℝ) ^ (ℓ + 4) = 2 ^ ℓ * 16 := by rw [pow_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_right hpow hu]
  exact lt_of_mul_lt_mul_left this hl.le

/-- **No certificate at a cut followed by `1`.**  If `τ ≥ 1/2` (digit `N` of `√2` is `1`), no `C`
gives an all-phase certificate for `11` at the cut `N ≥ 4`. -/
theorem allPhase_fails_of_one (N : ℕ) (hN : 4 ≤ N) (hτ : 1 / 2 ≤ uN N) (C : ℕ) :
    ¬ (Certified N C ∧ AllPhaseCert (q N) C [1, 1]) := by
  rintro ⟨hc, ha⟩
  have := allPhase_obstruction N hN C hc ha
  have hs : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

theorem digit_one_iff (N : ℕ) : digitOf 2 (Int.fract √2) N = 1 → 1 / 2 ≤ uN N := by
  intro h
  have hfr : Int.fract (√2 : ℝ) * 2 ^ (N + 1) = 2 * (2 ^ N * Int.fract √2) := by ring
  have hu : uN N = Int.fract (2 ^ N * Int.fract √2) := by
    rw [← orbit_eq_uN]; unfold orbit
    rw [Int.fract_eq_fract]
    refine ⟨(⌊√2⌋ * 2 ^ N : ℤ), ?_⟩
    rw [Int.fract]; push_cast; ring
  by_contra hlt
  push Not at hlt
  unfold digitOf at h
  simp only [Nat.cast_ofNat] at h
  rw [hfr] at h
  set y := (2 : ℝ) ^ N * Int.fract √2
  have hy : 2 * y = 2 * ⌊y⌋ + 2 * Int.fract y := by rw [Int.fract]; ring
  have hfl : ⌊2 * y⌋ = 2 * ⌊y⌋ := by
    rw [Int.floor_eq_iff, hy]; push_cast
    constructor <;> nlinarith [Int.fract_nonneg y, hu ▸ hlt]
  have hy0 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.2 (by positivity)
  rw [hfl] at h
  omega

/-- **Infinitely many failing cuts, unconditionally.** -/
theorem allPhase_fails_infinitely (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ ∀ C, ¬ (Certified N C ∧ AllPhaseCert (q N) C [1, 1]) := by
  obtain ⟨N, hN, h1⟩ := RigidRatio.exists_one_digit irrational_sqrt_two (max N₀ 4)
  exact ⟨N, le_trans (le_max_left _ _) hN, allPhase_fails_of_one N
    (le_trans (le_max_right _ _) hN) (digit_one_iff N h1)⟩

/-- **The open crux (reopen Prop).**  All-phase certificates for `11` fail at EVERY late cut, not
only at cuts followed by a `1`.  By `failsLate_of_slowUnit` it follows from
`SlowUnit (q N) (3ℓ)` at every late cut (a unit start avoiding `11` for `3ℓ` digits); not proved. -/
def AllPhaseFailsLate : Prop :=
  ∃ N₀, ∀ N, N₀ ≤ N → ∀ C, ¬ (Certified N C ∧ AllPhaseCert (q N) C [1, 1])

/-! ## The odd core: a cubic ceiling on the shadow -/

theorem four_pow_split (N : ℕ) :
    4 ^ N = (2 ^ e N * 2 ^ e N) * 4 ^ (N - e N) := by
  have h4 : (4 : ℕ) ^ e N = 2 ^ e N * 2 ^ e N := by rw [← mul_pow]; norm_num
  rw [← h4, ← pow_add, Nat.add_sub_cancel' (e_le N)]

/-- **The odd core.**  `q N = ⌊2^(N-e) √2⌋`: dropping the trailing zeros of `p` is a cut. -/
theorem pN_core (N : ℕ) : pN (N - e N) = q N := by
  have hs := Nat.sqrt_le' (2 * 4 ^ N)
  have hl := Nat.lt_succ_sqrt' (2 * 4 ^ N)
  change pN N ^ 2 ≤ _ at hs
  change _ < (pN N).succ ^ 2 at hl
  rw [pN_eq, four_pow_split] at hs hl
  set a := 2 ^ e N
  set Q := q N
  set M := 4 ^ (N - e N)
  have ha : 0 < a := by positivity
  symm
  unfold pN
  rw [Nat.eq_sqrt]
  constructor
  · have : (a * a) * (Q * Q) ≤ (a * a) * (2 * M) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  · have h1 : a * Q + 1 ≤ a * (Q + 1) := by nlinarith
    have : (a * a) * (2 * M) < (a * a) * ((Q + 1) * (Q + 1)) := by
      rw [Nat.succ_eq_add_one] at hl
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left this

/-- `τ_N = 2^e τ_n` at the odd core `n = N - e`. -/
theorem uN_core (N : ℕ) : uN N = 2 ^ e N * uN (N - e N) := by
  unfold uN
  rw [pN_core, pN_eq]
  push_cast
  have : (2 : ℝ) ^ N = 2 ^ e N * 2 ^ (N - e N) := by
    rw [← pow_add, Nat.add_sub_cancel' (e_le N)]
  rw [this]; ring

theorem q_odd (N : ℕ) : Odd (q N) := by
  rw [Nat.odd_iff]
  have := Nat.not_dvd_ordCompl Nat.prime_two (Nat.pos_iff_ne_zero.1 (pN_pos N))
  unfold q e; omega

/-- **The odd-core norm.**  For `n ≥ 1`, `E = 2·4^n - q² ≡ 7 (mod 8)`, so `q² + 7 ≤ 2·4^n`. -/
theorem core_norm (N : ℕ) (hn : 1 ≤ N - e N) : q N ^ 2 + 7 ≤ 2 * 4 ^ (N - e N) := by
  have hs := Nat.sqrt_le' (2 * 4 ^ (N - e N))
  change pN (N - e N) ^ 2 ≤ _ at hs
  rw [pN_core] at hs
  obtain ⟨b, hb⟩ := q_odd N
  obtain ⟨k, hk⟩ : ∃ k, N - e N = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  rw [hk] at hs ⊢
  have h8 : 2 * 4 ^ (k + 1) = 8 * 4 ^ k := by rw [pow_succ]; ring
  rw [h8] at hs ⊢
  rw [hb] at hs ⊢
  have e1 : (2 * b + 1) ^ 2 = 4 * (b * (b + 1)) + 1 := by ring
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self b
  rw [e1, hc] at hs ⊢
  omega

/-- **The odd-core lower bound.**  `τ_n > 7 / (2q + 1)`. -/
theorem core_tau_lower (N : ℕ) (hn : 1 ≤ N - e N) :
    7 < uN (N - e N) * (2 * q N + 1) := by
  have hE := core_norm N hn
  have hE' : (q N : ℝ) ^ 2 + 7 ≤ 2 * 4 ^ (N - e N) := by exact_mod_cast hE
  have hu := uN_mem (N - e N)
  have hsq : (2 * 4 ^ (N - e N) : ℝ) = (q N + uN (N - e N)) ^ 2 := by
    unfold uN; rw [pN_core]
    have h4 : (4 : ℝ) ^ (N - e N) = (2 ^ (N - e N)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  rw [hsq] at hE'
  nlinarith [hu.1, hu.2]

/-- **Odd-core ceiling.**  A common prefix through `K + C` forces `49·2^(C+2e) < q (2q+1)²`:
the valuation costs bits rather than buying them. -/
theorem odd_core_ceiling (N C : ℕ) (hn : 1 ≤ N - e N) (h : Certified N C) :
    49 * 2 ^ (C + 2 * e N) < q N * (2 * q N + 1) ^ 2 := by
  have hsh := shadow_bound N C h
  have hl := core_tau_lower N hn
  rw [uN_core] at hsh
  set t := uN (N - e N)
  have ht : 0 ≤ t := (uN_mem _).1
  have hQ : (0 : ℝ) < q N := Nat.cast_pos.2 (q_pos N)
  have h2 : (0 : ℝ) < 2 ^ (C + 2 * e N) := by positivity
  have hpow : (2 : ℝ) ^ C * (2 ^ e N * t) ^ 2 = 2 ^ (C + 2 * e N) * t ^ 2 := by
    rw [mul_pow, ← pow_mul, pow_add, mul_comm (e N) 2]; ring
  rw [hpow] at hsh
  have h49 : (49 : ℝ) < (t * (2 * q N + 1)) ^ 2 := by nlinarith
  have : (49 : ℝ) * 2 ^ (C + 2 * e N) < q N * (2 * q N + 1) ^ 2 := by
    have := mul_lt_mul_of_pos_left h49 h2
    have hb := mul_lt_mul_of_pos_right hsh (by positivity : (0 : ℝ) < (2 * q N + 1) ^ 2)
    nlinarith
  exact_mod_cast this

/-- **Cubic ceiling.**  At a cut `N ≥ 4`, `C + 2e < 3ℓ`, `ℓ = N - e = ⌊log₂ q⌋`. -/
theorem cubic_ceiling (N C : ℕ) (hN : 4 ≤ N) (h : Certified N C) :
    C + 2 * e N < 3 * (N - e N) := by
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
  have hc := odd_core_ceiling N C hl1 h
  have hq3 : 3 ≤ q N := by
    have : 2 ≤ 2 ^ ℓ := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hl1
    omega
  -- `(2q+1)² ≤ (7q/3)²`, so `9 · 2^(C+2e) < q³ ≤ 2√2 · 8^ℓ < 9 · 8^ℓ`
  have hQ : (3 : ℝ) ≤ q N := by exact_mod_cast hq3
  have hcR : (49 : ℝ) * 2 ^ (C + 2 * e N) < q N * (2 * q N + 1) ^ 2 := by exact_mod_cast hc
  have hs : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hqℓ : (q N : ℝ) < 1.415 * 2 ^ ℓ := by nlinarith
  have hcube : (9 : ℝ) * 2 ^ (C + 2 * e N) < 9 * (2 ^ ℓ) ^ 3 := by
    have h7 : (2 * (q N : ℝ) + 1) ^ 2 ≤ (7 / 3 * q N) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have hq3' : (q N : ℝ) ^ 3 < (1.415 * 2 ^ ℓ) ^ 3 :=
      pow_lt_pow_left₀ hqℓ (by positivity) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ q N)]
  have : (2 : ℝ) ^ (C + 2 * e N) < 2 ^ (3 * ℓ) := by
    rw [mul_comm 3 ℓ, pow_mul]; linarith
  exact (pow_lt_pow_iff_right₀ (by norm_num)).1 this

/-- A unit start `s/q` with no `11` starting before `L - 2`, i.e. within its first `L - 1`
digits. -/
def SlowUnit (q L : ℕ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ s < q ∧ Nat.Coprime s q ∧ ∀ v, v + 2 < L → ¬ OccursAt 2 ((s : ℝ) / q) [1, 1] v

/-- **The crux is a denominator statement.**  By `cubic_ceiling`, a unit start avoiding `11` for
`3ℓ` digits kills every certificate at the cut. -/
theorem fails_of_slowUnit (N : ℕ) (hN : 4 ≤ N) (hs : SlowUnit (q N) (3 * (N - e N))) (C : ℕ) :
    ¬ (Certified N C ∧ AllPhaseCert (q N) C [1, 1]) := by
  rintro ⟨hc, ha⟩
  obtain ⟨s, h0, hq, hco, hslow⟩ := hs
  obtain ⟨v, hv, hocc⟩ := ha s h0 hq hco
  have := cubic_ceiling N C hN hc
  simp only [List.length_cons, List.length_nil] at hv
  exact hslow v (by omega) hocc

theorem failsLate_of_slowUnit (h : ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (3 * (N - e N))) :
    AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := h
  exact ⟨max N₀ 4, fun N hN C => fails_of_slowUnit N (le_trans (le_max_right _ _) hN)
    (hN₀ N (le_trans (le_max_left _ _) hN)) C⟩


end NormalNumbers.SqrtTwoRoutes.AllPhase
