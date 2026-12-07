/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhasePell
import NormalNumbers.SqrtTwoRoutes.CantorSubsetRotation
import NormalNumbers.LnTwoRuns

/-!
# Arbitrarily large fixed delays at Newton cuts with few prime factors

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`CantorSubsetRotation.sqrtTwo_witness` discharges `AllPhasePell.FibApprox`
(`fibApprox_holds`), so `AllPhasePell.slow_fixed_gap` holds outright: for each fixed `m` and `r`,
every late cut whose odd core `q N` has at most `r` distinct prime factors has a unit start `s/q`
avoiding `11` for `ℓ + m` digits (`slow_fixed_gap_uncond`), so the all-phase test needs a certified
length beyond `ℓ + m` there.  With `AllPhase.shadow_bound` that means `τ_N < 2^(-m/2)`, about `m/2`
zeros of `√2` at the cut (`zeros_of_long`).

**POSITIVE (kernel), unconditional; scope.**  A fixed additive delay on the subfamily
`ω(q N) ≤ r`, not `δ ℓ`.  Whether that subfamily is infinite for some fixed `r` is NOT known (it
would follow from, e.g., infinitely many prime odd cores).  Numerically 21 of the 87 distinct odd
cores with `N ≤ 160` have `ω ≤ 2` (`experiments/allphase/omega.py`).  Like the rest of the row, this
concerns whether the denominator-only test fails, not whether `11` recurs.

**+57 at infinitely many cuts (POSITIVE, unconditional).**  `approx_slow_gen`: if
`2^m s/√2 ∈ (A, A + 3/4)` with `A` fibbinary and `2^(m+2) s ≤ q`, the unit `s/q` reads `0…0` and
then the bits of `A` through `ℓ + m`.  At a digit `1` after the cut, `p_(N+1) = 2 p_N + 1`
(`pN_succ_of_half`), so the consecutive cores satisfy `q_(N+1) = 2^(e+1) q_N + 1`, and no `d > 1`
divides both (`not_dvd_both`).  Hence `slow_infinitely`: one good prime `s` gives infinitely many
slow cuts.  The witness `s = 6773441`, `A = 690246331676874263134369`, `m = 57`
(`witness57`, exact) gives `plus57`: infinitely many cuts have a unit avoiding `11` for `ℓ + 57`
digits, and a certificate for `11` at any of them forces `0^28` in `√2` there (`zeros_of_long`).
Compare `AllPhase.allPhase_fails_infinitely`, which rules out the cuts followed by a `1`; this
says how long the offending phase avoids `11`.  Arbitrary `m` at infinitely many cuts remains
open on this route.

**Odd cycles (POSITIVE, unconditional).**  `cycle_coprime`: for coprime `Q, Q'` and an
odd cycle of primes `p_0, …, p_k = p_0`, some edge `p_i p_(i+1)` is prime to `Q` or to `Q'`.
`core_coprime` supplies such a pair across a digit `1`, so `slow_infinitely_cycle`: an odd cycle of
semiprime numerators meeting `approx_slow_gen`'s margins (squared, `margins_of_sq`) gives infinitely
many slow cuts, with no prime numerator and no bound on `ω(q)`.  `cycle5_slow`: the `m = 4`
five-cycle `73, 5, 3, 2069, 2879` (`experiments/allphase/cycle.py` also checks its `m = 8`
eleven-cycle).  A different input to the method, not a larger delay than `plus57`; cycles for every
`m` remain open.
-/

namespace NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell

theorem fibApprox_holds : FibApprox := fun m P hP => by
  obtain ⟨F, y, -, hb, hy, -, ⟨k, hk⟩, hlo, hhi⟩ :=
    CantorSubsetRotation.sqrtTwo_witness P 0 m hP
  refine ⟨(F, y), ⟨hy, hb, hlo, hhi⟩, ?_⟩
  simp only [hk, Nat.add_mul_mod_self_left]

/-- **Fixed extra delay, unconditionally.** -/
theorem slow_fixed_gap_uncond (m r : ℕ) :
    ∃ N₀, ∀ N, N₀ ≤ N → (q N).primeFactors.card ≤ r → SlowUnit (q N) (N - e N + m + 1) :=
  slow_fixed_gap fibApprox_holds m r

/-- **General transfer.**  If `2^m s / √2` lies in `(A, A + 3/4)` with `A` fibbinary and
`2^(m+2) s ≤ q`, the first `ℓ + m` digits of `s/q` are the bits of `A`. -/
theorem approx_slow_gen (N m s A : ℕ) (hs : 0 < s) (hA : A &&& (A >>> 1) = 0)
    (hlo : (A : ℝ) * √2 < 2 ^ m * s) (hhi : (2 : ℝ) ^ m * s < (A + 3 / 4) * √2)
    (h2 : 2 ^ (m + 2) * s ≤ q N) (h16 : 16 ≤ q N) (hcop : Nat.Coprime s (q N)) :
    SlowUnit (q N) (N - e N + m + 1) := by
  set ℓ := N - e N
  set Q := q N
  obtain ⟨hQlt0, hQgt0⟩ := core_bounds N (by omega)
  have hQlt : (Q : ℝ) < 2 ^ ℓ * √2 := hQlt0
  have hQgt : 2 ^ ℓ * √2 < (Q : ℝ) + 1 := hQgt0
  have hsQ : s < Q := by
    have : 4 ≤ 2 ^ (m + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  refine ⟨s, hs, hsQ, hcop, fun v hv hocc => ?_⟩
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have h2R : (2 : ℝ) ^ (m + 2) * s ≤ Q := by exact_mod_cast h2
  have h16R : (16 : ℝ) ≤ Q := by exact_mod_cast h16
  have hs141 : (1.414 : ℝ) < √2 := AllPhase.sqrt_two_gt
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hfloor : ⌊(s : ℝ) / Q * 2 ^ (ℓ + m)⌋₊ = A := by
    rw [Nat.floor_eq_iff (by positivity), div_mul_eq_mul_div, le_div_iff₀ hQR, div_lt_iff₀ hQR,
      pow_add]
    constructor
    · have e1 : (A : ℝ) * Q ≤ A * (2 ^ ℓ * √2) := mul_le_mul_of_nonneg_left hQlt.le hA0
      have e2 : (A : ℝ) * √2 * 2 ^ ℓ ≤ 2 ^ m * s * 2 ^ ℓ :=
        mul_le_mul_of_nonneg_right hlo.le hP.le
      nlinarith
    · set L := (2 : ℝ) ^ ℓ * √2
      have hL : 16 < L := by linarith
      have e1 : (s : ℝ) * (2 ^ ℓ * 2 ^ m) < (A + 3 / 4) * L := by
        have := mul_lt_mul_of_pos_right hhi hP
        simp only [L]; nlinarith
      have hq4 : (A : ℝ) * √2 < L / 4 := by
        have : (2 : ℝ) ^ (m + 2) * s = 4 * (2 ^ m * s) := by rw [pow_add]; ring
        linarith
      have hA1 : (A : ℝ) + 1 ≤ L / 4 := by nlinarith
      have e2 : (A + 3 / 4) * L ≤ (A + 1) * (L - 1) := by nlinarith
      have e3 : (A + 1 : ℝ) * (L - 1) < (A + 1) * Q :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      linarith
  have hdig : ∀ i, i < ℓ + m →
      digitOf 2 (Int.fract ((s : ℝ) / Q)) i = A * 2 ^ 0 / 2 ^ (ℓ + m - 1 - i) % 2 := by
    intro i hi
    have h0 : (0 : ℝ) ≤ s / Q := by positivity
    have h1' : (s : ℝ) / Q < 1 := by rw [div_lt_one hQR]; exact_mod_cast hsQ
    rw [TrinomialWords.digit_of_floor _ h0 h1' (ℓ + m) i (by omega), hfloor]; simp
  have d0 := hocc 0 (by simp)
  have d1 := hocc 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at d0 d1
  rw [hdig v (by omega)] at d0
  rw [hdig (v + 1) (by omega)] at d1
  refine no_adj A 0 (ℓ + m - 1 - v) hA (by omega) ⟨d0, ?_⟩
  rw [show ℓ + m - 1 - v - 1 = ℓ + m - 1 - (v + 1) by omega]; exact d1

/-- A digit `1` after the cut makes the next `p` odd: `p_(N+1) = 2 p_N + 1`. -/
theorem pN_succ_of_half (N : ℕ) (h : 1 / 2 ≤ uN N) : pN (N + 1) = 2 * pN N + 1 := by
  have h1 := pN_le (N + 1)
  have h2 := lt_pN_add_one (N + 1)
  have hu := uN_mem N
  have hx : (2 : ℝ) ^ (N + 1) * √2 = 2 * pN N + 2 * uN N := by unfold uN; rw [pow_succ]; ring
  rw [hx] at h1 h2
  have ha : ((pN (N + 1) : ℕ) : ℝ) < 2 * pN N + 2 := by linarith
  have hb : (2 * pN N + 1 : ℝ) < pN (N + 1) + 1 := by linarith
  have ha' : pN (N + 1) < 2 * pN N + 2 := by exact_mod_cast ha
  have hb' : 2 * pN N + 1 < pN (N + 1) + 1 := by exact_mod_cast hb
  omega

/-- Consecutive odd cores across a digit `1`: `q_(N+1) = 2^(e+1) q_N + 1`, so no `d > 1` divides
both. -/
theorem not_dvd_both (N d : ℕ) (hd : 1 < d) (h : 1 / 2 ≤ uN N) :
    ¬ (d ∣ q N ∧ d ∣ q (N + 1)) := by
  rintro ⟨h1, h2⟩
  have hp := pN_succ_of_half N h
  have hodd : ¬ 2 ∣ pN (N + 1) := by omega
  have he : e (N + 1) = 0 := Nat.factorization_eq_zero_of_not_dvd hodd
  have hq1 : q (N + 1) = pN (N + 1) := by unfold q; rw [he]; simp
  have hq : q (N + 1) = 2 ^ (e N + 1) * q N + 1 := by
    rw [hq1, hp, pN_eq N]; ring
  rw [hq] at h2
  have : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 _)).1 h2
  have := Nat.le_of_dvd one_pos this
  omega

/-- **Infinitely many slow cuts from one good prime.**  If `2^m s / √2 ∈ (A, A + 3/4)` with `A`
fibbinary and `s` prime, infinitely many cuts have a unit avoiding `11` for `ℓ + m`
digits. -/
theorem slow_infinitely (m s A : ℕ) (hs : s.Prime) (hA : A &&& (A >>> 1) = 0)
    (hlo : (A : ℝ) * √2 < 2 ^ m * s) (hhi : (2 : ℝ) ^ m * s < (A + 3 / 4) * √2) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + m + 1) := by
  set t := m + 2 + s + 4
  obtain ⟨N, hN, h1⟩ := RigidRatio.exists_one_digit irrational_sqrt_two (max N₀ (max 4 (2 * t)))
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNt : 2 * t ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hu := digit_one_iff N h1
  have hbig : ∀ M, N ≤ M → 2 ^ t ≤ q M := by
    intro M hM
    have hl := ell_half M (by omega)
    have hm := (mantissa M (by omega)).1
    have : 2 ^ t ≤ 2 ^ (M - e M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsize : ∀ M, N ≤ M → 2 ^ (m + 2) * s ≤ q M ∧ 16 ≤ q M := by
    intro M hM
    have h := hbig M hM
    have hs' : s < 2 ^ s := Nat.lt_two_pow_self
    constructor
    · calc 2 ^ (m + 2) * s ≤ 2 ^ (m + 2) * 2 ^ s := Nat.mul_le_mul_left _ hs'.le
        _ = 2 ^ (m + 2 + s) := by rw [← pow_add]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
    · calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
  by_cases hd : s ∣ q N
  · have hd' : ¬ s ∣ q (N + 1) := fun h' => not_dvd_both N s hs.one_lt hu ⟨hd, h'⟩
    obtain ⟨a, b⟩ := hsize (N + 1) (by omega)
    exact ⟨N + 1, by omega, approx_slow_gen (N + 1) m s A hs.pos hA hlo hhi a b
      ((Nat.Prime.coprime_iff_not_dvd hs).2 hd')⟩
  · obtain ⟨a, b⟩ := hsize N le_rfl
    exact ⟨N, hN0, approx_slow_gen N m s A hs.pos hA hlo hhi a b
      ((Nat.Prime.coprime_iff_not_dvd hs).2 hd)⟩

/-- **Long certificates force zeros.**  A certified length `C ≥ ℓ + 2j + 1` at the cut `N` forces
`0^j` in `√2` at `N`. -/
theorem zeros_of_long (N C j : ℕ) (hN : 4 ≤ N) (hcert : Certified N C)
    (hC : N - e N + 2 * j + 1 ≤ C) : OccursAt 2 (√2) (List.replicate j 0) N := by
  have hsh := shadow_bound N C hcert
  have hmant := (mantissa N hN).2
  set ℓ := N - e N
  have hs : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hP : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hpow : (2 : ℝ) ^ (ℓ + 2 * j + 1) ≤ 2 ^ C := pow_le_pow_right₀ (by norm_num) hC
  have hu0 := (uN_mem N).1
  have h1 : (2 : ℝ) ^ (ℓ + 2 * j + 1) * uN N ^ 2 < 2 * 2 ^ ℓ := by
    have := mul_le_mul_of_nonneg_right hpow (sq_nonneg (uN N))
    nlinarith
  have hsplit : (2 : ℝ) ^ (ℓ + 2 * j + 1) = 2 * 2 ^ ℓ * (2 ^ j) ^ 2 := by
    rw [← pow_mul, pow_add, pow_add, pow_one]; ring
  rw [hsplit] at h1
  have h2 : ((2 : ℝ) ^ j * uN N) ^ 2 < 1 := by
    have : 2 * 2 ^ ℓ * (((2 : ℝ) ^ j * uN N) ^ 2) < 2 * 2 ^ ℓ * 1 := by nlinarith
    exact lt_of_mul_lt_mul_left this (by positivity)
  have hj : (0 : ℝ) < 2 ^ j := by positivity
  have h3 : (2 : ℝ) ^ j * uN N < 1 := by nlinarith [mul_nonneg hj.le hu0]
  apply (occursAt_replicate_zero_iff _ _ _).2
  rw [orbit_eq_uN]
  refine ⟨hu0, ?_⟩
  rw [lt_div_iff₀ hj]; linarith

/-- The explicit witness: `2^57 · 6773441 / √2` lies in `(A, A + 3/4)`. -/
theorem witness57 :
    (690246331676874263134369 : ℕ) &&& ((690246331676874263134369 : ℕ) >>> 1) = 0 ∧
    ((690246331676874263134369 : ℕ) : ℝ) * √2 < 2 ^ 57 * (6773441 : ℕ) ∧
    (2 : ℝ) ^ 57 * (6773441 : ℕ) < ((690246331676874263134369 : ℕ) + 3 / 4) * √2 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  refine ⟨by decide, ?_, ?_⟩
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, h2]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, h2]; norm_num

/-- **+57 at infinitely many cuts, unconditionally.**  Infinitely many cuts have a unit start
(`6773441 / q`, or the same at the next cut) avoiding `11` for `ℓ + 57` digits, and an all-phase
certificate for `11` at any of them forces `0^28` in `√2` at the cut. -/
theorem plus57 (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + 57 + 1) ∧
      ∀ C, Certified N C → AllPhaseCert (q N) C [1, 1] →
        OccursAt 2 (√2) (List.replicate 28 0) N := by
  obtain ⟨hA, hlo, hhi⟩ := witness57
  obtain ⟨N, hN, hslow⟩ :=
    slow_infinitely 57 6773441 690246331676874263134369 (by norm_num) hA hlo hhi (max N₀ 4)
  refine ⟨N, le_trans (le_max_left _ _) hN, hslow, fun C hcert ha => ?_⟩
  obtain ⟨s, h0, hsq, hco, hsl⟩ := hslow
  obtain ⟨v, hv, hocc⟩ := ha s h0 hsq hco
  simp only [List.length_cons, List.length_nil] at hv
  have hL : N - e N + 57 + 1 ≤ v + 2 := by
    by_contra h; exact hsl v (by omega) hocc
  exact zeros_of_long N C 28 (le_trans (le_max_right _ _) hN) hcert (by omega)

/-- **Odd cycles of semiprimes.**  If `Q, Q'` are coprime and `p_0, …, p_k = p_0` are primes with
`k` odd, some edge `p_i p_(i+1)` is prime to `Q` or to `Q'`: a 2-coloring by `p ∣ Q` cannot
alternate around an odd cycle. -/
theorem cycle_coprime (k : ℕ) (hk : k % 2 = 1) (p : ℕ → ℕ) (hp : ∀ i ≤ k, (p i).Prime)
    (hclose : p k = p 0) (Q Q' : ℕ) (hQQ : Nat.Coprime Q Q') :
    ∃ i < k, Nat.Coprime (p i * p (i + 1)) Q ∨ Nat.Coprime (p i * p (i + 1)) Q' := by
  by_contra hcon
  push Not at hcon
  have halt : ∀ i < k, (p (i + 1) ∣ Q ↔ ¬ p i ∣ Q) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hcon i hi
    have hpi := hp i (by omega)
    have hpj := hp (i + 1) (by omega)
    constructor
    · intro hj hi'
      apply h2
      have c1 : Nat.Coprime (p i) Q' := (Nat.Prime.coprime_iff_not_dvd hpi).2 fun hd =>
        hpi.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hQQ hi' hd)
      have c2 : Nat.Coprime (p (i + 1)) Q' := (Nat.Prime.coprime_iff_not_dvd hpj).2 fun hd =>
        hpj.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hQQ hj hd)
      exact Nat.Coprime.mul_left c1 c2
    · intro hi'
      by_contra hj
      apply h1
      exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hpi).2 hi')
        ((Nat.Prime.coprime_iff_not_dvd hpj).2 hj)
  have hpar : ∀ i ≤ k, (p i ∣ Q ↔ (p 0 ∣ Q ↔ i % 2 = 0)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have := halt i (by omega)
      have h := ih (by omega)
      have hm : (i + 1) % 2 = 0 ↔ ¬ i % 2 = 0 := by omega
      rw [this, h, hm]; tauto
  have := hpar k le_rfl
  rw [hclose, hk] at this
  simp at this

/-- Consecutive cores across a digit `1` are coprime. -/
theorem core_coprime (N : ℕ) (h : 1 / 2 ≤ uN N) : Nat.Coprime (q N) (q (N + 1)) := by
  by_contra hc
  exact not_dvd_both N _ (by
    have h0 : Nat.gcd (q N) (q (N + 1)) ≠ 0 := Nat.gcd_ne_zero_left (q_pos N).ne'
    unfold Nat.Coprime at hc; omega) h ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

/-- Squared margins give `approx_slow_gen`'s real margins. -/
theorem margins_of_sq (X A : ℕ) (h1 : 2 * A ^ 2 < X ^ 2) (h2 : 16 * X ^ 2 < 2 * (4 * A + 3) ^ 2) :
    (A : ℝ) * √2 < X ∧ (X : ℝ) < (A + 3 / 4) * √2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have h1R : (2 : ℝ) * A ^ 2 < X ^ 2 := by exact_mod_cast h1
  have h2R : (16 : ℝ) * X ^ 2 < 2 * (4 * A + 3) ^ 2 := by exact_mod_cast h2
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, hs]; linarith
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, hs]; nlinarith

/-- **Infinitely many slow cuts from an odd cycle of admissible semiprimes.**  No numerator need
be prime and no bound on `ω(q)` is used. -/
theorem slow_infinitely_cycle (m k : ℕ) (hk : k % 2 = 1) (p A : ℕ → ℕ)
    (hp : ∀ i ≤ k, (p i).Prime) (hclose : p k = p 0)
    (hA : ∀ i < k, A i &&& (A i >>> 1) = 0)
    (h1 : ∀ i < k, 2 * A i ^ 2 < (2 ^ m * (p i * p (i + 1))) ^ 2)
    (h2 : ∀ i < k, 16 * (2 ^ m * (p i * p (i + 1))) ^ 2 < 2 * (4 * A i + 3) ^ 2) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + m + 1) := by
  set S := ∑ i ∈ Finset.range k, p i * p (i + 1)
  set t := m + 2 + S + 4
  obtain ⟨N, hN, hd1⟩ := RigidRatio.exists_one_digit irrational_sqrt_two (max N₀ (max 4 (2 * t)))
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNt : 2 * t ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hu := digit_one_iff N hd1
  have hbig : ∀ M, N ≤ M → 2 ^ t ≤ q M := by
    intro M hM
    have hl := ell_half M (by omega)
    have hm := (mantissa M (by omega)).1
    have : 2 ^ t ≤ 2 ^ (M - e M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsize : ∀ i < k, ∀ M, N ≤ M →
      2 ^ (m + 2) * (p i * p (i + 1)) ≤ q M ∧ 16 ≤ q M := by
    intro i hi M hM
    have h := hbig M hM
    have hsS : p i * p (i + 1) ≤ S :=
      Finset.single_le_sum (f := fun i => p i * p (i + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hi)
    have hs' : S < 2 ^ S := Nat.lt_two_pow_self
    constructor
    · calc 2 ^ (m + 2) * (p i * p (i + 1)) ≤ 2 ^ (m + 2) * 2 ^ S :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ (m + 2 + S) := by rw [← pow_add]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
    · calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q M := h
  obtain ⟨i, hi, hc⟩ := cycle_coprime k hk p hp hclose (q N) (q (N + 1)) (core_coprime N hu)
  have hspos : 0 < p i * p (i + 1) :=
    Nat.mul_pos (hp i (by omega)).pos (hp (i + 1) (by omega)).pos
  obtain ⟨mlo, mhi⟩ := margins_of_sq _ _ (h1 i hi) (h2 i hi)
  push_cast at mlo mhi
  rcases hc with hc | hc
  · obtain ⟨a, b⟩ := hsize i hi N le_rfl
    exact ⟨N, hN0, approx_slow_gen N m _ (A i) hspos (hA i hi) (by exact_mod_cast mlo)
      (by exact_mod_cast mhi) a b hc⟩
  · obtain ⟨a, b⟩ := hsize i hi (N + 1) (by omega)
    exact ⟨N + 1, by omega, approx_slow_gen (N + 1) m _ (A i) hspos (hA i hi)
      (by exact_mod_cast mlo) (by exact_mod_cast mhi) a b hc⟩

/-- The `m = 4` five-cycle: `73, 5, 3, 2069, 2879`. -/
def cyc5 (i : ℕ) : ℕ := [73, 5, 3, 2069, 2879, 73].getD i 0
def cycA5 (i : ℕ) : ℕ := [4129, 169, 70224, 67391813, 2377768].getD i 0

theorem cycle5_slow (N₀ : ℕ) : ∃ N, N₀ ≤ N ∧ SlowUnit (q N) (N - e N + 4 + 1) := by
  refine slow_infinitely_cycle 4 5 (by norm_num) cyc5 cycA5 ?_ (by decide) ?_ ?_ ?_ N₀
  · intro i hi; interval_cases i <;> norm_num [cyc5]
  · intro i hi; interval_cases i <;> decide
  · intro i hi; interval_cases i <;> norm_num [cyc5, cycA5]
  · intro i hi; interval_cases i <;> norm_num [cyc5, cycA5]

end NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap
