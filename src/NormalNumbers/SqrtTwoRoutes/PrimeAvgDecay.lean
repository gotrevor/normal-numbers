/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FejerGeneral
import NormalNumbers.SqrtTwoRoutes.RoughProduct

/-!
# Prime-conditioned short attenuation gives a fractional delay at every late cut

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  The
route, through one named averaged inequality at `P = 1`.

`F_S = ∑_S 4^j` (fibbinary), `x_S = F_S/√2`, `yOf S = ⌊x_S⌋ + 1` (the `y` of
`EffectiveWitness.witness_of_hit` at `P = 1`).  `PrimeAvgDecayShort K` (named, OPEN): for every
`m` some block `[B, B + K(m+1))`, `B ≤ K(m+1)`, has a nonempty support
`primeSupp B T = {S : yOf S prime}` with `∑_(1 ≤ d < 32·2^m) |∑_S e(d x_S)| ≤ #support/4`.

* `good_of_fract`: `frac(x_S) ∈ (1 - η, 1)`, `η = 1/(4·2^m √2)`, makes `(F_S, yOf S)` Good at `m`.
  `pow_lt_of_good`: a Good numerator exceeds `2^m` (`2y² - F² ≥ 1`).  `F_unique`: for a fixed `y`
  Good fixes `F`.
* `prime_hits`: at accuracy `m + r`, `J ≤ 2^r` disjoint open arcs inside `(1 - η, 1)` each get a hit
  by `FejerGeneral.fejerTransferGen` (one measure, many centers), so `J` distinct primes `yOf S_i`,
  all Good at `m`, with `F < 4^(2K(m+r+1))`.
* `slow_every_late_cut_primeAvg`: with `m = ⌊ℓ/(8(K+1))⌋` and `J = r = 16(K+1)`, each candidate
  meets `2^(m+2) y ≤ q N` and the `J` distinct primes multiply past `2^(mJ) ≥ 2^(ℓ+1) > q N`, so one is
  coprime (`RoughProduct.coprime_of_rough_prod`); `q N` is odd, so `2y` is a unit and
  `AllPhasePell.approx_slow` gives a unit avoiding `11` for `ℓ + ⌊ℓ/(8(K+1))⌋` digits at EVERY late
  cut.  `failsLate_of_ridout_primeAvg`: with `PairWindow.RidoutDyadic`, `AllPhaseFailsLate` at
  `δ = 1/(16(K+1))`.

**CONDITIONAL (kernel); scope.**  Two dependencies, both named: the literature `RidoutDyadic` and
the OPEN `PrimeAvgDecayShort K`.  This concerns the denominator-only method, not a recurrence
result.  The hypothesis is sufficient, not known to be necessary; the one-center signed
minorant is a weaker local target.  Numerics: at `m = 3`, `T = 12` the prime-filtered
sums are `12.2` and `18.2`, far above `1/4`, while direct hits exist; no evidence
yet that some fixed `K` works.
-/

namespace NormalNumbers.SqrtTwoRoutes.PrimeAvgDecay

open Finset EscapeBlocks EffectiveWitness FejerGeneral
open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell

/-- The base-4 subset sum `F_S = ∑_S 4^j`. -/
def Fv (S : Finset ℕ) : ℕ := ∑ j ∈ S, 4 ^ j

/-- The point `F_S/√2`. -/
noncomputable def xv (S : Finset ℕ) : ℝ := (Fv S : ℝ) / √2

/-- The numerator `⌈F_S/√2⌉ = ⌊F_S/√2⌋ + 1` (the `y` of `witness_of_hit` at `P = 1`). -/
noncomputable def yOf (S : Finset ℕ) : ℕ := ⌊xv S⌋₊ + 1

theorem fib_Fv (S : Finset ℕ) : Fv S &&& (Fv S >>> 1) = 0 :=
  CantorSubsetRotation.sum_four_no_pair S

/-- **A hit just below `1` is a Good witness.** -/
theorem good_of_fract (S : Finset ℕ) (m : ℕ)
    (h : 1 - 1 / (4 * 2 ^ m * √2) < Int.fract (xv S)) :
    (Fv S : ℝ) < yOf S * √2 ∧ (2 : ℝ) ^ m * (yOf S * √2 - Fv S) < 1 / 4 := by
  have hs : (0 : ℝ) < √2 := by positivity
  have hx0 : 0 ≤ xv S := by unfold xv; positivity
  have he : ((⌊xv S⌋₊ : ℕ) : ℝ) = xv S - Int.fract (xv S) := by
    rw [show ((⌊xv S⌋₊ : ℕ) : ℝ) = ((⌊xv S⌋ : ℤ) : ℝ) from natCast_floor_eq_intCast_floor hx0,
      Int.fract]; ring
  have hF : (Fv S : ℝ) = xv S * √2 := by unfold xv; field_simp
  have hy : (yOf S : ℝ) * √2 - Fv S = (1 - Int.fract (xv S)) * √2 := by
    unfold yOf; push_cast; rw [he, hF]; ring
  have hfr1 := Int.fract_lt_one (xv S)
  constructor
  · have : 0 < (yOf S : ℝ) * √2 - Fv S := by rw [hy]; nlinarith
    linarith
  · rw [hy]
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hη : (2 : ℝ) ^ m * (1 / (4 * 2 ^ m * √2) * √2) = 1 / 4 := by field_simp
    calc (2 : ℝ) ^ m * ((1 - Int.fract (xv S)) * √2)
        < 2 ^ m * (1 / (4 * 2 ^ m * √2) * √2) := by
          apply mul_lt_mul_of_pos_left _ h2m
          exact mul_lt_mul_of_pos_right (by linarith) hs
      _ = 1 / 4 := hη

/-- **Good numerators are large**: `2y² - F² ≥ 1` forces `y > 2^m`. -/
theorem pow_lt_of_good (m F y : ℕ) (hlo : (F : ℝ) < y * √2)
    (hhi : (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4) : 2 ^ m < y := by
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : (0 : ℝ) < √2 := by positivity
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hsq : (F : ℝ) ^ 2 < 2 * (y : ℝ) ^ 2 := by nlinarith
  have hsqN : F ^ 2 < 2 * y ^ 2 := by exact_mod_cast hsq
  have h1 : (F : ℝ) ^ 2 + 1 ≤ 2 * (y : ℝ) ^ 2 := by exact_mod_cast hsqN
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  -- (y√2 - F)(y√2 + F) ≥ 1 and y√2 + F < 2 y √2
  have hprod : 1 ≤ (y * √2 - F) * (y * √2 + F) := by nlinarith
  have hy0 : (0 : ℝ) < y := by
    by_contra h; push Not at h
    have : (y : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this] at hlo; linarith
  have : (1 : ℝ) < 2 ^ m * (y * √2 - F) * (4 * y * √2) / 2 ^ m := by
    rw [mul_div_assoc, mul_comm, mul_div_assoc] at *
    have h3 : (y * √2 + F) < 2 * y * √2 := by linarith
    have h4 : 0 < (y : ℝ) * √2 - F := by linarith
    field_simp
    nlinarith [mul_lt_mul_of_pos_left h3 h4]
  have hlt : (2 : ℝ) ^ m < y := by
    have h5 : 2 ^ m * (y * √2 - F) * (4 * y * √2) < 1 / 4 * (4 * y * √2) :=
      mul_lt_mul_of_pos_right hhi (by positivity)
    rw [lt_div_iff₀ h2m] at this
    nlinarith
  exact_mod_cast hlt

/-- **For a fixed numerator, Good fixes the fibbinary integer.** -/
theorem F_unique (m F F' y : ℕ) (h1 : (F : ℝ) < y * √2)
    (h2 : (2 : ℝ) ^ m * (y * √2 - F) < 1 / 4) (h1' : (F' : ℝ) < y * √2)
    (h2' : (2 : ℝ) ^ m * (y * √2 - F') < 1 / 4) : F = F' := by
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have a : (y : ℝ) * √2 - F < 1 / 4 := by nlinarith
  have b : (y : ℝ) * √2 - F' < 1 / 4 := by nlinarith
  have c : |(F : ℝ) - F'| < 1 := by rw [abs_lt]; constructor <;> linarith
  have : |(F : ℤ) - F'| < 1 := by exact_mod_cast c
  rw [abs_lt] at this
  omega

theorem yOf_le (S : Finset ℕ) : yOf S ≤ Fv S + 1 := by
  unfold yOf
  have : ⌊xv S⌋₊ ≤ Fv S := by
    apply Nat.floor_le_of_le
    unfold xv
    have hs : (1 : ℝ) ≤ √2 := by have := sqrt_two_gt; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fv S)]
  omega

open scoped Classical in
/-- The subsets of `[B, B + T)` whose numerator `yOf S` is prime. -/
noncomputable def primeSupp (B T : ℕ) : Finset (Finset ℕ) :=
  (Ico B (B + T)).powerset.filter fun S => (yOf S).Prime

/-- **Prime-conditioned short attenuation (named, OPEN).**  At `P = 1`, for every accuracy `m`
some block `[B, B + K(m+1))` with `B ≤ K(m+1)` has a nonempty prime-filtered support whose
normalized coefficients below the `FejerShort` cutoff `32·2^m` have total size at most `1/4`.
The actual base-4 family and the actual primality of `⌈F_S/√2⌉`; no reweighting. -/
def PrimeAvgDecayShort (K : ℕ) : Prop :=
  ∀ m : ℕ, ∃ B, B ≤ K * (m + 1) ∧ (primeSupp B (K * (m + 1))).Nonempty ∧
    ∑ d ∈ Ico 1 (2 * (16 * 2 ^ m) : ℕ), ‖∑ S ∈ primeSupp B (K * (m + 1)), ee ((d : ℝ) * xv S)‖ ≤
      (primeSupp B (K * (m + 1))).card * (1 / 4)

/-- **Packing `J ≤ 2^r` disjoint arcs** into the Good-`m` target, at accuracy `m + r`. -/
theorem prime_hits {K : ℕ} (hW : PrimeAvgDecayShort K) (m r J : ℕ) (hJ : J ≤ 2 ^ r) :
    ∃ S : ℕ → Finset ℕ, (∀ i < J, (yOf (S i)).Prime ∧ Fv (S i) < 4 ^ (2 * (K * (m + r + 1))) ∧
      (Fv (S i) : ℝ) < yOf (S i) * √2 ∧ (2 : ℝ) ^ m * (yOf (S i) * √2 - Fv (S i)) < 1 / 4) ∧
      ∀ i < J, ∀ k < J, yOf (S i) = yOf (S k) → i = k := by
  obtain ⟨B, hB, hne, havg⟩ := hW (m + r)
  set T := K * (m + r + 1) with hT
  set U := primeSupp B T with hU
  set δ : ℝ := 1 / (8 * √2 * 2 ^ (m + r)) with hδ
  have hs : (0 : ℝ) < √2 := by positivity
  have hδ0 : 0 < δ := by positivity
  have hkey : 2 * 2 ^ r * δ = 1 / (4 * 2 ^ m * √2) := by
    rw [hδ, pow_add]; field_simp; ring
  have hη1 : 1 / (4 * 2 ^ m * √2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have := sqrt_two_gt
    nlinarith
  have hnδ : (1 : ℝ) ≤ ((16 * 2 ^ (m + r) : ℕ) : ℝ) * δ := by
    push_cast
    have hs2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hδ, show (16 : ℝ) * 2 ^ (m + r) * (1 / (8 * √2 * 2 ^ (m + r))) = 2 / √2 by
      field_simp; ring, le_div_iff₀ hs]
    linarith
  have hhit : ∀ i, i < J → ∃ S ∈ U, Int.fract (xv S) ∈
      Set.Ioo (1 - δ - 2 * i * δ - δ) (1 - δ - 2 * i * δ + δ) := by
    intro i hi
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast (show i + 1 ≤ 2 ^ r by omega)
    push_cast at hi1
    obtain ⟨S, hS, hdn⟩ := fejerTransferGen U xv (16 * 2 ^ (m + r)) (1 / 4) δ
      (1 - δ - 2 * i * δ) hne (by positivity) hδ0 hnδ (by exact_mod_cast havg) le_rfl
    refine ⟨S, hS, fract_mem_of_dn hdn ?_ ?_⟩
    · nlinarith
    · nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  choose! S hSU hSf using hhit
  refine ⟨S, fun i hi => ?_, fun i hi k hk hik => ?_⟩
  · have hSU' := hSU i hi
    rw [hU, primeSupp, mem_filter] at hSU'
    obtain ⟨hpow, hpr⟩ := hSU'
    have hi1 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast (show i + 1 ≤ 2 ^ r by omega)
    push_cast at hi1
    have hgood : 1 - 1 / (4 * 2 ^ m * √2) < Int.fract (xv (S i)) := by
      have := (hSf i hi).1
      nlinarith
    obtain ⟨g1, g2⟩ := good_of_fract (S i) m hgood
    refine ⟨hpr, ?_, g1, g2⟩
    have hsub := mem_powerset.1 hpow
    calc Fv (S i) < 4 ^ (B + T) :=
          Nat.geomSum_lt (by norm_num) fun j hj => (mem_Ico.1 (hsub hj)).2
      _ ≤ 4 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · -- equal numerators force equal points, and the arcs are disjoint
    have hgood : ∀ i < J, 1 - 1 / (4 * 2 ^ m * √2) < Int.fract (xv (S i)) := fun i hi => by
      have hi1 : ((i + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast (show i + 1 ≤ 2 ^ r by omega)
      push_cast at hi1
      have := (hSf i hi).1
      nlinarith
    obtain ⟨a1, a2⟩ := good_of_fract (S i) m (hgood i hi)
    obtain ⟨b1, b2⟩ := good_of_fract (S k) m (hgood k hk)
    rw [hik] at a1 a2
    have hF := F_unique m _ _ _ a1 a2 b1 b2
    have hx : Int.fract (xv (S i)) = Int.fract (xv (S k)) := by unfold xv; rw [hF]
    have ai := hSf i hi
    have ak := hSf k hk
    rw [hx] at ai
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
      nlinarith [ai.1, ak.2]
    · have : ((k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h
      nlinarith [ai.2, ak.1]

/-- Exponent bookkeeping for `slow_every_late_cut_primeAvg`. -/
theorem budget_exps (K m l : ℕ) (h1 : m * (8 * (K + 1)) ≤ l)
    (h2 : l < m * (8 * (K + 1)) + 8 * (K + 1))
    (hl : 8 * K * (16 * K + 17) + 16 * K + 40 ≤ l) :
    m + 2 + 2 * (2 * (K * (m + 16 * (K + 1) + 1))) ≤ l ∧ l + 1 ≤ m * (16 * (K + 1)) := by
  constructor <;> nlinarith

/-- **A fractional delay at every late cut, conditionally**.  Under
`PrimeAvgDecayShort K`, every late cut has a unit avoiding `11` for `ℓ + ⌊ℓ/(8(K+1))⌋` digits. -/
theorem slow_every_late_cut_primeAvg {K : ℕ} (hW : PrimeAvgDecayShort K) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + (N - e N) / (8 * (K + 1)) + 1) := by
  refine ⟨2 * (8 * K * (16 * K + 17) + 16 * K + 40) + 8, fun N hN => ?_⟩
  have hl := ell_half N (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = (N - e N) / (8 * (K + 1)) := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m * (8 * (K + 1)) ≤ N - e N := hm ▸ Nat.div_mul_le_self _ _
  have hm2 : N - e N < m * (8 * (K + 1)) + 8 * (K + 1) :=
    hm ▸ Nat.lt_div_mul_add (by positivity)
  obtain ⟨hbud, hprod⟩ := budget_exps K m (N - e N) hm1 hm2 (by omega)
  set J := 16 * (K + 1) with hJ
  obtain ⟨S, hS, hinj⟩ := prime_hits hW m J J (Nat.lt_two_pow_self).le
  have hqlt := PrimeWitnessCuts.q_lt_two_pow N (by omega)
  have hqgt := (mantissa N (by omega)).1
  -- every candidate meets the size budget
  have hsize : ∀ i < J, 2 ^ (m + 2) * yOf (S i) ≤ q N := by
    intro i hi
    obtain ⟨-, hF, -⟩ := hS i hi
    have hy := yOf_le (S i)
    have h4 : 4 ^ (2 * (K * (m + J + 1))) = 2 ^ (2 * (2 * (K * (m + J + 1)))) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hyle : yOf (S i) ≤ 2 ^ (2 * (2 * (K * (m + J + 1)))) := by omega
    have : 2 ^ (m + 2) * 2 ^ (2 * (2 * (K * (m + J + 1)))) ≤ 2 ^ (N - e N) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hbud
    have := Nat.mul_le_mul_left (2 ^ (m + 2)) hyle
    omega
  -- one of the `J` distinct primes is prime to `q N`
  set Y := (range J).image fun i => yOf (S i) with hY
  have hinjOn : Set.InjOn (fun i => yOf (S i)) (range J) := fun i hi k hk h =>
    hinj i (mem_range.1 hi) k (mem_range.1 hk) h
  have hYprod : 2 ^ (m * J) ≤ ∏ s ∈ Y, s := by
    rw [hY, prod_image hinjOn, pow_mul]
    have := Finset.pow_card_le_prod (range J) (fun i => yOf (S i)) (2 ^ m) (fun i hi => by
      obtain ⟨-, -, a, b⟩ := hS i (mem_range.1 hi)
      exact (pow_lt_of_good m _ _ a b).le)
    simpa using this
  have hbig : 2 ^ (N - e N + 1) ≤ 2 ^ (m * J) := Nat.pow_le_pow_right (by norm_num) hprod
  obtain ⟨y, hyY, hcop⟩ := RoughProduct.coprime_of_rough_prod (q N) Y id (q_pos N)
    (fun a ha c hc hac => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 ha
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hc
      exact (Nat.coprime_primes (hS i (mem_range.1 hi)).1 (hS k (mem_range.1 hk)).1).2 hac)
    (fun s hs p hp hd => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp (hS i (mem_range.1 hi)).1).1 hd).symm)
    (by simp only [id]; omega)
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hyY
  obtain ⟨hpr, -, hlo, hgap⟩ := hS i (mem_range.1 hi)
  have h2 : Nat.Coprime 2 (q N) := (Nat.coprime_two_left).2 (q_odd N)
  exact approx_slow N m (Fv (S i)) (yOf (S i)) hpr.pos hlo hgap (fib_Fv _)
    (hsize i (mem_range.1 hi)) (Nat.Coprime.mul_left h2 hcop)

/-- **The crux, conditional on Ridout and `PrimeAvgDecayShort K`** (`δ = 1/(16(K+1))`).  Two
hypotheses: the literature `PairWindow.RidoutDyadic` and the OPEN `PrimeAvgDecayShort K`. -/
theorem failsLate_of_ridout_primeAvg (hR : PairWindow.RidoutDyadic) {K : ℕ}
    (hW : PrimeAvgDecayShort K) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut_primeAvg hW
  refine AllPhaseRidout.failsLate_of_ridout hR (1 / (16 * (K + 1))) (by positivity)
    ⟨N₀, fun N hN => ?_⟩
  refine slowUnit_mono (hN₀ N hN) (Nat.floor_le_of_le ?_)
  obtain ⟨m, hm⟩ : ∃ m, m = (N - e N) / (8 * (K + 1)) := ⟨_, rfl⟩
  rw [← hm]
  have hm2 : N - e N < m * (8 * (K + 1)) + 8 * (K + 1) :=
    hm ▸ Nat.lt_div_mul_add (by positivity)
  have h2R : ((N - e N : ℕ) : ℝ) < m * (8 * (K + 1)) + 8 * (K + 1) := by exact_mod_cast hm2
  have hK : (0 : ℝ) < K + 1 := by positivity
  have hl0 : (0 : ℝ) ≤ ((N - e N : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [add_mul, one_mul]
  have : 1 / (16 * ((K : ℝ) + 1)) * ((N - e N : ℕ) : ℝ) ≤ m + 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end NormalNumbers.SqrtTwoRoutes.PrimeAvgDecay
