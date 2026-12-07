/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap
import NormalNumbers.SqrtTwoRoutes.AllPhaseRidout

/-!
# Three prime witnesses per bit length give a slow unit at every late cut

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

A `k`-witness is a `k`-bit prime `s` with `2^k s/√2 ∈ (A, A + 3/4)`, `A` fibbinary: the
input of `AllPhaseFixedGap.approx_slow_gen` at delay `m = k`.  At a cut with `ℓ = N - e N`,
a `k`-bit numerator with `2k + 2 ≤ ℓ` meets the size margin `2^(k+2) s ≤ q N` by the mantissa
bound, and three distinct `k`-bit primes cannot all divide `q N < 2^(ℓ+1)` once `ℓ + 4 ≤ 3k`
(`slow_of_three`).  So coprimality comes from size alone, at every cut.

`PrimeWitness3 k₀` (named, OPEN): every bit length `k ≥ k₀` has three distinct prime
`k`-witnesses.  `slow_every_late_cut`: under it, EVERY late cut has a unit avoiding `11` for
`ℓ + ⌊(ℓ-2)/2⌋` digits, about `1.5 ℓ`, and `certificate_forces_zeros`: a certificate for `11`
at any late cut forces `0^⌊⌊(ℓ-2)/2⌋/2⌋` (about `ℓ/4`) in `√2` there.

**One witness per length suffices.**  `PrimeWitness1 k₀` (named, OPEN, implied by
`PrimeWitness3`): one prime `k`-witness for each `k ≥ k₀`.  Witnesses at lengths `k, k-1, k-2` are
automatically distinct, their product is `≥ 2^(3k-6)`, and each meets its own size budget, so one
is coprime and `slow_of_witness` applies at its own delay (`slow_of_consecutive`).
`slow_every_late_cut_one`: every late cut has a unit avoiding `11` for `ℓ + ⌊(ℓ-2)/2⌋ - 2` digits.
`failsLate_of_ridout_primeWitness1`: with the literature hypothesis `PairWindow.RidoutDyadic`
(through `AllPhaseRidout.failsLate_of_ridout` at `δ = 1/3`), the crux `AllPhaseFailsLate` holds.

**Bounded and ratio gaps.**  `slow_of_three_lengths`: witnesses at any three
distinct lengths `jᵢ` with `2jᵢ + 2 ≤ ℓ` and `ℓ + 4 ≤ Σ jᵢ` give `ℓ + min jᵢ`.
`PrimeWitnessGap g k₀` (every window `[k - g, k]` has a witnessed length; named, OPEN) gives
`slow_every_late_cut_gap`, delay `ℓ/2 - 3g - O(1)`.  `PrimeWitnessRatio k₀` (every window
`[k - ⌊k/8⌋, k]`; named, OPEN, implied by every `PrimeWitnessGap g`) gives about `1.31 ℓ`
(`slow_every_late_cut_ratio`) and, under Ridout at `δ = 1/4`, the crux
(`failsLate_of_ridout_primeWitnessRatio`).  Chain: `PrimeWitness3 → PrimeWitness1 →
PrimeWitnessGap g → PrimeWitnessRatio`.

**Relation to `AllPhaseStar.RoughFamilies`.**  Three primes at ONE length `k` form a rough family
in the sense of `AllPhaseStar.RoughFamilies` (`w = k - 1`, `#S = 3`), so the `PrimeWitness3` route
is a special case of that existing reduction.  The mixed-length variants (`PrimeWitness1`, `Gap`,
`Ratio`) use a different delay for each numerator, which `RoughFamilies` does not allow.

**CONDITIONAL (kernel); scope.**  The hypothesis is a statement about `11`-free prefixes of
`s/√2` for `k`-bit primes `s`, at the same frontier as `FibApprox` with linear height; what the
reduction buys is that coprimality and the every-cut quantifier are free.  It is sufficient, not
known to be necessary.  Numerics (`experiments/allphase/prime_witness_per_k.log`, exhaustive DFS,
probable primes): at least one prime `k`-witness for every `k = 5` and `k = 10..34`, at least three
for `k = 18..34`; the count grows about `1.3x` per bit.  Empirical only.
-/

namespace NormalNumbers.SqrtTwoRoutes.PrimeWitnessCuts

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

/-- `s` is a `k`-bit prime and `2^k s/√2 ∈ (A, A + 3/4)` with `A` fibbinary. -/
def KWitness (k s A : ℕ) : Prop :=
  s.Prime ∧ 2 ^ (k - 1) ≤ s ∧ s < 2 ^ k ∧ A &&& (A >>> 1) = 0 ∧
    (A : ℝ) * √2 < 2 ^ k * s ∧ (2 : ℝ) ^ k * s < (A + 3 / 4) * √2

/-- **Named, OPEN.**  Every bit length `k ≥ k₀` has three distinct prime `k`-witnesses. -/
def PrimeWitness3 (k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → ∃ S : Finset ℕ, S.card = 3 ∧ ∀ s ∈ S, ∃ A, KWitness k s A

/-- `q N < 2^(ℓ+1)`. -/
theorem q_lt_two_pow (N : ℕ) (hN : 4 ≤ N) : q N < 2 ^ (N - e N + 1) := by
  have h := (mantissa N hN).2
  have hs : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hP : (0 : ℝ) < 2 ^ (N - e N) := by positivity
  have : (q N : ℝ) < 2 ^ (N - e N + 1) := by rw [pow_succ]; nlinarith
  exact_mod_cast this

/-- **One witness.**  A coprime `j`-witness with `2j + 2 ≤ ℓ` gives a unit avoiding `11` for
`ℓ + j` digits at the cut. -/
theorem slow_of_witness (N j s A : ℕ) (hN : 4 ≤ N) (hW : KWitness j s A) (h2 : 2 * j + 2 ≤ N - e N)
    (hcop : Nat.Coprime s (q N)) : SlowUnit (q N) (N - e N + j + 1) := by
  obtain ⟨hp, -, hslt, hA, hlo, hhi⟩ := hW
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hslt; exact absurd hslt hp.ne_zero
    · exact h
  have hqgt := (mantissa N hN).1
  have hpow : 2 ^ (j + 2) * 2 ^ j ≤ 2 ^ (N - e N) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsize : 2 ^ (j + 2) * s ≤ q N := by
    have := Nat.mul_le_mul_left (2 ^ (j + 2)) hslt.le
    omega
  have h16 : 16 ≤ q N := by
    have : 2 ^ 4 ≤ 2 ^ (N - e N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact approx_slow_gen N j s A hp.pos hA hlo hhi hsize h16 hcop

/-- **Size pigeonhole.**  Three distinct `k`-witnesses with `2k + 2 ≤ ℓ` and `ℓ + 4 ≤ 3k` give a
unit avoiding `11` for `ℓ + k` digits at the cut. -/
theorem slow_of_three (N k : ℕ) (hN : 4 ≤ N) (S : Finset ℕ) (hS : S.card = 3)
    (hW : ∀ s ∈ S, ∃ A, KWitness k s A) (h2 : 2 * k + 2 ≤ N - e N)
    (h3 : N - e N + 4 ≤ 3 * k) : SlowUnit (q N) (N - e N + k + 1) := by
  have hqlt := q_lt_two_pow N hN
  have hqgt := (mantissa N hN).1
  have hq0 : q N ≠ 0 := (q_pos N).ne'
  obtain ⟨s, hsS, hcop⟩ : ∃ s ∈ S, Nat.Coprime s (q N) := by
    by_contra hall
    push Not at hall
    have hdvd : ∀ s ∈ S, s ∣ q N := fun s hs => by
      obtain ⟨A, hp, -⟩ := hW s hs
      exact (Nat.Prime.dvd_iff_not_coprime hp).2 (hall s hs)
    have hprod : (∏ s ∈ S, s) ∣ q N :=
      Finset.prod_primes_dvd (q N) (fun s hs => by
        obtain ⟨A, hp, -⟩ := hW s hs; exact hp.prime) hdvd
    have hle : (2 ^ (k - 1)) ^ S.card ≤ ∏ s ∈ S, s :=
      Finset.pow_card_le_prod S (fun s => s) _ (fun s hs => by
        obtain ⟨A, -, hlo, -⟩ := hW s hs; exact hlo)
    have hP := Nat.le_of_dvd (q_pos N) hprod
    rw [hS, ← pow_mul] at hle
    have : 2 ^ ((k - 1) * 3) < 2 ^ (N - e N + 1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  obtain ⟨A, hA⟩ := hW s hsS
  exact slow_of_witness N k s A hN hA (by omega) hcop

/-- **Every late cut, conditionally.**  Under `PrimeWitness3 k₀`, every late cut has a unit
avoiding `11` for `ℓ + ⌊(ℓ-2)/2⌋` digits. -/
theorem slow_every_late_cut (k₀ : ℕ) (hW : PrimeWitness3 k₀) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + (N - e N - 2) / 2 + 1) := by
  refine ⟨max 40 (4 * k₀ + 4), fun N hN => ?_⟩
  have h40 : 40 ≤ N := le_trans (le_max_left _ _) hN
  have hk : 4 * k₀ + 4 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  obtain ⟨S, hS, hSW⟩ := hW ((N - e N - 2) / 2) (by omega)
  exact slow_of_three N _ (by omega) S hS hSW (by omega) (by omega)

/-- **Corollary.**  Under `PrimeWitness3 k₀`, a certificate for `11` at any late cut forces
`0^⌊⌊(ℓ-2)/2⌋/2⌋` in `√2` at the cut. -/
theorem certificate_forces_zeros (k₀ : ℕ) (hW : PrimeWitness3 k₀) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∀ C, Certified N C → AllPhaseCert (q N) C [1, 1] →
      OccursAt 2 (√2) (List.replicate ((N - e N - 2) / 2 / 2) 0) N := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut k₀ hW
  refine ⟨max N₀ 4, fun N hN C hcert ha => ?_⟩
  obtain ⟨s, h0, hsq, hco, hsl⟩ := hN₀ N (le_trans (le_max_left _ _) hN)
  obtain ⟨v, hv, hocc⟩ := ha s h0 hsq hco
  simp only [List.length_cons, List.length_nil] at hv
  have hL : N - e N + (N - e N - 2) / 2 + 1 ≤ v + 2 := by
    by_contra h; exact hsl v (by omega) hocc
  exact zeros_of_long N C _ (le_trans (le_max_right _ _) hN) hcert (by omega)

/-- **Named, OPEN; weaker than `PrimeWitness3`**.  Every bit length `k ≥ k₀` has
one prime `k`-witness. -/
def PrimeWitness1 (k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → ∃ s A, KWitness k s A

theorem primeWitness1_of_three {k₀ : ℕ} (h : PrimeWitness3 k₀) : PrimeWitness1 k₀ := by
  intro k hk
  obtain ⟨S, hS, hW⟩ := h k hk
  obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨A, hA⟩ := hW s hs
  exact ⟨s, A, hA⟩

/-- **Three consecutive lengths**.  Witnesses at lengths `k, k-1, k-2` are
distinct primes; if all divided `q N`, their product `≥ 2^(3k-6)` would exceed `q N`.  So one is
coprime, and `slow_of_witness` at its own delay, then `slowUnit_mono`, gives `ℓ + k - 2`. -/
theorem slow_of_consecutive (N k s₀ s₁ s₂ A₀ A₁ A₂ : ℕ) (hN : 4 ≤ N) (hk : 3 ≤ k)
    (h₀ : KWitness k s₀ A₀) (h₁ : KWitness (k - 1) s₁ A₁) (h₂ : KWitness (k - 2) s₂ A₂)
    (h2 : 2 * k + 2 ≤ N - e N) (h3 : N - e N + 7 ≤ 3 * k) :
    SlowUnit (q N) (N - e N + (k - 2) + 1) := by
  have hqlt := q_lt_two_pow N hN
  obtain ⟨p₀, l₀, u₀, -⟩ := id h₀
  obtain ⟨p₁, l₁, u₁, -⟩ := id h₁
  obtain ⟨p₂, l₂, u₂, -⟩ := id h₂
  rw [show k - 1 - 1 = k - 2 by omega] at l₁
  rw [show k - 2 - 1 = k - 3 by omega] at l₂
  -- distinct bit lengths
  have d01 : s₀ ≠ s₁ := by omega
  have e1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ']; congr 1; omega
  have e2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [← pow_succ']; congr 1; omega
  have d12 : s₁ ≠ s₂ := by omega
  have d02 : s₀ ≠ s₂ := by omega
  by_cases c₀ : Nat.Coprime s₀ (q N)
  · exact slowUnit_mono (slow_of_witness N k s₀ A₀ hN h₀ h2 c₀) (by omega)
  by_cases c₁ : Nat.Coprime s₁ (q N)
  · exact slowUnit_mono (slow_of_witness N (k - 1) s₁ A₁ hN h₁ (by omega) c₁) (by omega)
  by_cases c₂ : Nat.Coprime s₂ (q N)
  · exact slowUnit_mono (slow_of_witness N (k - 2) s₂ A₂ hN h₂ (by omega) c₂) (by omega)
  exfalso
  have v₀ := (Nat.Prime.dvd_iff_not_coprime p₀).2 c₀
  have v₁ := (Nat.Prime.dvd_iff_not_coprime p₁).2 c₁
  have v₂ := (Nat.Prime.dvd_iff_not_coprime p₂).2 c₂
  have c01 : Nat.Coprime s₀ s₁ := (Nat.coprime_primes p₀ p₁).2 d01
  have c02 : Nat.Coprime s₀ s₂ := (Nat.coprime_primes p₀ p₂).2 d02
  have c12 : Nat.Coprime s₁ s₂ := (Nat.coprime_primes p₁ p₂).2 d12
  have hdvd : s₀ * s₁ * s₂ ∣ q N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left c02 c12)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd c01 v₀ v₁) v₂
  have hle := Nat.le_of_dvd (q_pos N) hdvd
  have hlow : 2 ^ (k - 1) * 2 ^ (k - 2) * 2 ^ (k - 3) ≤ s₀ * s₁ * s₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul l₀ l₁) l₂
  rw [← pow_add, ← pow_add] at hlow
  have : 2 ^ (k - 1 + (k - 2) + (k - 3)) < 2 ^ (N - e N + 1) := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  omega

/-- **Every late cut from one witness per length.**  Under `PrimeWitness1 k₀`, every late cut has
a unit avoiding `11` for `ℓ + ⌊(ℓ-2)/2⌋ - 2` digits. -/
theorem slow_every_late_cut_one (k₀ : ℕ) (hW : PrimeWitness1 k₀) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + ((N - e N - 2) / 2 - 2) + 1) := by
  refine ⟨max 60 (4 * k₀ + 12), fun N hN => ?_⟩
  have h60 : 60 ≤ N := le_trans (le_max_left _ _) hN
  have hk : 4 * k₀ + 12 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set k := (N - e N - 2) / 2 with hkdef
  obtain ⟨s₀, A₀, h₀⟩ := hW k (by omega)
  obtain ⟨s₁, A₁, h₁⟩ := hW (k - 1) (by omega)
  obtain ⟨s₂, A₂, h₂⟩ := hW (k - 2) (by omega)
  exact slow_of_consecutive N k s₀ s₁ s₂ A₀ A₁ A₂ (by omega) (by omega) h₀ h₁ h₂ (by omega)
    (by omega)

/-- Witnesses at different bit lengths are different numbers. -/
theorem ne_of_length_ne {a b s t A B : ℕ} (ha : KWitness a s A) (hb : KWitness b t B)
    (hab : a ≠ b) : s ≠ t := by
  rintro rfl
  obtain ⟨-, la, ua, -⟩ := ha
  obtain ⟨-, lb, ub, -⟩ := hb
  have h1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt la ub)
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt lb ua)
  omega

/-- **Three witnessed lengths** (general form).  Witnesses at three distinct lengths
`j₀, j₁, j₂` with `2jᵢ + 2 ≤ ℓ` and `ℓ + 4 ≤ j₀ + j₁ + j₂` give a unit avoiding `11` for
`ℓ + j` digits, for every `j` below all three. -/
theorem slow_of_three_lengths (N j₀ j₁ j₂ s₀ s₁ s₂ A₀ A₁ A₂ j : ℕ) (hN : 4 ≤ N)
    (h₀ : KWitness j₀ s₀ A₀) (h₁ : KWitness j₁ s₁ A₁) (h₂ : KWitness j₂ s₂ A₂)
    (n01 : j₀ ≠ j₁) (n02 : j₀ ≠ j₂) (n12 : j₁ ≠ j₂)
    (b₀ : 2 * j₀ + 2 ≤ N - e N) (b₁ : 2 * j₁ + 2 ≤ N - e N) (b₂ : 2 * j₂ + 2 ≤ N - e N)
    (h3 : N - e N + 4 ≤ j₀ + j₁ + j₂) (m₀ : j ≤ j₀) (m₁ : j ≤ j₁) (m₂ : j ≤ j₂) :
    SlowUnit (q N) (N - e N + j + 1) := by
  have hqlt := q_lt_two_pow N hN
  have d01 := ne_of_length_ne h₀ h₁ n01
  have d02 := ne_of_length_ne h₀ h₂ n02
  have d12 := ne_of_length_ne h₁ h₂ n12
  by_cases c₀ : Nat.Coprime s₀ (q N)
  · exact slowUnit_mono (slow_of_witness N j₀ s₀ A₀ hN h₀ b₀ c₀) (by omega)
  by_cases c₁ : Nat.Coprime s₁ (q N)
  · exact slowUnit_mono (slow_of_witness N j₁ s₁ A₁ hN h₁ b₁ c₁) (by omega)
  by_cases c₂ : Nat.Coprime s₂ (q N)
  · exact slowUnit_mono (slow_of_witness N j₂ s₂ A₂ hN h₂ b₂ c₂) (by omega)
  exfalso
  obtain ⟨p₀, l₀, -⟩ := h₀
  obtain ⟨p₁, l₁, -⟩ := h₁
  obtain ⟨p₂, l₂, -⟩ := h₂
  have v₀ := (Nat.Prime.dvd_iff_not_coprime p₀).2 c₀
  have v₁ := (Nat.Prime.dvd_iff_not_coprime p₁).2 c₁
  have v₂ := (Nat.Prime.dvd_iff_not_coprime p₂).2 c₂
  have c01 : Nat.Coprime s₀ s₁ := (Nat.coprime_primes p₀ p₁).2 d01
  have c02 : Nat.Coprime s₀ s₂ := (Nat.coprime_primes p₀ p₂).2 d02
  have c12 : Nat.Coprime s₁ s₂ := (Nat.coprime_primes p₁ p₂).2 d12
  have hdvd : s₀ * s₁ * s₂ ∣ q N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left c02 c12)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd c01 v₀ v₁) v₂
  have hle := Nat.le_of_dvd (q_pos N) hdvd
  have hlow : 2 ^ (j₀ - 1) * 2 ^ (j₁ - 1) * 2 ^ (j₂ - 1) ≤ s₀ * s₁ * s₂ :=
    Nat.mul_le_mul (Nat.mul_le_mul l₀ l₁) l₂
  rw [← pow_add, ← pow_add] at hlow
  have : 2 ^ (j₀ - 1 + (j₁ - 1) + (j₂ - 1)) < 2 ^ (N - e N + 1) := by omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  omega

/-- **Named, OPEN; weaker than `PrimeWitness1` for `g ≥ 1`.**  Every window `[k - g, k]` of bit
lengths with `k ≥ k₀` contains a length with a prime witness. -/
def PrimeWitnessGap (g k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → ∃ j s A, k - g ≤ j ∧ j ≤ k ∧ KWitness j s A

theorem primeWitnessGap_of_one {k₀ : ℕ} (g : ℕ) (h : PrimeWitness1 k₀) :
    PrimeWitnessGap g k₀ := fun k hk => by
  obtain ⟨s, A, hA⟩ := h k hk
  exact ⟨k, s, A, by omega, le_rfl, hA⟩

/-- **Every late cut from bounded witness gaps.**  Under `PrimeWitnessGap g k₀`, every late cut
has a unit avoiding `11` for `ℓ + ⌊(ℓ-2)/2⌋ - (3g + 2)` digits: the delay is still `ℓ/2 - O(g)`. -/
theorem slow_every_late_cut_gap (g k₀ : ℕ) (hW : PrimeWitnessGap g k₀) :
    ∃ N₀, ∀ N, N₀ ≤ N →
      SlowUnit (q N) (N - e N + ((N - e N - 2) / 2 - (3 * g + 2)) + 1) := by
  refine ⟨max (24 * g + 60) (4 * k₀ + 12 * g + 20), fun N hN => ?_⟩
  have h60 : 24 * g + 60 ≤ N := le_trans (le_max_left _ _) hN
  have hk : 4 * k₀ + 12 * g + 20 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set k := (N - e N - 2) / 2 with hkdef
  obtain ⟨j₀, s₀, A₀, a₀, z₀, h₀⟩ := hW k (by omega)
  obtain ⟨j₁, s₁, A₁, a₁, z₁, h₁⟩ := hW (k - (g + 1)) (by omega)
  obtain ⟨j₂, s₂, A₂, a₂, z₂, h₂⟩ := hW (k - 2 * (g + 1)) (by omega)
  exact slow_of_three_lengths N j₀ j₁ j₂ s₀ s₁ s₂ A₀ A₁ A₂ _ (by omega) h₀ h₁ h₂
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- **The crux, conditional on Ridout and one witness per length.**  `δ = 1/3` fits under
`ℓ + ⌊(ℓ-2)/2⌋ - 2`, so `AllPhaseRidout.failsLate_of_ridout` applies.  Two hypotheses: the
literature `PairWindow.RidoutDyadic` and the OPEN `PrimeWitness1 k₀`. -/
theorem failsLate_of_ridout_primeWitness1 (hR : PairWindow.RidoutDyadic) (k₀ : ℕ)
    (hW : PrimeWitness1 k₀) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut_one k₀ hW
  refine AllPhaseRidout.failsLate_of_ridout hR (1 / 3) (by norm_num)
    ⟨max N₀ 60, fun N hN => ?_⟩
  have hN60 : 60 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  refine slowUnit_mono (hN₀ N (le_trans (le_max_left _ _) hN)) (Nat.floor_le_of_le ?_)
  have h : 4 * (N - e N) ≤ 3 * (N - e N + ((N - e N - 2) / 2 - 2) + 1) := by omega
  have h' : ((4 * (N - e N) : ℕ) : ℝ) ≤ ((3 * (N - e N + ((N - e N - 2) / 2 - 2) + 1) : ℕ) : ℝ) :=
    by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- **Named, OPEN; weaker than every `PrimeWitnessGap g`.**  Every window `[k - ⌊k/8⌋, k]` of bit
lengths with `k ≥ k₀` contains a length with a prime witness: witnessed lengths may thin out, as
long as consecutive ones stay within ratio `8/7`. -/
def PrimeWitnessRatio (k₀ : ℕ) : Prop :=
  ∀ k, k₀ ≤ k → ∃ j s A, k - k / 8 ≤ j ∧ j ≤ k ∧ KWitness j s A

theorem primeWitnessRatio_of_gap {g k₀ : ℕ} (h : PrimeWitnessGap g k₀) :
    PrimeWitnessRatio (max k₀ (8 * g)) := fun k hk => by
  obtain ⟨j, s, A, a, b, hA⟩ := h k (le_trans (le_max_left _ _) hk)
  have : 8 * g ≤ k := le_trans (le_max_right _ _) hk
  exact ⟨j, s, A, by omega, b, hA⟩

/-- **Every late cut from ratio-bounded witness lengths.**  Under `PrimeWitnessRatio k₀`, with
`k = ⌊(ℓ-2)/2⌋`, every late cut has a unit avoiding `11` for `ℓ + k - 3⌊k/8⌋ - 2` digits, about
`1.31 ℓ`. -/
theorem slow_every_late_cut_ratio (k₀ : ℕ) (hW : PrimeWitnessRatio k₀) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N)
      (N - e N + ((N - e N - 2) / 2 - 3 * ((N - e N - 2) / 2 / 8) - 2) + 1) := by
  refine ⟨max 400 (8 * k₀ + 40), fun N hN => ?_⟩
  have h400 : 400 ≤ N := le_trans (le_max_left _ _) hN
  have hk : 8 * k₀ + 40 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  set k := (N - e N - 2) / 2 with hkdef
  set g := k / 8 with hgdef
  obtain ⟨j₀, s₀, A₀, a₀, z₀, h₀⟩ := hW k (by omega)
  obtain ⟨j₁, s₁, A₁, a₁, z₁, h₁⟩ := hW (k - (g + 1)) (by omega)
  obtain ⟨j₂, s₂, A₂, a₂, z₂, h₂⟩ := hW (k - 2 * (g + 1)) (by omega)
  exact slow_of_three_lengths N j₀ j₁ j₂ s₀ s₁ s₂ A₀ A₁ A₂ _ (by omega) h₀ h₁ h₂
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- **The crux, conditional on Ridout and ratio-bounded witness lengths.**  `δ = 1/4` fits under
`ℓ + k - 3⌊k/8⌋ - 2`.  Hypotheses: the literature `PairWindow.RidoutDyadic` and the OPEN
`PrimeWitnessRatio k₀`. -/
theorem failsLate_of_ridout_primeWitnessRatio (hR : PairWindow.RidoutDyadic) (k₀ : ℕ)
    (hW : PrimeWitnessRatio k₀) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut_ratio k₀ hW
  refine AllPhaseRidout.failsLate_of_ridout hR (1 / 4) (by norm_num)
    ⟨max N₀ 400, fun N hN => ?_⟩
  have hN400 : 400 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  refine slowUnit_mono (hN₀ N (le_trans (le_max_left _ _) hN)) (Nat.floor_le_of_le ?_)
  set M := N - e N + ((N - e N - 2) / 2 - 3 * ((N - e N - 2) / 2 / 8) - 2) + 1
  have h : 5 * (N - e N) ≤ 4 * M := by omega
  have h' : ((5 * (N - e N) : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

end NormalNumbers.SqrtTwoRoutes.PrimeWitnessCuts
