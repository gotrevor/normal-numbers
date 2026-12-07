/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.AllPhaseStar
import NormalNumbers.SqrtTwoRoutes.PrimeWitnessCuts
import NormalNumbers.SqrtTwoRoutes.FibCover

/-!
# Rough families with a product of least prime factors

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").

`AllPhaseStar.coprime_of_rough` asks every prime factor of every numerator to reach one bound
`2^w` and compares `Q` with `2^(w · #S)`.  `coprime_of_rough_prod` lets each
numerator `s` carry its own bound `b s` on its prime factors: pairwise coprime numerators with
`Q < ∏ b s` contain one prime to `Q`, for EVERY `Q > 0`.  `slow_of_rough_prod` feeds that to
`approx_slow_gen`.

**Positive control, unconditional.**  `fam21`: five pairwise coprime semiprime
`21`-witnesses (no prime numerator), `1959563 = 823 · 2381`, `1959359 = 751 · 2609`,
`1949681 = 673 · 2897`, `1715003 = 557 · 3079`, `1868177 = 311 · 6007`, each with
`2^21 s/√2 ∈ (A, A + 3/4)`, `A` fibbinary.  The least factors multiply to
`72056044947283 > 2^46`, so `hitting21`: every `0 < Q < 2^46` is prime to one of them, and
`slow_band`: every cut with `ℓ ∈ {44, 45}` has a unit avoiding `11` for `ℓ + 21` digits.

**Scope.**  A finite band: `q N` depends only on `ℓ`, so `slow_band` concerns two cores.  What
the instance shows is that the hitting step is universal in `Q` and needs no prime numerator.
Discriminating controls (`experiments/allphase/rough_product_check.py`, exact): the uniform
lemma gives only `5 · 8 = 40 < 46` bits here (least factor `311 < 2^9`), and the best four of
the five reach `38` bits, so all five and the product form are needed.  A cofinal supply of such
families at `k ~ ℓ/2` is OPEN.  Coprimality looks like the easy half: with any factorization
allowed, greedy pairwise coprime families of `k`-witnesses beat `2^(2k+4)` at every `k = 12..30`,
with slack growing from `33` versus `28` bits to `3093` versus `64`, while semiprimes alone fail at
`k = 20` (`experiments/allphase/rough_cover_table.log`; empirical only).  What remains is the
existence of witnesses at unbounded scales.

**Precision reduction and sparse witnesses.**  `witness_reduce`: a witness at
precision `j` is one at precision `j - r` for every `r ≥ 2`, with integer part `A >>> r`, since
the low `r` bits of a fibbinary number plus `3/4` stay below `3/4 · 2^r` (`low_bits_bound`, from
`FibCover.fib_lt`).  So a `j`-bit witness with `ℓ ≤ 2j` serves at delay `ℓ - j - 2` within the
size budget (`slow_of_long_witness`).  `PrimeWitnessSparse L₀` (named, OPEN): two distinct prime
witnesses with bit lengths in every window `[L, L + L/2]`.  It is implied by
`PrimeWitnessCuts.PrimeWitnessRatio` (`primeWitnessSparse_of_ratio`), hence by every hypothesis
of that file.  `slow_every_late_cut_sparse` gives about `1.25 ℓ` at every late cut, and
`failsLate_of_ridout_primeWitnessSparse` gives `AllPhaseFailsLate` under Ridout at `δ = 1/8`.
So the source condition asks for witnesses only at geometrically spaced scales.  It is still an
existence statement at unbounded scales, the open part.
-/

namespace NormalNumbers.SqrtTwoRoutes.RoughProduct

open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.AllPhaseFixedGap

/-- **Generic hitting lemma**.  Pairwise coprime numerators whose prime factors
are bounded below by `b s`, with `Q < ∏ b s`, contain one prime to `Q`. -/
theorem coprime_of_rough_prod (Q : ℕ) (S : Finset ℕ) (b : ℕ → ℕ) (hQ : 0 < Q)
    (hpair : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Nat.Coprime a c)
    (hrough : ∀ s ∈ S, ∀ p, p.Prime → p ∣ s → b s ≤ p) (hsize : Q < ∏ s ∈ S, b s) :
    ∃ s ∈ S, Nat.Coprime s Q := by
  by_contra hcon
  push Not at hcon
  set f : ℕ → ℕ := fun s => (Nat.gcd s Q).minFac
  have hg : ∀ s ∈ S, Nat.gcd s Q ≠ 1 := fun s hs => hcon s hs
  have hfp : ∀ s ∈ S, (f s).Prime := fun s hs => Nat.minFac_prime (hg s hs)
  have hfs : ∀ s ∈ S, f s ∣ s := fun s hs => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hfQ : ∀ s ∈ S, f s ∣ Q := fun s hs => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hinj : Set.InjOn f S := by
    intro a ha c hc hac
    by_contra hne
    have h1 : f a ∣ Nat.gcd a c := Nat.dvd_gcd (hfs a ha) (hac ▸ hfs c hc)
    rw [hpair a ha c hc hne] at h1
    exact (hfp a ha).one_lt.ne' (Nat.dvd_one.1 h1)
  have hdvd : ∏ x ∈ S.image f, x ∣ Q :=
    Finset.prod_primes_dvd Q (fun a ha => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact (hfp s hs).prime)
      (fun a ha => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact hfQ s hs)
  rw [Finset.prod_image hinj] at hdvd
  have hle := Nat.le_of_dvd hQ hdvd
  have hlow : ∏ s ∈ S, b s ≤ ∏ s ∈ S, f s :=
    Finset.prod_le_prod' (fun s hs => hrough s hs _ (hfp s hs) (hfs s hs))
  omega

/-- **A slow unit from a rough family with a product bound.** -/
theorem slow_of_rough_prod (N m : ℕ) (S : Finset ℕ) (A b : ℕ → ℕ)
    (hpair : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → Nat.Coprime a c)
    (hrough : ∀ s ∈ S, ∀ p, p.Prime → p ∣ s → b s ≤ p) (hsize : q N < ∏ s ∈ S, b s)
    (hadm : ∀ s ∈ S, 0 < s ∧ 2 ^ (m + 2) * s ≤ q N ∧ A s &&& (A s >>> 1) = 0 ∧
      2 * A s ^ 2 < (2 ^ m * s) ^ 2 ∧ 16 * (2 ^ m * s) ^ 2 < 2 * (4 * A s + 3) ^ 2)
    (h16 : 16 ≤ q N) : SlowUnit (q N) (N - e N + m + 1) := by
  obtain ⟨s, hs, hco⟩ := coprime_of_rough_prod (q N) S b (q_pos N) hpair hrough hsize
  obtain ⟨h0, hz, hA, l, u⟩ := hadm s hs
  obtain ⟨ml, mh⟩ := margins_of_sq _ _ l u
  push_cast at ml mh
  exact approx_slow_gen N m s (A s) h0 hA (by exact_mod_cast ml) (by exact_mod_cast mh) hz h16 hco

/-- Five semiprime `21`-witnesses. -/
def fam21 : Finset ℕ := {1959563, 1959359, 1949681, 1715003, 1868177}

/-- `A s = ⌊2^21 s/√2⌋` on `fam21`. -/
def A21 (s : ℕ) : ℕ :=
  if s = 1959563 then 2905856352897 else if s = 1959359 then 2905553839176 else
  if s = 1949681 then 2891202232321 else if s = 1715003 then 2543195785381 else 2770339103048

/-- The least prime factor on `fam21`. -/
def b21 (s : ℕ) : ℕ :=
  if s = 1959563 then 823 else if s = 1959359 then 751 else
  if s = 1949681 then 673 else if s = 1715003 then 557 else 311

theorem rough_semiprime {u v p : ℕ} (hu : u.Prime) (hv : v.Prime) (huv : u ≤ v) (hp : p.Prime)
    (h : p ∣ u * v) : u ≤ p := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hu).1 h).symm
  · exact huv.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hp hv).1 h).symm)

theorem fam21_pair : ∀ a ∈ fam21, ∀ c ∈ fam21, a ≠ c → Nat.Coprime a c := by
  decide

theorem fam21_rough : ∀ s ∈ fam21, ∀ p, p.Prime → p ∣ s → b21 s ≤ p := by
  intro s hs p hp hd
  simp only [fam21, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact rough_semiprime (u := 823) (v := 2381) (by norm_num) (by norm_num) (by norm_num) hp
      (by norm_num at hd ⊢; exact hd)
  · exact rough_semiprime (u := 751) (v := 2609) (by norm_num) (by norm_num) (by norm_num) hp
      (by norm_num at hd ⊢; exact hd)
  · exact rough_semiprime (u := 673) (v := 2897) (by norm_num) (by norm_num) (by norm_num) hp
      (by norm_num at hd ⊢; exact hd)
  · exact rough_semiprime (u := 557) (v := 3079) (by norm_num) (by norm_num) (by norm_num) hp
      (by norm_num at hd ⊢; exact hd)
  · exact rough_semiprime (u := 311) (v := 6007) (by norm_num) (by norm_num) (by norm_num) hp
      (by norm_num at hd ⊢; exact hd)

theorem fam21_prod : ∏ s ∈ fam21, b21 s = 72056044947283 := by decide

theorem fam21_adm : ∀ s ∈ fam21, 0 < s ∧ s < 2 ^ 21 ∧ A21 s &&& (A21 s >>> 1) = 0 ∧
    2 * A21 s ^ 2 < (2 ^ 21 * s) ^ 2 ∧ 16 * (2 ^ 21 * s) ^ 2 < 2 * (4 * A21 s + 3) ^ 2 := by
  intro s hs
  simp only [fam21, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Universal hitting below `2^46`, no prime numerator.** -/
theorem hitting21 (Q : ℕ) (hQ : 0 < Q) (hQ46 : Q < 2 ^ 46) : ∃ s ∈ fam21, Nat.Coprime s Q :=
  coprime_of_rough_prod Q fam21 b21 hQ fam21_pair fam21_rough (by rw [fam21_prod]; omega)

/-- **A slow band, unconditionally.**  Every cut with `ℓ ∈ {44, 45}` has a unit avoiding `11` for
`ℓ + 21` digits, from the semiprime family `fam21`. -/
theorem slow_band (N : ℕ) (hN : 4 ≤ N) (hl : N - e N = 44 ∨ N - e N = 45) :
    SlowUnit (q N) (N - e N + 21 + 1) := by
  have hqlt := PrimeWitnessCuts.q_lt_two_pow N hN
  have hqgt := (mantissa N hN).1
  have h44 : 2 ^ 44 ≤ 2 ^ (N - e N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h46 : 2 ^ (N - e N + 1) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine slow_of_rough_prod N 21 fam21 A21 b21 fam21_pair fam21_rough
    (by rw [fam21_prod]; omega) (fun s hs => ?_) (by omega)
  obtain ⟨h0, hlt, hA, l, u⟩ := fam21_adm s hs
  refine ⟨h0, ?_, hA, l, u⟩
  have : 2 ^ (21 + 2) * s ≤ 2 ^ 44 := by
    have := Nat.mul_le_mul_left (2 ^ (21 + 2)) hlt.le
    norm_num at this ⊢; omega
  omega

/-! ## Lowering a witness's precision -/

theorem fib_shiftRight (x r : ℕ) (h : x &&& (x >>> 1) = 0) :
    (x >>> r) &&& ((x >>> r) >>> 1) = 0 := by
  rw [FibCover.fib_iff] at h ⊢
  intro i hi
  rw [Nat.testBit_shiftRight] at hi ⊢
  have := h (r + i) hi
  rwa [show r + (i + 1) = r + i + 1 by omega]

theorem fib_mod_two_pow (x r : ℕ) (h : x &&& (x >>> 1) = 0) :
    (x % 2 ^ r) &&& ((x % 2 ^ r) >>> 1) = 0 := by
  rw [FibCover.fib_iff] at h ⊢
  intro i hi
  rw [Nat.testBit_mod_two_pow] at hi ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  simp [h i hi.2]

/-- The low `r ≥ 2` bits of a fibbinary number, plus `3/4`, stay below `3/4 · 2^r`. -/
theorem low_bits_bound (x r : ℕ) (h : x &&& (x >>> 1) = 0) (hr : 2 ≤ r) :
    4 * (x % 2 ^ r) + 3 < 3 * 2 ^ r := by
  have h3 := FibCover.fib_lt r (x % 2 ^ r) (fib_mod_two_pow x r h) (Nat.mod_lt _ (by positivity))
  rw [pow_succ] at h3
  rcases (show r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with rfl | rfl | h4
  · norm_num at h3 ⊢; omega
  · norm_num at h3 ⊢; omega
  · have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h4
    omega

/-- **Precision reduction**.  A witness at precision `j` is a witness at every
precision `j - r` with `r ≥ 2`, with integer part `A >>> r`.  (`r = 1` can fail: low bit `1`
with fractional part `≥ 1/2`.) -/
theorem witness_reduce (j r s A : ℕ) (hr : 2 ≤ r) (hrj : r ≤ j) (hA : A &&& (A >>> 1) = 0)
    (hlo : (A : ℝ) * √2 < 2 ^ j * s) (hhi : (2 : ℝ) ^ j * s < (A + 3 / 4) * √2) :
    (A >>> r) &&& ((A >>> r) >>> 1) = 0 ∧ ((A >>> r : ℕ) : ℝ) * √2 < 2 ^ (j - r) * s ∧
      (2 : ℝ) ^ (j - r) * s < ((A >>> r : ℕ) + 3 / 4) * √2 := by
  refine ⟨fib_shiftRight A r hA, ?_, ?_⟩ <;>
  · have hdecomp : A = 2 ^ r * (A >>> r) + A % 2 ^ r := by
      rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_add_mod A (2 ^ r)).symm
    have hlow := low_bits_bound A r hA hr
    have hdR : (A : ℝ) = 2 ^ r * ((A >>> r : ℕ) : ℝ) + ((A % 2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hdecomp
    have hlowR : 4 * ((A % 2 ^ r : ℕ) : ℝ) + 3 < 3 * 2 ^ r := by exact_mod_cast hlow
    have hR0 : (0 : ℝ) ≤ ((A % 2 ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hpj : (2 : ℝ) ^ j = 2 ^ r * 2 ^ (j - r) := by
      rw [← pow_add, Nat.add_sub_cancel' hrj]
    have hP : (0 : ℝ) < 2 ^ r := by positivity
    have hs2 : (0 : ℝ) < √2 := by positivity
    rw [hpj] at hlo hhi
    rw [hdR] at hlo hhi
    first
    | (have : (2 : ℝ) ^ r * (((A >>> r : ℕ) : ℝ) * √2) < 2 ^ r * (2 ^ (j - r) * s) := by
         nlinarith [mul_nonneg hR0 hs2.le]
       exact lt_of_mul_lt_mul_left this hP.le)
    | (have : (2 : ℝ) ^ r * (2 ^ (j - r) * s) < 2 ^ r * ((((A >>> r : ℕ) : ℝ) + 3 / 4) * √2) := by
         nlinarith [mul_lt_mul_of_pos_right hlowR hs2]
       exact lt_of_mul_lt_mul_left this hP.le)

/-- **A long witness at a reduced delay.**  A coprime `j`-witness with `ℓ ≤ 2j` and `j + 2 ≤ ℓ`,
lowered to precision `d = ℓ - j - 2`, meets the size budget `2^(d+2) s ≤ q N` and gives a unit
avoiding `11` for `ℓ + d` digits. -/
theorem slow_of_long_witness (N j s A : ℕ) (hN : 4 ≤ N) (hW : PrimeWitnessCuts.KWitness j s A)
    (h1 : N - e N ≤ 2 * j) (h2 : j + 2 ≤ N - e N) (hcop : Nat.Coprime s (q N)) :
    SlowUnit (q N) (N - e N + (N - e N - j - 2) + 1) := by
  obtain ⟨hp, -, hslt, hA, hlo, hhi⟩ := hW
  set d := N - e N - j - 2 with hd
  obtain ⟨hA', hlo', hhi'⟩ := witness_reduce j (j - d) s A (by omega) (by omega) hA hlo hhi
  rw [show j - (j - d) = d by omega] at hlo' hhi'
  have hqgt := (mantissa N hN).1
  have hpow : 2 ^ (d + 2) * 2 ^ j = 2 ^ (N - e N) := by rw [← pow_add]; congr 1; omega
  have hsize : 2 ^ (d + 2) * s ≤ q N := by
    have := Nat.mul_le_mul_left (2 ^ (d + 2)) hslt.le
    omega
  have h16 : 16 ≤ q N := by
    have : 2 ^ 4 ≤ 2 ^ (N - e N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact approx_slow_gen N d s (A >>> (j - d)) hp.pos hA' hlo' hhi' hsize h16 hcop

/-- **Named, OPEN; implied by `PrimeWitnessCuts.PrimeWitnessRatio`.**  Every window `[L, L + L/2]`
with `L ≥ L₀` contains the bit lengths of two distinct prime witnesses. -/
def PrimeWitnessSparse (L₀ : ℕ) : Prop :=
  ∀ L, L₀ ≤ L → ∃ j₁ j₂ s₁ s₂ A₁ A₂, s₁ ≠ s₂ ∧ L ≤ j₁ ∧ j₁ ≤ L + L / 2 ∧ L ≤ j₂ ∧
    j₂ ≤ L + L / 2 ∧ PrimeWitnessCuts.KWitness j₁ s₁ A₁ ∧ PrimeWitnessCuts.KWitness j₂ s₂ A₂

theorem primeWitnessSparse_of_ratio {k₀ : ℕ} (h : PrimeWitnessCuts.PrimeWitnessRatio k₀) :
    PrimeWitnessSparse (max 16 k₀) := fun L hL => by
  have h16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hk : k₀ ≤ L := le_trans (le_max_right _ _) hL
  set k := L + L / 2 with hkdef
  obtain ⟨j₁, s₁, A₁, a₁, b₁, h₁⟩ := h k (by omega)
  obtain ⟨j₂, s₂, A₂, a₂, b₂, h₂⟩ := h (k - k / 8 - 1) (by omega)
  exact ⟨j₁, j₂, s₁, s₂, A₁, A₂, PrimeWitnessCuts.ne_of_length_ne h₁ h₂ (by omega), by omega,
    by omega, by omega, by omega, h₁, h₂⟩

/-- **Every late cut from sparse witnesses.**  Under `PrimeWitnessSparse L₀`, with
`L = ⌊ℓ/2⌋ + 2`, every late cut has a unit avoiding `11` for `ℓ + (ℓ - (L + ⌊L/2⌋) - 2)` digits,
about `1.25 ℓ`. -/
theorem slow_every_late_cut_sparse (L₀ : ℕ) (hW : PrimeWitnessSparse L₀) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N)
      (N - e N + (N - e N - ((N - e N) / 2 + 2 + ((N - e N) / 2 + 2) / 2) - 2) + 1) := by
  refine ⟨max 200 (4 * L₀), fun N hN => ?_⟩
  have h200 : 200 ≤ N := le_trans (le_max_left _ _) hN
  have hk : 4 * L₀ ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  have hqlt := PrimeWitnessCuts.q_lt_two_pow N (by omega)
  set L := (N - e N) / 2 + 2 with hLdef
  obtain ⟨j₁, j₂, s₁, s₂, A₁, A₂, hne, a₁, z₁, a₂, z₂, h₁, h₂⟩ := hW L (by omega)
  by_cases c₁ : Nat.Coprime s₁ (q N)
  · exact slowUnit_mono (slow_of_long_witness N j₁ s₁ A₁ (by omega) h₁ (by omega) (by omega) c₁)
      (by omega)
  by_cases c₂ : Nat.Coprime s₂ (q N)
  · exact slowUnit_mono (slow_of_long_witness N j₂ s₂ A₂ (by omega) h₂ (by omega) (by omega) c₂)
      (by omega)
  exfalso
  obtain ⟨p₁, l₁, -⟩ := h₁
  obtain ⟨p₂, l₂, -⟩ := h₂
  have v₁ := (Nat.Prime.dvd_iff_not_coprime p₁).2 c₁
  have v₂ := (Nat.Prime.dvd_iff_not_coprime p₂).2 c₂
  have hdvd : s₁ * s₂ ∣ q N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes p₁ p₂).2 hne) v₁ v₂
  have hle := Nat.le_of_dvd (q_pos N) hdvd
  have hlow : 2 ^ (j₁ - 1) * 2 ^ (j₂ - 1) ≤ s₁ * s₂ := Nat.mul_le_mul l₁ l₂
  rw [← pow_add] at hlow
  have : 2 ^ (N - e N + 1) ≤ 2 ^ (j₁ - 1 + (j₂ - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **The crux, conditional on Ridout and sparse witnesses** (`δ = 1/8`). -/
theorem failsLate_of_ridout_primeWitnessSparse (hR : PairWindow.RidoutDyadic) (L₀ : ℕ)
    (hW : PrimeWitnessSparse L₀) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut_sparse L₀ hW
  refine AllPhaseRidout.failsLate_of_ridout hR (1 / 8) (by norm_num)
    ⟨max N₀ 200, fun N hN => ?_⟩
  have hN200 : 200 ≤ N := le_trans (le_max_right _ _) hN
  have hl := ell_half N (by omega)
  refine slowUnit_mono (hN₀ N (le_trans (le_max_left _ _) hN)) (Nat.floor_le_of_le ?_)
  set M := N - e N + (N - e N - ((N - e N) / 2 + 2 + ((N - e N) / 2 + 2) / 2) - 2) + 1
  have h : 9 * (N - e N) ≤ 8 * M := by omega
  have h' : ((9 * (N - e N) : ℕ) : ℝ) ≤ ((8 * M : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

end NormalNumbers.SqrtTwoRoutes.RoughProduct
