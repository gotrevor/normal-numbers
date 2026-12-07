/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PrimeAvgDecay

/-!
# Rough hits clustered by their high base-4 digits

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts").  The
argument answers how to get coprimality from ROUGH (not prime) witnesses that may share large
factors: cluster them by their high base-4 digits.

* `head_coprime`: distinct numerators with pairwise differences `< W`, all odd prime factors `≥ W`,
  contain one prime to any odd `0 < Q < W^#Y`.  An odd prime `≥ W` cannot divide two of them, so
  otherwise `#Y` distinct primes `≥ W` divide `Q`.  No equidistribution modulo any prime.
* The family `fam L`: base-4 0/1 digits on `[0, L)` with the top digit `L - 1` set; `head t L S` =
  the digits in `[t, L - 1)`, so there are `2^(L - 1 - t)` heads.  Within a head `F` varies by less
  than `4^t/3` (`Fv_low_lt`, `Fv_split`, `high_eq`), so Good numerators vary by less than `4^t`
  (`y_close`), and distinct Good hits have distinct numerators (`F_unique`, `Fv_injective`).
* `RoughCount R` (named, OPEN): for all large `m`, with `t = 2m`, `L = 2Rm + 2`, more than
  `(R + 1) · 2^(L - 1 - t)` members of `fam L` are Good at `m` with every odd prime factor of the
  numerator at least `4^t`.  By pigeonhole `R + 2` of them share a head.
* `slow_every_late_cut_rough` (`R ≥ 1`): with `m = ⌊ℓ/(4R+2)⌋` every candidate meets
  `2^(m+2) y ≤ q N` (`y < 4^L`), and `q N < 2^(ℓ+1) ≤ 4^(t(R+2))`, so `head_coprime` gives a unit and
  `approx_slow` a unit avoiding `11` for `ℓ + ⌊ℓ/(4R+2)⌋` digits at EVERY late cut.
  `failsLate_of_ridout_rough`: with `PairWindow.RidoutDyadic`, `AllPhaseFailsLate` at
  `δ = 1/(4R+2)`.

**CONDITIONAL (kernel); scope.**  Two named dependencies: the literature `RidoutDyadic` and the OPEN
`RoughCount R`, a single global lower count on one constrained set, with no primality and no
Fourier uniformity.  It concerns the denominator-only method, not recurrence.  Heuristically the
count is about `2^(L - 1 - m)/poly(m)` against the required `O_R(2^(L - 1 - 2m))`, an exponential
slack; that is a heuristic, not a theorem.
-/

namespace NormalNumbers.SqrtTwoRoutes.RoughHeads

open Finset
open NormalNumbers.SqrtTwoRoutes.Newton NormalNumbers.SqrtTwoRoutes.AllPhase
  NormalNumbers.SqrtTwoRoutes.AllPhasePell NormalNumbers.SqrtTwoRoutes.PrimeAvgDecay

/-- **Head lemma**.  Distinct numerators whose pairwise differences are below `W`,
all of whose odd prime factors are at least `W`, contain one prime to any odd `0 < Q < W^#Y`: no
odd prime `≥ W` divides two of them, so otherwise `#Y` distinct primes `≥ W` divide `Q`. -/
theorem head_coprime (Y : Finset ℕ) (W Q : ℕ) (hQ : 0 < Q) (hodd : Odd Q)
    (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, a < b → b - a < W)
    (hrough : ∀ y ∈ Y, ∀ p, p.Prime → p ∣ y → p ≠ 2 → W ≤ p) (hsize : Q < W ^ Y.card) :
    ∃ y ∈ Y, Nat.Coprime y Q := by
  by_contra hcon
  push Not at hcon
  set f : ℕ → ℕ := fun y => (Nat.gcd y Q).minFac
  have hg : ∀ y ∈ Y, Nat.gcd y Q ≠ 1 := fun y hy => hcon y hy
  have hfp : ∀ y ∈ Y, (f y).Prime := fun y hy => Nat.minFac_prime (hg y hy)
  have hfy : ∀ y ∈ Y, f y ∣ y := fun y hy => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
  have hfQ : ∀ y ∈ Y, f y ∣ Q := fun y hy => (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
  have hf2 : ∀ y ∈ Y, f y ≠ 2 := fun y hy h => by
    have := hfQ y hy; rw [h] at this
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 this)
  have hfW : ∀ y ∈ Y, W ≤ f y := fun y hy => hrough y hy _ (hfp y hy) (hfy y hy) (hf2 y hy)
  have hinj : Set.InjOn f Y := by
    intro a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hd : f a ∣ b - a := Nat.dvd_sub (hab ▸ hfy b hb) (hfy a ha)
      have hpos : 0 < b - a := by omega
      have := Nat.le_of_dvd hpos hd
      have := hdiam a ha b hb h
      have := hfW a ha
      omega
    · have hd : f b ∣ a - b := Nat.dvd_sub (hab ▸ hfy a ha) (hfy b hb)
      have hpos : 0 < a - b := by omega
      have := Nat.le_of_dvd hpos hd
      have := hdiam b hb a ha h
      have := hfW b hb
      omega
  have hdvd : ∏ x ∈ Y.image f, x ∣ Q :=
    Finset.prod_primes_dvd Q (fun a ha => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact (hfp s hs).prime)
      (fun a ha => by obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha; exact hfQ s hs)
  rw [Finset.prod_image hinj] at hdvd
  have hle := Nat.le_of_dvd hQ hdvd
  have hlow : W ^ Y.card ≤ ∏ y ∈ Y, f y := Finset.pow_card_le_prod Y f W hfW
  omega

/-- Base-4 0/1 sums are injective. -/
theorem Fv_injective : Function.Injective Fv :=
  Finset.geomSum_injective (by norm_num : 2 ≤ 4)

/-- The low digits contribute at most `(4^t - 1)/3`. -/
theorem Fv_low_lt (S : Finset ℕ) (t : ℕ) (hS : ∀ j ∈ S, j < t) : 3 * Fv S < 4 ^ t := by
  have hsub : S ⊆ range t := fun j hj => mem_range.2 (hS j hj)
  have h1 : Fv S ≤ ∑ j ∈ range t, 4 ^ j :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have h2 : 3 * ∑ j ∈ range t, 4 ^ j + 1 = 4 ^ t := FibCover.geom_four t
  omega

/-- **Diameter in a head.**  Two Good numerators whose `F` differ by less than `4^t/3` differ by
less than `4^t`. -/
theorem y_close (m t : ℕ) (ht : 1 ≤ t) (S S' : Finset ℕ)
    (g1 : (Fv S : ℝ) < yOf S * √2) (g2 : (2 : ℝ) ^ m * (yOf S * √2 - Fv S) < 1 / 4)
    (g1' : (Fv S' : ℝ) < yOf S' * √2) (g2' : (2 : ℝ) ^ m * (yOf S' * √2 - Fv S') < 1 / 4)
    (hF : 3 * ((Fv S' : ℤ) - Fv S) < 4 ^ t) (hlt : yOf S < yOf S') : yOf S' - yOf S < 4 ^ t := by
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have a : (yOf S : ℝ) * √2 - Fv S < 1 / 4 := by nlinarith
  have hs := sqrt_two_gt
  have hFR : 3 * ((Fv S' : ℝ) - Fv S) < 4 ^ t := by exact_mod_cast hF
  have h4 : (4 : ℝ) ≤ 4 ^ t := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ t := pow_le_pow_right₀ (by norm_num) ht
  have hd : ((yOf S' : ℝ) - yOf S) * √2 < 4 ^ t / 3 + 1 / 4 := by nlinarith
  have hR : ((yOf S' : ℝ) - yOf S) < 4 ^ t := by
    have : ((yOf S' : ℝ) - yOf S) * 1.414 < ((yOf S' : ℝ) - yOf S) * √2 := by
      have : (0 : ℝ) < (yOf S' : ℝ) - yOf S := by
        have : (yOf S : ℝ) < yOf S' := by exact_mod_cast hlt
        linarith
      nlinarith
    nlinarith
  have : ((yOf S' - yOf S : ℕ) : ℝ) < 4 ^ t := by
    rw [Nat.cast_sub hlt.le]; exact hR
  exact_mod_cast this

open scoped Classical in
/-- The family: base-4 0/1 digits on `[0, L)` with top digit `L - 1` set. -/
noncomputable def fam (L : ℕ) : Finset (Finset ℕ) := (range L).powerset.filter fun S => L - 1 ∈ S

/-- The head: digits in `[t, L - 1)`. -/
def head (t L : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter fun j => t ≤ j ∧ j < L - 1

/-- Good at `m`, with every odd prime factor of the numerator at least `4^t`. -/
def RGood (m t : ℕ) (S : Finset ℕ) : Prop :=
  (Fv S : ℝ) < yOf S * √2 ∧ (2 : ℝ) ^ m * (yOf S * √2 - Fv S) < 1 / 4 ∧
    ∀ p, p.Prime → p ∣ yOf S → p ≠ 2 → 4 ^ t ≤ p

open scoped Classical in
/-- The rough Good hits at accuracy `m`, roughness `4^(2m)`, length `L = 2Rm + 2`. -/
noncomputable def hits (R m : ℕ) : Finset (Finset ℕ) :=
  (fam (2 * R * m + 2)).filter (RGood m (2 * m))

/-- **Global rough count (named, OPEN).**  For all large `m`, more than
`(R + 1) · 2^(L - 1 - t)` members of the top-bit family (`t = 2m`, `L = 2Rm + 2`) are Good at `m`
with numerator `4^t`-rough.  No primality, no Fourier uniformity. -/
def RoughCount (R : ℕ) : Prop :=
  ∃ m₀, ∀ m, m₀ ≤ m → (R + 1) * 2 ^ (2 * R * m + 1 - 2 * m) < (hits R m).card

theorem high_eq {t L : ℕ} {S S' : Finset ℕ} (hS : S ∈ fam L) (hS' : S' ∈ fam L)
    (hh : head t L S = head t L S') : S.filter (t ≤ ·) = S'.filter (t ≤ ·) := by
  classical
  simp only [fam, mem_filter, mem_powerset] at hS hS'
  ext j
  simp only [mem_filter]
  have hj := congrArg (j ∈ ·) hh
  simp only [head, mem_filter, eq_iff_iff] at hj
  constructor
  · rintro ⟨hjS, htj⟩
    have hjL : j < L := mem_range.1 (hS.1 hjS)
    rcases (show j < L - 1 ∨ j = L - 1 by omega) with h | h
    · exact ⟨(hj.1 ⟨hjS, htj, h⟩).1, htj⟩
    · exact ⟨h ▸ hS'.2, htj⟩
  · rintro ⟨hjS, htj⟩
    have hjL : j < L := mem_range.1 (hS'.1 hjS)
    rcases (show j < L - 1 ∨ j = L - 1 by omega) with h | h
    · exact ⟨(hj.2 ⟨hjS, htj, h⟩).1, htj⟩
    · exact ⟨h ▸ hS.2, htj⟩

theorem Fv_split (S : Finset ℕ) (t : ℕ) :
    Fv S = Fv (S.filter (· < t)) + Fv (S.filter (t ≤ ·)) := by
  unfold Fv
  rw [← sum_filter_add_sum_filter_not S (· < t)]
  congr 1
  exact sum_congr (by ext j; simp) fun _ _ => rfl

/-- **A fractional delay at every late cut from the rough count**.  Under
`RoughCount R`, every late cut has a unit avoiding `11` for `ℓ + ⌊ℓ/(4R+2)⌋` digits. -/
theorem slow_every_late_cut_rough {R : ℕ} (hR1 : 1 ≤ R) (hW : RoughCount R) :
    ∃ N₀, ∀ N, N₀ ≤ N → SlowUnit (q N) (N - e N + (N - e N) / (4 * R + 2) + 1) := by
  classical
  obtain ⟨m₀, hm₀⟩ := hW
  refine ⟨2 * ((4 * R + 2) * (m₀ + R + 8)) + 8, fun N hN => ?_⟩
  have hl := ell_half N (by omega)
  obtain ⟨m, hm⟩ : ∃ m, m = (N - e N) / (4 * R + 2) := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m * (4 * R + 2) ≤ N - e N := hm ▸ Nat.div_mul_le_self _ _
  have hm2 : N - e N < m * (4 * R + 2) + (4 * R + 2) := hm ▸ Nat.lt_div_mul_add (by positivity)
  have hmbig : m₀ + R + 8 ≤ m := by
    have h1 : (4 * R + 2) * (m₀ + R + 8) ≤ N - e N := by omega
    have h2 : (4 * R + 2) * (m₀ + R + 8) < (4 * R + 2) * (m + 1) := by nlinarith
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hqlt := PrimeWitnessCuts.q_lt_two_pow N (by omega)
  have hqgt := (mantissa N (by omega)).1
  -- pigeonhole over heads
  have hc := hm₀ m (by omega)
  set t := 2 * m with ht
  set L := 2 * R * m + 2 with hL
  have hmaps : ∀ S ∈ hits R m, head t L S ∈ (Ico t (L - 1)).powerset := fun S _ => by
    rw [mem_powerset]; intro j hj
    simp only [head, mem_filter] at hj
    exact mem_Ico.2 hj.2
  have hcard : (Ico t (L - 1)).powerset.card * (R + 1) < (hits R m).card := by
    rw [card_powerset, Nat.card_Ico, mul_comm]
    have : L - 1 - t = 2 * R * m + 1 - 2 * m := by omega
    rw [this]; exact hc
  obtain ⟨h, -, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  set Fib := (hits R m).filter fun S => head t L S = h with hFib
  have hmem : ∀ S ∈ Fib, S ∈ fam L ∧ RGood m t S ∧ head t L S = h := fun S hS => by
    rw [hFib, mem_filter, hits, mem_filter] at hS
    exact ⟨hS.1.1, hS.1.2, hS.2⟩
  have hinj : Set.InjOn yOf Fib := fun S hS S' hS' hy => by
    obtain ⟨-, ⟨a1, a2, -⟩, -⟩ := hmem S hS
    obtain ⟨-, ⟨b1, b2, -⟩, -⟩ := hmem S' hS'
    rw [hy] at a1 a2
    exact Fv_injective (F_unique m _ _ _ a1 a2 b1 b2)
  set Y := Fib.image yOf with hY
  have hYcard : R + 2 ≤ Y.card := by rw [hY, card_image_of_injOn hinj]; omega
  -- every hit lies below `4^L`
  have hlow : ∀ S ∈ Fib, 3 * Fv (S.filter (· < t)) < 4 ^ t := fun S _ =>
    Fv_low_lt _ t fun j hj => (mem_filter.1 hj).2
  have hdiam : ∀ a ∈ Y, ∀ b ∈ Y, a < b → b - a < 4 ^ t := by
    intro a ha b hb hab
    obtain ⟨S, hS, rfl⟩ := mem_image.1 ha
    obtain ⟨S', hS', rfl⟩ := mem_image.1 hb
    obtain ⟨f1, ⟨a1, a2, -⟩, e1⟩ := hmem S hS
    obtain ⟨f2, ⟨b1, b2, -⟩, e2⟩ := hmem S' hS'
    have hhigh := high_eq f1 f2 (e1.trans e2.symm)
    have s1 := Fv_split S t
    have s2 := Fv_split S' t
    rw [hhigh] at s1
    have l2 := hlow S' hS'
    refine y_close m t (by omega) S S' a1 a2 b1 b2 ?_ hab
    have : (Fv S' : ℤ) - Fv S = Fv (S'.filter (· < t)) - Fv (S.filter (· < t)) := by
      rw [s1, s2]; push_cast; ring
    rw [this]
    have : (3 * Fv (S'.filter (· < t)) : ℤ) < 4 ^ t := by exact_mod_cast l2
    have : (0 : ℤ) ≤ Fv (S.filter (· < t)) := Nat.cast_nonneg _
    linarith
  have hrough : ∀ y ∈ Y, ∀ p, p.Prime → p ∣ y → p ≠ 2 → 4 ^ t ≤ p := by
    intro y hy
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hy
    exact (hmem S hS).2.1.2.2
  have hsize : q N < (4 ^ t) ^ Y.card := by
    have e4 : (4 ^ t) ^ (R + 2) = 2 ^ (4 * m * (R + 2)) := by
      rw [ht, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
    have hexp : N - e N + 1 ≤ 4 * m * (R + 2) := by nlinarith
    have h1 : 2 ^ (N - e N + 1) ≤ 2 ^ (4 * m * (R + 2)) := Nat.pow_le_pow_right (by norm_num) hexp
    have h2 : (4 ^ t) ^ (R + 2) ≤ (4 ^ t) ^ Y.card :=
      Nat.pow_le_pow_right (by positivity) hYcard
    omega
  obtain ⟨y, hyY, hcop⟩ := head_coprime Y (4 ^ t) (q N) (q_pos N) (q_odd N) hdiam hrough hsize
  obtain ⟨S, hS, rfl⟩ := mem_image.1 hyY
  obtain ⟨hfam, ⟨g1, g2, -⟩, -⟩ := hmem S hS
  have hsub : S ⊆ range L := by
    rw [fam, mem_filter, mem_powerset] at hfam; exact hfam.1
  have hFL : Fv S < 4 ^ L := Nat.geomSum_lt (by norm_num) fun j hj => mem_range.1 (hsub hj)
  have hyL : yOf S ≤ 2 ^ (2 * L) := by
    have := yOf_le S
    have : 4 ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
    omega
  have hbud : 2 ^ (m + 2) * yOf S ≤ q N := by
    have hexp : m + 2 + 2 * L ≤ N - e N := by rw [hL]; nlinarith
    have : 2 ^ (m + 2) * 2 ^ (2 * L) ≤ 2 ^ (N - e N) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp
    have := Nat.mul_le_mul_left (2 ^ (m + 2)) hyL
    omega
  have h2 : Nat.Coprime 2 (q N) := (Nat.coprime_two_left).2 (q_odd N)
  exact approx_slow N m (Fv S) (yOf S) (by unfold yOf; omega) g1 g2 (fib_Fv S) hbud
    (Nat.Coprime.mul_left h2 hcop)

/-- **The crux, conditional on Ridout and the rough count** (`δ = 1/(4R+2)`).  Two hypotheses:
the literature `PairWindow.RidoutDyadic` and the OPEN `RoughCount R`. -/
theorem failsLate_of_ridout_rough (hR : PairWindow.RidoutDyadic) {R : ℕ} (hR1 : 1 ≤ R)
    (hW : RoughCount R) : AllPhaseFailsLate := by
  obtain ⟨N₀, hN₀⟩ := slow_every_late_cut_rough hR1 hW
  refine AllPhaseRidout.failsLate_of_ridout hR (1 / (4 * R + 2)) (by positivity)
    ⟨N₀, fun N hN => ?_⟩
  refine slowUnit_mono (hN₀ N hN) (Nat.floor_le_of_le ?_)
  obtain ⟨m, hm⟩ : ∃ m, m = (N - e N) / (4 * R + 2) := ⟨_, rfl⟩
  rw [← hm]
  have hm2 : N - e N < m * (4 * R + 2) + (4 * R + 2) := hm ▸ Nat.lt_div_mul_add (by positivity)
  have h2R : ((N - e N : ℕ) : ℝ) < m * (4 * R + 2) + (4 * R + 2) := by exact_mod_cast hm2
  have hK : (0 : ℝ) < 4 * R + 2 := by positivity
  push_cast
  rw [add_mul, one_mul]
  have : 1 / (4 * (R : ℝ) + 2) * ((N - e N : ℕ) : ℝ) ≤ m + 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hK]
    nlinarith
  linarith

end NormalNumbers.SqrtTwoRoutes.RoughHeads
