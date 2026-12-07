/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixShellSieve

/-!
# The sharp shortest prefix at precision six, all odd primes up to `2^24`

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`HasWitness L`: some `S ⊆ range L` gives a `Good 6` pair `(F_S, y)` with `y` free of every odd prime
`≤ 2^24`.  `exact_length`: this holds **iff** `L ≥ 14`.
* `witness`: `S = {5, 6, 9, 13}`, `F = 67376128`, `y = 47642117` (prime, `> 2^24`); monotone in `L`
  by inclusion (existence over arbitrary prefix subsets, not a top-bit or count statement).
* Converse: for `L ≤ 13`, `F ≤ 22369621` forces `y < 2^24`, so a rough `y` is a power of `2`, and
  none of the `24` powers puts `y √2` within `1/256` above an integer (`small_powers`, kernel).

**POSITIVE (kernel), unconditional, one precision.**  Compare
`SixShellSieve.rough_good_six_explicit` (the shell-sieve mechanism, threshold about
`4.3·10^13`): the true threshold is `14`.
-/

namespace NormalNumbers.SqrtTwoRoutes.ShortRoughSix
open Finset Real

/-- Some prefix subset of `range L` gives a `Good 6` pair with `y` free of odd primes `≤ 2^24`. -/
def HasWitness (L : ℕ) : Prop :=
  ∃ S ∈ (range L).powerset,
    AllPhasePell.Good 6 (PrimeAvgDecay.Fv S, CantorTent.yOf (PrimeAvgDecay.Fv S)) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2^24 → ¬p ∣ CantorTent.yOf (PrimeAvgDecay.Fv S)

private theorem root_bounds :
    1414213562373095/10^15 < √(2:ℝ) ∧ √(2:ℝ) < 1414213562373096/10^15 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).2; norm_num
  · apply (Real.sqrt_lt' (by norm_num)).2; norm_num

/-- **Witness** at every `L ≥ 14`: `S = {5, 6, 9, 13}`, `y = 47642117` prime. -/
theorem witness {L : ℕ} (hL : 14 ≤ L) : HasWitness L := by
  let S : Finset ℕ := {5,6,9,13}
  have hf : PrimeAvgDecay.Fv S = 67376128 := by decide +kernel
  have hy : CantorTent.yOf 67376128 = 47642117 := by
    have hd : 0 < √(2:ℝ) := by positivity
    have hfl : ⌊(67376128:ℝ)/√2⌋₊ = 47642116 := by
      apply Nat.floor_eq_iff (by positivity) |>.2
      constructor
      · rw [le_div_iff₀ hd]; push_cast; linarith [root_bounds.2]
      · rw [div_lt_iff₀ hd]; push_cast; linarith [root_bounds.1]
    simp [CantorTent.yOf, hfl]
  refine ⟨S, mem_powerset.mpr ?_, ?_⟩
  · intro i hi
    simp [S] at hi
    rw [mem_range]; omega
  rw [hf,hy]
  constructor
  · refine ⟨by decide,by decide,?_,?_⟩ <;> push_cast <;> norm_num <;>
      linarith [root_bounds.1,root_bounds.2]
  · have hprime : Nat.Prime 47642117 := by norm_num
    intro p hp _ hb hdiv
    have := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdiv
    omega

private theorem power_two (y : ℕ) (hy : 0 < y)
    (h : ∀ p : ℕ, p.Prime → p ∣ y → p = 2) : ∃ e : ℕ, y = 2^e := by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    by_cases h1 : y = 1
    · exact ⟨0, by omega⟩
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain rfl := h p hp hd
    obtain ⟨k,hk⟩ := hd
    obtain ⟨e,he⟩ := ih k (by omega) (by omega) (fun q hq hqd =>
      h q hq (dvd_trans hqd (by rw [hk]; exact dvd_mul_left _ _)))
    exact ⟨e+1, by rw [hk,he,pow_succ]; omega⟩

private def trunc (e : ℕ) : ℕ := 1414213562373095 * 2^e / 10^15

private theorem small_powers : ∀ e : Fin 24,
    (256 * trunc e + 1)*10^15 ≤ 256 * 2^e.val * 1414213562373095 ∧
    2^e.val * 1414213562373096 < (trunc e + 1)*10^15 := by decide +kernel

private theorem no_small_power {e F : ℕ} (he : e < 24) :
    ¬ AllPhasePell.Good 6 (F, 2^e) := by
  rintro ⟨_,_,hlo,hhi⟩
  obtain ⟨a,b⟩ := small_powers ⟨e,he⟩
  have aa : (256*(trunc e:ℝ)+1)*10^15 ≤ 256*(2:ℝ)^e*1414213562373095 := by exact_mod_cast a
  have bb : (2:ℝ)^e*1414213562373096 < ((trunc e:ℝ)+1)*10^15 := by exact_mod_cast b
  have lb := mul_le_mul_of_nonneg_left root_bounds.1.le (show (0:ℝ) ≤ 2^e by positivity)
  have ub := mul_le_mul_of_nonneg_left root_bounds.2.le (show (0:ℝ) ≤ 2^e by positivity)
  change (F:ℝ) < ((2^e:ℕ):ℝ)*√2 at hlo
  change (2:ℝ)^6 * (((2^e:ℕ):ℝ)*√2-F) < 1/4 at hhi
  push_cast at hlo hhi
  have upper : (F:ℝ) < trunc e+1 := by linarith
  have hF : F < trunc e+1 := by exact_mod_cast upper
  have lower : (F:ℝ) ≤ trunc e := by exact_mod_cast (show F ≤ trunc e by omega)
  linarith

/-- The exact shortest prefix for the all-odd-primes cutoff at precision six. -/
theorem exact_length (L : ℕ) : HasWitness L ↔ 14 ≤ L := by
  refine ⟨?_,witness⟩
  rintro ⟨S,hS,hgood,hrough⟩
  by_contra! hL
  have hsub : S ⊆ range 13 := (mem_powerset.mp hS).trans (range_mono (by omega))
  have hsize : PrimeAvgDecay.Fv S ≤ 22369621 := by
    calc PrimeAvgDecay.Fv S ≤ ∑ i ∈ range 13, (4:ℕ)^i :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
         _ = _ := by decide
  let y := CantorTent.yOf (PrimeAvgDecay.Fv S)
  have hy : 0 < y := hgood.1
  have hg := hgood.2.2.2
  change (2:ℝ)^6 * ((y:ℝ)*√2 - PrimeAvgDecay.Fv S) < 1/4 at hg
  have hsmall : y < 2^24 := by
    have hh : (PrimeAvgDecay.Fv S : ℝ) ≤ 22369621 := by exact_mod_cast hsize
    have lb := mul_le_mul_of_nonneg_left root_bounds.1.le (show (0:ℝ) ≤ y by positivity)
    have : (y:ℝ) < 2^24 := by linarith
    exact_mod_cast this
  obtain ⟨e,he⟩ := power_two y hy (fun p hp hd => by
    by_contra h
    exact hrough p hp h (le_trans (Nat.le_of_dvd hy hd) hsmall.le) hd)
  have he24 : e < 24 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (he ▸ hsmall)
  exact no_small_power he24 (he ▸ (show AllPhasePell.Good 6 (PrimeAvgDecay.Fv S,y) from hgood))

end NormalNumbers.SqrtTwoRoutes.ShortRoughSix
