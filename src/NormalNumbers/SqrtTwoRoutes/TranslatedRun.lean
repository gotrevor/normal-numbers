/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.InvWords
import NormalNumbers.SqrtTwoRoutes.RatAffine

/-!
# A single run in a rational translate buys a whole finite dictionary

`translated_run_window`: if `x - 3^(-a)` has a run of `2 · 3^a` zeros starting at digit `n`, then
every binary word `w` with `3 · 2^(|w|+1) < 3^(a-1)` occurs in `x` at some `n + v` with
`v < 2 · 3^(a-1)`, one doubling period of `1 / 3^a`.  It uses the kernel-proved
`InvWords.words_in_period`.

Conversely a disjunctive `x` has such runs in every translate (rational affine invariance), so an
existential supply of these runs, over unbounded `a`, is equivalent to `x` being disjunctive.

Stated 2026-11-28.
-/

namespace NormalNumbers.SqrtTwoRoutes.TranslatedRun

open NormalNumbers

/-- Appending a zero digit doubles the big-endian value. -/
theorem blockNatVal_append_zero (w : List ℕ) :
    blockNatVal 2 (w ++ [0]) = 2 * blockNatVal 2 w := by
  simp only [blockNatVal, List.foldl_append, List.foldl_cons, List.foldl_nil, add_zero]
  ring

/-- A run of zeros has value zero. -/
theorem blockNatVal_replicate_zero (k : ℕ) : blockNatVal 2 (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, blockNatVal_cons, ih]; simp

/-- `2^n mod 3^a` is prime to `3`. -/
theorem pow_mod_coprime (a n : ℕ) (ha : 1 ≤ a) : Nat.Coprime (2 ^ n % 3 ^ a) 3 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h3
  have h3q : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have h2 : 3 ∣ 2 ^ n := by
    rw [← Nat.div_add_mod (2 ^ n) (3 ^ a)]
    exact dvd_add (dvd_mul_of_dvd_left h3q _) h3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
  omega

/-- **Translated-run window.** -/
theorem translated_run_window (x : ℝ) (a n : ℕ) (ha : 1 ≤ a)
    (hz : OccursAt 2 (x - 1 / (3 : ℝ) ^ a) (List.replicate (2 * 3 ^ a) 0) n)
    (w : List ℕ) (hw : ∀ b ∈ w, b < 2) (hsize : 3 * 2 ^ (w.length + 1) < 3 ^ (a - 1)) :
    ∃ v < 2 * 3 ^ (a - 1), OccursAt 2 x w (n + v) := by
  set G : ℕ := 3 ^ (a - 1) with hGdef
  have hqG : 3 ^ a = 3 * G := by rw [hGdef, ← pow_succ', Nat.sub_add_cancel ha]
  set L := w.length with hLdef
  set s := 2 ^ n % 3 ^ a with hsdef
  set N := 2 ^ n / 3 ^ a with hNdef
  have hs3 : Nat.Coprime s 3 := pow_mod_coprime a n ha
  -- the extended word `w ++ [0]`
  have hw0 : ∀ d ∈ w ++ [0], d < 2 := by
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact hw d h
    · simp at h; omega
  have hlen0 : (w ++ [0]).length = L + 1 := by simp [hLdef]
  obtain ⟨v, hv, hocc⟩ := InvWords.words_in_period a s ha hs3 (w ++ [0]) hw0
    (by rw [hlen0]; exact hsize)
  refine ⟨v, hv, ?_⟩
  -- the cylinder of `w ++ [0]` for the rational point
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ hw0, hlen0, blockNatVal_append_zero] at hocc
  set B := blockNatVal 2 w with hBdef
  have hB : B + 1 ≤ 2 ^ L := blockNatVal_lt 2 w hw
  -- the run in the translate
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ (fun d hd => by
    rw [List.eq_of_mem_replicate hd]; norm_num), blockNatVal_replicate_zero,
    List.length_replicate] at hz
  rw [occursAt_iff_orbit_mem 2 le_rfl _ _ hw]
  unfold orbit at hz hocc ⊢
  simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div, zero_add] at hz hocc ⊢
  set f := Int.fract ((s : ℝ) / 3 ^ a * 2 ^ v) with hfdef
  set δ := Int.fract ((x - 1 / 3 ^ a) * 2 ^ n) with hδdef
  obtain ⟨hδ0, hδ1⟩ := hz
  obtain ⟨hf0, hf1⟩ := hocc
  push_cast at hf0 hf1
  -- size bookkeeping: `v + L + 1 ≤ 2 · 3^a`
  have hL1 : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
  have hnat : v + (L + 1) ≤ 2 * 3 ^ a := by omega
  obtain ⟨r, hr⟩ : ∃ r, 2 * 3 ^ a = v + (L + 1) + r :=
    ⟨_, (Nat.add_sub_cancel' hnat).symm⟩
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have hpert : (2 : ℝ) ^ v * δ < 1 / 2 ^ (L + 1) := by
    have hpow : (2 : ℝ) ^ (2 * 3 ^ a) = 2 ^ v * 2 ^ (L + 1) * 2 ^ r := by
      rw [hr, pow_add, pow_add]
    rw [hpow] at hδ1
    have h1r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    have hv0 : (0 : ℝ) < 2 ^ v := by positivity
    calc (2 : ℝ) ^ v * δ < 2 ^ v * (1 / (2 ^ v * 2 ^ (L + 1) * 2 ^ r)) :=
          mul_lt_mul_of_pos_left hδ1 hv0
      _ = 1 / 2 ^ (L + 1) / 2 ^ r := by field_simp
      _ ≤ 1 / 2 ^ (L + 1) := div_le_self (by positivity) h1r
  have hB1 : ((B : ℝ) + 1) ≤ 2 ^ L := by exact_mod_cast hB
  have hsplit : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  rw [hsplit] at hf0 hf1 hpert
  -- the orbit point of `x` is `f + 2^v δ`
  have hkey : Int.fract (x * 2 ^ (n + v)) = f + 2 ^ v * δ := by
    rw [Int.fract_eq_iff]
    refine ⟨by positivity, ?_, ?_⟩
    · have : (B + 1 : ℝ) / 2 ^ L ≤ 1 := by rw [div_le_one h2L]; exact hB1
      have : f + 2 ^ v * δ < (B + 1) / 2 ^ L := by
        have e : ((B : ℝ) + 1) / 2 ^ L = (2 * B + 1) / (2 * 2 ^ L) + 1 / (2 * 2 ^ L) := by
          field_simp; ring
        rw [e]; linarith
      linarith
    · refine ⟨2 ^ v * (⌊(x - 1 / 3 ^ a) * 2 ^ n⌋ + N) + ⌊(s : ℝ) / 3 ^ a * 2 ^ v⌋,
        ?_⟩
      have hpowR : (2 : ℝ) ^ n = 3 ^ a * N + s := by
        have := Nat.div_add_mod (2 ^ n) (3 ^ a)
        rw [← hNdef, ← hsdef] at this
        exact_mod_cast this.symm
      rw [hfdef, hδdef, Int.fract, Int.fract]
      generalize ⌊(x - 1 / 3 ^ a) * 2 ^ n⌋ = F1
      generalize ⌊(s : ℝ) / 3 ^ a * 2 ^ v⌋ = F2
      rw [pow_add, hpowR]
      push_cast
      field_simp
      ring
  rw [hkey]
  constructor
  · have : (B : ℝ) / 2 ^ L = 2 * B / (2 * 2 ^ L) := by field_simp
    rw [this]; nlinarith [hδ0, pow_pos (two_pos : (0 : ℝ) < 2) v]
  · have e : ((B : ℝ) + 1) / 2 ^ L = (2 * B + 1) / (2 * 2 ^ L) + 1 / (2 * 2 ^ L) := by
      field_simp; ring
    rw [e]; linarith

end NormalNumbers.SqrtTwoRoutes.TranslatedRun
