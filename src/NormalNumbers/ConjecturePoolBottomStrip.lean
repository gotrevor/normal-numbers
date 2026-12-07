/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.VandeheyKorobovCompletion
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# The bottom strip of the ternary triangle of the powers of two (strips.md, Theorem A)

`docs/conjecture-pool/strips.md` Part A proves, in prose, that the `r`-words read just below a
low column `j` of the ternary expansions of `2^n` are equidistributed along every interval of
exponents, with error `≈ 3^(j/2)`.  This file is the Lean form.

* `four_pow_three_pow_eq`: lifting the exponent, `4^(3^k) = 1 + 3^(k+1) u` with `3 ∤ u`.
* `orderOf_two_zmod_three_pow`: `2` has order `2·3^k` modulo `3^(k+1)` (it is a primitive root).
* `sum_period_ePhase_eq_zero`: a full period of `e(a 2^n / 3^(k+2))`, `3 ∤ a`, sums to `0`
  (the period splits into three blocks that differ by a nontrivial cube root of unity).
* `norm_sum_Icc_ePhase_le`: every incomplete sum is at most `3^((k+2)/2) (1 + log 3^(k+2))`
  (full periods vanish; the remainder is the repaired Vandehey–Korobov bound
  `VandeheyKorobov.norm_power_sum_Icc_le_sqrt_mul_log`).
* **`card_word_sub_le` (Theorem A)**: for `r < j`, `w < 3^r` and every interval
  `I` of `T` exponents `≥ 1`, the number of `n ∈ I` whose ternary digits of `2^n` at positions
  `j-1, …, j-r` spell `w` differs from `T / 3^r` by at most `√(3^j) (1 + j log 3)²`.

The bound improves strips.md A3 slightly (`√(3^j)` for `3^⌈j/2⌉`).  It is unconditional and
holds for every unit twist `c·2^n` as well, so (strips.md E1) it carries no `c = 1`-specific
information: it is the lane's one proved equidistribution statement, valid for columns
`j ≤ (2 - ε) log₃ N`.
-/

open scoped BigOperators
open Finset
open NormalNumbers.G4
open Erdos438.Fourier

namespace NormalNumbers.ConjecturePoolDigits.BottomStrip

/-! ## Lifting the exponent and the order of `2` modulo `3^(k+1)` -/

/-- **Lifting the exponent.**  `4^(3^k) = 1 + 3^(k+1) u` with `3 ∤ u`. -/
theorem four_pow_three_pow_eq (k : ℕ) : ∃ u : ℕ, 4^(3^k) = 1 + 3^(k+1) * u ∧ ¬ 3 ∣ u := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hv : padicValNat 3 (4^(3^k) - 1^(3^k)) = padicValNat 3 (4 - 1) + padicValNat 3 (3^k) :=
    padicValNat.pow_sub_pow (x := 4) (y := 1) (p := 3) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by positivity)
  rw [one_pow] at hv
  have h3 : padicValNat 3 (4 - 1) = 1 := by norm_num
  have hk : padicValNat 3 (3^k) = k := padicValNat.prime_pow k
  have h1 : 1 < 4^(3^k) := Nat.one_lt_pow (by positivity) (by norm_num)
  have hne : 4^(3^k) - 1 ≠ 0 := by omega
  have hdvd : 3^(k+1) ∣ 4^(3^k) - 1 := (padicValNat_dvd_iff_le hne).2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, by omega, ?_⟩
  rintro ⟨w, rfl⟩
  have h2 : 3^(k+2) ∣ 4^(3^k) - 1 := ⟨w, by rw [hu]; ring⟩
  have := (padicValNat_dvd_iff_le hne).1 h2
  omega

/-- If `2^m ≡ 1 (mod 3^(k+1))` then `2·3^k ∣ m`. -/
theorem dvd_of_two_pow_modEq_one {k m : ℕ} (h : 2^m ≡ 1 [MOD 3^(k+1)]) : 2 * 3^k ∣ m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : 2^m ≡ 1 [MOD 3] := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
  obtain ⟨t, rfl⟩ : 2 ∣ m := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t, by omega⟩
    · exfalso
      have he : 2^m = 2 * 4^t := by rw [ht, pow_succ, pow_mul]; norm_num; ring
      have hmod : 4^t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      unfold Nat.ModEq at h3
      rw [he, Nat.mul_mod, hmod] at h3
      norm_num at h3
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have h4 : (2:ℕ)^(2*t) = 4^t := by rw [pow_mul]; norm_num
  rw [h4] at h
  have h1 : 1 ≤ 4^t := Nat.one_le_pow _ _ (by norm_num)
  have hd : 3^(k+1) ∣ 4^t - 1 := (Nat.modEq_iff_dvd' h1).1 h.symm
  have hv : padicValNat 3 (4^t - 1^t) = padicValNat 3 (4 - 1) + padicValNat 3 t :=
    padicValNat.pow_sub_pow (x := 4) (y := 1) (p := 3) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by omega)
  rw [one_pow] at hv
  have h3' : padicValNat 3 (4 - 1) = 1 := by norm_num
  have hlt : 1 < 4^t := Nat.one_lt_pow (by omega) (by norm_num)
  have hne : 4^t - 1 ≠ 0 := by omega
  have hk := (padicValNat_dvd_iff_le hne).1 hd
  have hkt : 3^k ∣ t := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
  exact Nat.mul_dvd_mul_left 2 hkt

/-- `2` is a primitive root modulo `3^(k+1)`: its order is `2·3^k`. -/
theorem orderOf_two_zmod_three_pow (k : ℕ) : orderOf (2 : ZMod (3^(k+1))) = 2 * 3^k := by
  obtain ⟨u, hu, -⟩ := four_pow_three_pow_eq k
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    have : ((2^(2 * 3^k) : ℕ) : ZMod (3^(k+1))) = ((1 + 3^(k+1) * u : ℕ) : ZMod (3^(k+1))) := by
      rw [pow_mul, show (2:ℕ)^2 = 4 by norm_num, hu]
    push_cast at this
    have h0 : (3 : ZMod (3^(k+1)))^(k+1) = 0 := by exact_mod_cast ZMod.natCast_self (3^(k+1))
    rw [this, h0]; simp
  · apply dvd_of_two_pow_modEq_one
    have h := pow_orderOf_eq_one (2 : ZMod (3^(k+1)))
    have : ((2^(orderOf (2 : ZMod (3^(k+1)))) : ℕ) : ZMod (3^(k+1))) = ((1 : ℕ) : ZMod (3^(k+1))) := by
      push_cast; exact h
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this

/-! ## Full periods vanish -/

/-- The three-term root-of-unity sum: `Σ_{t<3} e(t x / 3) = 0` when `3 ∤ x`. -/
theorem sum_range_three_phase {x : ℤ} (hx : ¬ (3:ℤ) ∣ x) :
    (∑ t ∈ range 3, phase 3 (t : ℤ) x) = 0 := by
  rw [phase_orthogonality 3 x, if_neg]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast hx

/-- **A full period vanishes.**  For `3 ∤ a`, `Σ_{n < 2·3^(k+1)} e(a 2^n / 3^(k+2)) = 0`. -/
theorem sum_period_ePhase_eq_zero (k : ℕ) (a : ℤ) (ha : ¬ (3:ℤ) ∣ a) :
    (∑ n ∈ range (2 * 3^(k+1)), ePhase ((a : ℝ) * 2^n / 3^(k+2))) = 0 := by
  obtain ⟨u, hu, hu3⟩ := four_pow_three_pow_eq k
  set σ := 2 * 3^k with hσ
  have hσ2 : (2:ℝ)^σ = 1 + 3^(k+1) * u := by
    rw [hσ, pow_mul]; norm_num
    exact_mod_cast hu
  set f : ℕ → ℂ := fun n => ePhase ((a : ℝ) * 2^n / 3^(k+2)) with hf
  -- the cube-root factor of row `n`
  set x : ℕ → ℤ := fun n => a * 2^n * u with hx
  have hx3 : ∀ n, ¬ (3:ℤ) ∣ x n := by
    intro n hdvd
    have hp : Prime (3:ℤ) := Int.prime_three
    rcases hp.dvd_or_dvd hdvd with h | h
    · rcases hp.dvd_or_dvd h with h' | h'
      · exact ha h'
      · have := hp.dvd_of_dvd_pow h'
        norm_num at this
    · exact hu3 (by exact_mod_cast h)
  have h1 : ∀ n, f (n + σ) = f n * phase 3 1 (x n) := by
    intro n
    simp only [hf, hx]
    rw [VandeheyKorobov.phase_eq_ePhase, ← ePhase_add]
    congr 1
    rw [pow_add, hσ2]
    push_cast
    field_simp <;> ring
  have h2 : ∀ n, f (n + σ + σ) = f n * phase 3 2 (x n) := by
    intro n
    simp only [hf, hx]
    rw [VandeheyKorobov.phase_eq_ePhase, ← ePhase_add]
    have e : (a : ℝ) * 2^(n + σ + σ) / 3^(k+2) =
        ((a : ℝ) * 2^n / 3^(k+2) + (2:ℤ) * (a * 2^n * u : ℤ) / (3:ℕ)) +
          ((a * 2^n * u^2 * 3^k : ℤ) : ℝ) := by
      rw [pow_add, pow_add, hσ2]
      push_cast
      field_simp <;> ring
    rw [e, ePhase_add_int]
  have hsplit : (∑ n ∈ range (2 * 3^(k+1)), f n) =
      ∑ n ∈ range σ, (f n + f (n + σ) + f (n + σ + σ)) := by
    have e3 : 2 * 3^(k+1) = σ + σ + σ := by rw [hσ, pow_succ]; ring
    rw [e3, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    rw [add_comm σ n, add_comm (σ + σ) n, ← add_assoc]
  change (∑ n ∈ range (2 * 3^(k+1)), f n) = 0
  rw [hsplit]
  apply sum_eq_zero
  intro n _
  rw [h1, h2]
  have h0 := sum_range_three_phase (hx3 n)
  rw [sum_range_succ, sum_range_succ, sum_range_one] at h0
  simp only [Nat.cast_zero, phase_zero_left, Nat.cast_one, Nat.cast_ofNat] at h0
  calc f n + f n * phase 3 1 (x n) + f n * phase 3 2 (x n)
      = f n * (1 + phase 3 1 (x n) + phase 3 2 (x n)) := by ring
    _ = 0 := by rw [h0, mul_zero]

/-! ## Incomplete sums -/

theorem isCoprime_three_pow {a : ℤ} (ha : ¬ (3:ℤ) ∣ a) (m : ℕ) : IsCoprime a ((3^m : ℕ) : ℤ) := by
  have h3 : IsCoprime a 3 :=
    ((Int.prime_three.irreducible.coprime_iff_not_dvd).2 ha).symm
  push_cast
  exact h3.pow_right

/-- **Incomplete sums of `e(a 2^n / 3^(k+2))`.**  For `3 ∤ a` and every `N`,
`‖Σ_{n=1}^N e(a 2^n / 3^(k+2))‖ ≤ √(3^(k+2)) (1 + log 3^(k+2))`. -/
theorem norm_sum_Icc_ePhase_le (k : ℕ) (a : ℤ) (ha : ¬ (3:ℤ) ∣ a) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, ePhase ((a : ℝ) * 2^n / 3^(k+2))‖ ≤
      Real.sqrt (3^(k+2)) * (1 + Real.log (3^(k+2))) := by
  set m : ℕ := 3^(k+2) with hm
  set τ : ℕ := 2 * 3^(k+1) with hτ
  have hm1 : 1 < m := Nat.one_lt_pow (by omega) (by norm_num)
  have hcop : Nat.Coprime 2 m := Nat.Coprime.pow_right _ (by norm_num)
  have hord : orderOf (2 : ZMod m) = τ := orderOf_two_zmod_three_pow (k+1)
  -- the bound for remainders shorter than a period
  have hrem : ∀ L, L ≤ τ → ‖∑ n ∈ Icc 1 L, ePhase ((a : ℝ) * 2^n / 3^(k+2))‖ ≤
      Real.sqrt (3^(k+2)) * (1 + Real.log (3^(k+2))) := by
    intro L hL
    have hb := VandeheyKorobov.norm_power_sum_Icc_le_sqrt_mul_log (b := 2) hm1 hcop a
      (isCoprime_three_pow ha (k+2)) L (by
        have : ((2:ℕ) : ZMod m) = 2 := by norm_num
        rw [this, hord]; exact hL)
    simp only [hm, Nat.cast_pow, Nat.cast_ofNat] at hb
    exact hb
  -- shift to a sum from `0`
  set f : ℕ → ℂ := fun r => ePhase ((a : ℝ) * 2^(r+1) / 3^(k+2)) with hf
  have hshift : ∀ L, (∑ n ∈ Icc 1 L, ePhase ((a : ℝ) * 2^n / 3^(k+2))) =
      ∑ r ∈ range L, f r := by
    intro L
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    apply sum_congr (by congr 1)
    intro r _
    simp only [hf]
    rw [add_comm 1 r]
  obtain ⟨u, hu, -⟩ := four_pow_three_pow_eq (k+1)
  have hper : Function.Periodic f τ := by
    intro r
    simp only [hf]
    have e : (a : ℝ) * 2^(r + τ + 1) / 3^(k+2) =
        (a : ℝ) * 2^(r+1) / 3^(k+2) + ((a * 2^(r+1) * u : ℤ) : ℝ) := by
      have hτ2 : (2:ℝ)^τ = 1 + 3^(k+2) * u := by
        rw [hτ, pow_mul]; norm_num
        exact_mod_cast hu
      rw [show r + τ + 1 = (r + 1) + τ by ring, pow_add, hτ2]
      push_cast
      field_simp <;> ring
    rw [e, ePhase_add_int]
  have hzero : (∑ r ∈ range τ, f r) = 0 := by
    have h := sum_period_ePhase_eq_zero k (2 * a) (by
      intro h
      rcases Int.prime_three.dvd_or_dvd h with h' | h'
      · norm_num at h'
      · exact ha h')
    rw [← h]
    apply sum_congr rfl
    intro r _
    simp only [hf]
    congr 1
    push_cast
    ring
  rw [hshift, ← Nat.div_add_mod N τ, mul_comm,
    VandeheyKorobov.sum_range_mul_add_of_periodic f τ (N / τ) (N % τ) hper, hzero, smul_zero,
    zero_add, ← hshift]
  exact hrem _ (Nat.mod_lt _ (by positivity)).le

/-! ## Theorem A: the word count along an interval of exponents -/

/-- Phases are symmetric in frequency and argument. -/
theorem phase_comm (T : ℕ) (t x : ℤ) : phase T t x = phase T x t := by
  unfold phase; congr 1; ring

/-- Scaling the modulus and the frequency together. -/
theorem phase_mul_mul (a L : ℕ) (h t : ℤ) (ha : a ≠ 0) :
    phase (a * L) ((a : ℤ) * h) t = phase L h t := by
  unfold phase
  congr 1
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  field_simp

/-- Digit window as residue interval: `y / L = w ↔ w L ≤ y < w L + L`. -/
theorem div_eq_iff_mem {y L w : ℕ} (hL : 0 < L) : y / L = w ↔ w * L ≤ y ∧ y < w * L + L := by
  have h0 := Nat.div_add_mod y L
  have h1 := Nat.mod_lt y hL
  generalize y / L = Q at h0 ⊢
  generalize y % L = R at h0 h1
  constructor
  · rintro rfl
    constructor <;> nlinarith
  · rintro ⟨h2, h3⟩
    rcases lt_trichotomy Q w with h | h | h
    · have : L * (Q + 1) ≤ L * w := Nat.mul_le_mul_left _ h
      nlinarith
    · exact h
    · have : L * (w + 1) ≤ L * Q := Nat.mul_le_mul_left _ h
      nlinarith

/-- The window indicator as a sum of point indicators. -/
theorem ite_div_eq_sum {y L w : ℕ} (hL : 0 < L) :
    (if y / L = w then (1 : ℂ) else 0) = ∑ t ∈ range L, if y = w * L + t then (1 : ℂ) else 0 := by
  rw [← Finset.natCast_card_filter]
  by_cases h : y / L = w
  · rw [if_pos h]
    have hm := (div_eq_iff_mem hL).1 h
    have : (range L).filter (fun t => y = w * L + t) = {y - w * L} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    rw [this, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg h]
    have hm : ¬ (w * L ≤ y ∧ y < w * L + L) := fun h' => h ((div_eq_iff_mem hL).2 h')
    have : (range L).filter (fun t => y = w * L + t) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [this, Finset.card_empty, Nat.cast_zero]

/-- A point indicator modulo `q` by orthogonality. -/
theorem ite_mod_eq_sum_phase {q : ℕ} [NeZero q] {x c : ℕ} (hc : c < q) :
    (if x % q = c then (1 : ℂ) else 0) =
      (q : ℂ)⁻¹ * ∑ h ∈ range q, phase q (h : ℤ) ((x : ℤ) - c) := by
  rw [phase_orthogonality]
  have hiff : (((x : ℤ) - c : ℤ) : ZMod q) = 0 ↔ x % q = c := by
    rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hc]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  by_cases h : x % q = c
  · rw [if_pos h, if_pos (hiff.2 h), inv_mul_cancel₀ hq]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), mul_zero]

/-- **The exponential-sum bound at a nonzero frequency** of the column modulus `3^j`, below
the word scale: if `1 ≤ h < 3^j` and `3^r ∤ h` with `r < j`, the sum of `e(h 2^n / 3^j)` over
`n ∈ [s, s+T)`, `s ≥ 1`, is at most `√(3^j) (1 + j log 3)`. -/
theorem norm_sum_phase_le {j r h s T : ℕ} (hrj : r < j) (h1 : 1 ≤ h) (hdvd : ¬ 3^r ∣ h)
    (hs : 1 ≤ s) :
    ‖∑ n ∈ Ico s (s + T), phase (3^j) (h : ℤ) ((2^n : ℕ) : ℤ)‖ ≤
      Real.sqrt (3^j) * (1 + j * Real.log 3) := by
  obtain ⟨e, h', hh', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : h ≠ 0) 3 (by norm_num)
  have her : e < r := by
    by_contra hcon
    exact hdvd (Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 (by omega)) _)
  obtain ⟨k, hk⟩ : ∃ k, j = e + (k + 2) := ⟨j - e - 2, by omega⟩
  have hterm : ∀ n, phase (3^j) ((3^e * h' : ℕ) : ℤ) ((2^n : ℕ) : ℤ) =
      ePhase (((h' * 2^(s-1) : ℤ) : ℝ) * 2^(n - (s - 1)) / 3^(k+2)) ∨ n < s - 1 := by
    intro n
    by_cases hn : s - 1 ≤ n
    · left
      rw [hk, pow_add, VandeheyKorobov.phase_eq_ePhase]
      congr 1
      have e2 : (2:ℝ)^n = 2^(s-1) * 2^(n - (s-1)) := by rw [← pow_add]; congr 1; omega
      push_cast
      rw [e2]
      field_simp
    · right; omega
  have hsum : (∑ n ∈ Ico s (s + T), phase (3^j) ((3^e * h' : ℕ) : ℤ) ((2^n : ℕ) : ℤ)) =
      ∑ n ∈ Icc 1 T, ePhase (((h' * 2^(s-1) : ℤ) : ℝ) * 2^n / 3^(k+2)) := by
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    have hT : s + T - s = T := by omega
    have hT' : T + 1 - 1 = T := by omega
    rw [hT, hT']
    apply sum_congr rfl
    intro i _
    rcases hterm (s + i) with h | h
    · rw [h, show s + i - (s - 1) = 1 + i by omega]
    · omega
  rw [hsum]
  have h3 : ¬ (3:ℤ) ∣ (h' * 2^(s-1) : ℤ) := by
    intro hd
    rcases Int.prime_three.dvd_or_dvd hd with h | h
    · exact hh' (by exact_mod_cast h)
    · have := Int.prime_three.dvd_of_dvd_pow h
      norm_num at this
  refine (norm_sum_Icc_ePhase_le k _ h3 T).trans ?_
  have hkj : k + 2 ≤ j := by omega
  have hpow : (3:ℝ)^(k+2) ≤ 3^j := pow_le_pow_right₀ (by norm_num) hkj
  have hlog : Real.log ((3:ℝ)^(k+2)) ≤ j * Real.log 3 := by
    rw [Real.log_pow]
    have : ((k + 2 : ℕ) : ℝ) ≤ j := by exact_mod_cast hkj
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    push_cast at this ⊢
    nlinarith
  have hlog0 : 0 ≤ Real.log ((3:ℝ)^(k+2)) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  apply mul_le_mul (Real.sqrt_le_sqrt hpow) (by linarith) (by linarith) (Real.sqrt_nonneg _)

/-- **Theorem A (strips.md A3), the bottom-strip word count.**  For `r < j`,
`w < 3^r`, and every interval `[s, s+T)` of exponents with `s ≥ 1`, the number of `n` in it
whose ternary digits of `2^n` at positions `j-1, …, j-r` spell `w` (that is,
`(2^n mod 3^j) / 3^(j-r) = w`) is `T / 3^r` up to `√(3^j) (1 + j log 3)²`.

Unconditional.  Summed over the columns `j ≤ J` it gives equidistribution of `r`-words on the
bottom strip of height `J = ⌊(2 - ε) log₃ N⌋` (strips.md A4).  The proof never uses the starting
point `2^s` beyond its being a unit, so it holds for every 3-adic unit twist as well. -/
@[blueprint (title := "Bottom-strip equidistribution of ternary words of the powers of two (Theorem A)")]
theorem card_word_sub_le {j r w s T : ℕ} (hrj : r < j) (hw : w < 3^r)
    (hs : 1 ≤ s) :
    |((((Ico s (s + T)).filter (fun n => (2^n % 3^j) / 3^(j - r) = w)).card : ℝ) - T / 3^r)| ≤
      Real.sqrt (3^j) * (1 + j * Real.log 3)^2 := by
  set q : ℕ := 3^j with hq
  set L : ℕ := 3^(j - r) with hL
  set A : ℕ := w * L with hA
  haveI : NeZero q := ⟨by positivity⟩
  have hL0 : 0 < L := by positivity
  have hqL : q = 3^r * L := by rw [hq, hL, ← pow_add]; congr 1; omega
  have hAL : A + L ≤ q := by
    rw [hqL, hA]
    have : w + 1 ≤ 3^r := hw
    nlinarith
  set I := Ico s (s + T) with hI
  -- the coefficient and the sum at frequency `h`
  set c : ℕ → ℂ := fun h => ∑ t ∈ range L, phase q (h : ℤ) (-((A + t : ℕ) : ℤ)) with hc
  set S : ℕ → ℂ := fun h => ∑ n ∈ I, phase q (h : ℤ) ((2^n : ℕ) : ℤ) with hS
  -- Fourier expansion of the count
  have hexp : (((I.filter (fun n => (2^n % q) / L = w)).card : ℕ) : ℂ) =
      (q : ℂ)⁻¹ * ∑ h ∈ range q, c h * S h := by
    rw [Finset.natCast_card_filter]
    have hpt : ∀ n, (if (2^n % q) / L = w then (1 : ℂ) else 0) =
        (q : ℂ)⁻¹ * ∑ h ∈ range q, ∑ t ∈ range L,
          phase q (h : ℤ) ((2^n : ℕ) : ℤ) * phase q (h : ℤ) (-((A + t : ℕ) : ℤ)) := by
      intro n
      rw [ite_div_eq_sum hL0, Finset.sum_comm, Finset.mul_sum]
      apply sum_congr rfl
      intro t ht
      have htq : A + t < q := by have := Finset.mem_range.1 ht; omega
      have := ite_mod_eq_sum_phase (q := q) (x := 2^n) htq
      simp only [← hA]
      rw [this]
      congr 1
      apply sum_congr rfl
      intro h _
      rw [← phase_add_right, sub_eq_add_neg]
    rw [sum_congr rfl (fun n _ => hpt n), ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro h _
    simp only [hc, hS]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  -- the zero frequency
  have hc0 : c 0 = L := by simp [hc]
  have hS0 : S 0 = T := by simp [hS, hI]
  have hqpos : (0 : ℝ) < q := by positivity
  have hmain : (((((I.filter (fun n => (2^n % q) / L = w)).card : ℝ) - T / 3^r : ℝ)) : ℂ) =
      (q : ℂ)⁻¹ * ∑ h ∈ Ico 1 q, c h * S h := by
    have h1 := hexp
    rw [Finset.sum_range_eq_add_Ico _ (by positivity : 0 < q), hc0, hS0, mul_add] at h1
    push_cast
    rw [h1]
    have hq3 : (q : ℂ) = 3^r * L := by rw [hqL]; push_cast; ring
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have h3 : (3 : ℂ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hq3]
    field_simp <;> ring
  -- norms of the coefficients
  have hcnorm : ∀ h, ‖c h‖ = ‖VandeheyKorobov.intervalCoefficient q L h‖ := by
    intro h
    have : c h = phase q (h : ℤ) (-(A : ℤ)) *
        (starRingEnd ℂ) (VandeheyKorobov.intervalCoefficient q L h) := by
      simp only [hc, VandeheyKorobov.intervalCoefficient, map_sum, conj_phase, Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      rw [← phase_add_right]
      congr 1
      push_cast
      ring
    rw [this, norm_mul, norm_phase, one_mul, Complex.norm_conj]
  -- the coefficients vanish at frequencies divisible by `3^r`
  have hcz : ∀ h ∈ Ico 1 q, 3^r ∣ h → VandeheyKorobov.intervalCoefficient q L h = 0 := by
    intro h hh hdvd
    obtain ⟨h', rfl⟩ := hdvd
    have hh := Finset.mem_Ico.1 hh
    have h'0 : 1 ≤ h' := by
      rcases Nat.eq_zero_or_pos h' with h0 | h0
      · rw [h0] at hh; omega
      · exact h0
    have h'L : h' < L := by
      by_contra hcon
      have : 3^r * L ≤ 3^r * h' := Nat.mul_le_mul_left _ (by omega)
      omega
    unfold VandeheyKorobov.intervalCoefficient
    haveI : NeZero L := ⟨hL0.ne'⟩
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    have h3c : (3 : ℂ)^r ≠ 0 := pow_ne_zero _ (by norm_num)
    have e : ∀ t : ℕ, phase q ((3^r * h' : ℕ) : ℤ) (t : ℤ) = phase L (t : ℤ) (h' : ℤ) := by
      intro t
      rw [hqL]
      unfold phase
      congr 1
      push_cast
      field_simp <;> ring
    rw [sum_congr rfl (fun t _ => e t), phase_orthogonality L (h' : ℤ), if_neg]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have := Int.le_of_dvd (by omega) hd
    omega
  -- assemble
  have hB : ∀ h ∈ Ico 1 q, ‖c h‖ * ‖S h‖ ≤
      ‖VandeheyKorobov.intervalCoefficient q L h‖ * (Real.sqrt (3^j) * (1 + j * Real.log 3)) := by
    intro h hh
    rw [hcnorm]
    by_cases hd : 3^r ∣ h
    · rw [hcz h hh hd]; simp
    · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_sum_phase_le hrj (Finset.mem_Ico.1 hh).1 hd hs
  have hsumc := VandeheyKorobov.sum_norm_intervalCoefficient_div_le q L (by positivity)
    (by omega)
  have hlogq : Real.log q = j * Real.log 3 := by rw [hq]; push_cast; rw [Real.log_pow]
  rw [hlogq] at hsumc
  have hsub : ∑ h ∈ Ico 1 q, ‖VandeheyKorobov.intervalCoefficient q L h‖ ≤
      ∑ h ∈ range q, ‖VandeheyKorobov.intervalCoefficient q L h‖ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro h hh; exact Finset.mem_range.2 (Finset.mem_Ico.1 hh).2
    · intros; exact norm_nonneg _
  have hBpos : 0 ≤ Real.sqrt (3^j) * (1 + j * Real.log 3) := by
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hmain, norm_mul, norm_inv, Complex.norm_natCast]
  calc (q : ℝ)⁻¹ * ‖∑ h ∈ Ico 1 q, c h * S h‖
      ≤ (q : ℝ)⁻¹ * ∑ h ∈ Ico 1 q, ‖c h‖ * ‖S h‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ (q : ℝ)⁻¹ * ∑ h ∈ Ico 1 q,
          ‖VandeheyKorobov.intervalCoefficient q L h‖ * (Real.sqrt (3^j) * (1 + j * Real.log 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum hB
    _ ≤ (q : ℝ)⁻¹ * ∑ h ∈ range q,
          ‖VandeheyKorobov.intervalCoefficient q L h‖ * (Real.sqrt (3^j) * (1 + j * Real.log 3)) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hBpos) (by positivity)
    _ = ((∑ h ∈ range q, ‖VandeheyKorobov.intervalCoefficient q L h‖) / q) *
          (Real.sqrt (3^j) * (1 + j * Real.log 3)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (1 + j * Real.log 3) * (Real.sqrt (3^j) * (1 + j * Real.log 3)) :=
        mul_le_mul_of_nonneg_right hsumc hBpos
    _ = Real.sqrt (3^j) * (1 + j * Real.log 3)^2 := by ring

end NormalNumbers.ConjecturePoolDigits.BottomStrip
