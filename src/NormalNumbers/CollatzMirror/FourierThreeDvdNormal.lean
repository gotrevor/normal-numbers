/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierCoprimeNormal
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Almost every point of a two-map measure is normal in every odd base divisible by 3

Lane G, lap 13.

* **Pointwise rate on the odd-twisted `3^y` axis** (`exists_pointwise_thDw`): `budgetDecay` gives
  `budG D (u/2^D) ≤ C (D+1)^{-A}`, `A > 1`, and the path reversal `thDw_le_tsum_budH` with
  `budH t D = 0` for `D < 2t` puts all of `thDw u 0 t 1` in the tail `D ≥ 2t`.  Splitting
  `(D+1)^{-A} ≤ (t+1)^{-δ} (D+1)^{-(A+1)/2}`, `δ = (A-1)/2`, gives `thDw ≤ C'(t+1)^{-δ}` for every
  odd `u`, with one constant.
* **Lift over `2^s`** (`exists_pointwise_nuHat_two_three`): `‖ν̂(2ξ)‖ ≤ ½‖ν̂(ξ)‖ + ½‖ν̂(ξ/3)‖`
  shifts the bound by one step of `y` per factor `2`.
* **Rows** (`sum_nuHat_three_dvd_row_le`): for `b = 3b''` odd and `K = 2^α w`, `w` odd,
  `ν̂(K b^m) = ν̂(w b''^m · 2^α 3^m)`; split at `m = L + 1 + 2M`.
* **DEL** along `N = (t+1)^{Q+2}`, `M = (t+1)^Q`, `Qδ ≥ 2` (`ae_isNormal_of_moment_poly`, a
  reusable DEL wrapper).
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.DecayAeNormal (ee)
open NormalNumbers.ConjecturePoolCollatzFourier

/-! ### Generic tools -/

/-- A row of numbers `≤ 1` that are `≤ B` from index `T` on sums to at most `T + N B`. -/
theorem sum_le_of_tail {a : ℕ → ℝ} {N T : ℕ} {B : ℝ} (hB : 0 ≤ B) (h1 : ∀ m, a m ≤ 1)
    (h2 : ∀ m, T ≤ m → a m ≤ B) : ∑ m ∈ range N, a m ≤ T + N * B := by
  have hpt : ∀ m, a m ≤ (if m < T then (1 : ℝ) else 0) + B := by
    intro m
    by_cases hm : m < T
    · rw [if_pos hm]; linarith [h1 m]
    · rw [if_neg hm, zero_add]; exact h2 m (by omega)
  have hcount : ∑ m ∈ range N, (if m < T then (1 : ℝ) else 0) ≤ T := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : ((range N).filter (· < T)).card ≤ T := by
      calc ((range N).filter (· < T)).card ≤ (range T).card :=
            card_le_card fun m hm => by simp only [mem_filter, mem_range] at hm ⊢; omega
        _ = T := card_range T
    exact_mod_cast this
  calc ∑ m ∈ range N, a m ≤ ∑ m ∈ range N, ((if m < T then (1 : ℝ) else 0) + B) :=
        sum_le_sum fun m _ => hpt m
    _ = ∑ m ∈ range N, (if m < T then (1 : ℝ) else 0) + N * B := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ T + N * B := by linarith

/-- **The second moment by gap rows**, for any base `b ≥ 1` and `h ≠ 0`. -/
theorem secondMoment_le_gapRows {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 1 ≤ b)
    (h : ℤ) (N : ℕ) :
    ∫ x, ‖∑ k ∈ range N, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
      N + 2 * ∑ d ∈ range N, ∑ m ∈ range N,
        ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ := by
  refine (secondMoment_id_le hν b h N).trans ?_
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ n - b ^ m))‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← norm_nuHat_neg,
      show -((h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)) = (h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n) by
        ring]
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero]
    exact norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans (le_of_eq ?_)
  -- v4.36 port: `congr 2` unfolds the real arithmetic; name the congruence instead
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine sum_congr rfl fun d _ => sum_congr rfl fun m _ => ?_
  have h1 : 1 ≤ b ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hcast : (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ)) =
      (h.natAbs : ℝ) * ((b : ℝ) ^ (d + 1) - 1) := by
    push_cast [h1]; ring
  have hpow : (b : ℝ) ^ (m + 1 + d) - (b : ℝ) ^ m = ((b : ℝ) ^ (d + 1) - 1) * (b : ℝ) ^ m := by
    rw [show m + 1 + d = (d + 1) + m by ring, pow_add]; ring
  simp only [hfdef]
  rw [hcast, hpow]
  rcases Int.natAbs_eq h with he | he
  · rw [he, Int.natAbs_natCast, Int.cast_natCast, mul_assoc]
  · rw [he, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul,
      norm_nuHat_neg, mul_assoc]

open NormalNumbers.DecayAeNormal in
/-- **DEL along `(t+1)^P` with a polynomial second moment.** -/
theorem ae_isNormal_of_moment_poly {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 2 ≤ b)
    (P : ℕ) (hP : 1 ≤ P)
    (hB : ∀ h : ℤ, h ≠ 0 → ∃ B : ℝ, ∀ t : ℕ,
      ∫ x, ‖∑ k ∈ range ((t + 1) ^ P), ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
        B * (((t + 1) ^ P : ℕ) : ℝ) ^ 2 / ((t : ℝ) + 1) ^ 2) :
    ∀ᵐ x ∂ν, IsNormal b x := by
  set n : ℕ → ℕ := fun t => (t + 1) ^ P with hn
  have hmono : StrictMono n := fun a c hac => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by omega)
  have hratio : Tendsto (fun t => (n (t + 1) : ℝ) / n t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 + 1 / ((t : ℝ) + 1)) ^ P) atTop (𝓝 ((1 + 0) ^ P)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow P)
    rw [show ((1 : ℝ) + 0) ^ P = 1 by norm_num] at h1
    refine h1.congr fun t => ?_
    simp only [hn]
    have ht : (0 : ℝ) < (t : ℝ) + 1 := Nat.cast_add_one_pos t
    rw [Nat.cast_pow, Nat.cast_pow, ← div_pow]
    congr 1
    push_cast
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν hb (fun x => x)
    measurable_id n hmono hratio ?_
  intro h hh
  obtain ⟨B, hBt⟩ := hB h hh
  have hp : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun t => by push_cast; ring
  refine (hp.mul_left B).of_nonneg_of_le
    (fun t => div_nonneg (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)) (fun t => ?_)
  have ht : (0 : ℝ) < (t : ℝ) + 1 := Nat.cast_add_one_pos t
  have hN : (0 : ℝ) < ((n t : ℕ) : ℝ) := by
    have : 0 < n t := by simp only [hn]; exact pow_pos (by omega) P
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos hN 2)]
  refine (hBt t).trans (le_of_eq ?_)
  simp only [hn]
  field_simp

/-! ### The pointwise rate -/

/-- **Pointwise rate of the twisted `3^y` walk, one constant for every odd twist.** -/
theorem exists_pointwise_thDw : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ u : ℤ, Odd u → ∀ t : ℕ,
    thDw (u : ℝ) 0 t 1 ≤ C / ((t : ℝ) + 1) ^ δ := by
  obtain ⟨C, A, hA, hC⟩ := budgetDecay
  have hC0 : 0 ≤ C := by
    have := (budG_nonneg 0 _).trans (hC 0 1 odd_one)
    simpa using this
  set δ : ℝ := (A - 1) / 2 with hδ
  set A' : ℝ := (A + 1) / 2 with hA'def
  have hA' : 1 < A' := by rw [hA'def]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hZ : Summable (fun D : ℕ => 1 / ((D : ℝ) + 1) ^ A') := by
    have h1 := (Real.summable_one_div_nat_add_rpow 1 A').2 hA'
    refine h1.congr fun D => ?_
    rw [abs_of_pos (by positivity)]
  refine ⟨C * ∑' D : ℕ, 1 / ((D : ℝ) + 1) ^ A', δ,
    mul_nonneg hC0 (tsum_nonneg fun D => by positivity), hδ0, fun u hu t => ?_⟩
  have hodd : Odd (3 * u) := Odd.mul (by decide) hu
  have hphase : ∀ D : ℕ, 2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D) =
      (((3 * u : ℤ) : ℝ)) / 2 ^ D := by
    intro D; push_cast; rw [pow_add]; field_simp
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := Nat.cast_add_one_pos t
  have hterm : ∀ D : ℕ, budH t D (2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D)) ≤
      C / ((t : ℝ) + 1) ^ δ * (1 / ((D : ℝ) + 1) ^ A') := by
    intro D
    by_cases hD : D < 2 * t
    · rw [budH_eq_zero_of_lt hD]; positivity
    · rw [hphase]
      set x : ℝ := (((3 * u : ℤ) : ℝ)) / 2 ^ D
      have h1 : budH t D x ≤ budG D x := by
        have := sum_range_budH_le_budG (t + 1) D x
        rw [sum_range_succ] at this
        have h0 : 0 ≤ ∑ s ∈ range t, budH s D x := sum_nonneg fun _ _ => budH_nonneg _ _ _
        linarith
      have hD1 : (0 : ℝ) < (D : ℝ) + 1 := Nat.cast_add_one_pos D
      have hDt : (t : ℝ) + 1 ≤ (D : ℝ) + 1 := by
        have : t + 1 ≤ D + 1 := by omega
        exact_mod_cast this
      have hsplit : ((D : ℝ) + 1) ^ A = ((D : ℝ) + 1) ^ A' * ((D : ℝ) + 1) ^ δ := by
        rw [← Real.rpow_add hD1]; congr 1; rw [hA'def, hδ]; ring
      have hmono : ((t : ℝ) + 1) ^ δ ≤ ((D : ℝ) + 1) ^ δ :=
        Real.rpow_le_rpow ht0.le hDt hδ0.le
      refine h1.trans ((hC D _ hodd).trans ?_)
      rw [hsplit, div_mul_div_comm, mul_one, mul_comm (((t : ℝ) + 1) ^ δ)]
      exact div_le_div_of_nonneg_left hC0 (by positivity)
        (mul_le_mul_of_nonneg_left hmono (by positivity))
  calc thDw (u : ℝ) 0 t 1
      ≤ ∑' D, budH t D (2 * (u : ℝ) * 3 ^ (0 + 1) / 2 ^ (1 + D)) := thDw_le_tsum_budH _ 0 t 1
    _ ≤ ∑' D : ℕ, C / ((t : ℝ) + 1) ^ δ * (1 / ((D : ℝ) + 1) ^ A') :=
        Summable.tsum_le_tsum hterm (summable_budH t _) (hZ.mul_left _)
    _ = C * (∑' D : ℕ, 1 / ((D : ℝ) + 1) ^ A') / ((t : ℝ) + 1) ^ δ := by
        rw [tsum_mul_left]; ring

/-- **Pointwise rate on the half row, one constant for every odd twist.** -/
theorem exists_pointwise_nuHat_odd_three_pow_half : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ u : ℤ, Odd u → ∀ y : ℕ,
      ‖nuHat ν ((u : ℝ) * 3 ^ y / 2)‖ ≤ C / (((y / 2 : ℕ) : ℝ) + 1) ^ δ := by
  obtain ⟨C, δ, hC0, hδ0, hC⟩ := exists_pointwise_thDw
  refine ⟨C, δ, hC0, hδ0, fun ν hν u hu y => ?_⟩
  rcases Nat.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hy : y / 2 = k := by omega
    have h := norm_thFw_le_thDw hν (u : ℝ) 0 k 1
    have e : (u : ℝ) * 3 ^ y / 2 = (u : ℝ) * 3 ^ (2 * k + 0) / 2 ^ 1 := by
      rw [hk, pow_one]; ring_nf
    rw [e, hy]
    exact h.trans (hC u hu k)
  · have hy : y / 2 = k := by omega
    have hodd3 : Odd (3 * u) := Odd.mul (by decide) hu
    have h := norm_thFw_le_thDw hν ((3 * u : ℤ) : ℝ) 0 k 1
    have e : (u : ℝ) * 3 ^ y / 2 = ((3 * u : ℤ) : ℝ) * 3 ^ (2 * k + 0) / 2 ^ 1 := by
      rw [hk]; push_cast; ring
    rw [e, hy]
    exact h.trans (hC _ hodd3 k)

/-- The rate `C/(⌊z/2⌋+1)^δ` is antitone. -/
theorem rate_anti {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) {z z' : ℕ} (h : z ≤ z') :
    C / (((z' / 2 : ℕ) : ℝ) + 1) ^ δ ≤ C / (((z / 2 : ℕ) : ℝ) + 1) ^ δ := by
  have h2 : (((z / 2 : ℕ) : ℝ) + 1) ≤ ((z' / 2 : ℕ) : ℝ) + 1 := by
    have : z / 2 ≤ z' / 2 := Nat.div_le_div_right h
    exact_mod_cast (by omega : z / 2 + 1 ≤ z' / 2 + 1)
  exact div_le_div_of_nonneg_left hC (by positivity) (Real.rpow_le_rpow (by positivity) h2 hδ)

/-- **Pointwise rate on `u 2^s 3^y`, odd `u`, one constant.**  For `s + 1 ≤ y`,
`‖ν̂(u 2^s 3^y)‖ ≤ C/(⌊(y-s-1)/2⌋+1)^δ`. -/
theorem exists_pointwise_nuHat_two_three : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ u : ℤ, Odd u → ∀ s y : ℕ, s + 1 ≤ y →
      ‖nuHat ν ((u : ℝ) * 2 ^ s * 3 ^ y)‖ ≤ C / ((((y - s - 1) / 2 : ℕ) : ℝ) + 1) ^ δ := by
  obtain ⟨C, δ, hC0, hδ0, hC⟩ := exists_pointwise_nuHat_odd_three_pow_half
  refine ⟨C, δ, hC0, hδ0, fun ν hν u hu s => ?_⟩
  induction s with
  | zero =>
    intro y hy
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have h := norm_nuHat_le_half hν ((u : ℝ) * 2 ^ 0 * 3 ^ (y' + 1))
    have e1 : (u : ℝ) * 2 ^ 0 * 3 ^ (y' + 1) / 2 = (u : ℝ) * 3 ^ (y' + 1) / 2 := by ring
    have e2 : (u : ℝ) * 2 ^ 0 * 3 ^ (y' + 1) / 6 = (u : ℝ) * 3 ^ y' / 2 := by
      rw [pow_succ]; ring
    rw [e1, e2] at h
    have a1 := (hC ν hν u hu (y' + 1)).trans (rate_anti hC0 hδ0.le (Nat.le_succ y'))
    have a2 := hC ν hν u hu y'
    rw [show y' + 1 - 0 - 1 = y' by omega]
    linarith
  | succ s ih =>
    intro y hy
    have h := norm_nuHat_le_half hν ((u : ℝ) * 2 ^ (s + 1) * 3 ^ y)
    have e1 : (u : ℝ) * 2 ^ (s + 1) * 3 ^ y / 2 = (u : ℝ) * 2 ^ s * 3 ^ y := by
      rw [pow_succ]; ring
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have e2 : (u : ℝ) * 2 ^ (s + 1) * 3 ^ (y' + 1) / 6 = (u : ℝ) * 2 ^ s * 3 ^ y' := by
      rw [pow_succ, pow_succ]; ring
    rw [e1, e2] at h
    have a1 := (ih (y' + 1) (by omega)).trans
      (rate_anti hC0 hδ0.le (show y' + 1 - (s + 1) - 1 ≤ y' + 1 - s - 1 by omega))
    have a2 := ih y' (by omega)
    rw [show y' - s - 1 = y' + 1 - (s + 1) - 1 by omega] at a2
    linarith

/-! ### Rows and the second moment -/

/-- **A gap row for an odd base divisible by 3.**  If `v_2(K) ≤ L`, then
`Σ_{m<N} ‖ν̂(K b^m)‖ ≤ (L + 1 + 2M) + N C/(M+1)^δ`. -/
theorem sum_nuHat_three_dvd_row_le {C δ : ℝ} (hC0 : 0 ≤ C) (hδ0 : 0 < δ)
    (hpt : ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ u : ℤ, Odd u → ∀ s y : ℕ, s + 1 ≤ y →
      ‖nuHat ν ((u : ℝ) * 2 ^ s * 3 ^ y)‖ ≤ C / ((((y - s - 1) / 2 : ℕ) : ℝ) + 1) ^ δ)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (h3 : 3 ∣ b) (h2 : ¬ 2 ∣ b) {K : ℕ}
    (hK : K ≠ 0) {L : ℕ} (hL : padicValNat 2 K ≤ L) (N M : ℕ) :
    ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ ≤
      ((L + 1 + 2 * M : ℕ) : ℝ) + N * (C / ((M : ℝ) + 1) ^ δ) := by
  obtain ⟨α, w, hw, hKw⟩ := Nat.exists_eq_two_pow_mul_odd hK
  have hw0 : w ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hw) (by decide)
  have hw2 : ¬ 2 ∣ w := by have := Nat.odd_iff.mp hw; omega
  have hv : padicValNat 2 K = α := by
    rw [hKw, padicValNat.mul (pow_ne_zero _ (by norm_num)) hw0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hw2, add_zero]
  obtain ⟨b', rfl⟩ := h3
  have hb' : Odd b' := Nat.odd_iff.mpr (by omega)
  refine sum_le_of_tail (by positivity) (fun m => norm_nuHat_le_one hν _) (fun m hm => ?_)
  have hodd : Odd (((w * b' ^ m : ℕ) : ℤ)) := (Int.odd_coe_nat _).mpr (hw.mul (hb'.pow))
  have e : (K : ℝ) * ((3 * b' : ℕ) : ℝ) ^ m =
      ((((w * b' ^ m : ℕ) : ℤ)) : ℝ) * 2 ^ α * 3 ^ m := by
    rw [hKw]; push_cast; ring
  rw [e]
  refine (hpt ν hν _ hodd α m (by omega)).trans ?_
  have h2' : (M : ℝ) + 1 ≤ (((m - α - 1) / 2 : ℕ) : ℝ) + 1 := by
    have : M ≤ (m - α - 1) / 2 := by omega
    exact_mod_cast (by omega : M + 1 ≤ (m - α - 1) / 2 + 1)
  exact div_le_div_of_nonneg_left hC0 (by positivity) (Real.rpow_le_rpow (by positivity) h2' hδ0.le)

open NormalNumbers.DecayAeNormal in
/-- **Normality in every odd base divisible by 3 of `ν`-almost every point**, for a two-map
measure `ν`, with no cited input. -/
@[blueprint (title := "Collatz mirror: two-map measure, almost every point normal in every odd base divisible by 3")]
theorem ae_isNormal_three_dvd_twoMap {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ}
    (hb : 2 ≤ b) (h3 : 3 ∣ b) (h2 : ¬ 2 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x := by
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨C, δ, hC0, hδ0, hpt⟩ := exists_pointwise_nuHat_two_three
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ⌈2 / δ⌉₊ := ⟨_, rfl⟩
  have hQδ : 2 ≤ (Q : ℝ) * δ := by
    have := Nat.le_ceil (2 / δ)
    rw [← hQ, div_le_iff₀ hδ0] at this
    exact this
  have hQ1 : 1 ≤ Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · rw [h0] at hQδ; simp at hQδ; linarith
    · exact h0
  have hb3 : 3 ≤ b := Nat.le_of_dvd (by omega) h3
  refine ae_isNormal_of_moment_poly hb (Q + 2) (by omega) fun h hh => ?_
  obtain ⟨H, hHdef⟩ : ∃ H, H = h.natAbs := ⟨_, rfl⟩
  have hH : H ≠ 0 := by rw [hHdef]; exact Int.natAbs_ne_zero.mpr hh
  set c0 : ℕ := padicValNat 2 H + padicValNat 2 (b ^ 2 - 1) with hc0
  refine ⟨1 + 2 * ((c0 : ℝ) + Q + 5) + 2 * C, fun t => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (t + 1) ^ (Q + 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (t + 1) ^ Q := ⟨_, rfl⟩
  rw [← hN]
  have hNlt : N < 2 ^ ((Q + 2) * t + 1) := by
    have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    calc N = (t + 1) ^ (Q + 2) := hN
      _ ≤ (2 ^ t) ^ (Q + 2) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ ((Q + 2) * t) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ ((Q + 2) * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set X : ℕ := c0 + (Q + 2) * t + 1 + 2 * M with hX
  set Y : ℝ := C / ((M : ℝ) + 1) ^ δ with hY
  have hrow : ∀ d ∈ range N, ∑ m ∈ range N,
      ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤ (X : ℝ) + N * Y := by
    intro d hd
    rw [mem_range] at hd
    rw [← hHdef]
    have hne : b ^ (d + 1) - 1 ≠ 0 := by
      have : 3 ≤ b ^ (d + 1) := le_trans hb3 (Nat.le_self_pow (by omega) b)
      omega
    have hv2 := padicValNat_two_pow_sub_one_le hb3 h2 (e := d + 1) (by omega)
    have hvd : padicValNat 2 (d + 1) ≤ (Q + 2) * t := by
      have h1 : 2 ^ padicValNat 2 (d + 1) ≤ d + 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2' : 2 ^ padicValNat 2 (d + 1) < 2 ^ ((Q + 2) * t + 1) := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2'
      omega
    have hL : padicValNat 2 (H * (b ^ (d + 1) - 1)) ≤ c0 + (Q + 2) * t := by
      rw [padicValNat.mul hH hne, hc0]; omega
    have := sum_nuHat_three_dvd_row_le hC0 hδ0 hpt hν h3 h2 (mul_ne_zero hH hne) hL N M
    refine this.trans (le_of_eq ?_)
    rw [hX]
  refine (secondMoment_le_gapRows hν (by omega) h N).trans ?_
  have hsum : ∑ d ∈ range N, ∑ m ∈ range N,
      ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤
        N * ((X : ℝ) + N * Y) := by
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  -- real bookkeeping
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hr0 : 0 < r := by linarith
  have hMr : (M : ℝ) = r ^ Q := by rw [hM, hr]; push_cast; ring
  have hNr : (N : ℝ) = r ^ Q * r ^ 2 := by rw [hN, hr, pow_add]; push_cast; ring
  have hrQ : 1 ≤ r ^ Q := one_le_pow₀ hr1
  have htQ : (t : ℝ) ≤ r ^ Q := by
    calc (t : ℝ) ≤ r := by rw [hr]; linarith
      _ = r ^ 1 := (pow_one r).symm
      _ ≤ r ^ Q := pow_le_pow_right₀ hr1 hQ1
  have hXr : (X : ℝ) ≤ ((c0 : ℝ) + Q + 5) * r ^ Q := by
    rw [hX]; push_cast
    rw [hMr]
    have hc : (c0 : ℝ) ≤ c0 * r ^ Q := le_mul_of_one_le_right (Nat.cast_nonneg _) hrQ
    have hQt : ((Q : ℝ) + 2) * t ≤ ((Q : ℝ) + 2) * r ^ Q :=
      mul_le_mul_of_nonneg_left htQ (by positivity)
    nlinarith
  have hYr : Y * r ^ 2 ≤ C := by
    have hpow : r ^ 2 ≤ ((M : ℝ) + 1) ^ δ := by
      calc r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
        _ ≤ r ^ ((Q : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le hr1 hQδ
        _ = (r ^ Q) ^ δ := Real.rpow_natCast_mul hr0.le Q δ
        _ ≤ ((M : ℝ) + 1) ^ δ := by
          rw [← hMr]
          exact Real.rpow_le_rpow (by positivity) (by linarith) hδ0.le
    rw [hY, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hpow hC0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity)]
  have k1 : (N : ℝ) * r ^ 2 ≤ (N : ℝ) * N := by
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [hNr]; exact le_mul_of_one_le_left (by positivity) hrQ
  have k2 : (N : ℝ) * X * r ^ 2 ≤ ((c0 : ℝ) + Q + 5) * ((N : ℝ) * N) := by
    calc (N : ℝ) * X * r ^ 2 ≤ (N : ℝ) * (((c0 : ℝ) + Q + 5) * r ^ Q) * r ^ 2 := by gcongr
      _ = ((c0 : ℝ) + Q + 5) * ((N : ℝ) * (r ^ Q * r ^ 2)) := by ring
      _ = ((c0 : ℝ) + Q + 5) * ((N : ℝ) * N) := by rw [hNr]
  have k3 : (N : ℝ) * N * Y * r ^ 2 ≤ C * ((N : ℝ) * N) := by
    calc (N : ℝ) * N * Y * r ^ 2 = (N : ℝ) * N * (Y * r ^ 2) := by ring
      _ ≤ (N : ℝ) * N * C := mul_le_mul_of_nonneg_left hYr (by positivity)
      _ = C * ((N : ℝ) * N) := by ring
  calc ((N : ℝ) + 2 * ∑ d ∈ range N, ∑ m ∈ range N,
        ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖) * r ^ 2
      ≤ ((N : ℝ) + 2 * (N * ((X : ℝ) + N * Y))) * r ^ 2 := by gcongr
    _ = (N : ℝ) * r ^ 2 + 2 * ((N : ℝ) * X * r ^ 2) + 2 * ((N : ℝ) * N * Y * r ^ 2) := by ring
    _ ≤ (1 + 2 * ((c0 : ℝ) + Q + 5) + 2 * C) * (N : ℝ) ^ 2 := by nlinarith

end NormalNumbers.CollatzMirror
