/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.IntegerNormalLog
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Collatz mirrors of almost all integers are normal at logarithmic scale, with a power rate

Lane G, review lap 20.

`collatz_mirror_normal_log` (lap 19): for fixed `ε, δ`, all but a `δ` share of odd `N < 2^K`
have the first `L` base-`b` digits of `mirrorNat N` `ε`-balanced, for `L ≥ L₀(ε, δ)` and
`K ≥ K₀ + 3⌈log₃ b⌉L`.  Here both `ε` and `δ` are a power of `L`
(`collatz_mirror_normal_log_rate`).

Route.
* **Gap rows.**  `∫ ‖Σ_{k<N} e(h b^k x)‖² dν ≤ N + 2 gapRows ν b |h| N` (`secondMoment_le_gapRows`),
  with `gapRows ν b H N = Σ_{d<N} Σ_{m<N} ‖ν̂(H(b^{d+1}-1) b^m)‖`.  Each base class has a row
  lemma valid for every `N` whose twist dependence is through `v_2`, `v_3` only; the DEL proofs
  evaluate it at `N = (t+1)^P`.  `gapRows` is monotone in `N`, so a power saving at
  `N = (t+1)^P` gives one at every `N` (`GapRowPower`, four class leaves).
* **Mirror.**  `hMap x = (1 + x)/3`, so the mirror's frequencies are `ξ/3` with `ξ` an integer
  gap frequency; `ν̂(2ξ) = ½ν̂(ξ) + ½e(ξ/3)ν̂(ξ/3)` gives `‖ν̂(ξ/3)‖ ≤ 2‖ν̂(2ξ)‖ + ‖ν̂(ξ)‖`
  (`secondMoment_mirror_le`).
* **Chebyshev** (`measure_weyl_large_le`), the exact Terras transfer `share_weyl_bad_le` and the
  long-word bound `longMass_le` (`collatz_mirror_weyl_rate`), then Erdős–Turán
  (`balanced_err_le`) with `δ' = L^{-a}`, `H = L^{3a}`, `η = L^{-4a}` and a union bound over
  `1 ≤ k ≤ H`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.DecayAeNormal (ee)
open NormalNumbers.ConjecturePoolCollatzFourier

/-- The gap-row double sum of base `b` at twist `H`. -/
noncomputable def gapRows (ν : Measure ℝ) (b H N : ℕ) : ℝ :=
  ∑ d ∈ range N, ∑ m ∈ range N, ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖

/-- **Power saving for the gap rows of base `b`**, polynomial in the twist, at every `N`. -/
def GapRowPower (b : ℕ) : Prop :=
  ∃ C δ : ℝ, ∃ P : ℕ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ H : ℕ, H ≠ 0 → ∀ N : ℕ, gapRows ν b H N ≤ C * ((H : ℝ) + 1) ^ P * (N : ℝ) ^ (2 - δ)

/-! ### Gap rows by base class -/

theorem gapRows_mono (ν : Measure ℝ) (b H : ℕ) {N N' : ℕ} (h : N ≤ N') :
    gapRows ν b H N ≤ gapRows ν b H N' := by
  unfold gapRows
  have hs : range N ⊆ range N' := Finset.range_mono h
  refine (sum_le_sum fun d _ =>
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => norm_nonneg _).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sum_nonneg fun _ _ => norm_nonneg _

/-- **From `N = (t+1)^P` to every `N`.**  A gap-row bound `O((H+1) N²/(t+1)²)` along
`N = (t+1)^P` gives a power saving `N^{2 - 2/P}` at every `N`, by monotonicity in `N`. -/
theorem gapRowPower_of_poly {b : ℕ} (P : ℕ) (hP : 2 ≤ P) (B : ℝ) (hB0 : 0 ≤ B)
    (hbound : ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ H : ℕ, H ≠ 0 → ∀ t : ℕ,
      gapRows ν b H ((t + 1) ^ P) * ((t : ℝ) + 1) ^ 2 ≤
        B * ((H : ℝ) + 1) * (((t + 1) ^ P : ℕ) : ℝ) ^ 2) :
    GapRowPower b := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hPne : (P : ℝ) ≠ 0 := hP0.ne'
  refine ⟨B * 2 ^ (2 * P), 2 / P, 1, by positivity, by positivity, ?_, fun ν hν H hH N => ?_⟩
  · rw [div_le_one hP0]; exact_mod_cast hP
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    rw [show gapRows ν b H 0 = 0 by simp [gapRows]]
    positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set x : ℝ := (N : ℝ) ^ ((1 : ℝ) / P) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by positivity)
  have hxP : x ^ P = N := by
    rw [hx, ← Real.rpow_mul_natCast (by positivity), one_div, inv_mul_cancel₀ hPne,
      Real.rpow_one]
  set s : ℕ := ⌈x⌉₊ with hs
  have hxs : x ≤ s := Nat.le_ceil x
  have hsx : (s : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ s := hx1.trans hxs
    exact_mod_cast this
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hNs : N ≤ s ^ P := by
    have : (N : ℝ) ≤ (s : ℝ) ^ P := by
      rw [← hxP]; exact pow_le_pow_left₀ (by linarith) hxs P
    exact_mod_cast this
  have hb := hbound ν hν H hH (s - 1)
  rw [show s - 1 + 1 = s by omega] at hb
  have hcs : ((s - 1 : ℕ) : ℝ) + 1 = s := by rw [Nat.cast_sub hs1]; push_cast; ring
  rw [hcs] at hb
  have hg : gapRows ν b H (s ^ P) ≤ B * ((H : ℝ) + 1) * (s : ℝ) ^ (2 * P - 2) := by
    have e : (((s ^ P : ℕ) : ℝ)) ^ 2 = (s : ℝ) ^ 2 * (s : ℝ) ^ (2 * P - 2) := by
      push_cast; rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e] at hb
    have h2 : gapRows ν b H (s ^ P) * (s : ℝ) ^ 2 ≤
        (B * ((H : ℝ) + 1) * (s : ℝ) ^ (2 * P - 2)) * (s : ℝ) ^ 2 := by
      refine hb.trans (le_of_eq ?_); ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hss : (s : ℝ) ^ (2 * P - 2) ≤ 2 ^ (2 * P) * (N : ℝ) ^ (2 - 2 / (P : ℝ)) := by
    have h2x : (s : ℝ) ≤ 2 * x := by linarith
    calc (s : ℝ) ^ (2 * P - 2) ≤ (2 * x) ^ (2 * P - 2) := pow_le_pow_left₀ hs0.le h2x _
      _ = 2 ^ (2 * P - 2) * x ^ (2 * P - 2) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * P) * x ^ (2 * P - 2) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * P) * (N : ℝ) ^ (2 - 2 / (P : ℝ)) := by
          congr 1
          rw [hx, ← Real.rpow_mul_natCast (by positivity)]
          congr 1
          rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have hH0 : (0 : ℝ) ≤ (H : ℝ) + 1 := by positivity
  calc gapRows ν b H N ≤ gapRows ν b H (s ^ P) := gapRows_mono ν b H hNs
    _ ≤ B * ((H : ℝ) + 1) * (s : ℝ) ^ (2 * P - 2) := hg
    _ ≤ B * ((H : ℝ) + 1) * (2 ^ (2 * P) * (N : ℝ) ^ (2 - 2 / (P : ℝ))) := by gcongr
    _ = B * 2 ^ (2 * P) * ((H : ℝ) + 1) ^ 1 * (N : ℝ) ^ (2 - 2 / (P : ℝ)) := by ring

theorem padicValNat_le_self' (p n : ℕ) [Fact p.Prime] : padicValNat p n ≤ n :=
  (padicValNat_le_nat_log n).trans (Nat.log_le_self _ _)

set_option maxHeartbeats 1600000 in
/-- The gap rows of an odd base divisible by 3 along `N = (t+1)^{Q+2}` (the computation inside
`ae_isNormal_three_dvd_twoMap`). -/
theorem gapRows_three_dvd_le {b : ℕ} (hb : 2 ≤ b) (h3 : 3 ∣ b) (h2 : ¬ 2 ∣ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ P : ℕ, 2 ≤ P ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ H : ℕ, H ≠ 0 →
      ∀ t : ℕ, gapRows ν b H ((t + 1) ^ P) * ((t : ℝ) + 1) ^ 2 ≤
        B * ((H : ℝ) + 1) * (((t + 1) ^ P : ℕ) : ℝ) ^ 2 := by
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
  set cb : ℕ := padicValNat 2 (b ^ 2 - 1) with hcb
  refine ⟨(cb : ℝ) + Q + 5 + C + 1, by positivity, Q + 2, by omega, fun ν hν H hH t => ?_⟩
  set c0 : ℕ := padicValNat 2 H + cb with hc0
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
      ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤ (X : ℝ) + N * Y := by
    intro d hd
    rw [mem_range] at hd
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
  have hsum : gapRows ν b H N ≤ N * ((X : ℝ) + N * Y) := by
    unfold gapRows
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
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
  have k2 : (N : ℝ) * X * r ^ 2 ≤ ((c0 : ℝ) + Q + 5) * ((N : ℝ) * N) := by
    calc (N : ℝ) * X * r ^ 2 ≤ (N : ℝ) * (((c0 : ℝ) + Q + 5) * r ^ Q) * r ^ 2 := by gcongr
      _ = ((c0 : ℝ) + Q + 5) * ((N : ℝ) * (r ^ Q * r ^ 2)) := by ring
      _ = ((c0 : ℝ) + Q + 5) * ((N : ℝ) * N) := by rw [hNr]
  have k3 : (N : ℝ) * N * Y * r ^ 2 ≤ C * ((N : ℝ) * N) := by
    calc (N : ℝ) * N * Y * r ^ 2 = (N : ℝ) * N * (Y * r ^ 2) := by ring
      _ ≤ (N : ℝ) * N * C := mul_le_mul_of_nonneg_left hYr (by positivity)
      _ = C * ((N : ℝ) * N) := by ring
  have hc0H : (c0 : ℝ) ≤ H + cb := by
    have := padicValNat_le_self' 2 H
    rw [hc0]; push_cast; exact_mod_cast (by omega : padicValNat 2 H + cb ≤ H + cb)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hNN : (0 : ℝ) ≤ (N : ℝ) * N := by positivity
  calc gapRows ν b H N * r ^ 2 ≤ N * ((X : ℝ) + N * Y) * r ^ 2 := by gcongr
    _ = (N : ℝ) * X * r ^ 2 + (N : ℝ) * N * Y * r ^ 2 := by ring
    _ ≤ ((c0 : ℝ) + Q + 5 + C) * ((N : ℝ) * N) := by nlinarith
    _ ≤ ((cb : ℝ) + Q + 5 + C + 1) * ((H : ℝ) + 1) * (N : ℝ) ^ 2 := by
        have : (c0 : ℝ) + Q + 5 + C ≤ ((cb : ℝ) + Q + 5 + C + 1) * ((H : ℝ) + 1) := by
          have hK : (0 : ℝ) ≤ (cb : ℝ) + Q + 5 + C := by positivity
          nlinarith
        nlinarith

set_option maxHeartbeats 1600000 in
/-- The gap rows of an even base prime to 3 along `N = (t+1)^10` (the computation inside
`ae_isNormal_two_dvd_twoMap`). -/
theorem gapRows_two_dvd_le {b : ℕ} (hb : 2 ≤ b) (h2 : 2 ∣ b) (h3 : ¬ 3 ∣ b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ P : ℕ, 2 ≤ P ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ H : ℕ, H ≠ 0 →
      ∀ t : ℕ, gapRows ν b H ((t + 1) ^ P) * ((t : ℝ) + 1) ^ 2 ≤
        B * ((H : ℝ) + 1) * (((t + 1) ^ P : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_nuHat_three_two
  set cb : ℕ := NormalNumbers.CantorLiouvilleAll.tb b with hcb
  refine ⟨4 * (cb : ℝ) + 64 * C + 46, by positivity, 10, by norm_num, fun ν hν H hH t => ?_⟩
  set c0 : ℕ := padicValNat 3 H + cb with hc0
  obtain ⟨N, hN⟩ : ∃ N, N = (t + 1) ^ 10 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (t + 1) ^ 8 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = (t + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  have hNlt : N < 2 ^ (10 * t + 1) := by
    have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    calc N = (t + 1) ^ 10 := hN
      _ ≤ (2 ^ t) ^ 10 := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (10 * t) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (10 * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set β : ℕ := c0 + 10 * t with hβdef
  set L : ℕ := 3 * t with hL
  set T : ℕ := β * L + M with hT
  set Y : ℝ := K0 / √((M : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) + β * (1 / 2 : ℝ) ^ L with hY
  have hrow : ∀ d ∈ range N, ∑ m ∈ range N,
      ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤ (T : ℝ) + N * Y := by
    intro d hd
    rw [mem_range] at hd
    have hne : b ^ (d + 1) - 1 ≠ 0 := by
      have : 2 ≤ b ^ (d + 1) := le_trans hb (Nat.le_self_pow (by omega) b)
      omega
    have hv3 := NormalNumbers.CantorLiouvilleAll.padicValNat_pow_sub_one_le hb h3
      (d := d + 1) (by omega)
    have hvd : padicValNat 3 (d + 1) ≤ 10 * t := by
      have h1 : 3 ^ padicValNat 3 (d + 1) ≤ d + 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h1' : 2 ^ padicValNat 3 (d + 1) ≤ 3 ^ padicValNat 3 (d + 1) :=
        Nat.pow_le_pow_left (by norm_num) _
      have h2' : 2 ^ padicValNat 3 (d + 1) < 2 ^ (10 * t + 1) := by omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2'
      omega
    have hβ : padicValNat 3 (H * (b ^ (d + 1) - 1)) ≤ β := by
      rw [padicValNat.mul hH hne, hβdef, hc0]; omega
    exact sum_nuHat_two_dvd_row_le hC0 hpt hν h2 h3 (mul_ne_zero hH hne) hβ N M K0 L
  have hsum : gapRows ν b H N ≤ N * ((T : ℝ) + N * Y) := by
    unfold gapRows
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hr0 : 0 < r := by linarith
  have hMr : (M : ℝ) = r ^ 8 := by rw [hM, hr]; push_cast; ring
  have hNr : (N : ℝ) = r ^ 8 * r ^ 2 := by rw [hN, hr]; push_cast; ring
  have hK0r : (K0 : ℝ) = r ^ 2 := by rw [hK0, hr]; push_cast; ring
  have hr8 : 1 ≤ r ^ 8 := one_le_pow₀ hr1
  have hβr : (β : ℝ) ≤ ((c0 : ℝ) + 10) * r := by
    rw [hβdef]; push_cast
    nlinarith [(Nat.cast_nonneg c0 : (0 : ℝ) ≤ c0)]
  have hTr : (T : ℝ) ≤ (3 * (c0 : ℝ) + 31) * r ^ 8 := by
    rw [hT, hL]; push_cast
    rw [hMr]
    have hr2 : r ^ 2 ≤ r ^ 8 := pow_le_pow_right₀ hr1 (by norm_num)
    have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
    have e1 : (β : ℝ) * (3 * t) ≤ ((c0 : ℝ) + 10) * r * (3 * r) :=
      mul_le_mul hβr (by linarith) (by positivity) (by positivity)
    nlinarith
  have hYr : Y * r ^ 2 ≤ (c0 : ℝ) + 64 * C + 11 := by
    have hs : r ^ 4 ≤ √((M : ℝ) + 1) := by
      rw [show r ^ 4 = √((r ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by rw [hMr]; nlinarith)
    have y1 : (K0 : ℝ) / √((M : ℝ) + 1) * r ^ 2 ≤ 1 := by
      rw [hK0r, div_mul_eq_mul_div, div_le_one (by positivity)]
      calc r ^ 2 * r ^ 2 = r ^ 4 := by ring
        _ ≤ _ := hs
    have y2 : 64 * C / ((K0 : ℝ) + 1) * r ^ 2 ≤ 64 * C := by
      rw [hK0r, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have y3 : (β : ℝ) * (1 / 2 : ℝ) ^ L * r ^ 2 ≤ (c0 : ℝ) + 10 := by
      have h8 : r ^ 3 ≤ (2 : ℝ) ^ L := by
        rw [hL, pow_mul]
        have : r ≤ (2 : ℝ) ^ t := by
          rw [hr]
          have : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
          exact_mod_cast this
        calc r ^ 3 ≤ ((2 : ℝ) ^ t) ^ 3 := pow_le_pow_left₀ hr0.le this 3
          _ = ((2 : ℝ) ^ 3) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h2L : (0 : ℝ) < 2 ^ L := by positivity
      rw [one_div_pow, mul_one_div, div_mul_eq_mul_div, div_le_iff₀ h2L]
      calc (β : ℝ) * r ^ 2 ≤ ((c0 : ℝ) + 10) * r * r ^ 2 :=
            mul_le_mul_of_nonneg_right hβr (by positivity)
        _ = ((c0 : ℝ) + 10) * r ^ 3 := by ring
        _ ≤ ((c0 : ℝ) + 10) * 2 ^ L := mul_le_mul_of_nonneg_left h8 (by positivity)
    have e : Y * r ^ 2 = (K0 : ℝ) / √((M : ℝ) + 1) * r ^ 2 +
        64 * C / ((K0 : ℝ) + 1) * r ^ 2 + (β : ℝ) * (1 / 2 : ℝ) ^ L * r ^ 2 := by
      rw [hY]; ring
    rw [e]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have k2 : (N : ℝ) * T * r ^ 2 ≤ (3 * (c0 : ℝ) + 31) * ((N : ℝ) * N) := by
    calc (N : ℝ) * T * r ^ 2 ≤ (N : ℝ) * ((3 * (c0 : ℝ) + 31) * r ^ 8) * r ^ 2 := by gcongr
      _ = (3 * (c0 : ℝ) + 31) * ((N : ℝ) * (r ^ 8 * r ^ 2)) := by ring
      _ = (3 * (c0 : ℝ) + 31) * ((N : ℝ) * N) := by rw [hNr]
  have k3 : (N : ℝ) * N * Y * r ^ 2 ≤ ((c0 : ℝ) + 64 * C + 11) * ((N : ℝ) * N) := by
    calc (N : ℝ) * N * Y * r ^ 2 = (N : ℝ) * N * (Y * r ^ 2) := by ring
      _ ≤ (N : ℝ) * N * ((c0 : ℝ) + 64 * C + 11) :=
          mul_le_mul_of_nonneg_left hYr (by positivity)
      _ = ((c0 : ℝ) + 64 * C + 11) * ((N : ℝ) * N) := by ring
  have hc0H : (c0 : ℝ) ≤ H + cb := by
    have := padicValNat_le_self' 3 H
    rw [hc0]; push_cast; exact_mod_cast (by omega : padicValNat 3 H + cb ≤ H + cb)
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hNN : (0 : ℝ) ≤ (N : ℝ) * N := by positivity
  calc gapRows ν b H N * r ^ 2 ≤ N * ((T : ℝ) + N * Y) * r ^ 2 := by gcongr
    _ = (N : ℝ) * T * r ^ 2 + (N : ℝ) * N * Y * r ^ 2 := by ring
    _ ≤ (4 * (c0 : ℝ) + 64 * C + 42) * ((N : ℝ) * N) := by nlinarith
    _ ≤ (4 * (cb : ℝ) + 64 * C + 46) * ((H : ℝ) + 1) * (N : ℝ) ^ 2 := by
        have : 4 * (c0 : ℝ) + 64 * C + 42 ≤ (4 * (cb : ℝ) + 64 * C + 46) * ((H : ℝ) + 1) := by
          have hK : (0 : ℝ) ≤ 4 * (cb : ℝ) + 64 * C + 42 := by positivity
          nlinarith
        nlinarith

/-- `2^{v_2 H} 3^{v_3 H} ≤ H`. -/
theorem two_three_part_le (H : ℕ) (hH : H ≠ 0) :
    2 ^ padicValNat 2 H * 3 ^ padicValNat 3 H ≤ H := by
  have hd : 2 ^ padicValNat 2 H * 3 ^ padicValNat 3 H ∣ H :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) pow_padicValNat_dvd
      pow_padicValNat_dvd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hH) hd

set_option maxHeartbeats 1600000 in
/-- The gap rows of a base prime to 6 along `N = (t+1)^27` (the computation inside
`secondMoment_coprime_le`). -/
theorem gapRows_coprime_le {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime b 6) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ P : ℕ, 2 ≤ P ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ H : ℕ, H ≠ 0 →
      ∀ t : ℕ, gapRows ν b H ((t + 1) ^ P) * ((t : ℝ) + 1) ^ 2 ≤
        B * ((H : ℝ) + 1) * (((t + 1) ^ P : ℕ) : ℝ) ^ 2 := by
  set cb : ℕ := 2 ^ (2 * padicValNat 2 (b ^ 2 - 1)) * 3 ^ (2 * padicValNat 3 (b ^ 2 - 1))
    with hcb
  refine ⟨2 ^ 16 * (729 * (cb : ℝ) + 1), by positivity, 27, by norm_num,
    fun ν hν H hH t => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (t + 1) ^ 27 := ⟨_, rfl⟩
  rw [← hN]
  have hL : N < 2 ^ (27 * t + 1) := by
    have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    calc N = (t + 1) ^ 27 := hN
      _ ≤ (2 ^ t) ^ 27 := Nat.pow_le_pow_left h1 27
      _ = 2 ^ (27 * t) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (27 * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨h6, hq⟩ := depth_bounds t
  generalize 27 * Nat.log 6 (t + 1) = q at h6 hq
  rw [← hN] at h6
  clear hN
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := Nat.cast_add_one_pos t
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun e => 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = coprimeC H b := ⟨_, rfl⟩
  have hrow : ∀ d, ∑ m ∈ range N,
      ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤
      (N : ℝ) * ((C * s (d + 1) : ℕ) + 1) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 := by
    intro d
    have hne : b ^ (d + 1) - 1 ≠ 0 := by
      have : 2 ≤ b ^ (d + 1) := le_trans hb (Nat.le_self_pow (by omega) b)
      omega
    have hK : H * (b ^ (d + 1) - 1) ≠ 0 := mul_ne_zero hH hne
    refine (sum_nuHat_coprime_pow_le_depth hν hb hcop hK h6 hq).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr ?_) 1) (Nat.cast_nonneg _)) (by norm_num))
      (pow_nonneg ht0.le 4)
    rw [hC, hs]
    exact smoothG_le hb hcop hH d
  have hsm : ∑ d ∈ range N, s (d + 1) ≤ (27 * t + 1) ^ 2 * N := by
    have := sum_smooth_part_le (27 * t) N hL
    rw [hs]
    rw [show Ioc 0 N = Ico (0 + 1) (N + 1) by
        rw [zero_add]; exact (Finset.Ico_add_one_add_one_eq_Ioc 0 N).symm,
      ← sum_Ico_add', ← range_eq_Ico] at this
    exact this
  have hsmR : ∑ d ∈ range N, ((s (d + 1) : ℕ) : ℝ) ≤ 729 * ((t : ℝ) + 1) ^ 2 * N := by
    have h' : ((∑ d ∈ range N, s (d + 1) : ℕ) : ℝ) ≤ (((27 * t + 1) ^ 2 * N : ℕ) : ℝ) := by
      exact_mod_cast hsm
    push_cast at h'
    refine h'.trans ?_
    have : ((27 : ℝ) * t + 1) ^ 2 ≤ 729 * ((t : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    gcongr
  have hCH : (C : ℝ) ≤ cb * H := by
    rw [hC, coprimeC, hcb]
    have := two_three_part_le H hH
    have e : 2 ^ (padicValNat 2 H + 2 * padicValNat 2 (b ^ 2 - 1)) *
        3 ^ (padicValNat 3 H + 2 * padicValNat 3 (b ^ 2 - 1)) =
        (2 ^ (2 * padicValNat 2 (b ^ 2 - 1)) * 3 ^ (2 * padicValNat 3 (b ^ 2 - 1))) *
          (2 ^ padicValNat 2 H * 3 ^ padicValNat 3 H) := by
      rw [pow_add, pow_add]; ring
    rw [e]
    exact_mod_cast Nat.mul_le_mul_left _ this
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hT : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hsum : gapRows ν b H N ≤ (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
      ((729 * (C : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 * N) := by
    unfold gapRows
    calc ∑ d ∈ range N, ∑ m ∈ range N,
          ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖
        ≤ ∑ d ∈ range N,
            (N : ℝ) * ((C * s (d + 1) : ℕ) + 1) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 :=
          sum_le_sum fun d _ => hrow d
      _ = (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
            ((C : ℝ) * ∑ d ∈ range N, ((s (d + 1) : ℕ) : ℝ) + N) := by
          have hterm : ∀ d, (N : ℝ) * (((C * s (d + 1) : ℕ) : ℝ) + 1) * 2 ^ 16 /
              ((t : ℝ) + 1) ^ 4 = (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
                ((C : ℝ) * ((s (d + 1) : ℕ) : ℝ) + 1) := by
            intro d; push_cast; ring
          simp_rw [hterm]
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
            ((C : ℝ) * (729 * ((t : ℝ) + 1) ^ 2 * N) + N) := by gcongr
      _ ≤ (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
            ((729 * (C : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 * N) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hT hN0]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hcb0 : (0 : ℝ) ≤ cb := Nat.cast_nonneg _
  calc gapRows ν b H N * ((t : ℝ) + 1) ^ 2
      ≤ (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
          ((729 * (C : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 * N) * ((t : ℝ) + 1) ^ 2 := by gcongr
    _ = 2 ^ 16 * (729 * (C : ℝ) + 1) * (N : ℝ) ^ 2 := by field_simp
    _ ≤ 2 ^ 16 * (729 * (cb : ℝ) + 1) * ((H : ℝ) + 1) * (N : ℝ) ^ 2 := by
        have : 729 * (C : ℝ) + 1 ≤ (729 * (cb : ℝ) + 1) * ((H : ℝ) + 1) := by nlinarith
        have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
        nlinarith

/-- **Leaf (bases prime to 6).**  From `sum_nuHat_coprime_pow_le_depth` at `N = (t+1)^27`
(the gap-row bound inside `secondMoment_coprime_le`), then monotonicity in `N`. -/
theorem gapRowPower_coprime {b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime b 6) : GapRowPower b := by
  obtain ⟨B, hB0, P, hP, hbd⟩ := gapRows_coprime_le hb hcop
  exact gapRowPower_of_poly P hP B hB0 hbd

/-- **Leaf (odd bases divisible by 3).**  From `sum_nuHat_three_dvd_row_le` with the pointwise
rate `exists_pointwise_nuHat_two_three`, as in `ae_isNormal_three_dvd_twoMap`. -/
theorem gapRowPower_three_dvd {b : ℕ} (hb : 2 ≤ b) (h3 : 3 ∣ b) (h2 : ¬ 2 ∣ b) :
    GapRowPower b := by
  obtain ⟨B, hB0, P, hP, hbd⟩ := gapRows_three_dvd_le hb h3 h2
  exact gapRowPower_of_poly P hP B hB0 hbd

/-- **Leaf (even bases prime to 3).**  From `sum_nuHat_two_dvd_row_le` with
`exists_pointwise_nuHat_three_two`, as in `ae_isNormal_two_dvd_twoMap`. -/
theorem gapRowPower_two_dvd {b : ℕ} (hb : 2 ≤ b) (h2 : 2 ∣ b) (h3 : ¬ 3 ∣ b) :
    GapRowPower b := by
  obtain ⟨B, hB0, P, hP, hbd⟩ := gapRows_two_dvd_le hb h2 h3
  exact gapRowPower_of_poly P hP B hB0 hbd

theorem rpow_two_sub_half (N : ℕ) : (N : ℝ) ^ (2 - 1 / 2 : ℝ) = N * √(N : ℝ) := by
  rw [show (2 - 1 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg _)
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

/-- The gap rows of `b = 2^i 3^j b'` (`i, j ≥ 1`, `b'` prime to 6) are `O(N^{3/2})`, through
the lattice exit bound with a twist that moves with `m`. -/
theorem gapRows_six_mul_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ i j b' : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ b' → ¬ 2 ∣ b' → ¬ 3 ∣ b' → ∀ H : ℕ, H ≠ 0 → ∀ N : ℕ,
      gapRows ν (2 ^ i * 3 ^ j * b') H N ≤
        N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H + padicValNat 2 H)) := by
  obtain ⟨M, hM0, hM⟩ := NormalNumbers.ConjecturePoolCollatzFourier.exists_uniform_axes_int
  refine ⟨M, hM0, fun ν hν i j b' hi hj hb' h2b' h3b' H hH N => ?_⟩
  set b : ℕ := 2 ^ i * 3 ^ j * b' with hb
  have h2b : 2 ∣ b := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
  have h3b : 3 ∣ b := Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
  have hb1 : 1 ≤ b := by
    have : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    simp only [hb]; exact Nat.mul_pos (by positivity) hb'
  have hhZ : (H : ℤ) ≠ 0 := by exact_mod_cast hH
  unfold gapRows
  calc ∑ d ∈ range N, ∑ m ∈ range N,
        ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖
      ≤ ∑ d ∈ range N, (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H +
          padicValNat 2 H)) := by
        refine Finset.sum_le_sum fun d _ => ?_
        set K : ℕ → ℤ := fun m => (H : ℤ) * ((b ^ (d + 1) - 1 : ℕ) : ℤ) * ((b' ^ m : ℕ) : ℤ)
          with hKdef
        have hne : b ^ (d + 1) - 1 ≠ 0 := by
          have : 2 ≤ b ^ (d + 1) := le_trans (Nat.le_of_dvd hb1 h2b |>.trans' (by norm_num))
            (Nat.le_self_pow (by omega) b)
          omega
        have hK : ∀ m, K m ≠ 0 := fun m =>
          mul_ne_zero (mul_ne_zero hhZ (by exact_mod_cast hne))
            (by exact_mod_cast pow_ne_zero _ (by omega))
        have hv2 : ∀ m, padicValNat 2 (K m).natAbs = padicValNat 2 H := fun m => by
          have := padicValNat_twist_six (p := 2) hhZ (d := d) (m := m) hb1 h2b hb' h2b'
          rw [Int.natAbs_natCast] at this
          exact this
        have hv3 : ∀ m, padicValNat 3 (K m).natAbs = padicValNat 3 H := fun m => by
          have := padicValNat_twist_six (p := 3) hhZ (d := d) (m := m) hb1 h3b hb' h3b'
          rw [Int.natAbs_natCast] at this
          exact this
        have hC : ∀ m n : ℕ, ∑ x ∈ Finset.range n, ‖nuHat ν ((K m : ℝ) * 2 ^ x)‖ ≤
            M + 2 * padicValNat 3 H := fun m n => by
          have := ((hM ν hν _ (hK m)).1 n)
          rwa [hv3] at this
        have hA : ∀ m n : ℕ, ∑ y ∈ Finset.range n, ‖nuHat ν ((K m : ℝ) * 3 ^ y)‖ ≤
            M + padicValNat 2 H := fun m n => by
          have := ((hM ν hν _ (hK m)).2 n)
          rwa [hv2] at this
        have hrow := NormalNumbers.ConjecturePoolCollatzFourier.sum_nuHat_int_fam_mixed_pow_le
          hν K hi hj hC hA N
        have hfreq : ∀ m, (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m) =
            (K m : ℝ) * 2 ^ (i * m) * 3 ^ (j * m) := fun m => by
          have h1 : 1 ≤ b ^ (d + 1) := Nat.one_le_pow _ _ hb1
          simp only [hKdef, hb]
          push_cast [h1]
          rw [pow_mul, pow_mul, mul_pow, mul_pow]
          ring
        simp_rw [hfreq]
        refine hrow.trans (le_of_eq ?_)
        ring
    _ = N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H + padicValNat 2 H)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Leaf (bases divisible by 6).**  From `sum_nuHat_int_fam_mixed_pow_le` (rows `O(√N)`), as
in `secondMoment_six_dvd_le`; here `δ = 1/2` directly. -/
theorem gapRowPower_six_dvd {b : ℕ} (hb : 2 ≤ b) (h2 : 2 ∣ b) (h3 : 3 ∣ b) :
    GapRowPower b := by
  obtain ⟨M, hM0, hM⟩ := gapRows_six_mul_le
  have hb0 : b ≠ 0 := by omega
  obtain ⟨i, c, hc2, hbc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 2 (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hbc; omega
  obtain ⟨j, b', hb'3, hcb'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 3 (by norm_num)
  have hb'0 : b' ≠ 0 := by rintro rfl; simp at hcb'; exact hc0 hcb'
  have hb'2 : ¬ 2 ∣ b' := fun h => hc2 (hcb' ▸ Dvd.dvd.mul_left h _)
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact absurd (hbc ▸ h2) (by simpa using hc2)
    · exact h0
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have h3b := h3
      rw [hbc, hcb', pow_zero, one_mul] at h3b
      exact absurd ((Nat.Coprime.dvd_mul_left
        (Nat.Coprime.pow_right i (by norm_num) : Nat.Coprime 3 (2 ^ i))).mp h3b) hb'3
    · exact h0
  have e : b = 2 ^ i * 3 ^ j * b' := by rw [hbc, hcb', mul_assoc]
  refine ⟨7 + 4 * M, 1 / 2, 1, by linarith, by norm_num, by norm_num, fun ν hν H hH N => ?_⟩
  rw [e]
  refine (hM ν hν i j b' hi hj (Nat.one_le_iff_ne_zero.mpr hb'0) hb'2 hb'3 H hH N).trans ?_
  rw [rpow_two_sub_half, pow_one]
  have hv2 : (padicValNat 2 H : ℝ) ≤ H := by exact_mod_cast padicValNat_le_self' 2 H
  have hv3 : (padicValNat 3 H : ℝ) ≤ H := by exact_mod_cast padicValNat_le_self' 3 H
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; simp
  have hs1 : 1 ≤ √(N : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast h0
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have key : 1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H + padicValNat 2 H) ≤
      (7 + 4 * M) * ((H : ℝ) + 1) * √(N : ℝ) := by
    have hv : (2 * M + 2 * padicValNat 3 H + padicValNat 2 H : ℝ) ≤ 2 * M + 3 * H := by linarith
    have t1 : 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H + padicValNat 2 H) ≤
        2 * √(N : ℝ) * (2 * M + 3 * H) := mul_le_mul_of_nonneg_left hv (by positivity)
    have t2 : 0 ≤ √(N : ℝ) * (6 + H + 4 * M * H) :=
      mul_nonneg hs0 (by have := mul_nonneg hM0 hH0; linarith)
    have e : (7 + 4 * M) * ((H : ℝ) + 1) * √(N : ℝ) =
        √(N : ℝ) + 2 * √(N : ℝ) * (2 * M + 3 * H) + √(N : ℝ) * (6 + H + 4 * M * H) := by ring
    rw [e]; linarith
  calc (N : ℝ) * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 H + padicValNat 2 H))
      ≤ N * ((7 + 4 * M) * ((H : ℝ) + 1) * √(N : ℝ)) := mul_le_mul_of_nonneg_left key hN0
    _ = (7 + 4 * M) * ((H : ℝ) + 1) * (N * √(N : ℝ)) := by ring

/-- Every base `b ≥ 2` has a power-saving gap-row bound. -/
theorem gapRowPower {b : ℕ} (hb : 2 ≤ b) : GapRowPower b := by
  by_cases h2 : 2 ∣ b
  · by_cases h3 : 3 ∣ b
    · exact gapRowPower_six_dvd hb h2 h3
    · exact gapRowPower_two_dvd hb h2 h3
  · by_cases h3 : 3 ∣ b
    · exact gapRowPower_three_dvd hb h3 h2
    · refine gapRowPower_coprime hb ?_
      rw [show (6 : ℕ) = 2 * 3 by norm_num]
      exact Nat.Coprime.mul_right
        ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2)))
        ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3)))

/-! ### The mirror measure -/

open NormalNumbers.DecayAeNormal in
/-- The second moment of an exponential sum with phases, against a two-map measure. -/
theorem secondMoment_affine_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ a : ℕ → ℝ)
    (N : ℕ) :
    ∫ y, ‖∑ k ∈ range N, ee (ξ k * y + a k)‖ ^ 2 ∂ν ≤
      ∑ n ∈ range N, ∑ m ∈ range N, ‖nuHat ν (ξ n - ξ m)‖ := by
  have : IsProbabilityMeasure ν := hν.1
  have hint : ∀ c ξ' : ℝ, Integrable (fun y => ee c * ee (ξ' * y)) ν := fun c ξ' =>
    (Integrable.of_bound ((measurable_ee.comp (measurable_const_mul ξ')).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => (norm_ee _).le)).const_mul _
  have hexp : ∀ y, ((‖∑ k ∈ range N, ee (ξ k * y + a k)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ range N, ∑ m ∈ range N, ee (a n - a m) * ee ((ξ n - ξ m) * y) := by
    intro y
    rw [sq_norm_sum_ee (fun k => ξ k * y + a k)]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [← ee_add]; congr 1; ring
  have hI : ((∫ y, ‖∑ k ∈ range N, ee (ξ k * y + a k)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ n ∈ range N, ∑ m ∈ range N, ee (a n - a m) * ∫ y, ee ((ξ n - ξ m) * y) ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint _ _]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => hint _ _]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_const_mul]
  have := congrArg Complex.re hI
  rw [Complex.ofReal_re] at this
  rw [this]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun m _ => le_of_eq ?_
  rw [norm_mul, norm_ee, one_mul, integral_ee_mul_eq_nuHat]

/-- `‖ν̂(ξ/3)‖ ≤ 2‖ν̂(2ξ)‖ + ‖ν̂(ξ)‖`, from the self-similarity at `2ξ`. -/
theorem norm_nuHat_div_three_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (ξ : ℝ) :
    ‖nuHat ν (ξ / 3)‖ ≤ 2 * ‖nuHat ν (2 * ξ)‖ + ‖nuHat ν ξ‖ := by
  have h := nuHat_selfSimilar hν (2 * ξ)
  rw [show 2 * ξ / 2 = ξ by ring, show 2 * ξ / 6 = ξ / 3 by ring] at h
  have hph : ‖Complex.exp (2 * Real.pi * Complex.I * ((ξ / 3 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hkey : (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((ξ / 3 : ℝ) : ℂ)) *
      nuHat ν (ξ / 3) = nuHat ν (2 * ξ) - (1 / 2 : ℂ) * nuHat ν ξ := by
    rw [h]; ring
  have hn := congrArg norm hkey
  rw [norm_mul, norm_mul, hph] at hn
  have h2 : ‖nuHat ν (2 * ξ) - (1 / 2 : ℂ) * nuHat ν ξ‖ ≤
      ‖nuHat ν (2 * ξ)‖ + (1 / 2) * ‖nuHat ν ξ‖ := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; norm_num
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [this] at hn
  linarith

/-- A gap frequency in normal form. -/
theorem norm_nuHat_gap_eq (ν : Measure ℝ) {b : ℕ} (hb : 1 ≤ b) (h : ℤ) (d m : ℕ) :
    ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ (m + 1 + d) - (b : ℝ) ^ m))‖ =
      ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ := by
  have h1 : 1 ≤ b ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hcast : (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ)) =
      (h.natAbs : ℝ) * ((b : ℝ) ^ (d + 1) - 1) := by
    push_cast [h1]; ring
  have hpow : (b : ℝ) ^ (m + 1 + d) - (b : ℝ) ^ m = ((b : ℝ) ^ (d + 1) - 1) * (b : ℝ) ^ m := by
    rw [show m + 1 + d = (d + 1) + m by ring, pow_add]; ring
  rw [hcast, hpow]
  rcases Int.natAbs_eq h with he | he
  · rw [he, Int.natAbs_natCast, Int.cast_natCast, mul_assoc]
  · rw [he, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, neg_mul,
      norm_nuHat_neg, mul_assoc]

open NormalNumbers.DecayAeNormal in
/-- **Leaf (the mirror's `/3` frequencies).**  For `μ = ν.map hMap`, the Weyl second moment is
controlled by the gap rows at twists `|h|` and `2|h|`. -/
theorem secondMoment_mirror_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 1 ≤ b)
    (h : ℤ) (hh : h ≠ 0) (L : ℕ) :
    ∫ x, ‖∑ k ∈ range L, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂(ν.map hMap) ≤
      L + 2 * (2 * gapRows ν b (2 * h.natAbs) L + gapRows ν b h.natAbs L) := by
  have hm : Measurable hMap := by unfold hMap; fun_prop
  have hcont : Continuous fun x : ℝ => ‖∑ k ∈ range L, ee (h * (b : ℝ) ^ k * x)‖ ^ 2 := by
    unfold ee; fun_prop
  rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have hrw : (fun y => ‖∑ k ∈ range L, ee (h * (b : ℝ) ^ k * hMap y)‖ ^ 2) =
      fun y => ‖∑ k ∈ range L, ee ((h * (b : ℝ) ^ k / 3) * y + h * (b : ℝ) ^ k / 3)‖ ^ 2 := by
    funext y
    have hk : ∀ k : ℕ, ee (h * (b : ℝ) ^ k * hMap y) =
        ee ((h * (b : ℝ) ^ k / 3) * y + h * (b : ℝ) ^ k / 3) := fun k => by
      unfold hMap; congr 1; ring
    simp only [hk]
  rw [hrw]
  refine (secondMoment_affine_le hν (fun k => h * (b : ℝ) ^ k / 3)
    (fun k => h * (b : ℝ) ^ k / 3) L).trans ?_
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * (b : ℝ) ^ n / 3 - h * (b : ℝ) ^ m / 3)‖
    with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← norm_nuHat_neg]; congr 2; ring
  have hdiag : ∀ n, f n n ≤ 1 := fun n => norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag L).trans ?_
  have hterm : ∀ d m, f (m + 1 + d) m ≤
      2 * ‖nuHat ν ((((2 * h.natAbs) * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ +
        ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ := by
    intro d m
    set X : ℝ := (h : ℝ) * ((b : ℝ) ^ (m + 1 + d) - (b : ℝ) ^ m) with hX
    have hfX : f (m + 1 + d) m = ‖nuHat ν (X / 3)‖ := by
      simp only [hfdef, hX]; congr 2; ring
    have h2X : ‖nuHat ν (2 * X)‖ =
        ‖nuHat ν ((((2 * h.natAbs) * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ := by
      have := norm_nuHat_gap_eq ν hb (2 * h) d m
      rw [show (2 * h).natAbs = 2 * h.natAbs by rw [Int.natAbs_mul]; rfl] at this
      rw [← this, hX]; congr 2; push_cast; ring
    rw [hfX, ← h2X, ← norm_nuHat_gap_eq ν hb h d m]
    exact norm_nuHat_div_three_le hν X
  unfold gapRows
  have hsum : ∑ d ∈ range L, ∑ m ∈ range L, f (m + 1 + d) m ≤
      2 * ∑ d ∈ range L, ∑ m ∈ range L,
          ‖nuHat ν ((((2 * h.natAbs) * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ +
        ∑ d ∈ range L, ∑ m ∈ range L,
          ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun m _ => hterm d m
  linarith

/-- **Leaf (Chebyshev).**  Large Weyl means of a mirror-measure point have probability
`O((|h|+1)^P L^{-δ} / η²)`. -/
theorem measure_weyl_large_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ C δ : ℝ, ∃ P : ℕ, 0 ≤ C ∧ 0 < δ ∧ ∀ μ : Measure ℝ, IsMirrorMeasure μ →
      ∀ h : ℤ, h ≠ 0 → ∀ L : ℕ, 1 ≤ L → ∀ η : ℝ, 0 < η →
        μ.real {x | η ≤ ‖QSpanCriterion.weylAvg b x h L‖} ≤
          C * ((h.natAbs : ℝ) + 1) ^ P * (L : ℝ) ^ (-δ) / η ^ 2 := by
  obtain ⟨C, δ, P, hC0, hδ, hδ1, hG⟩ := gapRowPower hb
  refine ⟨1 + (4 * 2 ^ P + 2) * C, δ, P, by positivity, hδ, ?_⟩
  rintro μ ⟨ν, hν, rfl⟩ h hh L hL η hη
  have : IsProbabilityMeasure ν := hν.1
  have hm : Measurable hMap := by unfold hMap; fun_prop
  haveI : IsProbabilityMeasure (ν.map hMap) := inferInstance
  set S : ℝ → ℝ := fun x =>
    ‖∑ k ∈ range L, NormalNumbers.DecayAeNormal.ee (h * (b : ℝ) ^ k * x)‖ ^ 2 with hS
  have hcont : Continuous S := by
    simp only [hS]; unfold NormalNumbers.DecayAeNormal.ee; fun_prop
  have hSb : ∀ x, S x ≤ (L : ℝ) ^ 2 := by
    intro x
    have := norm_sum_le (range L) fun k => NormalNumbers.DecayAeNormal.ee (h * (b : ℝ) ^ k * x)
    simp only [NormalNumbers.DecayAeNormal.norm_ee, sum_const, card_range, nsmul_eq_mul,
      mul_one] at this
    simp only [hS]
    gcongr
  have hS0 : ∀ x, 0 ≤ S x := fun x => by simp only [hS]; positivity
  have hint : Integrable S (ν.map hMap) :=
    Integrable.of_bound hcont.aestronglyMeasurable ((L : ℝ) ^ 2)
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hS0 x)]; exact hSb x)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsub : {x | η ≤ ‖QSpanCriterion.weylAvg b x h L‖} ⊆
      {x | η ^ 2 * (L : ℝ) ^ 2 ≤ S x} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have hw : ‖QSpanCriterion.weylAvg b x h L‖ =
        ‖∑ k ∈ range L, NormalNumbers.DecayAeNormal.ee (h * (b : ℝ) ^ k * x)‖ / L := by
      unfold QSpanCriterion.weylAvg
      rw [norm_div, Complex.norm_natCast]
    rw [hw, le_div_iff₀ hL0] at hx
    simp only [hS]
    have : 0 ≤ η * L := by positivity
    calc η ^ 2 * (L : ℝ) ^ 2 = (η * L) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ this hx 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hS0) hint
    (η ^ 2 * (L : ℝ) ^ 2)
  have hmono : (ν.map hMap).real {x | η ≤ ‖QSpanCriterion.weylAvg b x h L‖} ≤
      (ν.map hMap).real {x | η ^ 2 * (L : ℝ) ^ 2 ≤ S x} := measureReal_mono hsub
  have hmom := secondMoment_mirror_le hν (by omega : 1 ≤ b) h hh L
  set H : ℕ := h.natAbs with hHdef
  have hH : H ≠ 0 := Int.natAbs_ne_zero.mpr hh
  have hG1 := hG ν hν H hH L
  have hG2 := hG ν hν (2 * H) (by omega) L
  set u : ℝ := (L : ℝ) ^ (-δ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hpow : (L : ℝ) ^ (2 - δ) = (L : ℝ) ^ 2 * u := by
    rw [hu, sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_two]
  have hinv : 1 / (L : ℝ) ≤ u := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have := Real.rpow_le_rpow_of_exponent_le h1 (show -1 ≤ -δ by linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hH1 : (1 : ℝ) ≤ ((H : ℝ) + 1) ^ P := one_le_pow₀ (by linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)])
  have h2H : (((2 * H : ℕ) : ℝ) + 1) ^ P ≤ 2 ^ P * ((H : ℝ) + 1) ^ P := by
    rw [← mul_pow]
    gcongr
    push_cast; linarith [(Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  -- the integral bound
  have hI : ∫ x, S x ∂(ν.map hMap) ≤ (L : ℝ) ^ 2 * ((1 + (4 * 2 ^ P + 2) * C) *
      ((H : ℝ) + 1) ^ P * u) := by
    refine hmom.trans ?_
    rw [hpow] at hG1 hG2
    have hLu : (L : ℝ) ≤ (L : ℝ) ^ 2 * u := by
      have : (L : ℝ) * (1 / L) = 1 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_left hinv (sq_nonneg (L : ℝ))]
    have hCu : 0 ≤ C * ((L : ℝ) ^ 2 * u) := by positivity
    have a2 : gapRows ν b (2 * H) L ≤ 2 ^ P * ((H : ℝ) + 1) ^ P * (C * ((L : ℝ) ^ 2 * u)) := by
      calc gapRows ν b (2 * H) L ≤ C * (((2 * H : ℕ) : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u) := hG2
        _ = (((2 * H : ℕ) : ℝ) + 1) ^ P * (C * ((L : ℝ) ^ 2 * u)) := by ring
        _ ≤ (2 ^ P * ((H : ℝ) + 1) ^ P) * (C * ((L : ℝ) ^ 2 * u)) :=
            mul_le_mul_of_nonneg_right h2H hCu
        _ = 2 ^ P * ((H : ℝ) + 1) ^ P * (C * ((L : ℝ) ^ 2 * u)) := by ring
    have a1 : gapRows ν b H L ≤ ((H : ℝ) + 1) ^ P * (C * ((L : ℝ) ^ 2 * u)) :=
      hG1.trans (le_of_eq (by ring))
    have hX : 0 ≤ ((H : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u) := by positivity
    have hLu' : (L : ℝ) ≤ ((H : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u) := by
      have : (L : ℝ) ^ 2 * u ≤ ((H : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u) :=
        le_mul_of_one_le_left (by positivity) hH1
      linarith
    have : (L : ℝ) + 2 * (2 * gapRows ν b (2 * H) L + gapRows ν b H L) ≤
        ((H : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u) +
          (4 * 2 ^ P + 2) * C * (((H : ℝ) + 1) ^ P * ((L : ℝ) ^ 2 * u)) := by
      nlinarith
    refine this.trans (le_of_eq ?_)
    ring
  have hL2 : (0 : ℝ) < η ^ 2 * (L : ℝ) ^ 2 := by positivity
  have hB : (ν.map hMap).real {x | η ^ 2 * (L : ℝ) ^ 2 ≤ S x} ≤
      ((1 + (4 * 2 ^ P + 2) * C) * ((H : ℝ) + 1) ^ P * u) / η ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := hmark.trans hI
    nlinarith
  exact hmono.trans hB

/-! ### Integers -/

/-- **Leaf (integer Weyl means with a rate).**  The share of odd `N < 2^K` whose mirror has a
Weyl mean `≥ η` at frequency `h` is `O((|h|+1)^P L^{-δ}/η²) + 3^n (2/3)^K`, once the depth-`n`
valuation cells are fine enough for the Lipschitz constant. -/
theorem collatz_mirror_weyl_rate {b : ℕ} (hb : 2 ≤ b) :
    ∃ C δ : ℝ, ∃ P : ℕ, 0 ≤ C ∧ 0 < δ ∧ ∀ h : ℤ, h ≠ 0 → ∀ L n K : ℕ, 1 ≤ L → 1 ≤ K →
      ∀ η : ℝ, 0 < η → 2 * Real.pi * |(h : ℝ)| * (b : ℝ) ^ L / 3 ^ (n + 1) ≤ η / 2 →
        (((Finset.range (2 ^ K)).filter fun N : ℕ =>
            Odd N ∧ η ≤ ‖QSpanCriterion.weylAvg b (mirrorNat N) h L‖).card : ℝ) / 2 ^ (K - 1) ≤
          C * ((h.natAbs : ℝ) + 1) ^ P * (L : ℝ) ^ (-δ) / η ^ 2 + 3 ^ n * (2 / 3 : ℝ) ^ K := by
  obtain ⟨C, δ, P, hC0, hδ, hW⟩ := measure_weyl_large_le hb
  refine ⟨4 * C, δ, P, by positivity, hδ, fun h hh L n K hL hK η hη hlip => ?_⟩
  obtain ⟨ν, hν⟩ := exists_twoMapMeasure
  have : IsProbabilityMeasure ν := hν.1
  have hm : Measurable hMap := by unfold hMap; fun_prop
  haveI : IsProbabilityMeasure (ν.map hMap) := inferInstance
  have hμ : IsMirrorMeasure (ν.map hMap) := ⟨ν, hν, rfl⟩
  have h1 := share_weyl_bad_le hμ b (by omega) h L n K hK hlip
  have h2 := hW _ hμ h hh L hL (η / 2) (by positivity)
  have h3 := longMass_le n K
  refine h1.trans ((add_le_add h2 h3).trans (le_of_eq ?_))
  field_simp
  ring

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Headline (frozen, lap 20).**  Collatz mirrors of almost all integers are normal at
logarithmic scale with a power rate: for every base `b ≥ 2` and block `w` there are `γ > 0`, `C`
and `K₀` such that for every `L ≥ 1` and `K ≥ K₀ + 4⌈log₃ b⌉L`, at most a `C L^{-γ}` share of odd
`N < 2^K` have the first `L` base-`b` digits of `mirrorNat N` not `C L^{-γ}`-balanced on `w`. -/
@[blueprint (title := "Collatz mirrors of almost all integers are normal at logarithmic scale, with a power rate")]
theorem collatz_mirror_normal_log_rate (b : ℕ) (hb : 2 ≤ b) (w : List ℕ) (hw : w ≠ [])
    (hwb : ∀ d ∈ w, d < b) :
    ∃ γ C : ℝ, 0 < γ ∧ ∃ K₀ : ℕ, ∀ L K : ℕ, 1 ≤ L → K₀ + 4 * Nat.clog 3 b * L ≤ K →
      (((Finset.range (2 ^ K)).filter fun N : ℕ => Odd N ∧
          ¬ BalancedAt b w (C * (L : ℝ) ^ (-γ)) L (Int.fract (mirrorNat N))).card : ℝ) /
          2 ^ (K - 1) ≤ C * (L : ℝ) ^ (-γ) := by
  obtain ⟨C₁, δ, P, hC₁, hδ, hW⟩ := collatz_mirror_weyl_rate hb
  obtain ⟨D, hD⟩ := exists_pow_mul_geom_le 1 (r := 8 / 9) (by norm_num) (by norm_num)
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  set δ₀ : ℝ := min δ 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ one_pos
  have hδ₀1 : δ₀ ≤ 1 := min_le_right _ _
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  set a : ℝ := δ₀ / (2 * (3 * P + 12)) with ha
  have ha0 : 0 < a := by positivity
  have haP : a * (3 * P + 12) = δ₀ / 2 := by rw [ha]; field_simp
  have ha7 : 7 * a ≤ 1 := by
    have : 7 * a * (3 * P + 12) ≤ 1 * (3 * P + 12) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  set Cw : ℝ := (w.length : ℝ) + 5 with hCw
  set Cs : ℝ := 2 * 3 ^ P * C₁ + 2 * D with hCs
  have hCw0 : 0 ≤ Cw := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨a, Cw + Cs, ha0, 12, fun L K hL hK => ?_⟩
  set c := Nat.clog 3 b with hc
  have hc1 : 1 ≤ c := Nat.clog_pos (by norm_num) (by omega)
  have hb3 : (b : ℝ) ≤ 3 ^ c := by exact_mod_cast Nat.le_pow_clog (by norm_num) b
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set u : ℝ := (L : ℝ) ^ a with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hLR ha0.le
  have hu0 : 0 < u := by linarith
  have hupow : ∀ j : ℕ, u ^ j = (L : ℝ) ^ (a * j) := fun j => by
    rw [hu, Real.rpow_mul_natCast hL0.le]
  have hu7 : u ^ 7 ≤ L := by
    rw [hupow]
    calc (L : ℝ) ^ (a * ((7 : ℕ) : ℝ)) ≤ (L : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hLR (by push_cast; linarith)
      _ = L := Real.rpow_one _
  have hu4 : u ^ 4 ≤ L := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu7
  have huL : u ≤ L := le_trans (by simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 4 by norm_num)) hu4
  have hneg : (L : ℝ) ^ (-a) = 1 / u := by rw [Real.rpow_neg hL0.le, one_div]
  -- the big power: `u^{3P+12} L^{-δ} ≤ 1`
  have hbig : u ^ (3 * P + 12) * (L : ℝ) ^ (-δ) ≤ 1 := by
    rw [hupow]
    push_cast
    rw [haP, ← Real.rpow_add hL0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hLR (by linarith)
  -- parameters
  set H : ℕ := ⌈u ^ 3⌉₊ with hHdef
  have hH1 : u ^ 3 ≤ H := Nat.le_ceil _
  have hH2 : (H : ℝ) < u ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have hHle : (H : ℝ) ≤ 2 * u ^ 3 := by linarith
  have hH1' : ((H : ℝ) + 1) ≤ 3 * u ^ 3 := by linarith
  set δ' : ℝ := 1 / (2 * u) with hδ'def
  have hδ'0 : 0 < δ' := by positivity
  have hδ'2 : δ' ≤ 1 / 2 := by
    rw [hδ'def]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set η : ℝ := 1 / u ^ 4 with hηdef
  have hη : 0 < η := by positivity
  set m : ℕ := Nat.log 3 L + 4 with hm
  set n : ℕ := c * L + m with hn
  have hlog3 : 3 * Nat.log 3 L ≤ L := by
    have h1 : ∀ j : ℕ, 3 * j ≤ 3 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; norm_num
        · have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ]; omega
    exact (h1 _).trans (Nat.pow_log_le_self 3 (by omega))
  have hcL : L ≤ c * L := Nat.le_mul_of_pos_left L hc1
  have hK' : 12 + 4 * (c * L) ≤ K := by
    have e : 4 * c * L = 4 * (c * L) := by ring
    rw [← e]; exact hK
  have h3n : 3 * n ≤ K := by
    rw [hn, hm]
    generalize c * L = cL at hcL hK' ⊢
    omega
  have hnL : L ≤ n := by
    rw [hn]
    generalize c * L = cL at hcL ⊢
    omega
  have hK1 : 1 ≤ K := by omega
  -- the long-word term
  have hlong : (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ K ≤ (8 / 9 : ℝ) ^ L := by
    calc (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ K ≤ (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ (3 * n) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3n)
            (by positivity)
      _ = (8 / 9 : ℝ) ^ n := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ (8 / 9 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hnL
  -- the cells are fine enough for every `k ≤ H`
  have hlip : ∀ k ∈ Icc 1 H,
      2 * Real.pi * |((k : ℤ) : ℝ)| * (b : ℝ) ^ L / 3 ^ (n + 1) ≤ η / 2 := by
    intro k hk
    have hkH : (k : ℝ) ≤ H := by exact_mod_cast (mem_Icc.mp hk).2
    have hbL : (b : ℝ) ^ L ≤ (3 : ℝ) ^ (c * L) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hb3 L
    have h3m : (81 : ℝ) * L < 3 ^ (m + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) L
      have h' : (L : ℝ) < 3 ^ (Nat.log 3 L + 1) := by exact_mod_cast this
      rw [hm, show Nat.log 3 L + 4 + 1 = (Nat.log 3 L + 1) + 4 by ring, pow_add]
      nlinarith
    have hpow : (3 : ℝ) ^ (n + 1) = 3 ^ (c * L) * 3 ^ (m + 1) := by
      rw [hn, ← pow_add]; ring_nf
    have hpi : Real.pi < 4 := Real.pi_lt_four
    rw [div_le_iff₀ (by positivity), hpow]
    have habs : |((k : ℤ) : ℝ)| = k := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg k)
    rw [habs]
    -- `2π k b^L ≤ (η/2) 3^{cL} 3^{m+1}`
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : 2 * Real.pi * (k : ℝ) * (b : ℝ) ^ L ≤ 2 * Real.pi * (k : ℝ) * 3 ^ (c * L) := by
      gcongr
    have e2 : 2 * Real.pi * (k : ℝ) ≤ η / 2 * (81 * L) := by
      have hk2 : (k : ℝ) ≤ 2 * u ^ 3 := hkH.trans hHle
      have hu4p : 0 < u ^ 4 := by positivity
      have f1 : 2 * Real.pi * (k : ℝ) ≤ 2 * Real.pi * (2 * u ^ 3) :=
        mul_le_mul_of_nonneg_left hk2 (by positivity)
      have f2 : 2 * Real.pi * (2 * u ^ 3) ≤ 8 * (2 * u ^ 3) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have f3 : 16 * u ^ 3 ≤ η / 2 * (81 * L) := by
        rw [hηdef, show 1 / u ^ 4 / 2 * (81 * (L : ℝ)) = 81 * L / (2 * u ^ 4) by ring,
          le_div_iff₀ (by positivity)]
        have : 16 * u ^ 3 * (2 * u ^ 4) = 32 * u ^ 7 := by ring
        rw [this]; linarith
      linarith
    have h3c : (0 : ℝ) < 3 ^ (c * L) := by positivity
    calc 2 * Real.pi * (k : ℝ) * (b : ℝ) ^ L ≤ 2 * Real.pi * (k : ℝ) * 3 ^ (c * L) := e1
      _ ≤ η / 2 * (81 * L) * 3 ^ (c * L) := mul_le_mul_of_nonneg_right e2 h3c.le
      _ = η / 2 * 3 ^ (c * L) * (81 * L) := by ring
      _ ≤ η / 2 * 3 ^ (c * L) * 3 ^ (m + 1) :=
          mul_le_mul_of_nonneg_left h3m.le (by positivity)
      _ = η / 2 * (3 ^ (c * L) * 3 ^ (m + 1)) := by ring
  -- each frequency's bad set
  set badk : ℕ → Finset ℕ := fun k => (Finset.range (2 ^ K)).filter
    (fun N => Odd N ∧ η ≤ ‖QSpanCriterion.weylAvg b (mirrorNat N) (k : ℤ) L‖) with hbadk
  have hpos : (0 : ℝ) < 2 ^ (K - 1) := by positivity
  have hbadk_le : ∀ k ∈ Icc 1 H, ((badk k).card : ℝ) / 2 ^ (K - 1) ≤
      C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) + (8 / 9 : ℝ) ^ L := by
    intro k hk
    have hk0 : (k : ℤ) ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    have h1 := hW (k : ℤ) hk0 L n K hL hK1 η hη (hlip k hk)
    refine h1.trans (add_le_add ?_ hlong)
    have hkH : ((((k : ℤ).natAbs : ℕ) : ℝ) + 1) ≤ 3 * u ^ 3 := by
      have : (((k : ℤ).natAbs : ℕ) : ℝ) = k := by simp
      rw [this]
      have := (mem_Icc.mp hk).2
      have : (k : ℝ) ≤ H := by exact_mod_cast this
      linarith
    have hη2 : 1 / η ^ 2 = u ^ 8 := by
      rw [hηdef, one_div_pow, one_div_one_div, ← pow_mul]
    have hLd : 0 ≤ (L : ℝ) ^ (-δ) := Real.rpow_nonneg hL0.le _
    calc C₁ * ((((k : ℤ).natAbs : ℕ) : ℝ) + 1) ^ P * (L : ℝ) ^ (-δ) / η ^ 2
        = C₁ * ((((k : ℤ).natAbs : ℕ) : ℝ) + 1) ^ P * (L : ℝ) ^ (-δ) * (1 / η ^ 2) := by ring
      _ ≤ C₁ * (3 * u ^ 3) ^ P * (L : ℝ) ^ (-δ) * u ^ 8 := by
          rw [hη2]; gcongr
      _ = C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) := by
          rw [mul_pow, ← pow_mul, pow_add]; ring
  -- the union bound
  set Dset := (Finset.range (2 ^ K)).filter
    (fun N => Odd N ∧ ¬ BalancedAt b w ((Cw + Cs) * (L : ℝ) ^ (-a)) L
      (Int.fract (mirrorNat N))) with hDset
  have hDsub : Dset ⊆ (Icc 1 H).biUnion badk := by
    intro N hN
    simp only [hDset, mem_filter] at hN
    obtain ⟨hNr, hNo, hNb⟩ := hN
    by_contra hcon
    apply hNb
    have hgood : ∀ k ∈ Icc 1 H, ‖QSpanCriterion.weylAvg b (mirrorNat N) (k : ℤ) L‖ ≤ η := by
      intro k hkm
      by_contra hk'
      apply hcon
      rw [mem_biUnion]
      exact ⟨k, hkm, by simp only [hbadk, mem_filter]; exact ⟨hNr, hNo, by linarith⟩⟩
    have hx0 : 0 ≤ mirrorNat N := le_trans (by norm_num) (mirror_ge_one_third (vals N))
    have hx1 : mirrorNat N < 1 :=
      lt_of_le_of_lt (mirror_le_two_fifths (vals N) (vals_pos N hNo)) (by norm_num)
    have hfr : Int.fract (mirrorNat N) = mirrorNat N := Int.fract_eq_self.mpr ⟨hx0, hx1⟩
    unfold BalancedAt
    rw [hfr]
    have herr := balanced_err_le b hb w hw hwb (mirrorNat N) hx0 hx1 L H (by omega) hδ'0 hδ'2
      hgood
    have e1 : (w.length : ℝ) / L ≤ (w.length : ℝ) / u :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hu0 huL
    have e2 : 2 * δ' = 1 / u := by rw [hδ'def]; ring
    have e3 : 1 / (4 * δ' ^ 2 * ((H : ℝ) + 1)) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by positivity) hu0, one_mul, one_mul]
      have hd : 4 * δ' ^ 2 * u ^ 2 = 1 := by
        rw [hδ'def]; first | (field_simp; done) | (field_simp; ring)
      calc u = 4 * δ' ^ 2 * u ^ 3 := by
            rw [show 4 * δ' ^ 2 * u ^ 3 = (4 * δ' ^ 2 * u ^ 2) * u by ring, hd, one_mul]
        _ ≤ 4 * δ' ^ 2 * ((H : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e4 : (H : ℝ) * η ≤ 2 / u := by
      rw [hηdef, mul_one_div, div_le_div_iff₀ (by positivity) hu0]
      calc (H : ℝ) * u ≤ 2 * u ^ 3 * u := mul_le_mul_of_nonneg_right hHle hu0.le
        _ = 2 * u ^ 4 := by ring
    have hfin : (w.length : ℝ) / u + 1 / u + 1 / u + 2 / u < (Cw + Cs) * (L : ℝ) ^ (-a) := by
      have l1 : (w.length : ℝ) / u + 1 / u + 1 / u + 2 / u = ((w.length : ℝ) + 4) / u := by ring
      have r1 : (Cw + Cs) * (1 / u) = (Cw + Cs) / u := by ring
      rw [hneg, l1, r1]
      exact (div_lt_div_iff_of_pos_right hu0).mpr (by rw [hCw]; linarith)
    linarith
  have hDcard : (Dset.card : ℝ) / 2 ^ (K - 1) ≤ (Cw + Cs) * (L : ℝ) ^ (-a) := by
    have hsum : (Dset.card : ℝ) / 2 ^ (K - 1) ≤
        ∑ k ∈ Icc 1 H, ((badk k).card : ℝ) / 2 ^ (K - 1) := by
      rw [← sum_div]
      gcongr
      calc (Dset.card : ℝ) ≤ ((Icc 1 H).biUnion badk).card := by exact_mod_cast card_le_card hDsub
        _ ≤ ∑ k ∈ Icc 1 H, ((badk k).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine hsum.trans ?_
    refine (sum_le_sum hbadk_le).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    -- `H (A + B) ≤ (Cw + Cs)/u`
    rw [hneg]
    have hLd : 0 ≤ (L : ℝ) ^ (-δ) := Real.rpow_nonneg hL0.le _
    have hA : (H : ℝ) * (C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ)) ≤ 2 * 3 ^ P * C₁ / u := by
      have hX0 : 0 ≤ C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) := by positivity
      have hC3 : 0 ≤ 2 * 3 ^ P * C₁ := by positivity
      have hcore : u ^ 3 * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) ≤ 1 / u := by
        rw [le_div_iff₀ hu0]
        calc u ^ 3 * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) * u
            = u ^ (3 * P + 12) * (L : ℝ) ^ (-δ) := by ring
          _ ≤ 1 := hbig
      calc (H : ℝ) * (C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ))
          ≤ 2 * u ^ 3 * (C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_right hHle hX0
        _ = 2 * 3 ^ P * C₁ * (u ^ 3 * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ)) := by ring
        _ ≤ 2 * 3 ^ P * C₁ * (1 / u) := mul_le_mul_of_nonneg_left hcore hC3
        _ = 2 * 3 ^ P * C₁ / u := by ring
    have hB : (H : ℝ) * (8 / 9 : ℝ) ^ L ≤ 2 * D / u := by
      rw [le_div_iff₀ hu0]
      have h89 : 0 ≤ (8 / 9 : ℝ) ^ L := by positivity
      have hDL := hD L
      simp only [pow_one] at hDL
      have hHu : (H : ℝ) * u ≤ 2 * u ^ 4 := by
        calc (H : ℝ) * u ≤ 2 * u ^ 3 * u := mul_le_mul_of_nonneg_right hHle hu0.le
          _ = 2 * u ^ 4 := by ring
      calc (H : ℝ) * (8 / 9 : ℝ) ^ L * u = ((H : ℝ) * u) * (8 / 9 : ℝ) ^ L := by ring
        _ ≤ (2 * u ^ 4) * (8 / 9 : ℝ) ^ L := mul_le_mul_of_nonneg_right hHu h89
        _ ≤ (2 * ((L : ℝ) + 1)) * (8 / 9 : ℝ) ^ L :=
            mul_le_mul_of_nonneg_right (by linarith) h89
        _ = 2 * (((L : ℝ) + 1) * (8 / 9 : ℝ) ^ L) := by ring
        _ ≤ 2 * D := by linarith
    have : (H : ℝ) * (C₁ * 3 ^ P * u ^ (3 * P + 8) * (L : ℝ) ^ (-δ) + (8 / 9 : ℝ) ^ L) ≤
        Cs / u := by
      rw [hCs, add_div, mul_add]
      exact add_le_add hA hB
    refine this.trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hu0.le
  exact hDcard

end NormalNumbers.CollatzMirror
