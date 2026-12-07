/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeDvdNormal
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Almost every point of a two-map measure is normal in every even base prime to 3

Lane G, lap 13.

* **Pointwise bound on the twisted `2^x` axis** (`exists_pointwise_nuHat_twist`): for `3 ∤ c` and
  any cut `K₀`, `‖ν̂(c 2^x)‖ ≤ K₀/√(x+1) + 64C/(K₀+1)`, one `C` for every twist.  The levels
  `k < K₀` of the path expansion are binomial (`choose_div_two_pow_le`), the levels `k ≥ K₀` are
  bounded by the uniform level majorant `unifLevel C k ≤ 32C/(k+1)²`.
* **The `3`-adic lift** (`lift_iter`, `exists_pointwise_nuHat_three_two`): from
  `‖ν̂(c 3^{s+1} 2^{x+1})‖ ≤ ½‖ν̂(c 3^{s+1} 2^x)‖ + ½‖ν̂(c 3^s 2^x)‖`, each factor `3` shifts `x` by
  `L` at the cost `2^{-L}`.
* **DEL** along `(t+1)^{10}` with `K₀ = (t+1)²`, cut `M = (t+1)^8`, `L = 3t`; every parameter is a
  polynomial in `t`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.DecayAeNormal (ee)
open NormalNumbers.ConjecturePoolCollatzFourier

/-- Telescoping: `Σ_{K ≤ k < n} 1/(k+1)² ≤ 2/(K+1)`. -/
theorem sum_Ico_inv_succ_sq_le (K : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Ico K n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((K : ℝ) + 1) := by
  have key : ∀ n : ℕ, K ≤ n →
      ∑ k ∈ Ico K n, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 / ((K : ℝ) + 1) - 2 / ((n : ℝ) + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hKn ih =>
      rw [sum_Ico_succ_top hKn]
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hstep : 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / ((n : ℝ) + 1) - 2 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  intro n
  rcases le_or_gt K n with h | h
  · have hn0 : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
    linarith [key n h]
  · rw [Ico_eq_empty (by omega), sum_empty]; positivity

/-- **Pointwise bound on the twisted `2^x` axis, one constant for every twist `3 ∤ c`.** -/
theorem exists_pointwise_nuHat_twist : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ c : ℕ, ¬ 3 ∣ c → ∀ x K0 : ℕ,
      ‖nuHat ν ((c : ℝ) * 2 ^ x)‖ ≤ K0 / √((x : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) := by
  obtain ⟨C, hC, hW⟩ := exists_uniform_cosW
  refine ⟨C, hC, fun ν hν c hc x K0 => ?_⟩
  have hlev : ∀ k, ‖pathC c x 0 k‖ ≤ 32 * C * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k
    have hs := sum_norm_pathC_le_of_pairW_le (c := c) (k := k) (s := k / 2) (by omega)
      (fun m => (pairW_le_cosW c (k / 2) m).trans (hW c hc (k / 2) m)) (x + 1)
    have h1 : ‖pathC c x 0 k‖ ≤ ∑ y ∈ range (x + 1), ‖pathC c y 0 k‖ :=
      single_le_sum (f := fun y => ‖pathC c y 0 k‖) (fun _ _ => norm_nonneg _)
        (mem_range.mpr (Nat.lt_succ_self x))
    have h2 := inv_max_half_sq_le k
    push_cast at h2
    calc ‖pathC c x 0 k‖ ≤ 2 * (C / ((max (k / 2) 1 : ℕ) : ℝ) ^ 2) := h1.trans hs
      _ = 2 * C * (1 / ((max (k / 2) 1 : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ 2 * C * (16 * (1 / ((k : ℝ) + 1) ^ 2)) := by
          gcongr; push_cast; exact h2
      _ = 32 * C * (1 / ((k : ℝ) + 1) ^ 2) := by ring
  have hbin : ∀ k, ‖pathC c x 0 k‖ ≤ 1 / √((x : ℝ) + 1) := by
    intro k
    have h1 := norm_pathC_le c x 0 k (Nat.zero_le k)
    rw [Nat.sub_zero] at h1
    refine h1.trans (le_of_eq_of_le ?_ (BinomialLocal.choose_div_two_pow_le x k))
    rw [one_div_pow]; ring
  refine (norm_nuHat_twist_le hν c x).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (x + 1)) (· < K0)]
  gcongr
  · calc ∑ k ∈ (range (x + 1)).filter (· < K0), ‖pathC c x 0 k‖
        ≤ ∑ k ∈ (range (x + 1)).filter (· < K0), 1 / √((x : ℝ) + 1) := sum_le_sum fun k _ => hbin k
      _ = ((range (x + 1)).filter (· < K0)).card * (1 / √((x : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (K0 : ℝ) * (1 / √((x : ℝ) + 1)) := by
          gcongr
          have : ((range (x + 1)).filter (· < K0)).card ≤ K0 := by
            calc ((range (x + 1)).filter (· < K0)).card ≤ (range K0).card :=
                  card_le_card fun m hm => by simp only [mem_filter, mem_range] at hm ⊢; omega
              _ = K0 := card_range K0
          exact_mod_cast this
      _ = K0 / √((x : ℝ) + 1) := by ring
  · calc ∑ k ∈ (range (x + 1)).filter (fun k => ¬ k < K0), ‖pathC c x 0 k‖
        ≤ ∑ k ∈ Ico K0 (x + 1), 32 * C * (1 / ((k : ℝ) + 1) ^ 2) := by
          refine (sum_le_sum fun k _ => hlev k).trans ?_
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
          simp only [mem_filter, mem_range] at hk
          simp only [mem_Ico]; omega
      _ = 32 * C * ∑ k ∈ Ico K0 (x + 1), 1 / ((k : ℝ) + 1) ^ 2 := by rw [mul_sum]
      _ ≤ 32 * C * (2 / ((K0 : ℝ) + 1)) := by gcongr; exact sum_Ico_inv_succ_sq_le K0 (x + 1)
      _ = 64 * C / ((K0 : ℝ) + 1) := by ring

/-- **Iterated half-step.**  If `a(x+1) ≤ a(x)/2 + b(x)/2`, `a ≤ 1`, and `b ≤ B` on `[x-n, x)`,
then `a(x) ≤ 2^{-n} + B`. -/
theorem lift_iter {a b : ℕ → ℝ} (ha1 : ∀ x, a x ≤ 1) (hab : ∀ x, a (x + 1) ≤ a x / 2 + b x / 2)
    {B : ℝ} (hB : 0 ≤ B) : ∀ n x : ℕ, n ≤ x → (∀ j, x - n ≤ j → j < x → b j ≤ B) →
      a x ≤ (1 / 2 : ℝ) ^ n + B := by
  intro n
  induction n with
  | zero => intro x _ _; simp only [pow_zero]; linarith [ha1 x]
  | succ n ih =>
    intro x hx hb
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
    have h1 := ih x' (by omega) (fun j hj hj' => hb j (by omega) (by omega))
    have h2 := hb x' (by omega) (by omega)
    have h3 := hab x'
    rw [pow_succ]
    linarith

/-- **Pointwise bound on `c 3^s 2^x`, `3 ∤ c`, one constant.**  For `sL ≤ x`,
`‖ν̂(c 3^s 2^x)‖ ≤ K₀/√(x - sL + 1) + 64C/(K₀+1) + s 2^{-L}`. -/
theorem exists_pointwise_nuHat_three_two : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : Measure ℝ,
    IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 3 ∣ c → ∀ K0 L s x : ℕ, s * L ≤ x →
      ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ ≤
        K0 / √(((x - s * L : ℕ) : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) + s * (1 / 2 : ℝ) ^ L := by
  obtain ⟨C, hC, hpt⟩ := exists_pointwise_nuHat_twist
  refine ⟨C, hC, fun ν hν c hc K0 L s => ?_⟩
  induction s with
  | zero =>
    intro x _
    simpa using hpt ν hν c hc x K0
  | succ s ih =>
    intro x hx
    set a : ℕ → ℝ := fun x => ‖nuHat ν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ x)‖ with ha
    set b : ℕ → ℝ := fun x => ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ with hb
    have hab : ∀ x, a (x + 1) ≤ a x / 2 + b x / 2 := fun x => by
      have h := norm_nuHat_le_half hν ((c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1))
      have e1 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 2 = (c : ℝ) * 3 ^ (s + 1) * 2 ^ x := by
        rw [pow_succ (2 : ℝ) x]; ring
      have e2 : (c : ℝ) * 3 ^ (s + 1) * 2 ^ (x + 1) / 6 = (c : ℝ) * 3 ^ s * 2 ^ x := by
        rw [pow_succ (2 : ℝ) x, pow_succ (3 : ℝ) s]; ring
      rw [e1, e2] at h
      exact h
    set B : ℝ := K0 / √(((x - L - s * L : ℕ) : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) +
      s * (1 / 2 : ℝ) ^ L with hB
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have hlift := lift_iter (a := a) (b := b) (fun x => norm_nuHat_le_one hν _) hab hB0 L x
      (by rw [add_mul, one_mul] at hx; omega) (fun j hj hj' => ?_)
    · change a x ≤ _
      refine hlift.trans (le_of_eq ?_)
      rw [hB, show x - (s + 1) * L = x - L - s * L by rw [add_mul, one_mul]; omega]
      push_cast; ring
    · have hx' : s * L + L ≤ x := by rw [add_mul, one_mul] at hx; exact hx
      have hsj : s * L ≤ j := by omega
      refine (ih j hsj).trans ?_
      rw [hB]
      have hsq : √(((x - L - s * L : ℕ) : ℝ) + 1) ≤ √(((j - s * L : ℕ) : ℝ) + 1) := by
        refine Real.sqrt_le_sqrt ?_
        have : x - L - s * L ≤ j - s * L := by omega
        have : ((x - L - s * L : ℕ) : ℝ) ≤ ((j - s * L : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have t1 : (K0 : ℝ) / √(((j - s * L : ℕ) : ℝ) + 1) ≤ K0 / √(((x - L - s * L : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsq
      linarith

/-- **A gap row for an even base prime to 3.**  If `v_3(K) ≤ β`, then
`Σ_{m<N} ‖ν̂(K b^m)‖ ≤ (βL + M) + N (K₀/√(M+1) + 64C/(K₀+1) + β 2^{-L})`. -/
theorem sum_nuHat_two_dvd_row_le {C : ℝ} (hC0 : 0 ≤ C)
    (hpt : ∀ ν : Measure ℝ, IsTwoMapMeasure ν → ∀ c : ℕ, ¬ 3 ∣ c → ∀ K0 L s x : ℕ, s * L ≤ x →
      ‖nuHat ν ((c : ℝ) * 3 ^ s * 2 ^ x)‖ ≤
        K0 / √(((x - s * L : ℕ) : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) + s * (1 / 2 : ℝ) ^ L)
    {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (h2 : 2 ∣ b) (h3 : ¬ 3 ∣ b) {K : ℕ}
    (hK : K ≠ 0) {β : ℕ} (hβ : padicValNat 3 K ≤ β) (N M K0 L : ℕ) :
    ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ ≤
      ((β * L + M : ℕ) : ℝ) + N * (K0 / √((M : ℝ) + 1) + 64 * C / ((K0 : ℝ) + 1) +
        β * (1 / 2 : ℝ) ^ L) := by
  obtain ⟨s, w, hw, hKw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hK 3 (by norm_num)
  have hw0 : w ≠ 0 := by rintro rfl; exact hw (dvd_zero 3)
  have hv : padicValNat 3 K = s := by
    rw [hKw, padicValNat.mul (pow_ne_zero _ (by norm_num)) hw0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hw, add_zero]
  rw [hv] at hβ
  obtain ⟨b', rfl⟩ := h2
  have hb' : ¬ 3 ∣ b' := fun h => h3 (Dvd.dvd.mul_left h 2)
  refine sum_le_of_tail (by positivity) (fun m => norm_nuHat_le_one hν _) (fun m hm => ?_)
  have hc : ¬ 3 ∣ w * b' ^ m := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · exact hw h
    · exact hb' (Nat.prime_three.dvd_of_dvd_pow h)
  have e : (K : ℝ) * ((2 * b' : ℕ) : ℝ) ^ m = ((w * b' ^ m : ℕ) : ℝ) * 3 ^ s * 2 ^ m := by
    rw [hKw]; push_cast; ring
  rw [e]
  have hsL : s * L ≤ β * L := Nat.mul_le_mul_right L hβ
  refine (hpt ν hν _ hc K0 L s m (by omega)).trans ?_
  have hsq : √((M : ℝ) + 1) ≤ √(((m - s * L : ℕ) : ℝ) + 1) := by
    refine Real.sqrt_le_sqrt ?_
    have : M ≤ m - s * L := by omega
    have : (M : ℝ) ≤ ((m - s * L : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have t1 : (K0 : ℝ) / √(((m - s * L : ℕ) : ℝ) + 1) ≤ K0 / √((M : ℝ) + 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.mpr (by positivity)) hsq
  have t2 : (s : ℝ) * (1 / 2 : ℝ) ^ L ≤ β * (1 / 2 : ℝ) ^ L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hβ) (by positivity)
  linarith

set_option maxHeartbeats 1600000 in
open NormalNumbers.DecayAeNormal in
/-- **Normality in every even base prime to 3 of `ν`-almost every point**, for a two-map measure
`ν`, with no cited input. -/
@[blueprint (title := "Collatz mirror: two-map measure, almost every point normal in every even base prime to 3")]
theorem ae_isNormal_two_dvd_twoMap {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ}
    (hb : 2 ≤ b) (h2 : 2 ∣ b) (h3 : ¬ 3 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x := by
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_nuHat_three_two
  refine ae_isNormal_of_moment_poly hb 10 (by norm_num) fun h hh => ?_
  obtain ⟨H, hHdef⟩ : ∃ H, H = h.natAbs := ⟨_, rfl⟩
  have hH : H ≠ 0 := by rw [hHdef]; exact Int.natAbs_ne_zero.mpr hh
  set c0 : ℕ := padicValNat 3 H + NormalNumbers.CantorLiouvilleAll.tb b with hc0
  refine ⟨1 + 2 * (3 * (c0 : ℝ) + 31) + 2 * ((c0 : ℝ) + 64 * C + 11), fun t => ?_⟩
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
      ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤ (T : ℝ) + N * Y := by
    intro d hd
    rw [mem_range] at hd
    rw [← hHdef]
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
  refine (secondMoment_le_gapRows hν (by omega) h N).trans ?_
  have hsum : ∑ d ∈ range N, ∑ m ∈ range N,
      ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖ ≤
        N * ((T : ℝ) + N * Y) := by
    refine (sum_le_sum hrow).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  -- real bookkeeping
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hr0 : 0 < r := by linarith
  have htr : (t : ℝ) ≤ r := by rw [hr]; linarith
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
  rw [le_div_iff₀ (by positivity)]
  have k1 : (N : ℝ) * r ^ 2 ≤ (N : ℝ) * N := by
    refine mul_le_mul_of_nonneg_left ?_ hN0
    rw [hNr]; exact le_mul_of_one_le_left (by positivity) hr8
  have k2 : (N : ℝ) * T * r ^ 2 ≤ (3 * (c0 : ℝ) + 31) * ((N : ℝ) * N) := by
    calc (N : ℝ) * T * r ^ 2 ≤ (N : ℝ) * ((3 * (c0 : ℝ) + 31) * r ^ 8) * r ^ 2 := by gcongr
      _ = (3 * (c0 : ℝ) + 31) * ((N : ℝ) * (r ^ 8 * r ^ 2)) := by ring
      _ = (3 * (c0 : ℝ) + 31) * ((N : ℝ) * N) := by rw [hNr]
  have k3 : (N : ℝ) * N * Y * r ^ 2 ≤ ((c0 : ℝ) + 64 * C + 11) * ((N : ℝ) * N) := by
    calc (N : ℝ) * N * Y * r ^ 2 = (N : ℝ) * N * (Y * r ^ 2) := by ring
      _ ≤ (N : ℝ) * N * ((c0 : ℝ) + 64 * C + 11) :=
          mul_le_mul_of_nonneg_left hYr (by positivity)
      _ = ((c0 : ℝ) + 64 * C + 11) * ((N : ℝ) * N) := by ring
  calc ((N : ℝ) + 2 * ∑ d ∈ range N, ∑ m ∈ range N,
        ‖nuHat ν (((h.natAbs * (b ^ (d + 1) - 1) : ℕ) : ℝ) * (b : ℝ) ^ m)‖) * r ^ 2
      ≤ ((N : ℝ) + 2 * (N * ((T : ℝ) + N * Y))) * r ^ 2 := by gcongr
    _ = (N : ℝ) * r ^ 2 + 2 * ((N : ℝ) * T * r ^ 2) + 2 * ((N : ℝ) * N * Y * r ^ 2) := by ring
    _ ≤ (1 + 2 * (3 * (c0 : ℝ) + 31) + 2 * ((c0 : ℝ) + 64 * C + 11)) * (N : ℝ) ^ 2 := by
        nlinarith

end NormalNumbers.CollatzMirror
