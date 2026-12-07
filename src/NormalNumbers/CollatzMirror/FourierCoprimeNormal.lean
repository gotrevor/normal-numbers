/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierWordParseval
import NormalNumbers.CollatzMirror.FourierMixedNormal
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Almost every point of a two-map measure is normal in every base prime to 6

Lane G, lap 13.  Input: the averaged decay
`sum_nuHat_coprime_pow_sq_le` (`FourierWordParseval`):
`(Σ_{m<N} ‖ν̂(K b^m)‖)² ≤ N² (q + 1) (G_K + 1) / 2^q` for `6^q ≤ N`, `b` prime to 6.

Route (Davenport–Erdős–LeVeque with `G = id`, subsequence `N_t = (t+1)^27`, depth
`q_t = 27 ⌊log_6 (t+1)⌋`):
* `6^{q_t} ≤ N_t` and `(q_t + 1)(t+1)^8 ≤ 2^32 2^{q_t}` (`depth_bounds`), so
  `Σ_{m<N} ‖ν̂(K b^m)‖ ≤ N (G_K + 1) 2^16 / (t+1)^4` (`sum_nuHat_coprime_pow_le_depth`);
* for the gap frequency `K_d = |h|(b^{d+1} - 1)`, upper LTE gives
  `G_{K_d} ≤ C_{h,b} · 2^{v_2(d+1)} 3^{v_3(d+1)}` (`smoothG_le`);
* the `{2,3}`-smooth part of `e` summed over `e ≤ N` is `≤ (L+1)² N` when `N < 2^{L+1}`
  (`sum_smooth_part_le`, divisor swap);
* so the second moment is `≤ N + 2^17 (729 C + 1) N² / (t+1)²` (`secondMoment_coprime_le`),
  summable after dividing by `N²`.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology Finset
open NormalNumbers.DecayAeNormal (ee)

/-! ### Arithmetic -/

/-- **The `{2,3}`-smooth part, summed.**  `Σ_{0<e≤N} 2^{v_2 e} 3^{v_3 e} ≤ (L+1)² N` when
`N < 2^{L+1}`. -/
theorem sum_smooth_part_le (L N : ℕ) (hN : N < 2 ^ (L + 1)) :
    ∑ e ∈ Ioc 0 N, 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e ≤ (L + 1) ^ 2 * N := by
  have hpt : ∀ e ∈ Ioc 0 N, 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e ≤
      ∑ a ∈ range (L + 1), ∑ c ∈ range (L + 1),
        (if 2 ^ a * 3 ^ c ∣ e then 2 ^ a * 3 ^ c else 0) := by
    intro e he
    rw [mem_Ioc] at he
    have h2 : 2 ^ padicValNat 2 e ∣ e := pow_padicValNat_dvd
    have h3 : 3 ^ padicValNat 3 e ∣ e := pow_padicValNat_dvd
    have hdvd : 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e ∣ e :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) h2 h3
    have ha : padicValNat 2 e < L + 1 := by
      have h1 : 2 ^ padicValNat 2 e ≤ e := Nat.le_of_dvd (by omega) h2
      have h2' : 2 ^ padicValNat 2 e < 2 ^ (L + 1) := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2'
    have hc : padicValNat 3 e < L + 1 := by
      have h1 : 3 ^ padicValNat 3 e ≤ e := Nat.le_of_dvd (by omega) h3
      have h2' : 2 ^ padicValNat 3 e ≤ 3 ^ padicValNat 3 e := Nat.pow_le_pow_left (by norm_num) _
      have h3' : 2 ^ padicValNat 3 e < 2 ^ (L + 1) := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3'
    calc 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e
        = (if 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e ∣ e then
            2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e else 0) := by rw [if_pos hdvd]
      _ ≤ ∑ c ∈ range (L + 1), (if 2 ^ padicValNat 2 e * 3 ^ c ∣ e then
            2 ^ padicValNat 2 e * 3 ^ c else 0) :=
          single_le_sum (f := fun c => if 2 ^ padicValNat 2 e * 3 ^ c ∣ e then
            2 ^ padicValNat 2 e * 3 ^ c else 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr hc)
      _ ≤ ∑ a ∈ range (L + 1), ∑ c ∈ range (L + 1),
            (if 2 ^ a * 3 ^ c ∣ e then 2 ^ a * 3 ^ c else 0) :=
          single_le_sum (f := fun a => ∑ c ∈ range (L + 1),
            (if 2 ^ a * 3 ^ c ∣ e then 2 ^ a * 3 ^ c else 0)) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr ha)
  calc ∑ e ∈ Ioc 0 N, 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e
      ≤ ∑ e ∈ Ioc 0 N, ∑ a ∈ range (L + 1), ∑ c ∈ range (L + 1),
          (if 2 ^ a * 3 ^ c ∣ e then 2 ^ a * 3 ^ c else 0) := sum_le_sum hpt
    _ = ∑ a ∈ range (L + 1), ∑ c ∈ range (L + 1), ∑ e ∈ Ioc 0 N,
          (if 2 ^ a * 3 ^ c ∣ e then 2 ^ a * 3 ^ c else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ range (L + 1), ∑ c ∈ range (L + 1), N := by
        refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.div_mul_le_self N _
    _ = (L + 1) ^ 2 * N := by
        simp only [sum_const, card_range, smul_eq_mul]
        ring

/-- The constant of `smoothG_le`. -/
def coprimeC (H b : ℕ) : ℕ :=
  2 ^ (padicValNat 2 H + 2 * padicValNat 2 (b ^ 2 - 1)) *
    3 ^ (padicValNat 3 H + 2 * padicValNat 3 (b ^ 2 - 1))

/-- **Upper LTE for the gap frequency.**  `G_{K_d} ≤ C_{H,b} 2^{v_2(d+1)} 3^{v_3(d+1)}` for
`K_d = H (b^{d+1} - 1)`. -/
theorem smoothG_le {b H : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime b 6) (hH : H ≠ 0) (d : ℕ) :
    2 ^ (padicValNat 2 (H * (b ^ (d + 1) - 1)) + padicValNat 2 (b ^ 2 - 1)) *
      3 ^ (padicValNat 3 (H * (b ^ (d + 1) - 1)) + padicValNat 3 (b ^ 2 - 1)) ≤
      coprimeC H b * (2 ^ padicValNat 2 (d + 1) * 3 ^ padicValNat 3 (d + 1)) := by
  have h2b : ¬ 2 ∣ b := fun h2 => by
    have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hcop
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
    exact this h2
  have h3b : ¬ 3 ∣ b := fun h3 => by
    have := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 by norm_num) hcop
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this
    exact this h3
  have hb3 : 3 ≤ b := by
    rcases Nat.lt_or_ge b 3 with h | h
    · exact absurd (show 2 ∣ b by interval_cases b; norm_num) h2b
    · exact h
  have hne : b ^ (d + 1) - 1 ≠ 0 := by
    have : 3 ≤ b ^ (d + 1) := le_trans hb3 (Nat.le_self_pow (by omega) b)
    omega
  have hv2 := padicValNat_two_pow_sub_one_le hb3 h2b (e := d + 1) (by omega)
  have hv3 := NormalNumbers.CantorLiouvilleAll.padicValNat_pow_sub_one_le hb h3b
    (d := d + 1) (by omega)
  unfold NormalNumbers.CantorLiouvilleAll.tb at hv3
  rw [padicValNat.mul hH hne, padicValNat.mul hH hne]
  unfold coprimeC
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))

/-! ### One depth per subsequence index -/

/-- **The depth schedule.**  For `q = 27 ⌊log_6 (t+1)⌋`: `6^q ≤ (t+1)^27` and
`(q+1)(t+1)^8 ≤ 2^32 2^q`. -/
theorem depth_bounds (t : ℕ) :
    6 ^ (27 * Nat.log 6 (t + 1)) ≤ (t + 1) ^ 27 ∧
      (27 * Nat.log 6 (t + 1) + 1) * (t + 1) ^ 8 ≤ 2 ^ 32 * 2 ^ (27 * Nat.log 6 (t + 1)) := by
  set l := Nat.log 6 (t + 1) with hl
  have hpow : 6 ^ l ≤ t + 1 := Nat.pow_log_le_self 6 (by omega)
  have hlt : t + 1 < 6 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨?_, ?_⟩
  · rw [pow_mul']
    exact Nat.pow_le_pow_left hpow 27
  · have hl_le : l ≤ t := by
      have : l < 6 ^ l := Nat.lt_pow_self (by norm_num)
      omega
    have h8 : t + 1 < 2 ^ (3 * (l + 1)) := by
      calc t + 1 < 6 ^ (l + 1) := hlt
        _ ≤ 8 ^ (l + 1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (3 * (l + 1)) := by rw [pow_mul]; norm_num
    have h9 : (t + 1) ^ 9 ≤ 2 ^ 27 * 2 ^ (27 * l) := by
      calc (t + 1) ^ 9 ≤ (2 ^ (3 * (l + 1))) ^ 9 := Nat.pow_le_pow_left h8.le 9
        _ = 2 ^ 27 * 2 ^ (27 * l) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    calc (27 * l + 1) * (t + 1) ^ 8 ≤ (27 * (t + 1)) * (t + 1) ^ 8 := by gcongr; omega
      _ = 27 * (t + 1) ^ 9 := by ring
      _ ≤ 27 * (2 ^ 27 * 2 ^ (27 * l)) := by gcongr
      _ ≤ 2 ^ 32 * 2 ^ (27 * l) := by
        rw [← mul_assoc]; gcongr; norm_num

set_option maxHeartbeats 800000 in
/-- **Averaged decay at one subsequence index.**  Any depth `q` with `6^q ≤ N` and
`(q+1)(t+1)^8 ≤ 2^32 2^q`. -/
theorem sum_nuHat_coprime_pow_le_depth {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime b 6) {K : ℕ} (hK : K ≠ 0) {t q N : ℕ} (h6 : 6 ^ q ≤ N)
    (hq : (q + 1) * (t + 1) ^ 8 ≤ 2 ^ 32 * 2 ^ q) :
    ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ ≤
      (N : ℝ) * ((2 ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
        3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1)) : ℕ) + 1) * 2 ^ 16 /
          ((t : ℝ) + 1) ^ 4 := by
  set G : ℕ := 2 ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
    3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1)) with hG
  have hsq := sum_nuHat_coprime_pow_sq_le hν hb hcop hK h6
  have hGc : ((2 : ℝ) ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
      3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1))) = (G : ℝ) := by
    rw [hG]; push_cast; ring
  rw [hGc] at hsq
  have hqR : ((q : ℝ) + 1) * ((t : ℝ) + 1) ^ 8 ≤ 2 ^ 32 * 2 ^ q := by
    have := (Nat.cast_le (α := ℝ)).mpr hq
    push_cast at this
    exact this.trans_eq (by norm_num)
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hG1 : (1 : ℝ) ≤ (G : ℝ) + 1 := by linarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  have hX0 : 0 ≤ ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  have hR0 : 0 ≤ (N : ℝ) * ((G : ℝ) + 1) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 := by positivity
  refine (pow_le_pow_iff_left₀ hX0 hR0 (two_ne_zero)).mp (hsq.trans ?_)
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  rw [div_pow, div_le_div_iff₀ h2q (by positivity)]
  have hNn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hGG : (G : ℝ) + 1 ≤ ((G : ℝ) + 1) ^ 2 := by nlinarith
  calc (N : ℝ) ^ 2 * ((q : ℝ) + 1) * ((G : ℝ) + 1) * (((t : ℝ) + 1) ^ 4) ^ 2
      = (N : ℝ) ^ 2 * ((G : ℝ) + 1) * (((q : ℝ) + 1) * ((t : ℝ) + 1) ^ 8) := by ring
    _ ≤ (N : ℝ) ^ 2 * ((G : ℝ) + 1) * (2 ^ 32 * 2 ^ q) := by gcongr
    _ ≤ (N : ℝ) ^ 2 * ((G : ℝ) + 1) ^ 2 * (2 ^ 32 * 2 ^ q) := by gcongr
    _ = ((N : ℝ) * ((G : ℝ) + 1) * 2 ^ 16) ^ 2 * 2 ^ q := by ring

/-! ### The second moment -/

set_option maxHeartbeats 1600000 in
open NormalNumbers.DecayAeNormal in
/-- **The coprime second moment.**  With `N = (t+1)^27`:
`∫ ‖Σ_{k<N} e(h b^k x)‖² dν ≤ N + 2^17 (729 C + 1) N² / (t+1)²`. -/
theorem secondMoment_coprime_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime b 6) (h : ℤ) (hh : h ≠ 0) (t : ℕ) :
    ∫ x, ‖∑ k ∈ range ((t + 1) ^ 27), ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
      (((t + 1) ^ 27 : ℕ) : ℝ) + 2 ^ 17 * (729 * (coprimeC h.natAbs b : ℝ) + 1) *
        (((t + 1) ^ 27 : ℕ) : ℝ) ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, N = (t + 1) ^ 27 := ⟨_, rfl⟩
  rw [← hN]
  have hL : N < 2 ^ (27 * t + 1) := by
    have h1 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    calc N = (t + 1) ^ 27 := hN
      _ ≤ (2 ^ t) ^ 27 := Nat.pow_le_pow_left h1 27
      _ = 2 ^ (27 * t) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ (27 * t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hN1 : 1 ≤ N := hN ▸ Nat.one_le_pow _ _ (by omega)
  obtain ⟨h6, hq⟩ := depth_bounds t
  generalize 27 * Nat.log 6 (t + 1) = q at h6 hq
  rw [← hN] at h6
  clear hN
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := Nat.cast_add_one_pos t
  obtain ⟨H, hHdef⟩ : ∃ H, H = h.natAbs := ⟨_, rfl⟩
  rw [← hHdef]
  have hH : H ≠ 0 := by rw [hHdef]; exact Int.natAbs_ne_zero.mpr hh
  refine (secondMoment_id_le hν b h N).trans ?_
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ n - b ^ m))‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg,
      show -((h : ℝ) * ((b : ℝ) ^ n - (b : ℝ) ^ m)) = (h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n) by
        ring]
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero]
    exact NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans ?_
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun e => 2 ^ padicValNat 2 e * 3 ^ padicValNat 3 e :=
    ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = coprimeC H b := ⟨_, rfl⟩
  rw [← hC]
  -- each gap row
  have hrow : ∀ d, ∑ m ∈ range N, f (m + 1 + d) m ≤
      (N : ℝ) * ((C * s (d + 1) : ℕ) + 1) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 := by
    intro d
    have hne : b ^ (d + 1) - 1 ≠ 0 := by
      have : 2 ≤ b ^ (d + 1) := le_trans hb (Nat.le_self_pow (by omega) b)
      omega
    have hK : H * (b ^ (d + 1) - 1) ≠ 0 := mul_ne_zero hH hne
    have hfreq : ∀ m, f (m + 1 + d) m = ‖nuHat ν (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ) *
        (b : ℝ) ^ m)‖ := by
      intro m
      have h1 : 1 ≤ b ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      have hcast : (((H * (b ^ (d + 1) - 1) : ℕ) : ℝ)) = (H : ℝ) * ((b : ℝ) ^ (d + 1) - 1) := by
        push_cast [h1]; ring
      have hpow : (b : ℝ) ^ (m + 1 + d) - (b : ℝ) ^ m = ((b : ℝ) ^ (d + 1) - 1) * (b : ℝ) ^ m := by
        rw [show m + 1 + d = (d + 1) + m by ring, pow_add]; ring
      simp only [hfdef]
      rw [hcast, hpow]
      rcases Int.natAbs_eq h with he | he
      · rw [he, Int.cast_natCast, mul_assoc, ← hHdef]
      · rw [he, Int.cast_neg, Int.cast_natCast, neg_mul,
          NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg, mul_assoc, ← hHdef]
    simp_rw [hfreq]
    refine (sum_nuHat_coprime_pow_le_depth hν hb hcop hK h6 hq).trans ?_
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.cast_le.mpr ?_) 1) (Nat.cast_nonneg _)) (by norm_num)) (pow_nonneg ht0.le 4)
    rw [hC, hs]
    exact smoothG_le hb hcop hH d
  -- the smooth-part sum
  have hsm : ∑ d ∈ range N, s (d + 1) ≤ (27 * t + 1) ^ 2 * N := by
    have := sum_smooth_part_le (27 * t) N hL
    rw [hs]
    rw [show Ioc 0 N = Ico (0 + 1) (N + 1) by rw [zero_add]; exact (Finset.Ico_add_one_add_one_eq_Ioc 0 N).symm,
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
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hN1
  calc (N : ℝ) + 2 * ∑ d ∈ range N, ∑ m ∈ range N, f (m + 1 + d) m
      ≤ (N : ℝ) + 2 * ∑ d ∈ range N,
          (N : ℝ) * ((C * s (d + 1) : ℕ) + 1) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 := by
        gcongr with d _
        exact hrow d
    _ = (N : ℝ) + 2 * ((N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
          ((C : ℝ) * ∑ d ∈ range N, ((s (d + 1) : ℕ) : ℝ) + N)) := by
        congr 2
        have hterm : ∀ d, (N : ℝ) * (((C * s (d + 1) : ℕ) : ℝ) + 1) * 2 ^ 16 /
            ((t : ℝ) + 1) ^ 4 = (N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
              ((C : ℝ) * ((s (d + 1) : ℕ) : ℝ) + 1) := by
          intro d; push_cast; ring
        simp_rw [hterm]
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
    _ ≤ (N : ℝ) + 2 * ((N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
          ((C : ℝ) * (729 * ((t : ℝ) + 1) ^ 2 * N) + N)) := by gcongr
    _ ≤ (N : ℝ) + 2 * ((N : ℝ) * 2 ^ 16 / ((t : ℝ) + 1) ^ 4 *
          ((729 * (C : ℝ) + 1) * ((t : ℝ) + 1) ^ 2 * N)) := by
        have hN0 : (0 : ℝ) ≤ N := by positivity
        have hT : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 2 := by
          nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
        gcongr
        nlinarith [mul_le_mul_of_nonneg_right hT hN0]
    _ = (N : ℝ) + 2 ^ 17 * (729 * (C : ℝ) + 1) * (N : ℝ) ^ 2 / ((t : ℝ) + 1) ^ 2 := by
        field_simp

/-! ### Davenport–Erdős–LeVeque -/

open NormalNumbers.DecayAeNormal in
/-- **Normality in every base prime to 6 of `ν`-almost every point**, for a two-map measure `ν`,
with no cited input. -/
@[blueprint (title := "Collatz mirror: two-map measure, almost every point normal in every base prime to 6")]
theorem ae_isNormal_coprime_twoMap {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime b 6) : ∀ᵐ x ∂ν, IsNormal b x := by
  have : IsProbabilityMeasure ν := hν.1
  set n : ℕ → ℕ := fun t => (t + 1) ^ 27 with hn
  have hmono : StrictMono n := fun a b hab => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hratio : Tendsto (fun t => (n (t + 1) : ℝ) / n t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 + 1 / ((t : ℝ) + 1)) ^ 27) atTop (𝓝 ((1 + 0) ^ 27)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 27)
    rw [show ((1 : ℝ) + 0) ^ 27 = 1 by norm_num] at h1
    refine h1.congr fun t => ?_
    simp only [hn]
    push_cast
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν hb (fun x => x)
    measurable_id n hmono hratio ?_
  intro h hh
  set B : ℝ := 2 ^ 17 * (729 * (coprimeC h.natAbs b : ℝ) + 1) with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hp : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun t => by push_cast; ring
  refine (hp.mul_left (1 + B)).of_nonneg_of_le
    (fun t => div_nonneg (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)) (fun t => ?_)
  have hbd := secondMoment_coprime_le hν hb hcop h hh t
  rw [← hB] at hbd
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hr0 : 0 < r := by linarith
  have hnj : ((n t : ℕ) : ℝ) = r ^ 27 := by simp only [hn, hr]; push_cast; ring
  have hnj' : (((t + 1) ^ 27 : ℕ) : ℝ) = r ^ 27 := by rw [hr]; push_cast; ring
  rw [hnj'] at hbd
  rw [hnj, div_le_iff₀ (pow_pos (pow_pos hr0 27) 2)]
  have h52 : r ^ 27 ≤ r ^ 52 := pow_le_pow_right₀ hr1 (by norm_num)
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr0 2).ne'
  have e1 : B * (r ^ 27) ^ 2 / r ^ 2 = B * r ^ 52 := by
    rw [div_eq_iff hr2]; ring
  have e2 : (1 + B) * (1 / r ^ 2) * (r ^ 27) ^ 2 = r ^ 52 + B * r ^ 52 := by
    rw [show (1 + B) * (1 / r ^ 2) * (r ^ 27) ^ 2 = (1 + B) * r ^ 52 * (r ^ 2 * (1 / r ^ 2)) by
      ring, mul_one_div_cancel hr2]
    ring
  calc ∫ x, ‖∑ k ∈ Finset.range (n t), ee (h * (b : ℝ) ^ k * x)‖ ^ 2 ∂ν
      ≤ r ^ 27 + B * (r ^ 27) ^ 2 / r ^ 2 := hbd
    _ ≤ (1 + B) * (1 / r ^ 2) * (r ^ 27) ^ 2 := by rw [e1, e2]; linarith

end NormalNumbers.CollatzMirror
