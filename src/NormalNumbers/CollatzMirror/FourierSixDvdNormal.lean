/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierMixedNormal
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Almost every point of a two-map measure is normal in every base divisible by 6

Lane G, lap 14.

Write `b = 2^i 3^j b'` with `i, j ≥ 1` and `b'` prime to 6.  The gap frequency of the second
moment is

    h (b^{m+1+d} - b^m) = K_{d,m} · 2^{im} 3^{jm},     K_{d,m} = h (b^{d+1} - 1) b'^m,

and `v_2(K_{d,m}) = v_2(h)`, `v_3(K_{d,m}) = v_3(h)` (`b^{d+1} - 1` and `b'^m` are prime to 6).
The lap-11 exit bound `norm_nuHat_int_le_exit` is pointwise in the twist and the axis bounds of
`exists_uniform_axes_int` depend on the twist only through `v_2`, `v_3`, so the row bound
`Σ_{m<N} ‖ν̂(K_{d,m} 2^{im} 3^{jm})‖ ≤ 1 + 2√N (C + A)` holds although the twist moves with `m`
(`sum_nuHat_int_fam_mixed_pow_le`).  The second moment is `O(N^{3/2})` and DEL along `(t+1)^4`
finishes, exactly as in `ae_isNormal_mixed_uncond`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open MeasureTheory Filter Topology Finset
open NormalNumbers.CollatzMirror

/-- **The `2^{im} 3^{jm}` row with a twist that moves with `m`**, given axis bounds uniform in
the twist. -/
theorem sum_nuHat_int_fam_mixed_pow_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (K : ℕ → ℤ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {CK AK : ℝ}
    (hC : ∀ m n : ℕ, ∑ x ∈ range n, ‖nuHat ν ((K m : ℝ) * 2 ^ x)‖ ≤ CK)
    (hA : ∀ m n : ℕ, ∑ y ∈ range n, ‖nuHat ν ((K m : ℝ) * 3 ^ y)‖ ≤ AK) (N : ℕ) :
    ∑ m ∈ range N, ‖nuHat ν ((K m : ℝ) * 2 ^ (i * m) * 3 ^ (j * m))‖ ≤
      1 + 2 * √(N : ℝ) * (CK + AK) := by
  have hB : 0 ≤ CK + AK := by
    have h1 := hC 0 0; have h2 := hA 0 0; simp at h1 h2; linarith
  have hpt : ∀ m : ℕ,
      ‖nuHat ν ((K (m + 1) : ℝ) * 2 ^ (i * (m + 1)) * 3 ^ (j * (m + 1)))‖ ≤
        (1 / √((m : ℝ) + 1)) * (CK + AK) := by
    intro m
    have h := norm_nuHat_int_le_exit hν (K (m + 1)) (i * (m + 1)) (j * (m + 1)) (m + 1)
      (by omega) (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_mul_of_pos_left _ (by omega))
    refine h.trans ?_
    have : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC _ _) (hA _ _)) (by positivity)
  rcases N with _ | N
  · simp
  rw [sum_range_succ']
  have h0 : ‖nuHat ν ((K 0 : ℝ) * 2 ^ (i * 0) * 3 ^ (j * 0))‖ ≤ 1 := norm_nuHat_le_one hν _
  have hs : ∑ m ∈ range N,
      ‖nuHat ν ((K (m + 1) : ℝ) * 2 ^ (i * (m + 1)) * 3 ^ (j * (m + 1)))‖ ≤
        2 * √(N : ℝ) * (CK + AK) := by
    refine (sum_le_sum fun m _ => hpt m).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_inv_sqrt_le N) hB
  have hmono : √(N : ℝ) ≤ √((N + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
  have : 2 * √(N : ℝ) * (CK + AK) ≤ 2 * √((N + 1 : ℕ) : ℝ) * (CK + AK) := by gcongr
  linarith

end NormalNumbers.ConjecturePoolCollatzFourier

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

/-- The gap frequency for `b = 2^i 3^j b'`. -/
theorem gap_freq_six (h : ℤ) (i j b' m d : ℕ) (hb' : 1 ≤ b') :
    (h : ℝ) * (((2 ^ i * 3 ^ j * b' : ℕ) : ℝ) ^ (m + 1 + d) - ((2 ^ i * 3 ^ j * b' : ℕ) : ℝ) ^ m) =
      (((h * (((2 ^ i * 3 ^ j * b') ^ (d + 1) - 1 : ℕ) : ℤ) * ((b' ^ m : ℕ) : ℤ)) : ℤ) : ℝ) *
        2 ^ (i * m) * 3 ^ (j * m) := by
  have h1 : 1 ≤ (2 ^ i * 3 ^ j * b') ^ (d + 1) :=
    Nat.one_le_pow _ _ (Nat.mul_pos (by positivity) hb')
  push_cast [h1]
  rw [show m + 1 + d = m + (d + 1) by ring, pow_add, pow_mul, pow_mul, mul_pow, mul_pow]
  ring

/-- Valuation of the moving twist at a prime `p ∈ {2, 3}` dividing `b` and not `b'`. -/
theorem padicValNat_twist_six {p : ℕ} [Fact p.Prime] {h : ℤ} (hh : h ≠ 0) {b b' d m : ℕ}
    (hb : 1 ≤ b) (hpb : p ∣ b) (hb' : 1 ≤ b') (hpb' : ¬ p ∣ b') :
    padicValNat p (h * ((b ^ (d + 1) - 1 : ℕ) : ℤ) * ((b' ^ m : ℕ) : ℤ)).natAbs =
      padicValNat p h.natAbs := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hb2 : 2 ≤ b := le_trans hp2 (Nat.le_of_dvd hb hpb)
  have hne : b ^ (d + 1) - 1 ≠ 0 := by
    have : b ≤ b ^ (d + 1) := Nat.le_self_pow (by omega) b
    omega
  have hbm : b' ^ m ≠ 0 := pow_ne_zero _ (by omega)
  have hndvd : ¬ p ∣ b' ^ m := fun hd => hpb' ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    padicValNat.mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hh) hne) hbm,
    padicValNat.mul (Int.natAbs_ne_zero.mpr hh) hne,
    padicValNat_pow_sub_one_eq_zero hb hpb (by omega),
    padicValNat.eq_zero_of_not_dvd hndvd]
  simp

open NormalNumbers.DecayAeNormal in
/-- **The second moment in a base divisible by 6 is `O(N^{3/2})`.** -/
theorem secondMoment_six_dvd_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ i j b' : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ b' → ¬ 2 ∣ b' → ¬ 3 ∣ b' → ∀ h : ℤ, h ≠ 0 → ∀ N : ℕ,
      ∫ x, ‖∑ k ∈ Finset.range N, ee (h * ((2 ^ i * 3 ^ j * b' : ℕ) : ℝ) ^ k * x)‖ ^ 2 ∂ν ≤
        N + 2 * (N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs))) := by
  obtain ⟨M, hM0, hM⟩ := NormalNumbers.ConjecturePoolCollatzFourier.exists_uniform_axes_int
  refine ⟨M, hM0, fun ν hν i j b' hi hj hb' h2b' h3b' h hh N => ?_⟩
  refine (secondMoment_id_le hν _ h N).trans ?_
  set b : ℕ := 2 ^ i * 3 ^ j * b' with hb
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((b : ℝ) ^ n - b ^ m))‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg]
    congr 2
    ring
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero]
    exact NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans ?_
  gcongr
  have h2b : 2 ∣ b := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
  have h3b : 3 ∣ b := Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
  have hb1 : 1 ≤ b := by
    have : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    simp only [hb]; exact Nat.mul_pos (by positivity) hb'
  calc ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m
      ≤ ∑ d ∈ Finset.range N, (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        set K : ℕ → ℤ := fun m => h * ((b ^ (d + 1) - 1 : ℕ) : ℤ) * ((b' ^ m : ℕ) : ℤ) with hKdef
        have hne : b ^ (d + 1) - 1 ≠ 0 := by
          have : 2 ≤ b ^ (d + 1) := le_trans (Nat.le_of_dvd hb1 h2b |>.trans' (by norm_num))
            (Nat.le_self_pow (by omega) b)
          omega
        have hK : ∀ m, K m ≠ 0 := fun m =>
          mul_ne_zero (mul_ne_zero hh (by exact_mod_cast hne))
            (by exact_mod_cast pow_ne_zero _ (by omega))
        have hv2 : ∀ m, padicValNat 2 (K m).natAbs = padicValNat 2 h.natAbs := fun m =>
          padicValNat_twist_six hh hb1 h2b hb' h2b'
        have hv3 : ∀ m, padicValNat 3 (K m).natAbs = padicValNat 3 h.natAbs := fun m =>
          padicValNat_twist_six hh hb1 h3b hb' h3b'
        have hC : ∀ m n : ℕ, ∑ x ∈ Finset.range n, ‖nuHat ν ((K m : ℝ) * 2 ^ x)‖ ≤
            M + 2 * padicValNat 3 h.natAbs := fun m n => by
          have := ((hM ν hν _ (hK m)).1 n)
          rwa [hv3] at this
        have hA : ∀ m n : ℕ, ∑ y ∈ Finset.range n, ‖nuHat ν ((K m : ℝ) * 3 ^ y)‖ ≤
            M + padicValNat 2 h.natAbs := fun m n => by
          have := ((hM ν hν _ (hK m)).2 n)
          rwa [hv2] at this
        have hrow := NormalNumbers.ConjecturePoolCollatzFourier.sum_nuHat_int_fam_mixed_pow_le
          hν K hi hj hC hA N
        simp only [hfdef]
        simp only [hb] at hrow ⊢
        simp_rw [gap_freq_six h i j b' _ _ hb']
        refine hrow.trans (le_of_eq ?_)
        ring
    _ = N * (1 + 2 * √(N : ℝ) * (2 * M + 2 * padicValNat 3 h.natAbs +
          padicValNat 2 h.natAbs)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

open NormalNumbers.DecayAeNormal in
/-- **Normality in base `2^i 3^j b'` of `ν`-almost every point** (`i, j ≥ 1`, `b'` prime to 6),
no cited input. -/
theorem ae_isNormal_six_mul_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {i j b' : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hb' : 1 ≤ b') (h2b' : ¬ 2 ∣ b') (h3b' : ¬ 3 ∣ b') :
    ∀ᵐ x ∂ν, IsNormal (2 ^ i * 3 ^ j * b') x := by
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨M, hM0, hSM⟩ := secondMoment_six_dvd_le
  have hb2 : 2 ≤ 2 ^ i * 3 ^ j * b' := by
    have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ≤ 2 ^ i * 3 ^ j := by nlinarith
    nlinarith
  set n : ℕ → ℕ := fun t => (t + 1) ^ 4 with hn
  have hmono : StrictMono n := fun a b hab => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hratio : Tendsto (fun t => (n (t + 1) : ℝ) / n t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℕ => (1 + 1 / ((t : ℝ) + 1)) ^ 4) atTop (𝓝 ((1 + 0) ^ 4)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 4)
    rw [show ((1 : ℝ) + 0) ^ 4 = 1 by norm_num] at h1
    refine h1.congr fun t => ?_
    simp only [hn]
    push_cast
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν hb2 (fun x => x)
    measurable_id n hmono hratio ?_
  intro h hh
  set B : ℝ := 2 * M + 2 * padicValNat 3 h.natAbs + padicValNat 2 h.natAbs with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hp : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun t => by push_cast; ring
  refine (hp.mul_left (3 + 4 * B)).of_nonneg_of_le
    (fun t => div_nonneg (integral_nonneg fun ω => by positivity) (by positivity)) (fun t => ?_)
  have hb := hSM ν hν i j b' hi hj hb' h2b' h3b' h hh (n t)
  set r : ℝ := (t : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hnj : ((n t : ℕ) : ℝ) = r ^ 4 := by simp only [hn, hr]; push_cast; ring
  have hsq : √(r ^ 4) = r ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hnj, hsq] at hb
  rw [hnj]
  rw [div_le_iff₀ (by positivity)]
  have hr4 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
  have hkey : r ^ 4 + 2 * (r ^ 4 * (1 + 2 * r ^ 2 * B)) = 3 * r ^ 4 + 4 * B * r ^ 6 := by ring
  calc ∫ x, ‖∑ k ∈ Finset.range (n t), ee (h * ((2 ^ i * 3 ^ j * b' : ℕ) : ℝ) ^ k * x)‖ ^ 2 ∂ν
      ≤ _ := hb
    _ = 3 * r ^ 4 + 4 * B * r ^ 6 := by rw [← hB]; exact hkey
    _ ≤ 3 * r ^ 6 + 4 * B * r ^ 6 := by gcongr
    _ = (3 + 4 * B) * (1 / r ^ 2) * (r ^ 4) ^ 2 := by field_simp

/-- **Almost every point of a two-map measure is normal in every base divisible by 6**, with no
cited input. -/
@[blueprint (title := "Two-map measure: almost every point is normal in every base divisible by 6, no cited input")]
theorem ae_isNormal_six_dvd_twoMap {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (h6 : 6 ∣ b) : ∀ᵐ x ∂ν, IsNormal b x := by
  have hb0 : b ≠ 0 := by omega
  obtain ⟨i, c, hc2, hbc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 2 (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hbc; omega
  obtain ⟨j, b', hb'3, hcb'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hc0 3 (by norm_num)
  have hb'0 : b' ≠ 0 := by rintro rfl; simp at hcb'; exact hc0 hcb'
  have hb'2 : ¬ 2 ∣ b' := fun h => hc2 (hcb' ▸ Dvd.dvd.mul_left h _)
  have hi : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      exact absurd (hbc ▸ (dvd_trans (by norm_num : 2 ∣ 6) h6)) (by simpa using hc2)
    · exact h0
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have h3b : 3 ∣ b := dvd_trans (by norm_num : 3 ∣ 6) h6
      rw [hbc, hcb', pow_zero, one_mul] at h3b
      exact absurd ((Nat.Coprime.dvd_mul_left (Nat.Coprime.pow_right i (by norm_num) : Nat.Coprime 3 (2 ^ i))).mp h3b)
        hb'3
    · exact h0
  have e : b = 2 ^ i * 3 ^ j * b' := by rw [hbc, hcb', mul_assoc]
  rw [e]
  exact ae_isNormal_six_mul_uncond hν hi hj (Nat.one_le_iff_ne_zero.mpr hb'0) hb'2 hb'3

end NormalNumbers.CollatzMirror
