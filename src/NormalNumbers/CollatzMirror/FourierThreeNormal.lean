/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierThreeTwist
import NormalNumbers.CollatzMirror.FourierTwistNormalPow
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Base-3 normality of almost every Collatz mirror, with no cited input

Lane G, lap 11.  The base-3 case of the FROZEN `MirrorNormal.ae_isNormal_mirrorMeasure` without
`HochmanShmerkinTwoMap`, by Davenport–Erdős–LeVeque (`CantorLiouvilleAll.ae_isNormal_of_secondMoment`)
for `hMap x`, `x ∼ ν`:

* the second moment of `Σ_{k<N} e(h 3^k hMap x)` is at most `Σ_{n,m<N} ‖ν̂(h(3^n - 3^m)/3)‖`;
* at gap `d + 1` the frequency is `K 3^m/3` with `K = h(3^{d+1} - 1)`, and the twisted `3^y` chain
  (`FourierThreeTwist.exists_uniform_sum_nuHat_int_three_pow_div_three`) bounds the row by
  `M + v_2(K)`;
* LTE at `p = 2` (`padicValNat.pow_two_sub_one`): `v_2(3^e - 1) ≤ 3 + v_2(e)`, and
  `v_2(e)² ≤ 2e`, so the second moment is `O(N^{3/2})` and DEL runs along `n_j = (j+1)^4`.

With lap 10 (`ae_isNormal_two_pow_mirror_uncond`), almost every mirror is normal in every base
`2^a` and every base `3^a` with no cited input.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Filter Topology

open NormalNumbers.DecayAeNormal in
/-- **The base-3 second moment, expanded.** -/
theorem secondMoment_hMap_three_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) (h : ℤ) (N : ℕ) :
    ∫ x, ‖∑ k ∈ Finset.range N, ee (h * (3 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ‖nuHat ν ((h : ℝ) * ((3 : ℝ) ^ n - 3 ^ m) / 3)‖ := by
  have : IsProbabilityMeasure ν := hν.1
  have hG : Measurable hMap := by unfold hMap; fun_prop
  have hint : ∀ ξ : ℝ, Integrable (fun x => ee (ξ * hMap x)) ν := fun ξ =>
    Integrable.of_bound ((measurable_ee.comp (hG.const_mul ξ)).aestronglyMeasurable) 1
      (Eventually.of_forall fun x => (norm_ee _).le)
  have hexp : ∀ x, ((‖∑ k ∈ Finset.range N, ee (h * (3 : ℝ) ^ k * hMap x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ee ((h * ((3 : ℝ) ^ n - 3 ^ m)) * hMap x) := by
    intro x
    rw [sq_norm_sum_ee (fun k => h * (3 : ℝ) ^ k * hMap x)]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    congr 1; ring
  have hI : ((∫ x, ‖∑ k ∈ Finset.range N, ee (h * (3 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ∫ x, ee ((h * ((3 : ℝ) ^ n - 3 ^ m)) * hMap x) ∂ν := by
    rw [← integral_complex_ofReal]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => hint _]
  have := congrArg Complex.re hI
  rw [Complex.ofReal_re] at this
  rw [this]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun m _ => le_of_eq ?_
  rw [norm_integral_ee_hMap]

/-- `v² ≤ 2 · 2^v`. -/
theorem sq_le_two_mul_two_pow : ∀ v : ℕ, v * v ≤ 2 * 2 ^ v
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | v + 3 => by
    have ih := sq_le_two_mul_two_pow (v + 2)
    have hv : v + 2 < 2 ^ (v + 2) := Nat.lt_pow_self (by norm_num)
    rw [pow_succ]
    nlinarith

/-- `v_2(e)² ≤ 2e` for `e ≥ 1`. -/
theorem padicValNat_two_sq_le {e : ℕ} (he : e ≠ 0) :
    padicValNat 2 e * padicValNat 2 e ≤ 2 * e :=
  (sq_le_two_mul_two_pow _).trans
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd (Nat.pos_of_ne_zero he) pow_padicValNat_dvd))

/-- **LTE at `2` for `3^e - 1`**: `v_2(3^e - 1) ≤ 3 + v_2(e)`. -/
theorem padicValNat_two_three_pow_sub_one_le {e : ℕ} (he : e ≠ 0) :
    padicValNat 2 (3 ^ e - 1) ≤ 3 + padicValNat 2 e := by
  have hlte := padicValNat.pow_two_sub_one (x := 3) (n := 2 * e) (by norm_num) (by decide)
    (by omega) (even_two_mul e)
  have h4 : padicValNat 2 (3 + 1) = 2 := by
    rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have h2 : padicValNat 2 (3 - 1) = 1 := by
    rw [show (3 - 1 : ℕ) = 2 ^ 1 by norm_num, padicValNat.prime_pow]
  have h2e : padicValNat 2 (2 * e) = 1 + padicValNat 2 e := by
    rw [padicValNat.mul (by norm_num) he, padicValNat.self (by norm_num)]
  rw [h4, h2, h2e] at hlte
  have hne : 3 ^ (2 * e) - 1 ≠ 0 := by
    have : 3 ≤ 3 ^ (2 * e) := Nat.le_self_pow (by omega) 3
    omega
  have hdvd : 3 ^ e - 1 ∣ 3 ^ (2 * e) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (x := 3 ^ e) (y := 1) (n := 2)
    rwa [one_pow, ← pow_mul, mul_comm] at this
  have hle : padicValNat 2 (3 ^ e - 1) ≤ padicValNat 2 (3 ^ (2 * e) - 1) := by
    rw [← padicValNat_dvd_iff_le hne]
    exact pow_padicValNat_dvd.trans hdvd
  omega

/-- The base-3 gap frequency: `h(3^{m+1+d} - 3^m)/3 = h(3^{d+1} - 1) 3^m/3`. -/
theorem gap_freq_three (h : ℤ) (m d : ℕ) :
    (h : ℝ) * ((3 : ℝ) ^ (m + 1 + d) - 3 ^ m) / 3 =
      (((h * ((3 ^ (d + 1) - 1 : ℕ) : ℤ)) : ℤ) : ℝ) * 3 ^ m / 3 := by
  have h1 : 1 ≤ 3 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
  push_cast [h1]
  rw [show m + 1 + d = m + (d + 1) by ring, pow_add]
  ring

open NormalNumbers.DecayAeNormal in
/-- **The base-3 second moment is `O(N(1 + max v_2))`.** -/
theorem secondMoment_hMap_three_le_gap : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν : Measure ℝ, IsTwoMapMeasure ν →
    ∀ h : ℤ, h ≠ 0 → ∀ N V : ℕ, (∀ d, d < N → padicValNat 2 (d + 1) ≤ V) →
      ∫ x, ‖∑ k ∈ Finset.range N, ee (h * (3 : ℝ) ^ k * hMap x)‖ ^ 2 ∂ν ≤
        N + 2 * (N * (M + (padicValNat 2 h.natAbs + 3 + V))) := by
  obtain ⟨M, hM0, hM⟩ :=
    NormalNumbers.ConjecturePoolCollatzFourier.exists_uniform_sum_nuHat_int_three_pow_div_three
  refine ⟨M, hM0, fun ν hν h hh N V hV => ?_⟩
  refine (secondMoment_hMap_three_le hν h N).trans ?_
  set f : ℕ → ℕ → ℝ := fun n m => ‖nuHat ν ((h : ℝ) * ((3 : ℝ) ^ n - 3 ^ m) / 3)‖ with hfdef
  have hsymm : ∀ n m, f n m = f m n := fun n m => by
    simp only [hfdef]
    rw [← NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_neg]
    congr 2
    ring
  have hdiag : ∀ n, f n n ≤ 1 := fun n => by
    simp only [hfdef, sub_self, mul_zero, zero_div]
    exact NormalNumbers.ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
  refine (sum_sum_symm_le f (fun _ _ => norm_nonneg _) hsymm hdiag N).trans ?_
  gcongr
  calc ∑ d ∈ Finset.range N, ∑ m ∈ Finset.range N, f (m + 1 + d) m
      ≤ ∑ d ∈ Finset.range N, (M + (padicValNat 2 h.natAbs + 3 + V : ℕ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hne : 3 ^ (d + 1) - 1 ≠ 0 := by
          have : 3 ≤ 3 ^ (d + 1) := Nat.le_self_pow (by omega) 3
          omega
        have hK : h * ((3 ^ (d + 1) - 1 : ℕ) : ℤ) ≠ 0 :=
          mul_ne_zero hh (by exact_mod_cast hne)
        have hs := hM ν hν _ hK N
        simp only [hfdef, gap_freq_three]
        refine hs.trans ?_
        gcongr
        rw [Int.natAbs_mul, Int.natAbs_natCast,
          padicValNat.mul (Int.natAbs_ne_zero.mpr hh) hne]
        have hlte := padicValNat_two_three_pow_sub_one_le (e := d + 1) (by omega)
        have := hV d (Finset.mem_range.mp hd)
        omega
    _ = N * (M + (padicValNat 2 h.natAbs + 3 + V)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- **Base-3 normality of almost every point `hMap x`, `x ∼ ν`, with no cited input.** -/
theorem ae_isNormal_three_hMap_uncond {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∀ᵐ x ∂ν, IsNormal 3 (hMap x) := by
  have : IsProbabilityMeasure ν := hν.1
  have hG : Measurable hMap := by unfold hMap; fun_prop
  obtain ⟨M, hM0, hSM⟩ := secondMoment_hMap_three_le_gap
  set n : ℕ → ℕ := fun j => (j + 1) ^ 4 with hn
  have hmono : StrictMono n := fun a b hab => by
    simp only [hn]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hratio : Tendsto (fun j => (n (j + 1) : ℝ) / n j) atTop (𝓝 1) := by
    have h1 : Tendsto (fun j : ℕ => (1 + 1 / ((j : ℝ) + 1)) ^ 4) atTop (𝓝 ((1 + 0) ^ 4)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 4)
    rw [show ((1 : ℝ) + 0) ^ 4 = 1 by norm_num] at h1
    refine h1.congr fun j => ?_
    simp only [hn]
    push_cast
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
  refine NormalNumbers.CantorLiouvilleAll.ae_isNormal_of_secondMoment ν (b := 3) (by norm_num)
    hMap hG n hmono hratio ?_
  intro h hh
  set e : ℕ := padicValNat 2 h.natAbs
  set A : ℝ := 1 + 2 * M + 2 * e + 6 with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hp : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun j => by push_cast; ring
  refine (hp.mul_left (A + 4)).of_nonneg_of_le
    (fun j => div_nonneg (integral_nonneg fun ω => by positivity) (by positivity)) (fun j => ?_)
  simp only [Nat.cast_ofNat]
  have hV : ∀ d, d < n j → padicValNat 2 (d + 1) ≤ 2 * (j + 1) ^ 2 := by
    intro d hd
    have h1 := padicValNat_two_sq_le (e := d + 1) (by omega)
    have h2 : padicValNat 2 (d + 1) * padicValNat 2 (d + 1) ≤
        (2 * (j + 1) ^ 2) * (2 * (j + 1) ^ 2) := by
      have : (2 * (j + 1) ^ 2) * (2 * (j + 1) ^ 2) = 4 * (j + 1) ^ 4 := by ring
      simp only [hn] at hd
      omega
    exact Nat.mul_self_le_mul_self_iff.mp h2
  have hb := hSM ν hν h hh (n j) (2 * (j + 1) ^ 2) hV
  set r : ℝ := (j : ℝ) + 1 with hr
  have hr1 : 1 ≤ r := by rw [hr]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hnj : ((n j : ℕ) : ℝ) = r ^ 4 := by simp only [hn, hr]; push_cast; ring
  have hVj : ((2 * (j + 1) ^ 2 : ℕ) : ℝ) = 2 * r ^ 2 := by rw [hr]; push_cast; ring
  rw [hnj] at hb ⊢
  rw [hVj] at hb
  rw [div_le_iff₀ (by positivity)]
  have hr4 : r ^ 4 ≤ r ^ 6 := pow_le_pow_right₀ hr1 (by norm_num)
  have hkey : r ^ 4 + 2 * (r ^ 4 * (M + ((e : ℝ) + 3 + 2 * r ^ 2))) = A * r ^ 4 + 4 * r ^ 6 := by
    rw [hA]; ring
  calc _ ≤ _ := hb
    _ = A * r ^ 4 + 4 * r ^ 6 := hkey
    _ ≤ A * r ^ 6 + 4 * r ^ 6 := by gcongr
    _ = (A + 4) * (1 / r ^ 2) * (r ^ 4) ^ 2 := by
        field_simp

/-- **Almost every Collatz mirror is normal in base 3**, with no cited input.  The base-3 case of
the FROZEN `ae_isNormal_mirrorMeasure` without `HochmanShmerkinTwoMap`.  Proved (lap 11). -/
@[blueprint (title := "Collatz mirror: almost every mirror is normal in base 3, with no cited input")]
theorem ae_isNormal_three_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, IsNormal 3 x := by
  obtain ⟨ν, hν, rfl⟩ := hμ
  let hInv : ℝ → ℝ := fun y => 3 * y - 1
  have hhMeas : Measurable hMap := by
    unfold hMap
    fun_prop
  have hInvMeas : Measurable hInv := by
    dsimp [hInv]
    fun_prop
  have hmapInv : (ν.map hMap).map hInv = ν := by
    rw [Measure.map_map hInvMeas hhMeas]
    convert Measure.map_id
    funext x
    dsimp [hInv, Function.comp_def]
    unfold hMap
    ring
  have hn : ∀ᵐ x ∂ν, IsNormal 3 (hMap x) := ae_isNormal_three_hMap_uncond hν
  have hn' : ∀ᵐ x ∂(ν.map hMap).map hInv, IsNormal 3 (hMap x) := by
    rw [hmapInv]
    exact hn
  filter_upwards [ae_of_ae_map hInvMeas.aemeasurable hn'] with x hx
  convert hx using 1
  dsimp [hInv]
  unfold hMap
  ring

/-- **Almost every Collatz mirror is normal in every base `2^a` and every base `3^a`**, with no
cited input. -/
@[blueprint (title := "Collatz mirror: almost every mirror is normal in every base 2^a and 3^a, with no cited input")]
theorem ae_isNormal_two_three_pow_mirror_uncond {μ : Measure ℝ} (hμ : IsMirrorMeasure μ) :
    ∀ᵐ x ∂μ, ∀ a : ℕ, 0 < a → IsNormal (2 ^ a) x ∧ IsNormal (3 ^ a) x := by
  filter_upwards [ae_isNormal_two_pow_mirror_uncond hμ, ae_isNormal_three_mirror_uncond hμ]
    with x h2 h3 a ha
  exact ⟨h2 a ha, NormalNumbers.PowerBase.isNormal_pow (by norm_num) ha h3⟩

end NormalNumbers.CollatzMirror
