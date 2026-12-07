/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineCoefficients

/-!
# Zero-padded short-lag bounds for the full quadratic family

Padding before Cauchy--Schwarz avoids a shifting error. All correlations use
the original start and truncated time intervals; no uniformity in shifted
starts is needed. The joint coefficient/time cancellation remains open.
-/

namespace NormalNumbers.BorelClass.AffineFejer

open NormalNumbers AffineFourier AffineSecondMoment AffineCoefficients
  AffineLag RadicalDerivative DecayAeNormal
open scoped BigOperators ComplexConjugate
attribute [local instance] Classical.propDecidable

/-- A finite sequence with an initial margin of `K` zeros. -/
noncomputable def pad (u : ℕ → ℂ) (Q K n : ℕ) : ℂ :=
  if n ∈ Finset.Ico K (K + Q) then u (n - K) else 0

private theorem sum_restrict (f : ℕ → ℂ) {a c L : ℕ} (hc : c ≤ L)
    (hf : ∀ n ∈ Finset.range L, n ∉ Finset.Ico a c → f n = 0) :
    (∑ n ∈ Finset.range L, f n) = ∑ n ∈ Finset.Ico a c, f n := by
  symm
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hn).2.trans_le hc)
  · exact hf

/-- Every shifted padded sum equals the original finite sum exactly. -/
theorem sum_pad_shift (u : ℕ → ℂ) (Q K : ℕ) {j : ℕ} (hj : j ≤ K) :
    (∑ n ∈ Finset.range (Q + K), pad u Q K (n + j)) =
      ∑ n ∈ Finset.range Q, u n := by
  rw [sum_restrict (fun n => pad u Q K (n + j))
    (a := K - j) (c := K + Q - j) (L := Q + K) (by omega)]
  · rw [Finset.sum_Ico_eq_sum_range, show K + Q - j - (K - j) = Q by omega]
    apply Finset.sum_congr rfl
    intro n hn
    have hnQ := Finset.mem_range.mp hn
    simp only [pad, Finset.mem_Ico]
    rw [if_pos (by omega), show K - j + n + j - K = n by omega]
  · intro n hn hnI
    simp only [pad, Finset.mem_Ico]
    rw [if_neg (by simpa only [Finset.mem_Ico] using
      (show ¬ (K ≤ n + j ∧ n + j < K + Q) from by
        intro h; apply hnI; exact Finset.mem_Ico.mpr (by omega)))]

/-- Padding turns an ordered pair of shifts into one truncated correlation
at the original start. This is an exact complex identity, before norms. -/
theorem sum_pad_correlation (u : ℕ → ℂ) (Q K : ℕ) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ K) (hkQ : k - j ≤ Q) :
    (∑ n ∈ Finset.range (Q + K),
      pad u Q K (n + j) * conj (pad u Q K (n + k))) =
      ∑ n ∈ Finset.range (Q - (k - j)), u n * conj (u (n + (k - j))) := by
  rw [sum_restrict (fun n => pad u Q K (n + j) * conj (pad u Q K (n + k)))
    (a := K - j) (c := K + Q - k) (L := Q + K) (by omega)]
  · rw [Finset.sum_Ico_eq_sum_range,
      show K + Q - k - (K - j) = Q - (k - j) by omega]
    apply Finset.sum_congr rfl
    intro n hn
    have hnQ := Finset.mem_range.mp hn
    simp only [pad, Finset.mem_Ico]
    rw [if_pos (by omega), if_pos (by omega),
      show K - j + n + j - K = n by omega,
      show K - j + n + k - K = n + (k - j) by omega]
  · intro n hn hnI
    simp only [pad, Finset.mem_Ico]
    split_ifs with hj' hk' hk' <;> simp_all
    omega

/-- Cauchy--Schwarz after exact zero padding, with no boundary-error term. -/
theorem sum_sq_le_padded_window {α : Type*} (S : Finset α)
    (u : α → ℕ → ℂ) (Q K : ℕ) :
    (K : ℝ) ^ 2 * (∑ x ∈ S, ‖∑ n ∈ Finset.range Q, u x n‖ ^ 2) ≤
      (Q + K : ℝ) * (∑ x ∈ S, ∑ n ∈ Finset.range (Q + K),
        ‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖ ^ 2) := by
  have hpoint (x : α) :
      (K : ℝ) ^ 2 * ‖∑ n ∈ Finset.range Q, u x n‖ ^ 2 ≤
        (Q + K : ℝ) * ∑ n ∈ Finset.range (Q + K),
          ‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖ ^ 2 := by
    have he : (∑ n ∈ Finset.range (Q + K),
        ∑ j ∈ Finset.range K, pad (u x) Q K (n + j)) =
        (K : ℂ) * ∑ n ∈ Finset.range Q, u x n := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _j ∈ Finset.range K, ∑ n ∈ Finset.range Q, u x n :=
          Finset.sum_congr rfl fun j hj => sum_pad_shift (u x) Q K
            (Finset.mem_range.mp hj).le
        _ = _ := by simp
    have hs := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le (Finset.range (Q + K))
        (fun n => ∑ j ∈ Finset.range K, pad (u x) Q K (n + j))) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.range (Q + K))
        (f := fun n => ‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖))
    rw [he, norm_mul, Complex.norm_natCast, mul_pow] at hs
    simpa only [Finset.card_range, Nat.cast_add] using hs
  simpa only [← Finset.mul_sum] using Finset.sum_le_sum (fun x _ => hpoint x)

/-- One short lag, with the entire family and time interval inside the sum. -/
noncomputable def correlation {α : Type*} (S : Finset α) (u : α → ℕ → ℂ)
    (Q d : ℕ) : ℂ :=
  ∑ x ∈ S, ∑ n ∈ Finset.range (Q - d), u x n * conj (u x (n + d))

noncomputable def paddedCorrelation {α : Type*} (S : Finset α)
    (u : α → ℕ → ℂ) (Q K j k : ℕ) : ℂ :=
  ∑ x ∈ S, ∑ n ∈ Finset.range (Q + K),
    pad (u x) Q K (n + j) * conj (pad (u x) Q K (n + k))

theorem paddedCorrelation_eq {α : Type*} (S : Finset α) (u : α → ℕ → ℂ)
    (Q K : ℕ) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ K) (hkQ : k - j ≤ Q) :
    paddedCorrelation S u Q K j k = correlation S u Q (k - j) := by
  unfold paddedCorrelation correlation
  exact Finset.sum_congr rfl fun x _ => sum_pad_correlation (u x) Q K hjk hk hkQ

private theorem paddedCorrelation_swap_re {α : Type*} (S : Finset α)
    (u : α → ℕ → ℂ) (Q K j k : ℕ) :
    (paddedCorrelation S u Q K j k).re = (paddedCorrelation S u Q K k j).re := by
  simp only [paddedCorrelation, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem padded_energy_eq {α : Type*} (S : Finset α)
    (u : α → ℕ → ℂ) (Q K : ℕ) :
    (∑ x ∈ S, ∑ n ∈ Finset.range (Q + K),
      ‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖ ^ 2) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (paddedCorrelation S u Q K j k).re := by
  have hex (x : α) (n : ℕ) :
      ‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖ ^ 2 =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
        (pad (u x) Q K (n + j) * conj (pad (u x) Q K (n + k))).re := by
    rw [← Complex.ofReal_re (‖∑ j ∈ Finset.range K, pad (u x) Q K (n + j)‖ ^ 2),
      ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    simp only [Complex.re_sum]
  simp_rw [hex]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [paddedCorrelation, Complex.re_sum]
  rw [Finset.sum_comm]

/-- A finite Fejér bound. Only positive lags below `K` are estimated; the norm
is taken after summing over every family member and every observation time. -/
@[blueprint (title := "Exact zero padding removes the finite correlation-window boundary cost")]
theorem sum_sq_le_fejer {α : Type*} (S : Finset α) (u : α → ℕ → ℂ)
    (hu : ∀ x ∈ S, ∀ n, ‖u x n‖ ≤ 1) (Q K : ℕ) (hKQ : K ≤ Q)
    {E : ℝ} (hE : 0 ≤ E)
    (hcorr : ∀ d, 0 < d → d < K → ‖correlation S u Q d‖ ≤ E) :
    (K : ℝ) ^ 2 * (∑ x ∈ S, ‖∑ n ∈ Finset.range Q, u x n‖ ^ 2) ≤
      (Q + K : ℝ) * ((K : ℝ) * Q * S.card + (K : ℝ) * (K - 1 : ℝ) * E) := by
  have hentry (j : ℕ) (hj : j ∈ Finset.range K) (k : ℕ) (hk : k ∈ Finset.range K) :
      (paddedCorrelation S u Q K j k).re ≤
        (if j = k then (Q : ℝ) * S.card else E) := by
    have hjK := Finset.mem_range.mp hj
    have hkK := Finset.mem_range.mp hk
    by_cases he : j = k
    · subst k
      rw [if_pos rfl, paddedCorrelation_eq S u Q K le_rfl hjK.le (by omega)]
      simp only [Nat.sub_self, correlation, Nat.sub_zero, Nat.add_zero, Complex.re_sum]
      calc
        _ ≤ ∑ _x ∈ S, ∑ _n ∈ Finset.range Q, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          apply Finset.sum_le_sum
          intro n _
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          simpa using pow_le_pow_left₀ (norm_nonneg _) (hu x hx n) 2
        _ = _ := by simp; ring
    · rw [if_neg he]
      rcases le_total j k with hjk | hkj
      · rw [paddedCorrelation_eq S u Q K hjk hkK.le (by omega)]
        exact (Complex.re_le_norm _).trans (hcorr (k - j) (by omega) (by omega))
      · rw [paddedCorrelation_swap_re, paddedCorrelation_eq S u Q K hkj hjK.le (by omega)]
        exact (Complex.re_le_norm _).trans (hcorr (j - k) (by omega) (by omega))
  have hsum := Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => hentry j hj k hk
  have heq : (∑ j ∈ Finset.range K, ∑ k ∈ Finset.range K,
      if j = k then (Q : ℝ) * S.card else E) =
      (K : ℝ) * Q * S.card + (K : ℝ) * (K - 1 : ℝ) * E := by
    have hi (j k : ℕ) : (if j = k then (Q : ℝ) * S.card else E) =
        E + (if j = k then (Q : ℝ) * S.card - E else 0) := by split <;> ring
    simp_rw [hi, Finset.sum_add_distrib]
    have hd (j : ℕ) (hj : j ∈ Finset.range K) :
        (∑ k ∈ Finset.range K, if j = k then (Q : ℝ) * S.card - E else 0) =
          (Q : ℝ) * S.card - E := by rw [Finset.sum_ite_eq, if_pos hj]
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hd]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [heq] at hsum
  have hs := sum_sq_le_padded_window S u Q K
  rw [padded_energy_eq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

/-- The padded inequality uses precisely the existing signed short lag sum,
up to conjugation; no shifted start appears. -/
theorem correlation_phase_eq (S : Finset ℝ) (b N T : ℕ) (h : ℤ) (d : ℕ) :
    correlation S (fun x n => ee ((h : ℝ) * (b : ℝ) ^ (T + n) * x)) (N - T) d =
      conj (lagSum S b N T h d) := by
  unfold correlation lagSum rootSum
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro x _
  rw [conj_ee, conj_ee, ← ee_add]
  congr 1
  ring

/-- The full tail moment from short, same-start correlations. There is no
term proportional to `(K/N)^2` and no shifted-start hypothesis. -/
@[blueprint (title := "Same-start short lags bound quadratic tail moments without a boundary loss")]
theorem tailMoment_le_of_short_lags (S : Finset ℝ) (b N T K : ℕ)
    (h : ℤ) (hN : 0 < N) (hK : 0 < K) (hKQ : K ≤ N - T)
    {E : ℝ} (hE : 0 ≤ E)
    (hcorr : ∀ d, 0 < d → d < K → ‖lagSum S b N T h d‖ ≤ E) :
    tailMoment S b N T h ≤ 2 * S.card / K + 2 * E / N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hQ : ((N - T : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N T
  have hKQR : (K : ℝ) ≤ (N - T : ℕ) := by exact_mod_cast hKQ
  have hs := sum_sq_le_fejer S
    (fun x n => ee ((h : ℝ) * (b : ℝ) ^ (T + n) * x))
    (fun x _ n => (norm_ee _).le) (N - T) K hKQ hE
    (fun d hd hdK => by simpa only [correlation_phase_eq, Complex.norm_conj] using hcorr d hd hdK)
  let V : ℝ := ∑ x ∈ S, ‖∑ n ∈ Finset.range (N - T),
    ee ((h : ℝ) * (b : ℝ) ^ (T + n) * x)‖ ^ 2
  have hi : (K : ℝ) * (N - T : ℕ) * S.card + (K : ℝ) * (K - 1 : ℝ) * E ≤
      (K : ℝ) * N * S.card + (K : ℝ) ^ 2 * E := by
    calc
      _ ≤ (K : ℝ) * N * S.card + (K : ℝ) * K * E := by gcongr; linarith
      _ = _ := by ring
  have hb : (K : ℝ) ^ 2 * V ≤
      (2 * (N : ℝ)) * ((K : ℝ) * N * S.card + (K : ℝ) ^ 2 * E) := by
    refine hs.trans ?_
    calc
      _ ≤ (((N - T : ℕ) : ℝ) + K) *
          ((K : ℝ) * N * S.card + (K : ℝ) ^ 2 * E) :=
        mul_le_mul_of_nonneg_left hi (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hv : V ≤ (2 * (N : ℝ)) *
      ((K : ℝ) * N * S.card + (K : ℝ) ^ 2 * E) / (K : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hKR)).mpr
    nlinarith [hb]
  have ht : tailMoment S b N T h = V / (N : ℝ) ^ 2 := by
    unfold tailMoment tailMean V
    simp only [Finset.sum_Ico_eq_sum_range, norm_div, Complex.norm_natCast, div_pow]
    rw [← Finset.sum_div]
  rw [ht]
  refine (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans_eq ?_
  field_simp
  <;> ring

/-- The remaining analytic input is a bound `E h` on each positive short lag
of the full primitive coefficient family. Its sum over all modes stays explicit. -/
noncomputable def fejerBudget (H N T K R : ℕ) (E : ℤ → ℝ) : ℝ :=
  8 * R * (2 * (H : ℝ) + 1) ^ 3 * ((T : ℝ) / N) ^ 2 +
    16 * R * (2 * (H : ℝ) + 1) ^ 3 / K +
    4 * (∑ h ∈ modes R, E h) / N

/-- A same-start, short-lag estimate at full height bounds the actual exception
count. Every signed mode and primitive quadratic root branch is retained. -/
@[blueprint (title := "Short primitive coefficient lags control Fourier scarcity without shifting loss")]
theorem fourierBadPoints_lt_of_fejer_budget {b N T K R H M : ℕ}
    (hTN : T ≤ N) (hN : 0 < N) (hK : 0 < K) (hKQ : K ≤ N - T)
    (E : ℤ → ℝ) (hE : ∀ h ∈ modes R, 0 ≤ E h)
    (hcorr : ∀ h ∈ modes R, ∀ d, 0 < d → d < K →
      ‖coefficientLag H b N T h d‖ ≤ E h)
    {delta : ℝ} (hd : 0 < delta)
    (hbudget : fejerBudget H N T K R E < (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_tail_budget hTN hd
  apply lt_of_le_of_lt _ hbudget
  have hc : ((roots H).card : ℝ) ≤ 2 * (2 * (H : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_roots_le H
  have hw (h : ℤ) (hh : h ∈ modes R) : tailMoment (roots H) b N T h ≤
      4 * (2 * (H : ℝ) + 1) ^ 3 / K + 2 * E h / N := by
    refine (tailMoment_le_of_short_lags _ _ _ _ _ _ hN hK hKQ (hE h hh)
      (fun d hd hdK => by simpa only [lagSum_eq_coefficients] using hcorr h hh d hd hdK)).trans ?_
    calc
      _ ≤ 2 * (2 * (2 * (H : ℝ) + 1) ^ 3) / K + 2 * E h / N := by gcongr
      _ = _ := by ring
  have hh := add_le_add (prefix_cost_le H R N T)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := modes R) hw) (by norm_num : (0 : ℝ) ≤ 2))
  refine hh.trans_eq ?_
  unfold fejerBudget
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_modes,
    Nat.cast_mul, Nat.cast_ofNat, ← Finset.sum_div, ← Finset.mul_sum]
  ring

/-- Coherent control: no short-lag cancellation holds for constant phases. -/
theorem correlation_one {α : Type*} (S : Finset α) (Q d : ℕ) :
    correlation S (fun _ _ => 1) Q d = (S.card : ℂ) * (Q - d : ℕ) := by
  simp [correlation]

/-- Empty and truncated controls for the exact statistic. -/
theorem correlation_empty (u : ℝ → ℕ → ℂ) (Q d : ℕ) :
    correlation ∅ u Q d = 0 := by simp [correlation]

theorem correlation_of_length_le {α : Type*} (S : Finset α)
    (u : α → ℕ → ℂ) {Q d : ℕ} (hd : Q ≤ d) :
    correlation S u Q d = 0 := by simp [correlation, Nat.sub_eq_zero_of_le hd]

/-- At a one-point window there is no off-diagonal estimate to supply. -/
theorem one_window_no_positive_lag : ¬ ∃ d : ℕ, 0 < d ∧ d < 1 := by omega

/-- The rational singleton forces a linear-in-time error at lag one. -/
theorem coherent_error_floor {Q K : ℕ} (hQ : 1 ≤ Q) (hK : 1 < K) {E : ℝ}
    (hcorr : ∀ d, 0 < d → d < K →
      ‖correlation ({0} : Finset ℝ) (fun _ _ => 1) Q d‖ ≤ E) :
    (Q : ℝ) - 1 ≤ E := by
  have hh := hcorr 1 (by omega) hK
  simp only [correlation_one, Finset.card_singleton, Nat.cast_one, one_mul,
    Complex.norm_natCast] at hh
  simpa only [Nat.cast_sub hQ, Nat.cast_one] using hh

/-- Perfect cancellation leaves just the diagonal cost, even at `N=K`.
This is a statement about the deterministic budget, not an assertion that
quadratic coefficients satisfy perfect cancellation. -/
theorem fejerBudget_zero_error (H N K R : ℕ) :
    fejerBudget H N 0 K R (fun _ => 0) =
      16 * R * (2 * (H : ℝ) + 1) ^ 3 / K := by
  simp [fejerBudget]

/-- Any positive target budget is affordable with `N=K` when the analytic
error vanishes. The older shifting-error horizon floor is not intrinsic. -/
@[blueprint (title := "The zero-padded diagonal budget is affordable with horizon equal to window")]
theorem exists_diagonal_budget (H R : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ K : ℕ, 0 < K ∧ fejerBudget H K 0 K R (fun _ => 0) < B := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max (0 : ℝ)
    (16 * R * (2 * (H : ℝ) + 1) ^ 3 / B))
  have hKR : (0 : ℝ) < K := (le_max_left _ _).trans_lt hK
  refine ⟨K, by exact_mod_cast hKR, ?_⟩
  rw [fejerBudget_zero_error]
  apply (div_lt_iff₀ hKR).mpr
  have hb := (div_lt_iff₀ hB).mp ((le_max_right _ _).trans_lt hK)
  nlinarith [hb]

/-- At the actual affine height and mode scales, a horizon and window of
`C*M^5` afford the diagonal budget. This prices only the deterministic terms:
no vanishing of the coefficient correlations is asserted. -/
@[blueprint (title := "The affine Fejer diagonal budget admits a fifth-power horizon")]
theorem affine_diagonal_budget (H0 R0 M C : ℕ) (hM : 0 < M) (hC : 0 < C)
    {delta : ℝ}
    (hconstant : 48 * R0 * (18 * (H0 : ℝ) + 1) ^ 3 < C * delta ^ 2) :
    fejerBudget (9 * H0 * M ^ 2) (C * M ^ 5) 0 (C * M ^ 5)
      ((2 * M + 1) * R0) (fun _ => 0) < (M : ℝ) ^ 2 * delta ^ 2 := by
  rw [fejerBudget_zero_error]
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hden : (0 : ℝ) < (C * M ^ 5 : ℕ) := by exact_mod_cast (by positivity : 0 < C * M ^ 5)
  apply (div_lt_iff₀ hden).mpr
  push_cast
  have hheight : 2 * (9 * (H0 : ℝ) * (M : ℝ) ^ 2) + 1 ≤
      (18 * (H0 : ℝ) + 1) * (M : ℝ) ^ 2 := by nlinarith [sq_nonneg ((M : ℝ) - 1)]
  calc
    _ ≤ 16 * (3 * (M : ℝ) * R0) *
        ((18 * (H0 : ℝ) + 1) * (M : ℝ) ^ 2) ^ 3 := by
      gcongr
      linarith
    _ = (48 * R0 * (18 * (H0 : ℝ) + 1) ^ 3) * (M : ℝ) ^ 7 := by ring
    _ < (C * delta ^ 2) * (M : ℝ) ^ 7 :=
      mul_lt_mul_of_pos_right hconstant (pow_pos hMR _)
    _ = _ := by ring

end NormalNumbers.BorelClass.AffineFejer
