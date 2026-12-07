/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.AffineResonance

/-!
# The frequency range of a coefficient second-derivative estimate

On the monic rectangle, the curvature of `-sqrt(u^2-c)` in `c` has size
`L^(-3)`. Summing a second-derivative estimate over the `L` values of `u`
suggests the cost `sqrt(L*|t|) + sqrt(L^5/|t|)`, clipped at `L^2`.
We define that candidate cost explicitly; we do NOT assert a van der Corput
theorem with constant one. Even this optimistic cost saturates for
`|t| >= L^3`. The actual lacunary moment contains a positive proportion of
such pairs at every sufficiently late horizon, so this envelope cannot
certify the affine moment budget. This is not a lower bound for the signed
moment or for the radical sum itself.
-/

namespace NormalNumbers.BorelClass.RadicalDerivative

open NormalNumbers AffineFourier AffineSecondMoment AffineResonance
  DiscriminantCost DecayAeNormal
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Magnitude of the second derivative of `-sqrt(u^2-c)` in `c`.
The algebraic scale bounds below do not assume an exponential-sum estimate. -/
noncomputable def curvature (u c : ℝ) : ℝ :=
  1 / (4 * (u ^ 2 - c) * Real.sqrt (u ^ 2 - c))

theorem radical_hasDerivAt {u c : ℝ} (hc : c < u ^ 2) :
    HasDerivAt (fun y : ℝ => -Real.sqrt (u ^ 2 - y))
      (1 / (2 * Real.sqrt (u ^ 2 - c))) c := by
  have h := (((hasDerivAt_id c).const_sub (u ^ 2)).sqrt
    (by linarith : u ^ 2 - c ≠ 0)).neg
  convert h using 1
  · rfl
  · simp only [id_eq, neg_div, neg_neg]

theorem radical_secondDerivAt {u c : ℝ} (hc : c < u ^ 2) :
    HasDerivAt (fun y : ℝ => 1 / (2 * Real.sqrt (u ^ 2 - y)))
      (curvature u c) c := by
  have hd : 0 < u ^ 2 - c := by linarith
  have hs : Real.sqrt (u ^ 2 - c) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have h := ((((hasDerivAt_id c).const_sub (u ^ 2)).sqrt hd.ne').const_mul 2).inv
    (mul_ne_zero (by norm_num) hs)
  simp only [id_eq] at h
  simp only [one_div] at ⊢
  convert h using 1
  unfold curvature
  have hsq := Real.sq_sqrt hd.le
  field_simp [hs, hd.ne']
  nlinarith [congrArg (fun y : ℝ => y * Real.sqrt (u ^ 2 - c)) hsq]

theorem curvature_bounds {L u c : ℝ} (hL : 1 ≤ L)
    (hu : L + 1 ≤ u) (hu' : u ≤ 2 * L) (hc : 1 ≤ c) (hc' : c ≤ L) :
    1 / (32 * L ^ 3) ≤ curvature u c ∧
      curvature u c ≤ 1 / (4 * L ^ 3) := by
  have hL0 : 0 < L := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hdlo : L ^ 2 ≤ u ^ 2 - c := by nlinarith
  have hdhi : u ^ 2 - c ≤ 4 * L ^ 2 := by nlinarith
  have hd0 : 0 < u ^ 2 - c := lt_of_lt_of_le (sq_pos_of_pos hL0) hdlo
  have hs := Real.sq_sqrt hd0.le
  have hs0 := Real.sqrt_nonneg (u ^ 2 - c)
  have hslo : L ≤ Real.sqrt (u ^ 2 - c) := by nlinarith
  have hshi : Real.sqrt (u ^ 2 - c) ≤ 2 * L := by nlinarith
  have hlo : 4 * L ^ 3 ≤ 4 * (u ^ 2 - c) * Real.sqrt (u ^ 2 - c) := by
    calc
      _ = 4 * L ^ 2 * L := by ring
      _ ≤ _ := mul_le_mul (by nlinarith) hslo hL0.le (by positivity)
  have hhi : 4 * (u ^ 2 - c) * Real.sqrt (u ^ 2 - c) ≤ 32 * L ^ 3 := by
    calc
      _ ≤ (4 * (4 * L ^ 2)) * (2 * L) :=
        mul_le_mul (by nlinarith) hshi hs0 (by positivity)
      _ = _ := by ring
  exact ⟨one_div_le_one_div_of_le (by positivity) hhi,
    one_div_le_one_div_of_le (by positivity) hlo⟩

/-- Optimistic coefficient second-derivative cost, including the trivial cap.
Larger analytic constants only increase the unclipped expression. -/
noncomputable def derivativeCost (L : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (L : ℝ) ^ 2 else
    min ((L : ℝ) ^ 2)
      (Real.sqrt (L * |t|) + Real.sqrt ((L : ℝ) ^ 5 / |t|))

theorem derivativeCost_nonneg (L : ℕ) (t : ℝ) : 0 ≤ derivativeCost L t := by
  unfold derivativeCost
  split_ifs <;> positivity

theorem derivativeCost_le (L : ℕ) (t : ℝ) : derivativeCost L t ≤ (L : ℝ) ^ 2 := by
  unfold derivativeCost
  split_ifs
  · rfl
  · exact min_le_left _ _

/-- The high-frequency term alone reaches the trivial bound at `L^3`.
This concerns the candidate expression, not the actual exponential sum. -/
@[blueprint (title := "Coefficient second-derivative cost saturates above cubic frequency")]
theorem derivativeCost_eq_of_large {L : ℕ} {t : ℝ}
    (ht : (L : ℝ) ^ 3 ≤ |t|) : derivativeCost L t = (L : ℝ) ^ 2 := by
  unfold derivativeCost
  split_ifs with h
  · rfl
  · apply min_eq_left
    have hmul : (L : ℝ) ^ 4 ≤ L * |t| := by
      nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hs := Real.sq_sqrt (show 0 ≤ (L : ℝ) * |t| by positivity)
    have hs0 := Real.sqrt_nonneg ((L : ℝ) * |t|)
    have hbound : (L : ℝ) ^ 2 ≤ Real.sqrt (L * |t|) := by nlinarith
    exact hbound.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))

/-- The full time-pair cost, with the same normalization as the signed moment. -/
noncomputable def derivativeMomentCost (L b N : ℕ) (h : ℤ) : ℝ :=
  (∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
    derivativeCost L ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))) / (N : ℝ) ^ 2

theorem derivativeMomentCost_nonneg (L b N : ℕ) (h : ℤ) :
    0 ≤ derivativeMomentCost L b N h := by
  apply div_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => derivativeCost_nonneg _ _

/-- The candidate cost has the intended consumer: any bound of this shape
on the radical sums bounds the actual monic Fourier moment. The hypothesis
is explicit; no exponential-sum theorem is asserted at these constants. -/
theorem moment_le_derivativeMomentCost_of_bound (L b N : ℕ) (h : ℤ)
    (hbound : ∀ t : ℤ, ‖radicalSum L t‖ ≤ derivativeCost L t) :
    moment (monicRoots L) b N h ≤ derivativeMomentCost L b N h := by
  rw [moment_eq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro n _
  have ht : (h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n) =
      ((h * ((b : ℤ) ^ m - (b : ℤ) ^ n) : ℤ) : ℝ) := by push_cast; rfl
  rw [ht, rootSum_monicRoots_eq_radicalSum]
  exact (Complex.re_le_norm _).trans (hbound _)

/-- Every cross pair between the first and second half of the horizon has
frequency at least `b^(T-1)`, even for the smallest nonzero mode. -/
theorem cross_frequency_large {b T m n : ℕ} (hb : 2 ≤ b) (hT : 0 < T)
    (hm : T ≤ m) (hn : n < T) {h : ℤ} (hh : h ≠ 0) :
    (b : ℝ) ^ (T - 1) ≤ |(h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n)| := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hpn : (b : ℝ) ^ n ≤ (b : ℝ) ^ (T - 1) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hpm : (b : ℝ) ^ T ≤ (b : ℝ) ^ m := pow_le_pow_right₀ hb1 hm
  have hpow : (b : ℝ) ^ T = (b : ℝ) ^ (T - 1) * b := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow] at hpm
  have hp0 : (0 : ℝ) ≤ (b : ℝ) ^ (T - 1) := by positivity
  have hgap : (b : ℝ) ^ (T - 1) ≤ (b : ℝ) ^ m - (b : ℝ) ^ n := by
    nlinarith
  have hhR : (1 : ℝ) ≤ |(h : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hh)
  rw [abs_mul, abs_of_nonneg (hp0.trans hgap)]
  nlinarith [mul_le_mul_of_nonneg_right hhR (hp0.trans hgap)]

/-- A rectangle of `T^2` time pairs has saturated cost; it fits in every
horizon `N >= 2T`. No signed root-sum lower bound is used. -/
theorem cross_rectangle_cost {L b N T : ℕ} (hb : 2 ≤ b) (hT : 0 < T)
    (hTN : 2 * T ≤ N) (hlarge : (L : ℝ) ^ 3 ≤ (b : ℝ) ^ (T - 1))
    {h : ℤ} (hh : h ≠ 0) :
    (T : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
        derivativeCost L ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n)) := by
  let f : ℕ → ℕ → ℝ := fun m n =>
    derivativeCost L ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))
  have heq : (∑ m ∈ Finset.Ico T (2 * T), ∑ n ∈ Finset.range T, f m n) =
      (T : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have he (m : ℕ) (hm : m ∈ Finset.Ico T (2 * T))
        (n : ℕ) (hn : n ∈ Finset.range T) : f m n = (L : ℝ) ^ 2 := by
      apply derivativeCost_eq_of_large
      exact hlarge.trans (cross_frequency_large hb hT
        (Finset.mem_Ico.mp hm).1 (Finset.mem_range.mp hn) hh)
    simp_rw [Finset.sum_congr rfl (fun m hm =>
      Finset.sum_congr rfl (fun n hn => he m hm n hn))]
    simp [show 2 * T - T = T by omega, sq, mul_assoc]
  rw [← heq]
  calc
    _ ≤ ∑ m ∈ Finset.Ico T (2 * T), ∑ n ∈ Finset.range N, f m n := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show T ≤ N by omega))
      intro n _ _
      exact derivativeCost_nonneg _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hTN)
      · intro m _ _
        exact Finset.sum_nonneg fun n _ => derivativeCost_nonneg _ _

/-- At late horizons at least one ninth of the trivial cost survives.
The constant also covers odd horizons, using `T = N/2`. -/
@[blueprint (title := "Late lacunary moments saturate the coefficient derivative envelope")]
theorem derivativeMomentCost_floor {L b N : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N)
    (hlarge : (L : ℝ) ^ 3 ≤ (b : ℝ) ^ (N / 2 - 1))
    {h : ℤ} (hh : h ≠ 0) :
    (L : ℝ) ^ 2 / 9 ≤ derivativeMomentCost L b N h := by
  have hT : 0 < N / 2 := by omega
  have hTN : 2 * (N / 2) ≤ N := by omega
  have hNT : N ≤ 3 * (N / 2) := by omega
  have hc := cross_rectangle_cost hb hT hTN hlarge hh
  have hNr : (0 : ℝ) < N := by positivity
  have hNTr : (N : ℝ) ≤ 3 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hNT
  have hsq : (N : ℝ) ^ 2 ≤ 9 * ((N / 2 : ℕ) : ℝ) ^ 2 := by nlinarith
  unfold derivativeMomentCost
  apply (le_div_iff₀ (sq_pos_of_pos hNr)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hsq (sq_nonneg (L : ℝ))]

/-- The actual mode union and affine height retain the obstruction. A valid
majorant for the full root moment must also accommodate this monic subset,
which has `M^4` distinct roots at height `9HM^2`. -/
@[blueprint (title := "Second-derivative envelopes cannot meet the affine Fourier moment budget")]
theorem not_derivative_budget {b N M K H : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N)
    (hM : 3 ≤ M) (hK : 1 ≤ K) (hH : 1 ≤ H)
    (hlarge : ((M ^ 2 : ℕ) : ℝ) ^ 3 ≤ (b : ℝ) ^ (N / 2 - 1))
    {delta : ℝ} (hd : 0 ≤ delta) (hd1 : delta ≤ 1) :
    monicRoots (M ^ 2) ⊆ roots (9 * H * M ^ 2) ∧
      ¬ (∑ h ∈ modes ((2 * M + 1) * K), derivativeMomentCost (M ^ 2) b N h) <
        delta ^ 2 * (M : ℝ) ^ 2 := by
  refine ⟨monicRoots_subset_roots (by nlinarith), ?_⟩
  have hfloor := derivativeMomentCost_floor hb hN hlarge (h := 1) (by norm_num)
  have hone : (1 : ℤ) ∈ modes ((2 * M + 1) * K) := by
    apply (mem_modes _ _).mpr
    exact ⟨by norm_num, by simpa using (show 1 ≤ (2 * M + 1) * K by nlinarith)⟩
  have hsum := Finset.single_le_sum
    (fun h _ => derivativeMomentCost_nonneg (M ^ 2) b N h) hone
  have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hsq : (9 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hdsq : delta ^ 2 ≤ 1 := by nlinarith
  push_cast at hfloor
  apply not_lt_of_ge
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (M : ℝ)),
    mul_le_mul_of_nonneg_right hdsq (sq_nonneg (M : ℝ))]

/-- A tail sum normalized by the ORIGINAL horizon, so that no factor is lost
when it is combined with a discarded prefix. -/
noncomputable def tailMean (b : ℕ) (x : ℝ) (h : ℤ) (N T : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ico T N, ee (h * (b : ℝ) ^ n * x)) / N

noncomputable def tailMoment (S : Finset ℝ) (b N T : ℕ) (h : ℤ) : ℝ :=
  ∑ x ∈ S, ‖tailMean b x h N T‖ ^ 2

theorem tailMoment_eq (S : Finset ℝ) (b N T : ℕ) (h : ℤ) :
    tailMoment S b N T h =
      (∑ m ∈ Finset.Ico T N, ∑ n ∈ Finset.Ico T N,
        (rootSum S ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))).re) / (N : ℝ) ^ 2 := by
  have hex (x : ℝ) :
      ‖∑ n ∈ Finset.Ico T N, ee ((h : ℝ) * (b : ℝ) ^ n * x)‖ ^ 2 =
        (∑ m ∈ Finset.Ico T N, ∑ n ∈ Finset.Ico T N,
          ee ((h : ℝ) * (b : ℝ) ^ m * x - (h : ℝ) * (b : ℝ) ^ n * x)).re := by
    have hc : ((‖∑ n ∈ Finset.Ico T N, ee ((h : ℝ) * (b : ℝ) ^ n * x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Ico T N, ∑ n ∈ Finset.Ico T N,
          ee ((h : ℝ) * (b : ℝ) ^ m * x - (h : ℝ) * (b : ℝ) ^ n * x) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      rw [conj_ee, ← ee_add, sub_eq_add_neg]
    exact congrArg Complex.re hc
  unfold tailMoment tailMean
  simp only [norm_div, Complex.norm_natCast, div_pow]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [hex, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp only [rootSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  ring

/-- The same derivative envelope after a prefix has been discarded. -/
noncomputable def derivativeTailCost (L b N T : ℕ) (h : ℤ) : ℝ :=
  (∑ m ∈ Finset.Ico T N, ∑ n ∈ Finset.Ico T N,
    derivativeCost L ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))) / (N : ℝ) ^ 2

theorem tailMoment_le_derivativeTailCost_of_bound (L b N T : ℕ) (h : ℤ)
    (hbound : ∀ t : ℤ, ‖radicalSum L t‖ ≤ derivativeCost L t) :
    tailMoment (monicRoots L) b N T h ≤ derivativeTailCost L b N T h := by
  rw [tailMoment_eq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro n _
  have ht : (h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n) =
      ((h * ((b : ℤ) ^ m - (b : ℤ) ^ n) : ℤ) : ℝ) := by push_cast; rfl
  rw [ht, rootSum_monicRoots_eq_radicalSum]
  exact (Complex.re_le_norm _).trans (hbound _)

/-- Discarding even the first quarter of observations does not repair the
derivative envelope. The surviving middle two quarters contain `T^2`
saturated pairs. Any earlier prefix cutoff is covered by the same bound. -/
@[blueprint (title := "Removing the early prefix does not repair derivative saturation")]
theorem derivativeTailCost_floor {L b T a : ℕ} (hb : 2 ≤ b) (hT : 0 < T)
    (ha : a ≤ T) (hlarge : (L : ℝ) ^ 3 ≤ (b : ℝ) ^ (2 * T - 1))
    {h : ℤ} (hh : h ≠ 0) :
    (L : ℝ) ^ 2 / 16 ≤ derivativeTailCost L b (4 * T) a h := by
  let f : ℕ → ℕ → ℝ := fun m n =>
    derivativeCost L ((h : ℝ) * ((b : ℝ) ^ m - (b : ℝ) ^ n))
  have heq : (∑ m ∈ Finset.Ico (2 * T) (3 * T), ∑ n ∈ Finset.Ico T (2 * T), f m n) =
      (T : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
    have he (m : ℕ) (hm : m ∈ Finset.Ico (2 * T) (3 * T))
        (n : ℕ) (hn : n ∈ Finset.Ico T (2 * T)) : f m n = (L : ℝ) ^ 2 := by
      apply derivativeCost_eq_of_large
      exact hlarge.trans (cross_frequency_large hb (by omega : 0 < 2 * T)
        (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hn).2 hh)
    simp_rw [Finset.sum_congr rfl (fun m hm =>
      Finset.sum_congr rfl (fun n hn => he m hm n hn))]
    simp [show 3 * T - 2 * T = T by omega, show 2 * T - T = T by omega, sq, mul_assoc]
  have hsub1 : Finset.Ico (2 * T) (3 * T) ⊆ Finset.Ico a (4 * T) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  have hsub2 : Finset.Ico T (2 * T) ⊆ Finset.Ico a (4 * T) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn ⊢
    omega
  have hsum : (T : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤
      ∑ m ∈ Finset.Ico a (4 * T), ∑ n ∈ Finset.Ico a (4 * T), f m n := by
    rw [← heq]
    calc
      _ ≤ ∑ m ∈ Finset.Ico (2 * T) (3 * T), ∑ n ∈ Finset.Ico a (4 * T), f m n := by
        apply Finset.sum_le_sum
        intro m _
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun n _ _ => derivativeCost_nonneg _ _)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub1
        (fun m _ _ => Finset.sum_nonneg fun n _ => derivativeCost_nonneg _ _)
  unfold derivativeTailCost
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((4 * T : ℕ) : ℝ) ^ 2)).mpr
  push_cast
  nlinarith

/-- Even the tail-only envelope, before paying the prefix and cross-term
charges, exceeds the full affine target. -/
@[blueprint (title := "The derivative tail envelope also misses the full affine mode budget")]
theorem not_derivativeTail_budget {b T a M K : ℕ} (hb : 2 ≤ b) (hT : 0 < T)
    (ha : a ≤ T) (hM : 4 ≤ M) (hK : 1 ≤ K)
    (hlarge : ((M ^ 2 : ℕ) : ℝ) ^ 3 ≤ (b : ℝ) ^ (2 * T - 1))
    {delta : ℝ} (hd : 0 ≤ delta) (hd1 : delta ≤ 1) :
    ¬ (∑ h ∈ modes ((2 * M + 1) * K), derivativeTailCost (M ^ 2) b (4 * T) a h) <
      delta ^ 2 * (M : ℝ) ^ 2 := by
  have hfloor := derivativeTailCost_floor hb hT ha hlarge (h := 1) (by norm_num)
  have hone : (1 : ℤ) ∈ modes ((2 * M + 1) * K) := by
    apply (mem_modes _ _).mpr
    exact ⟨by norm_num, by simpa using (show 1 ≤ (2 * M + 1) * K by nlinarith)⟩
  have hn (h : ℤ) : 0 ≤ derivativeTailCost (M ^ 2) b (4 * T) a h := by
    apply div_nonneg _ (sq_nonneg _)
    exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ => derivativeCost_nonneg _ _
  have hsum := Finset.single_le_sum (fun h _ => hn h) hone
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hsq : (16 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hdsq : delta ^ 2 ≤ 1 := by nlinarith
  push_cast at hfloor
  apply not_lt_of_ge
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg (M : ℝ)),
    mul_le_mul_of_nonneg_right hdsq (sq_nonneg (M : ℝ))]

private theorem norm_add_sq_le {z w : ℂ} {a : ℝ} (hz : ‖z‖ ≤ a) :
    ‖z + w‖ ^ 2 ≤ 2 * a ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hn : ‖z + w‖ ≤ a + ‖w‖ := (norm_add_le z w).trans (add_le_add hz le_rfl)
  calc
    _ ≤ (a + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ _ := by nlinarith [sq_nonneg (a - ‖w‖)]

theorem rawMean_sq_le_prefix_tail (b : ℕ) (x : ℝ) (h : ℤ)
    {N T : ℕ} (hTN : T ≤ N) :
    ‖rawMean b x h N‖ ^ 2 ≤ 2 * ((T : ℝ) / N) ^ 2 +
      2 * ‖tailMean b x h N T‖ ^ 2 := by
  let P : ℂ := (∑ n ∈ Finset.range T, ee (h * (b : ℝ) ^ n * x)) / N
  have heq : rawMean b x h N = P + tailMean b x h N T := by
    unfold rawMean tailMean P
    rw [← Finset.sum_range_add_sum_Ico _ hTN, add_div]
  have hP : ‖P‖ ≤ (T : ℝ) / N := by
    dsimp [P]
    rw [norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    exact (norm_sum_le _ _).trans (by simp [norm_ee])
  calc
    _ = ‖P + tailMean b x h N T‖ ^ 2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) heq
    _ ≤ _ := norm_add_sq_le (z := P) (w := tailMean b x h N T)
      (a := (T : ℝ) / N) hP

/-- Removing `T` initial observations costs quadratically in `T/N` in the
second moment. This includes all prefix/tail cross terms by Cauchy--Schwarz. -/
@[blueprint (title := "Discarding the early Fourier prefix has a quadratic horizon cost")]
theorem moment_le_prefix_tail (S : Finset ℝ) (b : ℕ) (h : ℤ)
    {N T : ℕ} (hTN : T ≤ N) :
    moment S b N h ≤ 2 * S.card * ((T : ℝ) / N) ^ 2 +
      2 * tailMoment S b N T h := by
  unfold moment tailMoment
  simp_rw [fourierMean_orbit_eq_rawMean]
  calc
    _ ≤ ∑ x ∈ S, (2 * ((T : ℝ) / N) ^ 2 + 2 * ‖tailMean b x h N T‖ ^ 2) :=
      Finset.sum_le_sum fun x _ => rawMean_sq_le_prefix_tail b x h hTN
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring

/-- A genuine edge to the existing bounded-height exception count. The early
prefix, the ambient root count, and EVERY allowed signed mode are charged.
No tail estimate is asserted here. -/
@[blueprint (title := "A full tail-moment budget bounds quadratic Fourier exceptions")]
theorem fourierBadPoints_lt_of_tail_budget {b N T R H M : ℕ} (hTN : T ≤ N)
    {delta : ℝ} (hd : 0 < delta)
    (hbudget : 2 * (modes R).card * (roots H).card * ((T : ℝ) / N) ^ 2 +
      2 * (∑ h ∈ modes R, tailMoment (roots H) b N T h) <
        (M : ℝ) ^ 2 * delta ^ 2) :
    (fourierBadPoints b N R delta H).ncard < M ^ 2 := by
  apply fourierBadPoints_lt_of_moment b N R H M hd
  apply lt_of_le_of_lt _ hbudget
  calc
    _ ≤ ∑ h ∈ modes R, (2 * (roots H).card * ((T : ℝ) / N) ^ 2 +
        2 * tailMoment (roots H) b N T h) :=
      Finset.sum_le_sum fun h _ => moment_le_prefix_tail (roots H) b h hTN
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring

end NormalNumbers.BorelClass.RadicalDerivative
