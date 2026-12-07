/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzBorel
import NormalNumbers.Walsh
import NormalNumbers.VandeheyCocycle

/-!
# Binary normality is invariant under the Gray-code map

For a binary sequence `c` put `gray c k = c k xor c (k - 1)` (with `c (-1) = 0`); its inverse is
the running xor `cumXor`.  Then

* `normal_gray` : `c` normal `⟹` `gray c` normal (a 2-to-1 sliding block code; easy);
* `normal_of_gray` : `gray c` normal `⟹` `c` normal (a `ℤ/2` skew product; van der Corput).

Both are proved through the parity-character criterion `Walsh.isNormalSequence_two_iff_parityMean`.
With `u n = parityChar c S n` the two facts used are

* `parityChar_gray_succ` : `parityChar (gray c) S (n + 1) = u n * u (n + 1)`;
* `parityChar_mul_shift` : `u n * u (n + h) = parityChar (gray c) (foldSet S h) n`, where
  `foldSet S h` is the symmetric difference of the translates `S + 1, …, S + h`, nonempty for
  `h ≥ 1` because the top translate owns its maximum.

So every lag-`h` autocorrelation of `u` is a nontrivial character mean of `gray c` and tends to
`0`; `VandeheyCocycle.vanDerCorput_bound` then gives `mean u → 0`.

**Weight.**  Known in substance (running sums mod 2 of a normal sequence are normal: a group
extension of the Bernoulli shift; compare Schnorr-Stimm on finite-state machines).  It is here
because `CollatzUnits.lean` needs both directions to identify the `q = -1` member of the
Collatz family with the 2-adic Borel statement.
-/

namespace NormalNumbers.ConjugateDrift.GrayNormal

open Filter Topology Finset
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.Walsh

/-- The digit before position `k` (`false` before the start). -/
def prev (c : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => c k

@[simp] theorem prev_zero (c : ℕ → Bool) : prev c 0 = false := rfl
@[simp] theorem prev_succ (c : ℕ → Bool) (k : ℕ) : prev c (k + 1) = c k := rfl

/-- The Gray code of a binary sequence: `c k xor c (k - 1)`. -/
def gray (c : ℕ → Bool) (k : ℕ) : Bool := Bool.xor (c k) (prev c k)

/-- The running xor `b 0 xor … xor b k`, inverse to `gray`. -/
def cumXor (b : ℕ → Bool) : ℕ → Bool
  | 0 => b 0
  | k + 1 => Bool.xor (cumXor b k) (b (k + 1))

theorem gray_cumXor (b : ℕ → Bool) : gray (cumXor b) = b := by
  funext k
  cases k with
  | zero => simp [gray, cumXor]
  | succ k =>
    simp only [gray, cumXor, prev_succ]
    cases cumXor b k <;> cases b (k + 1) <;> rfl

theorem cumXor_gray (c : ℕ → Bool) : cumXor (gray c) = c := by
  funext k
  induction k with
  | zero => simp [gray, cumXor]
  | succ k ih =>
    simp only [cumXor, ih, gray, prev_succ]
    cases c k <;> cases c (k + 1) <;> rfl

theorem bits_lt_two (b : ℕ → Bool) (m : ℕ) : bits b m < 2 := by
  unfold bits; cases b m <;> simp

theorem sign_xor (a b : Bool) :
    (-1 : ℝ) ^ (Bool.xor a b).toNat = (-1) ^ a.toNat * (-1) ^ b.toNat := by
  cases a <;> cases b <;> simp

/-! ## Parity characters: products and translates -/

theorem parityChar_mul_self (s : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) :
    parityChar s S n * parityChar s S n = 1 := by
  unfold parityChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_add, ← two_mul, pow_mul]; simp

theorem abs_parityChar_le (s : ℕ → ℕ) (S : Finset ℕ) (n : ℕ) : |parityChar s S n| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.mpr (parityChar_mul_self s S n).le

/-- The product of two parity characters is the character of the symmetric difference. -/
theorem parityChar_mul (s : ℕ → ℕ) (A B : Finset ℕ) (n : ℕ) :
    parityChar s A n * parityChar s B n = parityChar s (symmDiff A B) n := by
  classical
  set f : ℕ → ℝ := fun i => (-1 : ℝ) ^ s (n + i) with hf
  show (∏ i ∈ A, f i) * (∏ i ∈ B, f i) = ∏ i ∈ symmDiff A B, f i
  have hsq : (∏ i ∈ A ∩ B, f i) * (∏ i ∈ A ∩ B, f i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [hf]
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hA := Finset.prod_inter_mul_prod_sdiff A B f
  have hB := Finset.prod_inter_mul_prod_sdiff B A f
  rw [Finset.inter_comm B A] at hB
  rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff, ← hA, ← hB]
  linear_combination ((∏ i ∈ A \ B, f i) * (∏ i ∈ B \ A, f i)) * hsq

theorem parityChar_image_add (s : ℕ → ℕ) (S : Finset ℕ) (t n : ℕ) :
    parityChar s (S.image (· + t)) n = parityChar s S (n + t) := by
  unfold parityChar
  rw [Finset.prod_image (fun x _ y _ h => Nat.add_right_cancel h)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show n + (i + t) = n + t + i by omega]

/-- The character of `gray c` at `n + 1` is the lag-one autocorrelation of the character of `c`. -/
theorem parityChar_gray_succ (c : ℕ → Bool) (S : Finset ℕ) (n : ℕ) :
    parityChar (bits (gray c)) S (n + 1) =
      parityChar (bits c) S n * parityChar (bits c) S (n + 1) := by
  unfold parityChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h : gray c (n + i + 1) = Bool.xor (c (n + i + 1)) (c (n + i)) := rfl
  simp only [bits]
  rw [show n + 1 + i = n + i + 1 by omega, h, sign_xor, mul_comm]

/-- Symmetric difference of the translates `S + 1, …, S + h`. -/
def foldSet (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | h + 1 => symmDiff (foldSet S h) (S.image (· + (h + 1)))

theorem foldSet_le (S : Finset ℕ) (M : ℕ) (hM : ∀ x ∈ S, x ≤ M) (h : ℕ) :
    ∀ x ∈ foldSet S h, x ≤ M + h := by
  induction h with
  | zero => intro x hx; simp [foldSet] at hx
  | succ h ih =>
    intro x hx
    rw [foldSet, Finset.mem_symmDiff] at hx
    rcases hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · have := ih x hx; omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have := hM j hj; omega

theorem foldSet_succ_nonempty (S : Finset ℕ) (hS : S.Nonempty) (h : ℕ) :
    (foldSet S (h + 1)).Nonempty := by
  refine ⟨S.max' hS + (h + 1), ?_⟩
  rw [foldSet, Finset.mem_symmDiff]
  right
  refine ⟨Finset.mem_image.mpr ⟨_, S.max'_mem hS, rfl⟩, fun hmem => ?_⟩
  have := foldSet_le S (S.max' hS) (fun x hx => S.le_max' x hx) h _ hmem
  omega

/-- Every lag-`h` autocorrelation of a character of `c` is a character of `gray c`. -/
theorem parityChar_mul_shift (c : ℕ → Bool) (S : Finset ℕ) (n h : ℕ) :
    parityChar (bits c) S n * parityChar (bits c) S (n + h) =
      parityChar (bits (gray c)) (foldSet S h) n := by
  induction h with
  | zero => simp [foldSet, parityChar_mul_self]
  | succ h ih =>
    rw [foldSet, ← parityChar_mul, ← ih, parityChar_image_add,
      show n + (h + 1) = n + h + 1 by omega, parityChar_gray_succ]
    linear_combination (-(parityChar (bits c) S n * parityChar (bits c) S (n + h + 1))) *
      parityChar_mul_self (bits c) S (n + h)

/-! ## Cesàro means under a shift of the index -/

theorem tendsto_mean_of_shift (f : ℕ → ℝ)
    (h : Tendsto (fun N : ℕ => (∑ n ∈ range N, f (n + 1)) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 0) := by
  have key : ∀ N : ℕ, f 0 * (1 / ((N : ℝ) + 1)) +
      (∑ n ∈ range N, f (n + 1)) / N * ((N : ℝ) / (N + 1)) =
      (∑ n ∈ range (N + 1), f n) / ((N + 1 : ℕ) : ℝ) := by
    intro N
    rw [Finset.sum_range_succ']
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : (N : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have h1 : Tendsto (fun N : ℕ => f 0 * (1 / ((N : ℝ) + 1))) atTop (𝓝 (f 0 * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (f 0)
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) / (N + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have h3 := h1.add (h.mul h2)
  simp only [mul_zero, zero_mul, add_zero] at h3
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h3.congr key

/-! ## The two directions -/

/-- **Easy direction.**  The Gray code of a normal binary sequence is normal. -/
theorem normal_gray (c : ℕ → Bool) (h : IsNormalSequence 2 (bits c)) :
    IsNormalSequence 2 (bits (gray c)) := by
  classical
  rw [isNormalSequence_two_iff_parityMean _ (bits_lt_two _)] at h ⊢
  intro S hS
  set T := symmDiff S (S.image (· + 1)) with hT
  have hTne : T.Nonempty := by
    refine ⟨S.min' hS, ?_⟩
    rw [hT, Finset.mem_symmDiff]
    left
    refine ⟨S.min'_mem hS, fun hmem => ?_⟩
    obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hmem
    have := S.min'_le j hj
    omega
  have hstep : ∀ n, parityChar (bits (gray c)) S (n + 1) = parityChar (bits c) T n := by
    intro n
    rw [parityChar_gray_succ, hT, ← parityChar_mul, parityChar_image_add]
  have hT0 : Tendsto (fun N : ℕ => (∑ n ∈ range N, parityChar (bits c) T n) / N) atTop (𝓝 0) :=
    h T hTne
  show Tendsto (fun N : ℕ => (∑ n ∈ range N, parityChar (bits (gray c)) S n) / N) atTop (𝓝 0)
  apply tendsto_mean_of_shift
  simpa only [hstep] using hT0

/-- **Hard direction.**  If the Gray code of `c` is normal then `c` is normal.

English proof: fix a nonempty `S` and put `u n = parityChar c S n`, a `±1` sequence.  For
`k ≠ k'` the correlation `u (i + k) * u (i + k')` is the character of `gray c` at `i` for a
nonempty set (`parityChar_mul_shift`, `foldSet_succ_nonempty`), so its mean tends to `0`.  The van
der Corput bound with window `K` gives `|mean u| ≤ √(F n) + 2K/n` with `F n → 1/K`; let
`K → ∞`. -/
theorem normal_of_gray (c : ℕ → Bool) (h : IsNormalSequence 2 (bits (gray c))) :
    IsNormalSequence 2 (bits c) := by
  classical
  rw [isNormalSequence_two_iff_parityMean _ (bits_lt_two _)] at h ⊢
  intro S hS
  set u : ℕ → ℝ := fun n => parityChar (bits c) S n with hu
  have hu1 : ∀ n, u n * u n = 1 := fun n => parityChar_mul_self _ _ _
  have huC : ∀ n, ‖u n‖ ≤ 1 := fun n => by
    rw [Real.norm_eq_abs]; exact abs_parityChar_le _ _ _
  -- the correlation sets
  set G : ℕ → ℕ → Finset ℕ := fun k k' =>
    if k < k' then (foldSet S (k' - k)).image (· + k) else (foldSet S (k - k')).image (· + k')
    with hG
  have hGne : ∀ k k', k ≠ k' → (G k k').Nonempty := by
    intro k k' hne
    simp only [hG]
    split_ifs with hlt
    · obtain ⟨j, hj⟩ : ∃ j, k' - k = j + 1 := ⟨k' - k - 1, by omega⟩
      rw [hj]; exact (foldSet_succ_nonempty S hS j).image _
    · obtain ⟨j, hj⟩ : ∃ j, k - k' = j + 1 := ⟨k - k' - 1, by omega⟩
      rw [hj]; exact (foldSet_succ_nonempty S hS j).image _
  have hcorr : ∀ k k' i, k ≠ k' →
      u (i + k) * u (i + k') = parityChar (bits (gray c)) (G k k') i := by
    intro k k' i hne
    simp only [hG, hu]
    split_ifs with hlt
    · rw [parityChar_image_add, ← parityChar_mul_shift,
        show i + k + (k' - k) = i + k' by omega]
    · rw [parityChar_image_add, ← parityChar_mul_shift,
        show i + k' + (k - k') = i + k by omega, mul_comm]
  -- the van der Corput majorant for a fixed window `K`
  have hbound : ∀ K : ℕ, 0 < K → ∀ n : ℕ, 0 < n →
      |parityMean (bits c) S n| ≤
        Real.sqrt ((K : ℝ)⁻¹ ^ 2 * ∑ k ∈ range K, ∑ k' ∈ range K,
          (if k = k' then (1 : ℝ) else parityMean (bits (gray c)) (G k k') n))
        + 2 * K / n := by
    intro K hK n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hv := VandeheyCocycle.vanDerCorput_bound (a := u) (C := 1) huC n hK
    have hinner : ∀ k k', ∑ i ∈ range n, (inner ℝ (u (i + k)) (u (i + k'))) =
        (n : ℝ) * (if k = k' then (1 : ℝ) else parityMean (bits (gray c)) (G k k') n) := by
      intro k k'
      simp only [Real.inner_apply]
      split_ifs with hkk
      · subst hkk
        simp only [hu1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · show _ = (n : ℝ) * ((∑ i ∈ range n, parityChar (bits (gray c)) (G k k') i) / (n : ℝ))
        rw [mul_div_cancel₀ _ hnR.ne']
        exact Finset.sum_congr rfl fun i _ => hcorr k k' i hkk
    have hrw : (n : ℝ) * ((K : ℝ)⁻¹ ^ 2 * ∑ k ∈ range K, ∑ k' ∈ range K,
          ∑ i ∈ range n, (inner ℝ (u (i + k)) (u (i + k')))) =
        (n : ℝ) ^ 2 * ((K : ℝ)⁻¹ ^ 2 * ∑ k ∈ range K, ∑ k' ∈ range K,
          (if k = k' then (1 : ℝ) else parityMean (bits (gray c)) (G k k') n)) := by
      simp only [hinner, ← Finset.mul_sum]
      ring
    rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le, Real.norm_eq_abs] at hv
    show |(∑ i ∈ range n, parityChar (bits c) S i) / (n : ℝ)| ≤ _
    rw [abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
    refine hv.trans (le_of_eq ?_)
    rw [add_mul, div_mul_cancel₀ _ hnR.ne']
    ring
  -- limit of the majorant
  have hlim : ∀ K : ℕ, 0 < K → Tendsto (fun n : ℕ =>
        Real.sqrt ((K : ℝ)⁻¹ ^ 2 * ∑ k ∈ range K, ∑ k' ∈ range K,
          (if k = k' then (1 : ℝ) else parityMean (bits (gray c)) (G k k') n))
        + 2 * K / n) atTop (𝓝 (Real.sqrt ((K : ℝ)⁻¹))) := by
    intro K hK
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    have hK0 : (K : ℝ) ≠ 0 := hKR.ne'
    have hsum : Tendsto (fun n : ℕ => ∑ k ∈ range K, ∑ k' ∈ range K,
          (if k = k' then (1 : ℝ) else parityMean (bits (gray c)) (G k k') n)) atTop
        (𝓝 (∑ k ∈ range K, ∑ k' ∈ range K, (if k = k' then (1 : ℝ) else 0))) := by
      refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun k' _ => ?_
      split_ifs with hkk
      · exact tendsto_const_nhds
      · exact h _ (hGne k k' hkk)
    have hval : (K : ℝ)⁻¹ ^ 2 * ∑ k ∈ range K, ∑ k' ∈ range K,
        (if k = k' then (1 : ℝ) else 0) = (K : ℝ)⁻¹ := by
      have : ∀ k ∈ range K, ∑ k' ∈ range K, (if k = k' then (1 : ℝ) else 0) = 1 := by
        intro k hk
        simp only [Finset.sum_ite_eq, hk, if_true]
      rw [Finset.sum_congr rfl this]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      field_simp
    have hconst : Tendsto (fun _ : ℕ => (K : ℝ)⁻¹ ^ 2) atTop (𝓝 ((K : ℝ)⁻¹ ^ 2)) :=
      tendsto_const_nhds
    have h1 := (Real.continuous_sqrt.tendsto _).comp (hconst.mul hsum)
    rw [hval] at h1
    have h2 : Tendsto (fun n : ℕ => 2 * (K : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using h1.add h2
  -- conclude
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (4 / ε ^ 2)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hsmall : Real.sqrt ((K : ℝ)⁻¹) < ε := by
    rw [Real.sqrt_lt' hε, inv_lt_comm₀ hKR (by positivity)]
    have hε2 : 0 < (ε ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    calc (ε ^ 2)⁻¹ ≤ 4 / ε ^ 2 := by
          rw [div_eq_mul_inv]; linarith
      _ < K := hK
  have hev := (hlim K hKpos).eventually (gt_mem_nhds hsmall)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (hbound K hKpos n h2) h1

/-- The running xor of a normal binary sequence is normal. -/
theorem normal_cumXor (b : ℕ → Bool) (h : IsNormalSequence 2 (bits b)) :
    IsNormalSequence 2 (bits (cumXor b)) :=
  normal_of_gray _ (by rw [gray_cumXor]; exact h)

/-- **Binary normality is invariant under the Gray-code map.** -/
theorem normal_gray_iff (c : ℕ → Bool) :
    IsNormalSequence 2 (bits (gray c)) ↔ IsNormalSequence 2 (bits c) :=
  ⟨normal_of_gray c, normal_gray c⟩

end NormalNumbers.ConjugateDrift.GrayNormal
