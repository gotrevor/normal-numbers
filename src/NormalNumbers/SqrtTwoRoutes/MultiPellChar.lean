/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.MultiPellMix
import NormalNumbers.SqrtTwoRoutes.CantorSmoothing

/-!
# Joint residues of multi-Pell subset sums (second half of the joint-mixing argument)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", multi-Pell family).

* `abs_cos_le_of_not_bad`: off the bad set, `|cos (π z / M)| ≤ cos (π/8)`.
* `norm_one_add_eC`: `‖1 + e(t)‖ = 2 |cos (π t)|`.
* `subset_char`, `norm_prod_le`: the subset character sum factors as `∏ (1 + e(z_j / M))`, of
  norm at most `2^|S| cos(π/8)^G` with `G` the number of good indices.
* `block_count`: one good index per window of `R` gives `⌊k/R⌋` good indices in `k`.
* `count_close`: character inversion on `(ℤ/M)²`.
* `joint_cells` (explicit budget): `M ≤ 2^b`, `R = 2b+3`, `k ≥ 12(2b+1)R`; then
  every pair of residues `(F mod M, y mod M)` is hit by at least `2^k / (2M²)` subsets of any
  `k` consecutive Pell indices.

**POSITIVE (kernel), elementary.**
-/

namespace NormalNumbers.SqrtTwoRoutes.MultiPellChar

open Finset MultiPell MultiPellMix CantorSmoothing

/-- **Off the bad set the cosine is bounded away from `±1`.** -/
theorem abs_cos_le_of_not_bad (M : ℕ) (hM : 0 < M) (z : ℤ) (hz : ¬ Bad M z) :
    |Real.cos (Real.pi * z / M)| ≤ Real.cos (Real.pi / 8) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hr0 : 0 ≤ z % (M : ℤ) := Int.emod_nonneg _ hM'.ne'
  have hrM : z % (M : ℤ) < M := Int.emod_lt_of_pos _ hM'
  have hqr : z = M * (z / (M : ℤ)) + z % (M : ℤ) := (Int.mul_ediv_add_emod z M).symm
  set r := z % (M : ℤ)
  set q := z / (M : ℤ)
  have hdiv : (M : ℤ) ∣ z - r := ⟨q, by linarith⟩
  have h1 : (M : ℤ) ≤ 8 * r := by
    by_contra h
    push Not at h
    exact hz ⟨r, hdiv, by rw [abs_of_nonneg hr0]; exact h⟩
  have h2 : (M : ℤ) ≤ 8 * (M - r) := by
    by_contra h
    push Not at h
    refine hz ⟨r - M, ⟨q + 1, by linarith⟩, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hr1 : (M : ℝ) ≤ 8 * r := by exact_mod_cast h1
  have hr2 : (M : ℝ) ≤ 8 * (M - r) := by exact_mod_cast h2
  have key : Real.pi * z / M = Real.pi * r / M + (q : ℝ) * Real.pi := by
    have : (z : ℝ) = M * q + r := by exact_mod_cast hqr
    rw [this]
    field_simp
    ring
  rw [key, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hθ1 : Real.pi / 8 ≤ Real.pi * r / M := by
    rw [le_div_iff₀ hMR]
    nlinarith [Real.pi_pos]
  have hθ2 : Real.pi * r / M ≤ Real.pi - Real.pi / 8 := by
    rw [div_le_iff₀ hMR]
    nlinarith [Real.pi_pos]
  rcases le_total (Real.pi * r / M) (Real.pi / 2) with h | h
  · have hc : 0 ≤ Real.cos (Real.pi * r / M) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h⟩
    rw [abs_of_nonneg hc]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hθ1
  · have hc : Real.cos (Real.pi * r / M) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    rw [abs_of_nonpos hc, ← Real.cos_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)

/-- `‖1 + e(t)‖ = 2 |cos (π t)|`. -/
theorem norm_one_add_eC (t : ℝ) : ‖1 + eC t‖ = 2 * |Real.cos (Real.pi * t)| := by
  have e : 1 + eC t = Complex.exp (↑(Real.pi * t) * Complex.I) *
      (2 * Complex.cos ↑(Real.pi * t)) := by
    rw [Complex.cos, show ∀ w : ℂ, 2 * (w / 2) = w from fun w => by ring, mul_add,
      ← Complex.exp_add, ← Complex.exp_add, eC]
    have h1 : (↑(Real.pi * t) * Complex.I + ↑(Real.pi * t) * Complex.I : ℂ) =
        2 * ↑Real.pi * Complex.I * ↑t := by push_cast; ring
    have h2 : (↑(Real.pi * t) * Complex.I + -↑(Real.pi * t) * Complex.I : ℂ) = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_cos, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem prod_eC {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ T, eC (f i) = eC (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [eC]
  | insert a T ha ih => rw [prod_insert ha, sum_insert ha, ih, eC_add]

/-- **The subset character sum factors.** -/
theorem subset_char (S : Finset ℕ) (z : ℕ → ℤ) (M : ℕ) :
    ∑ T ∈ S.powerset, eC (((∑ j ∈ T, z j : ℤ) : ℝ) / M) =
      ∏ j ∈ S, (1 + eC ((z j : ℝ) / M)) := by
  rw [prod_one_add]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_eC]
  congr 1
  push_cast
  rw [sum_div]

theorem cos_pi_div_eight_nonneg : 0 ≤ Real.cos (Real.pi / 8) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

open scoped Classical in
/-- **Each good index saves a factor `cos (π/8)`.** -/
theorem norm_prod_le (S : Finset ℕ) (z : ℕ → ℤ) (M : ℕ) (hM : 0 < M) :
    ‖∏ j ∈ S, (1 + eC ((z j : ℝ) / M))‖ ≤
      2 ^ S.card * Real.cos (Real.pi / 8) ^ (S.filter (fun j => ¬ Bad M (z j))).card := by
  classical
  rw [norm_prod]
  simp_rw [norm_one_add_eC]
  rw [← prod_filter_mul_prod_filter_not S (fun j => ¬ Bad M (z j))]
  have hA : ∏ j ∈ S.filter (fun j => ¬ Bad M (z j)), 2 * |Real.cos (Real.pi * ((z j : ℝ) / M))|
      ≤ (2 * Real.cos (Real.pi / 8)) ^ (S.filter (fun j => ¬ Bad M (z j))).card := by
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_).trans_eq (prod_const _)
    have := abs_cos_le_of_not_bad M hM (z j) (mem_filter.1 hj).2
    rw [mul_div_assoc']
    linarith
  have hB : ∏ j ∈ S.filter (fun j => ¬ ¬ Bad M (z j)),
      2 * |Real.cos (Real.pi * ((z j : ℝ) / M))|
      ≤ 2 ^ (S.filter (fun j => ¬ ¬ Bad M (z j))).card := by
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_).trans_eq (prod_const _)
    nlinarith [Real.abs_cos_le_one (Real.pi * ((z j : ℝ) / M))]
  have hcard := card_filter_add_card_filter_not (s := S) (fun j => ¬ Bad M (z j))
  calc _ ≤ (2 * Real.cos (Real.pi / 8)) ^ (S.filter (fun j => ¬ Bad M (z j))).card *
        2 ^ (S.filter (fun j => ¬ ¬ Bad M (z j))).card :=
        mul_le_mul hA hB (prod_nonneg fun _ _ => by positivity)
          (pow_nonneg (by have := cos_pi_div_eight_nonneg; positivity) _)
    _ = _ := by rw [mul_pow, ← hcard, pow_add]; ring

/-- **Block counting.** -/
theorem block_count (P : ℕ → Prop) [DecidablePred P] (R a k : ℕ)
    (hwin : ∀ i, a ≤ i → i + R ≤ a + k → ∃ j, i ≤ j ∧ j < i + R ∧ P j) :
    k / R ≤ ((Ico a (a + k)).filter P).card := by
  have key : ∀ q i, a ≤ i → i + q * R ≤ a + k →
      q ≤ ((Ico i (i + q * R)).filter P).card := by
    intro q
    induction q with
    | zero => intros; simp
    | succ q ih =>
      intro i hi hik
      rw [Nat.succ_mul] at hik ⊢
      obtain ⟨j, hj1, hj2, hPj⟩ := hwin i hi (by omega)
      have hsplit : Ico i (i + (q * R + R)) = Ico i (i + R) ∪ Ico (i + R) (i + R + q * R) := by
        rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
        congr 1
        ring
      rw [hsplit, filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]
      have h1 : 1 ≤ ((Ico i (i + R)).filter P).card :=
        card_pos.2 ⟨j, mem_filter.2 ⟨mem_Ico.2 ⟨hj1, hj2⟩, hPj⟩⟩
      have h2 := ih (i + R) (by omega) (by omega)
      omega
  have hle := Nat.div_mul_le_self k R
  calc k / R ≤ ((Ico a (a + k / R * R)).filter P).card := key _ a le_rfl (by omega)
    _ ≤ _ := card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega)))

/-- The combination `z j = h px j + g py j`. -/
def zc (h g : ℕ) (j : ℕ) : ℤ := (h : ℤ) * px j + (g : ℤ) * py j

theorem zc_rec (h g j : ℕ) : zc h g (j + 2) = 2 * zc h g (j + 1) + zc h g j :=
  comb_rec h g j

/-- **A nonzero residue pair never lands on `(0, 0)`** (the Pell map is invertible mod `M`). -/
theorem not_both_dvd (M h g : ℕ) (hh : h < M) (hg : g < M) (hne : h ≠ 0 ∨ g ≠ 0) (i : ℕ) :
    ¬ ((M : ℤ) ∣ zc h g i ∧ (M : ℤ) ∣ zc h g (i + 1)) := by
  have back : ∀ i, (M : ℤ) ∣ zc h g i ∧ (M : ℤ) ∣ zc h g (i + 1) →
      (M : ℤ) ∣ zc h g 0 ∧ (M : ℤ) ∣ zc h g 1 := by
    intro i
    induction i with
    | zero => exact id
    | succ i ih =>
      rintro ⟨d1, d2⟩
      refine ih ⟨?_, d1⟩
      have e : zc h g i = zc h g (i + 2) - 2 * zc h g (i + 1) := by rw [zc_rec]; ring
      rw [e]
      exact dvd_sub d2 (dvd_mul_of_dvd_right d1 _)
  intro hb
  obtain ⟨d0, d1⟩ := back i hb
  have e0 : zc h g 0 = h := by simp [zc, px_zero, py_zero]
  have e1 : zc h g 1 = ((h + g : ℕ) : ℤ) := by
    simp [zc, px_succ, py_succ, px_zero, py_zero]
  rw [e0, Int.natCast_dvd_natCast] at d0
  rw [e1, Int.natCast_dvd_natCast] at d1
  have h0 : h = 0 := Nat.eq_zero_of_dvd_of_lt d0 hh
  subst h0
  have : g = 0 := Nat.eq_zero_of_dvd_of_lt (by simpa using d1) hg
  omega

/-- **Every window of `t + 2` indices contains a good one**, once `ρ^t` beats the bad-run bound. -/
theorem window_good (M h g : ℕ) (hh : h < M) (hg : g < M) (hne : h ≠ 0 ∨ g ≠ 0) (t : ℕ)
    (ht : ((2 + √2) * (M / 8 : ℝ)) ^ 2 < (1 + √2) ^ t) (i : ℕ) :
    ∃ j, i ≤ j ∧ j < i + (t + 2) ∧ ¬ Bad M (zc h g j) := by
  by_contra hcon
  push Not at hcon
  have := mod_run_bound M (zc h g) (zc_rec h g) i t (not_both_dvd M h g hh hg hne i)
    (fun j hj hj2 => hcon j hj (by omega))
  linarith

/-- **Divisibility indicator as a character average.** -/
theorem ind_eq (M : ℕ) (hM : 0 < M) (q : ℤ) :
    (1 / (M : ℂ)) * ∑ h ∈ range M, eC ((h : ℝ) * q / M) = if (M : ℤ) ∣ q then 1 else 0 := by
  have := translate_average q M hM 0
  simp only [zero_add, mul_zero] at this
  rw [show eC 0 = 1 by simp [eC]] at this
  rw [← this]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  congr 1
  ring

/-- The number of subsets `T ⊆ S` with `Σ_T px ≡ A` and `Σ_T py ≡ B` modulo `M`. -/
noncomputable def cnt (M : ℕ) (S : Finset ℕ) (A B : ℤ) : ℕ := by
  classical
  exact (S.powerset.filter (fun T => (M : ℤ) ∣ (∑ j ∈ T, (px j : ℤ)) - A ∧
    (M : ℤ) ∣ (∑ j ∈ T, (py j : ℤ)) - B)).card

/-- The character expansion of `cnt`. -/
theorem cnt_eq (M : ℕ) (hM : 0 < M) (S : Finset ℕ) (A B : ℤ) :
    (cnt M S A B : ℂ) = (1 / (M : ℂ)) ^ 2 * ∑ p ∈ range M ×ˢ range M,
      eC (-((p.1 : ℝ) * A + (p.2 : ℝ) * B) / M) * ∏ j ∈ S, (1 + eC ((zc p.1 p.2 j : ℝ) / M)) := by
  classical
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold cnt
  rw [card_filter, Nat.cast_sum]
  have step : ∀ T ∈ S.powerset,
      ((if (M : ℤ) ∣ (∑ j ∈ T, (px j : ℤ)) - A ∧ (M : ℤ) ∣ (∑ j ∈ T, (py j : ℤ)) - B
        then 1 else 0 : ℕ) : ℂ) =
      (1 / (M : ℂ)) ^ 2 * ∑ p ∈ range M ×ˢ range M,
        eC (-((p.1 : ℝ) * A + (p.2 : ℝ) * B) / M) *
          eC (((∑ j ∈ T, zc p.1 p.2 j : ℤ) : ℝ) / M) := by
    intro T _
    have hsplit : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
      intro P Q _ _
      rw [ite_zero_mul_ite_zero, one_mul]
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hsplit,
      ← ind_eq M hM, ← ind_eq M hM, mul_mul_mul_comm, sum_mul_sum, ← sq, sum_product]
    -- v4.36 port: `congrArg` instead of `congr 1` (which whnf-unfolds `Real`/`ℂ` arithmetic).
    refine congrArg (HMul.hMul ((1 / (M : ℂ)) ^ 2)) ?_
    refine sum_congr rfl fun h _ => sum_congr rfl fun (g : ℕ) _ => ?_
    rw [← eC_add, ← eC_add]
    refine congrArg eC ?_
    simp only [zc, Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub,
      sum_add_distrib, ← mul_sum]
    field_simp
    ring
  rw [sum_congr rfl step, ← mul_sum, sum_comm]
  refine congrArg (HMul.hMul ((1 / (M : ℂ)) ^ 2)) ?_
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, subset_char]

open scoped Classical in
/-- **Character inversion on `(ℤ/M)²`.** -/
theorem count_close (M : ℕ) (hM : 0 < M) (S : Finset ℕ) (G : ℕ)
    (hG : ∀ h g : ℕ, h < M → g < M → (h ≠ 0 ∨ g ≠ 0) →
      G ≤ (S.filter (fun j => ¬ Bad M (zc h g j))).card) (A B : ℤ) :
    |(cnt M S A B : ℝ) - 2 ^ S.card / M ^ 2| ≤ 2 ^ S.card * Real.cos (Real.pi / 8) ^ G := by
  classical
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set c := Real.cos (Real.pi / 8) with hc
  have hc0 : 0 ≤ c := cos_pi_div_eight_nonneg
  have hc1 : c ≤ 1 := Real.cos_le_one _
  set F : ℕ × ℕ → ℂ := fun p => eC (-((p.1 : ℝ) * A + (p.2 : ℝ) * B) / M) *
    ∏ j ∈ S, (1 + eC ((zc p.1 p.2 j : ℝ) / M)) with hF
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ range M ×ˢ range M := by simp [hM]
  have hF00 : F (0, 0) = 2 ^ S.card := by
    simp only [hF, zc]
    simp [eC, prod_const]
    norm_num
  have hsplit := add_sum_erase (range M ×ˢ range M) F h00
  have hdiff : (cnt M S A B : ℂ) - 2 ^ S.card / (M : ℂ) ^ 2 =
      (1 / (M : ℂ)) ^ 2 * ∑ p ∈ (range M ×ˢ range M).erase (0, 0), F p := by
    rw [cnt_eq M hM, ← hF, ← hsplit, hF00]
    field_simp
    ring
  have hbound : ∀ p ∈ (range M ×ˢ range M).erase (0, 0), ‖F p‖ ≤ 2 ^ S.card * c ^ G := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_range] at h1 h2
    have hne' : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hne (Prod.ext hh.1 hh.2)
    simp only [hF]
    rw [norm_mul, norm_eC, one_mul]
    refine (norm_prod_le S (zc p.1 p.2) M hM).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1 (hG _ _ h1 h2 hne'))
      (by positivity)
  have hcardE : (((range M ×ˢ range M).erase (0, 0)).card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have := card_erase_le (s := range M ×ˢ range M) (a := (0, 0))
    rw [card_product, card_range] at this
    rw [sq]
    exact_mod_cast this
  have hreal : |(cnt M S A B : ℝ) - 2 ^ S.card / M ^ 2| =
      ‖(cnt M S A B : ℂ) - 2 ^ S.card / (M : ℂ) ^ 2‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    rfl
  rw [hreal, hdiff, norm_mul]
  calc ‖(1 / (M : ℂ)) ^ 2‖ * ‖∑ p ∈ (range M ×ˢ range M).erase (0, 0), F p‖
      ≤ (1 / (M : ℝ)) ^ 2 * ((((range M ×ˢ range M).erase (0, 0)).card : ℝ) *
          (2 ^ S.card * c ^ G)) := by
        rw [norm_pow, norm_div, norm_one, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        have := sum_le_card_nsmul _ _ _ hbound
        rwa [nsmul_eq_mul] at this
    _ ≤ (1 / (M : ℝ)) ^ 2 * ((M : ℝ) ^ 2 * (2 ^ S.card * c ^ G)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardE (by positivity))
          (by positivity)
    _ = 2 ^ S.card * c ^ G := by field_simp

theorem cos_pi_div_eight_pow_twelve : Real.cos (Real.pi / 8) ^ 12 ≤ 1 / 2 := by
  rw [Real.cos_pi_div_eight]
  have hs : (√(2 + √2) / 2) ^ 2 = (2 + √2) / 4 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, hs]
  have h2 : √2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  calc ((2 + √2) / 4) ^ 6 ≤ (0.854 : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
    _ ≤ 1 / 2 := by norm_num

open scoped Classical in
/-- **Every joint cell is populated** (explicit budget).  With `M ≤ 2^b` and
`k ≥ 12 (2b+1)(2b+3)`, every residue pair `(A, B)` modulo `M` is attained by
`(Σ_T px, Σ_T py)` for at least `2^k / (2 M²)` subsets `T` of any `k` consecutive indices.  A
forced first term `n` is a translation of `(A, B)` by `(px n, py n)`. -/
theorem joint_cells (M b : ℕ) (hM : 2 ≤ M) (hb : M ≤ 2 ^ b) (a k : ℕ)
    (hk : 12 * (2 * b + 1) * (2 * b + 3) ≤ k) (A B : ℤ) :
    (2 : ℝ) ^ k / (2 * M ^ 2) ≤ cnt M (Ico a (a + k)) A B := by
  have hM0 : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMb : (M : ℝ) ≤ 2 ^ b := by exact_mod_cast hb
  have hs2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs1 : 1 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hM2 : (M : ℝ) ^ 2 ≤ 2 ^ (2 * b) := by
    rw [pow_mul']
    exact pow_le_pow_left₀ hMR.le hMb 2
  have hthr : ((2 + √2) * (M / 8 : ℝ)) ^ 2 < (1 + √2) ^ (2 * b + 1) := by
    calc ((2 + √2) * (M / 8 : ℝ)) ^ 2 < (M : ℝ) ^ 2 :=
          pow_lt_pow_left₀ (by nlinarith) (by positivity) (by norm_num)
      _ ≤ 2 ^ (2 * b) := hM2
      _ < 2 ^ (2 * b + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ (1 + √2) ^ (2 * b + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  set G := k / (2 * b + 3) with hGdef
  have hG : ∀ h g : ℕ, h < M → g < M → (h ≠ 0 ∨ g ≠ 0) →
      G ≤ ((Ico a (a + k)).filter (fun j => ¬ Bad M (zc h g j))).card := by
    intro h g hh hg hne
    exact block_count _ (2 * b + 3) a k fun i _ _ =>
      window_good M h g hh hg hne (2 * b + 1) hthr i
  have hcl := count_close M hM0 (Ico a (a + k)) G hG A B
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hcl
  set c := Real.cos (Real.pi / 8) with hc
  have hc0 : 0 ≤ c := cos_pi_div_eight_nonneg
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hG12 : 12 * (2 * b + 1) ≤ G := (Nat.le_div_iff_mul_le (by omega)).2 hk
  have hcG : c ^ G ≤ 1 / (2 * M ^ 2) := by
    calc c ^ G ≤ c ^ (12 * (2 * b + 1)) := pow_le_pow_of_le_one hc0 hc1 hG12
      _ = (c ^ 12) ^ (2 * b + 1) := pow_mul _ _ _
      _ ≤ (1 / 2) ^ (2 * b + 1) :=
          pow_le_pow_left₀ (by positivity) cos_pi_div_eight_pow_twelve _
      _ ≤ 1 / (2 * M ^ 2) := by
          rw [one_div_pow, pow_succ]
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
  have hlo := (abs_le.1 hcl).1
  have hk2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have : (2 : ℝ) ^ k * c ^ G ≤ 2 ^ k * (1 / (2 * M ^ 2)) := mul_le_mul_of_nonneg_left hcG hk2
  have e : (2 : ℝ) ^ k / (2 * M ^ 2) = 2 ^ k / M ^ 2 - 2 ^ k * (1 / (2 * M ^ 2)) := by
    field_simp
    ring
  linarith

end NormalNumbers.SqrtTwoRoutes.MultiPellChar
