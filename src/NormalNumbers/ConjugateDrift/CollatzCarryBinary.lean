/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzCarry

/-!
# The carry count at the shift: a power law for the binary digits of 2-adic algebraic numbers

`TwoAdicBorel` is the dichotomy at `q = 1`, `d = -1`: the map `x ↦ x/2` or `(x - 1)/2` is the
binary shift and the itinerary is the binary digit sequence.  The carry count of `CollatzCarry`
runs here with no denominators: the carries are integers, so a nonzero one has absolute value
at least `1`, and the runs of zero coefficients are bounded by `log₂` of the size bound.
Result (`oddStepPowerLaw_one`): an algebraic irrational 2-adic integer of degree `D` has at least
`c N^{1/(D+1)}` ones among its first `N` binary digits (`count_of_root_one`; the method gives
`N^{1/D}` up to a logarithm, recorded only in the docstring of `count_of_positive_one`).

This is the 2-adic form of the Bailey-Borwein-Crandall-Pomerance bound (real binary expansions;
J. Théor. Nombres Bordeaux 16, 2004, recalled, not re-read; a `p`-adic version is attributed to
Kaneko by a search snippet, unread).  Its role here is the pair with
`CarryCharTwo.not_powerLaw_charTwo_shift`: at the same member (the shift), the power law holds in
characteristic `0` and fails in characteristic `2`.
-/

namespace NormalNumbers.ConjugateDrift.CollatzCarryBinary

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzLiouville
  NormalNumbers.ConjugateDrift.CollatzCarry

/-- The abstract carry count with a size bound that may grow (no denominators). -/
theorem carry_count_mono (γ : ℕ → ℚ) (r : ℚ) (C : ℕ → ℚ) (hC : Monotone C)
    (hγ : ∀ e, 0 ≤ γ e) (hinf : ∀ M, ∃ e, M ≤ e ∧ 0 < γ e)
    (hdiv : ∀ R, ∃ m : ℤ, carrySum γ r R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum γ r R| ≤ C R * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C N < 2 ^ G →
      N < L + (((range N).filter (fun e => γ e ≠ 0)).card + 1) * G := by
  obtain ⟨L, hL⟩ := zero_set_bounded γ r hγ hinf
  refine ⟨L, fun N G hG => ?_⟩
  set f : ℕ → ℕ := fun n => ((range n).filter (fun e => γ e ≠ 0)).card with hf
  have hwin : ∀ R₀, L ≤ R₀ → R₀ + G ≤ N → ∃ e, R₀ ≤ e ∧ e < R₀ + G ∧ γ e ≠ 0 := by
    intro R₀ hR₀ hN
    by_contra hno
    push_neg at hno
    have hne : carrySum γ r R₀ ≠ 0 := fun h0 => absurd (hL R₀ h0) (not_lt.mpr hR₀)
    obtain ⟨m, hm⟩ := hdiv (R₀ + G)
    have hgap := gap_bound γ r (C R₀) 0 R₀ G (fun e h1 h2 => hno e h1 h2) hne
      ⟨m, by rw [pow_zero, mul_one]; exact hm⟩ (hbd R₀)
    rw [pow_zero, mul_one] at hgap
    have hmono : C R₀ ≤ C N := hC (by omega)
    linarith
  have hstep : ∀ a b, a ≤ b → (∃ e, a ≤ e ∧ e < b ∧ γ e ≠ 0) → f a + 1 ≤ f b := by
    rintro a b hab ⟨e, h1, h2, h3⟩
    have hsub : (range a).filter (fun e => γ e ≠ 0) ⊂ (range b).filter (fun e => γ e ≠ 0) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨e, by simp [h2, h3], by simp; omega⟩
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        exact ⟨by omega, hx.2⟩
    exact Finset.card_lt_card hsub
  have hfmono : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hclaim : ∀ j, L + j * G ≤ N → j ≤ f (L + j * G) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have e1 : L + (j + 1) * G = L + j * G + G := by ring
      rw [e1] at hj ⊢
      have := ih (by omega)
      have := hstep _ _ (by omega) (hwin (L + j * G) (by omega) hj)
      omega
  by_contra hcon
  push_neg at hcon
  have h1 := hclaim (f N + 1) (by nlinarith)
  have h2 := hfmono _ _ (by nlinarith : L + (f N + 1) * G ≤ N)
  omega

/-! ### Binary digits -/

/-- `bin b n = ∑_{i < n, b i} 2^i`. -/
def bin (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if b n then bin b n + 2 ^ n else bin b n

/-- At `q = 1`, `d = -1`: `2^n o_n = o₀ - bin b n`. -/
theorem bin_affine (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b) (n : ℕ) :
    (2 : ℤ_[2]) ^ n * o n = o 0 - (bin b n : ℤ_[2]) := by
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    have hs := horb n
    cases hb : b n
    · simp only [hb, Bool.false_eq_true, if_false] at hs
      simp only [bin, hb, Bool.false_eq_true, if_false]
      rw [pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + ih
    · simp only [hb, if_true] at hs
      simp only [bin, hb, if_true]
      push_cast
      rw [pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + ih

/-- The digit polynomial over `ℚ`. -/
noncomputable def binQ (b : ℕ → Bool) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 => if b n then binQ b n + X ^ n else binQ b n

/-- The digit polynomial over `ℤ`. -/
noncomputable def binZ (b : ℕ → Bool) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => if b n then binZ b n + X ^ n else binZ b n

theorem binZ_map (b : ℕ → Bool) : ∀ n, (binZ b n).map (Int.castRingHom ℚ) = binQ b n := by
  intro n
  induction n with
  | zero => simp [binZ, binQ]
  | succ n ih => cases hb : b n <;> simp [binZ, binQ, hb, ih]

theorem binZ_eval (b : ℕ → Bool) : ∀ n, (binZ b n).eval 2 = (bin b n : ℤ) := by
  intro n
  induction n with
  | zero => simp [binZ, bin]
  | succ n ih => cases hb : b n <;> simp [binZ, bin, hb, ih]

theorem coeff_binQ_ge (b : ℕ → Bool) : ∀ n m, n ≤ m → (binQ b n).coeff m = 0 := by
  intro n
  induction n with
  | zero => intro m _; simp [binQ]
  | succ n ih =>
    intro m hm
    cases hb : b n
    · simp only [binQ, hb, Bool.false_eq_true, if_false]; exact ih m (by omega)
    · have hmn : m ≠ n := by omega
      simp [binQ, hb, coeff_add, coeff_X_pow, ih m (by omega), hmn]

theorem coeff_binQ_lt (b : ℕ → Bool) (i : ℕ) :
    ∀ n, i < n → (binQ b n).coeff i = if b i then 1 else 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    cases hb : b i
    · simp only [binQ, hb, Bool.false_eq_true, if_false]; exact coeff_binQ_ge b i i le_rfl
    · simp [binQ, hb, coeff_add, coeff_X_pow, coeff_binQ_ge b i i le_rfl]
  | succ n hn ih =>
    cases hb : b n
    · simp only [binQ, hb, Bool.false_eq_true, if_false]; exact ih
    · have hin : i ≠ n := by omega
      simp [binQ, hb, coeff_add, coeff_X_pow, ih, hin]

theorem binQ_nonneg (b : ℕ → Bool) (n m : ℕ) : 0 ≤ (binQ b n).coeff m := by
  rcases lt_or_ge m n with h | h
  · rw [coeff_binQ_lt b m n h]; split_ifs <;> norm_num
  · rw [coeff_binQ_ge b n m h]

theorem X_pow_dvd_binQ_sub (b : ℕ → Bool) {R R' : ℕ} (h : R ≤ R') :
    (X : ℚ[X]) ^ R ∣ binQ b R' - binQ b R := by
  induction R', h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    cases hb : b n
    · simpa [binQ, hb] using ih
    · simp only [binQ, hb, if_true]
      rw [show binQ b n + X ^ n - binQ b R = (binQ b n - binQ b R) + X ^ n by ring]
      exact dvd_add ih (pow_dvd_pow X hn)

theorem card_support_binQ (b : ℕ → Bool) : ∀ n, (binQ b n).support.card ≤ ones b 0 n := by
  intro n
  induction n with
  | zero => simp [binQ, ones_self]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [binQ, hb] using ih
    · simp only [binQ, hb, if_true]
      have h1 : ((X : ℚ[X]) ^ n).support.card ≤ 1 := by
        have e : (X : ℚ[X]) ^ n = C 1 * X ^ n := by simp
        rw [e]; exact (Finset.card_le_card (support_C_mul_X_pow_subset n _)).trans (by simp)
      exact (Finset.card_le_card (support_add)).trans
        ((Finset.card_union_le _ _).trans (by omega))

theorem binQ_eval_one (b : ℕ → Bool) : ∀ n, (binQ b n).eval 1 = (ones b 0 n : ℚ) := by
  intro n
  induction n with
  | zero => simp [binQ, ones_self]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n <;> simp [binQ, hb, ih]

/-! ### Carries of `F(x) = r` on the binary digits -/

noncomputable def bcarryPoly (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  ∑ j ∈ range (F.natDegree + 1), C (F.coeff j : ℚ) * binQ b R ^ j

noncomputable def bcarryZ (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℤ[X] :=
  ∑ j ∈ range (F.natDegree + 1), C (F.coeff j) * binZ b R ^ j

noncomputable def bcarryCoeff (F : ℤ[X]) (b : ℕ → Bool) (e : ℕ) : ℚ :=
  (bcarryPoly F b (e + 1)).coeff e

theorem bcarryZ_coeff (F : ℤ[X]) (b : ℕ → Bool) (R e : ℕ) :
    ((bcarryZ F b R).coeff e : ℚ) = (bcarryPoly F b R).coeff e := by
  have : (bcarryZ F b R).map (Int.castRingHom ℚ) = bcarryPoly F b R := by
    unfold bcarryZ bcarryPoly
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_pow, binZ_map, map_C]
    simp
  rw [← this, coeff_map]; simp

theorem bcarryPoly_nonneg (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) (R n : ℕ) :
    0 ≤ (bcarryPoly F b R).coeff n := by
  unfold bcarryPoly
  rw [finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [coeff_C_mul]
  exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (binQ_nonneg b R) j n)

theorem bcarryCoeff_eq (F : ℤ[X]) (b : ℕ → Bool) {e R : ℕ} (h : e < R) :
    bcarryCoeff F b e = (bcarryPoly F b R).coeff e := by
  have hdvd : (X : ℚ[X]) ^ (e + 1) ∣ bcarryPoly F b R - bcarryPoly F b (e + 1) := by
    unfold bcarryPoly
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right ((X_pow_dvd_binQ_sub b (h : e + 1 ≤ R)).trans
      (sub_dvd_pow_sub_pow _ _ _)) _
  exact (coeff_eq_of_X_pow_dvd hdvd (Nat.lt_succ_self e)).symm

theorem bcarryCoeff_pos (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) {k i : ℕ}
    (hk1 : 1 ≤ k) (hk : 0 < F.coeff k) (hi : b i = true) : 0 < bcarryCoeff F b (k * i) := by
  unfold bcarryCoeff bcarryPoly
  rw [finsetSum_coeff]
  have hkmem : k ∈ range (F.natDegree + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk.ne'))
  have hb : 0 < (binQ b (k * i + 1)).coeff i := by
    rw [coeff_binQ_lt b i _ (by nlinarith), hi, if_pos rfl]; norm_num
  have hterm : 0 < (C (F.coeff k : ℚ) * binQ b (k * i + 1) ^ k).coeff (k * i) := by
    rw [coeff_C_mul]
    exact mul_pos (by exact_mod_cast hk)
      (lt_of_lt_of_le (pow_pos hb k) (coeff_pow_mul_ge (binQ_nonneg b _) i k))
  exact lt_of_lt_of_le hterm (single_le_sum
    (f := fun j => (C (F.coeff j : ℚ) * binQ b (k * i + 1) ^ j).coeff (k * i))
    (fun j _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (binQ_nonneg b _) j _)) hkmem)

theorem card_bcarry_support (F : ℤ[X]) (b : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun e => bcarryCoeff F b e ≠ 0)).card ≤
      (F.natDegree + 1) * (ones b 0 N + 1) ^ F.natDegree := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]),
      (∑ j ∈ s, f j).support.card ≤ ∑ j ∈ s, (f j).support.card := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact (Finset.card_le_card support_add).trans ((Finset.card_union_le _ _).trans (by omega))
  have hpow : ∀ (p : ℚ[X]) (j : ℕ), (p ^ j).support.card ≤ p.support.card ^ j := by
    intro p j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, ← C_1]
      exact (Finset.card_le_card (support_C_subset 1)).trans (by simp)
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact card_support_mul_le.trans (Nat.mul_le_mul_right _ ih)
  calc ((range N).filter (fun e => bcarryCoeff F b e ≠ 0)).card
      ≤ (bcarryPoly F b N).support.card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [mem_support_iff, ← bcarryCoeff_eq F b he.1]
        exact he.2
    _ ≤ ∑ j ∈ range (F.natDegree + 1), (C (F.coeff j : ℚ) * binQ b N ^ j).support.card :=
        hsum _ _
    _ ≤ ∑ j ∈ range (F.natDegree + 1), (ones b 0 N + 1) ^ F.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← smul_eq_C_mul]
        refine (Finset.card_le_card (support_smul _ _)).trans ((hpow _ j).trans ?_)
        calc (binQ b N).support.card ^ j ≤ (ones b 0 N + 1) ^ j :=
              Nat.pow_le_pow_left ((card_support_binQ b N).trans (Nat.le_succ _)) j
          _ ≤ (ones b 0 N + 1) ^ F.natDegree :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = (F.natDegree + 1) * (ones b 0 N + 1) ^ F.natDegree := by simp

theorem bcarry_div (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (F : ℤ[X]) (r : ℤ) (hroot : aeval (o 0) F = (r : ℤ_[2])) (R : ℕ) :
    ∃ m : ℤ, carrySum (bcarryCoeff F b) r R = 2 ^ R * m := by
  set P := bcarryZ F b R
  have hcong : (2 : ℤ) ^ R ∣ P.eval 2 - r := by
    apply int_dvd_of_padic
    have hbin : (bin b R : ℤ_[2]) = o 0 - 2 ^ R * o R := by
      have := bin_affine o b horb R; linear_combination this
    have hev : ((P.eval 2 : ℤ) : ℤ_[2]) = ∑ j ∈ range (F.natDegree + 1),
        (F.coeff j : ℤ_[2]) * (o 0 - 2 ^ R * o R) ^ j := by
      rw [show P = bcarryZ F b R from rfl, bcarryZ, eval_finsetSum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, eval_pow, binZ_eval, ← hbin]
      push_cast; ring
    have hr : (r : ℤ_[2]) = ∑ j ∈ range (F.natDegree + 1), (F.coeff j : ℤ_[2]) * (o 0) ^ j := by
      rw [← hroot, aeval_eq_sum_range]; simp [zsmul_eq_mul]
    push_cast
    rw [hev, hr, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j _ => ?_
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have := sub_dvd_pow_sub_pow (o 0 - 2 ^ R * o R) (o 0) j
    rw [sub_sub_cancel_left] at this
    exact (dvd_neg.mpr (dvd_mul_right _ _)).trans this
  obtain ⟨m₁, hm₁⟩ := hcong
  have hsplit : P.eval 2 = ∑ e ∈ range R, P.coeff e * 2 ^ e +
      2 ^ R * ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e := by
    rw [eval_eq_sum_range' (n := R + (P.natDegree + 1)) (by omega), sum_range_add, mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pow_add]; ring
  refine ⟨m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e, ?_⟩
  have hS : carrySum (bcarryCoeff F b) r R = ((∑ e ∈ range R, P.coeff e * 2 ^ e - r : ℤ) : ℚ) := by
    unfold carrySum
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [bcarryCoeff_eq F b (mem_range.mp he), ← bcarryZ_coeff]
  rw [hS]
  have : ∑ e ∈ range R, P.coeff e * 2 ^ e - r =
      2 ^ R * (m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e) := by
    rw [mul_sub, ← hm₁, hsplit]; ring
  rw [this]; push_cast; ring

/-- `F(t)` for nonnegative `F` is monotone in `t`. -/
theorem eval_mono (F : ℤ[X]) (hF : ∀ j, 0 ≤ F.coeff j) {s t : ℕ} (h : s ≤ t) :
    ((F.eval (s : ℤ) : ℤ) : ℚ) ≤ ((F.eval (t : ℤ) : ℤ) : ℚ) := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) j)
    (by exact_mod_cast hF j)

theorem bcarry_bound (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) (r : ℤ) (R : ℕ) :
    |carrySum (bcarryCoeff F b) r R| ≤
      (((F.eval (ones b 0 R : ℤ) : ℤ) : ℚ) + |(r : ℚ)|) * 2 ^ R := by
  set G := bcarryPoly F b R
  have hG := bcarryPoly_nonneg F b hF R
  have hsum0 : 0 ≤ ∑ e ∈ range R, bcarryCoeff F b e * 2 ^ e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (by rw [bcarryCoeff]; exact bcarryPoly_nonneg F b hF _ _)
      (by positivity)
  have hsum1 : ∑ e ∈ range R, bcarryCoeff F b e * 2 ^ e ≤ 2 ^ R * ∑ e ∈ range R, G.coeff e := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [bcarryCoeff_eq F b (mem_range.mp he), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.mp he).le) (hG e)
  have hsum2 : ∑ e ∈ range R, G.coeff e ≤ G.eval 1 := by
    rw [eval_eq_sum_range' (n := R + (G.natDegree + 1)) (by omega)]
    simp only [one_pow, mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun e _ _ => hG e)
  have hsum3 : G.eval 1 = ((F.eval (ones b 0 R : ℤ) : ℤ) : ℚ) := by
    rw [show G = bcarryPoly F b R from rfl, bcarryPoly, eval_finsetSum, eval_eq_sum_range]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, binQ_eval_one]
  have hF0 : (0 : ℚ) ≤ ((F.eval (ones b 0 R : ℤ) : ℤ) : ℚ) := by
    rw [← hsum3]; exact le_trans (Finset.sum_nonneg fun e _ => hG e) hsum2
  have h2R : (1 : ℚ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
  unfold carrySum
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]

/-- **Carry count at the shift, positive model.**  With no denominators the runs of zero
coefficients are bounded by `log₂ (F(t) + |r|) = O(D log t)`, which gives `N^{1/D}` up to a
logarithm; the statement records the weaker `N ≤ L + c (t + 1)^{D+1}`. -/
theorem count_of_positive_one (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (F : ℤ[X]) (r : ℤ) (hF : ∀ j, 0 ≤ F.coeff j) (hdeg : 1 ≤ F.natDegree)
    (hroot : aeval (o 0) F = (r : ℤ_[2])) (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (F.natDegree + 1) := by
  set D := F.natDegree with hD
  have hFD : 0 < F.coeff D := by
    refine lt_of_le_of_ne (hF D) (fun h => ?_)
    have h0 : F.leadingCoeff = 0 := h.symm
    rw [leadingCoeff_eq_zero] at h0
    rw [h0] at hD; simp at hD; omega
  have hinfγ : ∀ M, ∃ e, M ≤ e ∧ 0 < bcarryCoeff F b e := by
    intro M
    obtain ⟨i, hi, hbi⟩ := hinf M
    exact ⟨D * i, by nlinarith, bcarryCoeff_pos F b hF hdeg hFD hbi⟩
  set Cf : ℕ → ℚ := fun R => ((F.eval (ones b 0 R : ℤ) : ℤ) : ℚ) + |(r : ℚ)|
  have hCmono : Monotone Cf := fun a c hac => by
    simp only [Cf]
    linarith [eval_mono F hF (ones_mono b hac)]
  obtain ⟨L, hL⟩ := carry_count_mono (bcarryCoeff F b) r Cf hCmono
    (fun e => by rw [bcarryCoeff]; exact bcarryPoly_nonneg F b hF _ _) hinfγ
    (bcarry_div o b horb F r hroot) (bcarry_bound F b hF r)
  set H : ℚ := ((F.eval 1 : ℤ) : ℚ) + |(r : ℚ)|
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, H < 2 ^ c₀ := pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨L, (D + 2) * (D + c₀), fun N => ?_⟩
  set t := ones b 0 N
  -- `F(t) ≤ F(1) (t + 1)^D ≤ F(1) 2^{D t}`
  have hFt : ((F.eval (t : ℤ) : ℤ) : ℚ) ≤ ((F.eval 1 : ℤ) : ℚ) * 2 ^ (D * t) := by
    rw [eval_eq_sum_range, eval_eq_sum_range]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have ht : (t : ℚ) ^ j ≤ 2 ^ (D * t) := by
      calc (t : ℚ) ^ j ≤ ((2 : ℚ) ^ t) ^ j :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self).le) j
        _ = 2 ^ (t * j) := by rw [← pow_mul]
        _ ≤ 2 ^ (D * t) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    simp only [one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left ht (by exact_mod_cast hF j)
  have hG : Cf N < 2 ^ (D * t + c₀) := by
    have h1 : Cf N ≤ H * 2 ^ (D * t) := by
      simp only [Cf, H]
      have : |(r : ℚ)| ≤ |(r : ℚ)| * 2 ^ (D * t) :=
        le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by norm_num))
      nlinarith
    calc Cf N ≤ H * 2 ^ (D * t) := h1
      _ < 2 ^ c₀ * 2 ^ (D * t) := mul_lt_mul_of_pos_right hc₀ (by positivity)
      _ = 2 ^ (D * t + c₀) := by rw [← pow_add, add_comm]
  have h1 := hL N (D * t + c₀) hG
  have h2 := card_bcarry_support F b N
  set s := ((range N).filter (fun e => bcarryCoeff F b e ≠ 0)).card
  have ht1 : 1 ≤ (t + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h3 : s + 1 ≤ (D + 2) * (t + 1) ^ D := by nlinarith
  have h4 : D * t + c₀ ≤ (D + c₀) * (t + 1) := by nlinarith
  have h5 : (s + 1) * (D * t + c₀) ≤ (D + 2) * (D + c₀) * (t + 1) ^ (D + 1) := by
    calc (s + 1) * (D * t + c₀) ≤ ((D + 2) * (t + 1) ^ D) * ((D + c₀) * (t + 1)) :=
          Nat.mul_le_mul h3 h4
      _ = (D + 2) * (D + c₀) * (t + 1) ^ (D + 1) := by rw [pow_succ]; ring
  omega

/-! ### Positivity by shifting, and the count for every root -/

theorem shift_coeff_pos_one (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hroot : aeval (o 0) P = 0) (n : ℕ)
    (hbig : (∑ j ∈ range (P.natDegree + 1), |P.coeff j|) * 2 ^ P.natDegree * 1 <
      (bin b n : ℤ)) :
    ∃ (F : ℤ[X]) (r : ℤ), (∀ j, 0 ≤ F.coeff j) ∧ F.natDegree = P.natDegree ∧
      aeval (o n) F = (r : ℤ_[2]) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  set D := P.natDegree with hD
  set s : ℤ := (bin b n : ℤ)
  set a : ℤ := 2 ^ n
  set H : ℤ := ∑ j ∈ range (D + 1), |P.coeff j|
  have hPD : P.coeff D ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  set ε : ℤ := if 0 < P.coeff D then 1 else -1 with hε
  set p : ℕ → ℤ := fun j => ε * P.coeff j with hp
  have hpD : 1 ≤ p D := by
    simp only [hp, hε]
    split_ifs with h
    · linarith
    · push_neg at h; have := lt_of_le_of_ne h hPD; linarith
  have habs : ∀ j, |p j| = |P.coeff j| := by
    intro j; simp only [hp, abs_mul, hε]; split_ifs <;> simp
  have hH : ∑ j ∈ range (D + 1), |p j| ≤ H := le_of_eq (Finset.sum_congr rfl fun j _ => habs j)
  set T : ℕ → ℤ := fun k => ∑ j ∈ range (D + 1), p j * 1 ^ (D - j) * s ^ (j - k) * (j.choose k)
    with hT
  have hTpos : ∀ k, k ≤ D → 0 < T k := shift_T_pos D p H 1 s le_rfl hH hpD hbig
  have hc : ∀ k, k < D → 0 < a ^ (k + 1) * T (k + 1) := fun k hk =>
    mul_pos (pow_pos (by positivity) _) (hTpos (k + 1) hk)
  refine ⟨∑ k ∈ range D, C (a ^ (k + 1) * T (k + 1)) * X ^ (k + 1), -T 0, ?_, ?_, ?_⟩
  · intro m
    rw [finsetSum_coeff]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact (hc k (mem_range.mp hk)).le
    · exact le_rfl
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (mem_range.mp hk)
    · refine ne_of_gt ?_
      rw [finsetSum_coeff]
      have hmem : D - 1 ∈ range D := mem_range.mpr (by omega)
      have hD1 : D - 1 + 1 = D := by omega
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k =>
        (C (a ^ (k + 1) * T (k + 1)) * X ^ (k + 1)).coeff D) (fun k hk => ?_) hmem)
      · simp only [coeff_C_mul_X_pow, hD1, if_true]
        have := hc (D - 1) (by omega)
        rwa [hD1] at this
      · simp only [coeff_C_mul_X_pow]
        split_ifs
        · exact (hc k (mem_range.mp hk)).le
        · exact le_rfl
  · have haff := bin_affine o b horb n
    have hsum0 : ∑ k ∈ range (D + 1), ((a ^ k * T k : ℤ) : ℤ_[2]) * (o n) ^ k = 0 := by
      have hbin : ∑ k ∈ range (D + 1), ((a ^ k * T k : ℤ) : ℤ_[2]) * (o n) ^ k =
          ∑ j ∈ range (D + 1), (p j : ℤ_[2]) * ((a : ℤ_[2]) * o n + (s : ℤ_[2])) ^ j := by
        simp only [hT]
        push_cast
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← binom_range _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hlin : (a : ℤ_[2]) * o n + (s : ℤ_[2]) = o 0 := by
        simp only [a, s]; push_cast; linear_combination haff
      rw [hbin, hlin]
      have hroot' : ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j = 0 := by
        rw [← hroot, aeval_eq_sum_range, ← hD]; simp [zsmul_eq_mul]
      rw [show ∑ j ∈ range (D + 1), (p j : ℤ_[2]) * o 0 ^ j =
          (ε : ℤ_[2]) * ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hp]; push_cast; ring, hroot', mul_zero]
    rw [Finset.sum_range_succ'] at hsum0
    have hev : aeval (o n) (∑ k ∈ range D, C (a ^ (k + 1) * T (k + 1)) * X ^ (k + 1)) =
        ∑ k ∈ range D, ((a ^ (k + 1) * T (k + 1) : ℤ) : ℤ_[2]) * (o n) ^ (k + 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.map_mul, aeval_C, aeval_X_pow, algebraMap_int_eq, eq_intCast]
    rw [hev]
    simp only [pow_zero, one_mul, mul_one] at hsum0
    push_cast at hsum0 ⊢
    linear_combination hsum0

/-- **The count for every root at the shift.**  If `o₀` is a root of `P` of degree `D ≥ 1` and
infinitely many of its binary digits are `1`, then `N ≤ L + c (t(N) + 1)^{D+1}`. -/
theorem count_of_root_one (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hroot : aeval (o 0) P = 0)
    (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) := by
  set H : ℤ := ∑ j ∈ range (P.natDegree + 1), |P.coeff j|
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => abs_nonneg _
  -- the digit sum is unbounded
  obtain ⟨i, hi, hbi⟩ := hinf (H.toNat * 2 ^ P.natDegree + 1)
  have hbin : H * 2 ^ P.natDegree * 1 < (bin b (i + 1) : ℤ) := by
    have h1 : 2 ^ i ≤ bin b (i + 1) := by simp [bin, hbi]
    have h2 : H.toNat * 2 ^ P.natDegree + 1 ≤ 2 ^ i := hi.trans (Nat.lt_two_pow_self).le
    zify at h1 h2
    rw [Int.toNat_of_nonneg hH0] at h2
    linarith
  obtain ⟨F, r, hF, hFdeg, hFroot⟩ := shift_coeff_pos_one o b horb P hdeg hroot (i + 1) hbin
  set n := i + 1
  have horb' : IsOrbit (1 : ℤ_[2]) (-1) (fun k => o (n + k)) (fun k => b (n + k)) := fun k => by
    simpa [add_assoc] using horb (n + k)
  obtain ⟨L, c, hLc⟩ := count_of_positive_one (fun k => o (n + k)) (fun k => b (n + k)) horb' F r
    hF (hFdeg ▸ hdeg) (by simpa using hFroot) (fun M => by
      obtain ⟨j, hj, hbj⟩ := hinf (n + M)
      exact ⟨j - n, by omega, by simpa [show n + (j - n) = j by omega] using hbj⟩)
  refine ⟨L + n, c, fun N => ?_⟩
  rw [hFdeg] at hLc
  rcases le_total N n with h | h
  · omega
  · have h1 := hLc (N - n)
    rw [ones_shift, show n + (N - n) = N by omega] at h1
    have h2 : ones b n N ≤ ones b 0 N := by rw [← ones_add b (Nat.zero_le n) h]; omega
    have h3 : (ones b n N + 1) ^ (P.natDegree + 1) ≤ (ones b 0 N + 1) ^ (P.natDegree + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have h4 := Nat.mul_le_mul_left c h3
    omega

/-- Finitely many ones: the point is a natural number. -/
theorem inf_one_of_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (1 : ℤ_[2]) (-1) o b)
    (hirr : ¬ IsRat (o 0)) : ∀ M, ∃ i, M ≤ i ∧ b i = true := by
  intro M
  by_contra hno
  push_neg at hno
  have hdiv : ∀ j, (2 : ℤ_[2]) ^ j ∣ o M := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      -- `o M = 2^j o (M + j)` by the even steps
      have key : ∀ j, o M = 2 ^ j * o (M + j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          have hs := horb (M + j)
          have hb : b (M + j) = false := by
            cases h : b (M + j)
            · rfl
            · exact absurd h (hno (M + j) (by omega))
          simp only [hb, Bool.false_eq_true, if_false] at hs
          rw [ihj, show M + (j + 1) = M + j + 1 by omega, pow_succ, mul_assoc, hs]
      exact ⟨o (M + (j + 1)), key (j + 1)⟩
  have h0 : o M = 0 := by
    by_contra hne
    have hpos : 0 < ‖o M‖ := norm_pos_iff.mpr hne
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨w, hw⟩ := hdiv j
    have : ‖o M‖ ≤ (1 / 2 : ℝ) ^ j := by
      rw [hw, norm_mul]
      have h2 := PadicInt.norm_p_pow (p := 2) j
      simp only [Nat.cast_ofNat] at h2
      rw [h2]
      have : (2 : ℝ) ^ (-(j : ℤ)) = (1 / 2) ^ j := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [this]
      exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    linarith
  apply hirr
  refine ⟨1, bin b M, one_ne_zero, ?_⟩
  have := bin_affine o b horb M
  rw [h0, mul_zero] at this
  push_cast
  linear_combination -this

/-- **The power law at the shift.**  An algebraic irrational 2-adic integer has at least
`c N^θ` ones among its first `N` binary digits (`θ = 1/(D+1)`).  Paired with
`CarryCharTwo.not_powerLaw_charTwo_shift`, which refutes the same statement over `𝔽₂⟦X⟧`. -/
@[blueprint (title := "2-adic BBCP: an algebraic irrational 2-adic integer has at least c N^(1/(D+1)) nonzero binary digits among the first N")]
theorem oddStepPowerLaw_one : ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) o b →
    IsAlgebraic ℤ (o 0) → ¬ IsRat (o 0) →
    ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧ ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones b 0 N : ℝ) := by
  intro o b horb halg hirr
  obtain ⟨P, hP, hroot⟩ := halg
  obtain ⟨L, c, h⟩ := count_of_root_one o b horb P (natDegree_pos_of_root P hP hroot) hroot
    (inf_one_of_irrational o b horb hirr)
  obtain ⟨c', N₀, hc', hpl⟩ := powerLaw_of_count (ones b 0) L c (P.natDegree + 1) (by omega) h
  exact ⟨(1 : ℝ) / (P.natDegree + 1 : ℕ), c', N₀, by positivity, hc', hpl⟩

end NormalNumbers.ConjugateDrift.CollatzCarryBinary
