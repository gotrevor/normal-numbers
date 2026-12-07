/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzCarry

/-!
# Carries for the whole `qx + 1` family

The carry proof in `CollatzCarry` is written at `q = 3`.  This file isolates the arithmetic that
depends on the odd multiplier and proves the same power-law alternative uniformly for every
natural `q >= 2`:

* `scQ q b R` is the integer numerator in
  `2^R o_R = q^t o_0 + scQ q b R`;
* `bernQ q b R` is Bernstein's truncated series with weights `q^-(i+1)`;
* clearing denominators in a degree-`D` polynomial costs `q^(D t)`;
* the elementary bound `q <= 2^q` makes every zero-carry run have length `O(q D t)`.

The sign-changing case is handled by the same orbit shift as at `q = 3`; if no shift is large
enough, the elementary affine numerator bound already gives positive density.  Thus every
algebraic `qx + 1` orbit either repeats or takes power-law many odd steps.  The theorem is stated
for `q >= 2`; the campaign target (odd `q >= 3`) is an immediate subfamily.
-/

namespace NormalNumbers.ConjugateDrift.CollatzCarryFamily

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel
open NormalNumbers.ConjugateDrift.CollatzCarry
open NormalNumbers.ConjugateDrift.CollatzStammer

/-! ### The carry count with a variable denominator base -/

/-- A run of `g` zero coefficients costs `2^g <= C q^k` when `q^k S` is an integer
multiple of the appropriate power of two. -/
theorem gap_bound_q (q : ℕ) (hq : 1 ≤ q) (γ : ℕ → ℚ) (r C : ℚ) (k R₀ g : ℕ)
    (hz : ∀ e, R₀ ≤ e → e < R₀ + g → γ e = 0) (hne : carrySum γ r R₀ ≠ 0)
    (hdiv : ∃ m : ℤ, carrySum γ r (R₀ + g) * (q : ℚ) ^ k = 2 ^ (R₀ + g) * m)
    (hbd : |carrySum γ r R₀| ≤ C * 2 ^ R₀) : (2 : ℚ) ^ g ≤ C * q ^ k := by
  obtain ⟨m, hm⟩ := hdiv
  rw [carrySum_run γ r R₀ g hz] at hm
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, mul_zero, mul_eq_zero, pow_ne_zero _ hq0.ne', or_false] at hm
    exact hne hm
  have h1 : (1 : ℚ) ≤ |(m : ℚ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  have h2 : |carrySum γ r R₀| * q ^ k = 2 ^ (R₀ + g) * |(m : ℚ)| := by
    have := congrArg abs hm
    rwa [abs_mul, abs_mul, abs_of_pos (pow_pos hq0 _),
      abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (R₀ + g))] at this
  have h3 : (2 : ℚ) ^ R₀ * 2 ^ g ≤ 2 ^ R₀ * (C * q ^ k) := by
    calc (2 : ℚ) ^ R₀ * 2 ^ g = 2 ^ (R₀ + g) := by rw [pow_add]
      _ ≤ 2 ^ (R₀ + g) * |(m : ℚ)| := le_mul_of_one_le_right (by positivity) h1
      _ = |carrySum γ r R₀| * q ^ k := h2.symm
      _ ≤ C * 2 ^ R₀ * q ^ k := mul_le_mul_of_nonneg_right hbd (pow_nonneg hq0.le _)
      _ = 2 ^ R₀ * (C * q ^ k) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The abstract carry count with denominator base `q`, assuming directly that late carries
do not vanish. Unlike `carry_count_q`, this form applies to signed coefficient sequences. -/
theorem carry_count_q_of_eventually_ne_zero (q : ℕ) (hq : 1 ≤ q) (γ : ℕ → ℚ)
    (r C : ℚ) (K : ℕ → ℕ) (hK : Monotone K)
    (hne : ∃ L, ∀ R, L ≤ R → carrySum γ r R ≠ 0)
    (hdiv : ∀ R, ∃ m : ℤ, carrySum γ r R * (q : ℚ) ^ K R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum γ r R| ≤ C * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C * q ^ K N < 2 ^ G →
      N < L + (((range N).filter (fun e => γ e ≠ 0)).card + 1) * G := by
  obtain ⟨L, hL⟩ := hne
  refine ⟨L, fun N G hG => ?_⟩
  have hC : 0 ≤ C := by
    have := hbd 0
    simp only [pow_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
  set f : ℕ → ℕ := fun n => ((range n).filter (fun e => γ e ≠ 0)).card with hf
  have hwin : ∀ R₀, L ≤ R₀ → R₀ + G ≤ N → ∃ e, R₀ ≤ e ∧ e < R₀ + G ∧ γ e ≠ 0 := by
    intro R₀ hR₀ hN
    by_contra hno
    push_neg at hno
    have hcarry : carrySum γ r R₀ ≠ 0 := hL R₀ hR₀
    have hgap := gap_bound_q q hq γ r C (K (R₀ + G)) R₀ G
      (fun e h1 h2 => hno e h1 h2) hcarry (hdiv (R₀ + G)) (hbd R₀)
    have hmono : C * (q : ℚ) ^ K (R₀ + G) ≤ C * q ^ K N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (hK hN)) hC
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

/-- The positive-coefficient carry count. Positivity and infinite support are used only to
deduce eventual nonvanishing; the remaining argument is the signed theorem above. -/
theorem carry_count_q (q : ℕ) (hq : 1 ≤ q) (γ : ℕ → ℚ) (r C : ℚ) (K : ℕ → ℕ)
    (hK : Monotone K) (hγ : ∀ e, 0 ≤ γ e) (hinf : ∀ M, ∃ e, M ≤ e ∧ 0 < γ e)
    (hdiv : ∀ R, ∃ m : ℤ, carrySum γ r R * (q : ℚ) ^ K R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum γ r R| ≤ C * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C * q ^ K N < 2 ^ G →
      N < L + (((range N).filter (fun e => γ e ≠ 0)).card + 1) * G := by
  refine carry_count_q_of_eventually_ne_zero q hq γ r C K hK ?_ hdiv hbd
  obtain ⟨L, hL⟩ := zero_set_bounded γ r hγ hinf
  exact ⟨L, fun R hR hzero => (not_lt_of_ge hR) (hL R hzero)⟩

/-! ### The parameterized Bernstein series -/

/-- Integer numerator of the truncated `q`-Bernstein series. -/
def scQ (q : ℕ) (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if b n then q * scQ q b n + 2 ^ n else scQ q b n

theorem scQ_affine (q : ℕ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (n : ℕ) :
    (2 : ℤ_[2]) ^ n * o n = q ^ ones b 0 n * o 0 + (scQ q b n : ℤ_[2]) := by
  induction n with
  | zero => simp [scQ, ones_self]
  | succ n ih =>
    have hs := horb n
    rw [ones_zero_succ]
    cases hb : b n
    · simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      simp only [scQ, hb, Bool.false_eq_true, if_false]
      rw [pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + ih
    · simp only [hb, if_true] at hs ⊢
      simp only [scQ, hb, if_true]
      push_cast
      rw [pow_succ, pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + q * ih

/-- The truncated Bernstein series with denominator base `q`. -/
noncomputable def bernQ (q : ℕ) (b : ℕ → Bool) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 => if b n then bernQ q b n + C ((q : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n
      else bernQ q b n

theorem coeff_bernQ_ge (q : ℕ) (b : ℕ → Bool) :
    ∀ n m, n ≤ m → (bernQ q b n).coeff m = 0 := by
  intro n
  induction n with
  | zero => intro m _; simp [bernQ]
  | succ n ih =>
    intro m hm
    cases hb : b n
    · simp only [bernQ, hb, Bool.false_eq_true, if_false]; exact ih m (by omega)
    · have hmn : m ≠ n := by omega
      simp [bernQ, hb, coeff_add, coeff_C_mul_X_pow, ih m (by omega), hmn]

theorem coeff_bernQ_lt (q : ℕ) (b : ℕ → Bool) (i : ℕ) :
    ∀ n, i < n → (bernQ q b n).coeff i =
      if b i then ((q : ℚ) ^ (ones b 0 i + 1))⁻¹ else 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    cases hb : b i
    · simp only [bernQ, hb, Bool.false_eq_true, if_false]; exact coeff_bernQ_ge q b i i le_rfl
    · simp only [bernQ, hb, if_true, coeff_add, coeff_C_mul_X_pow,
        coeff_bernQ_ge q b i i le_rfl]
      simp
  | succ n hn ih =>
    cases hb : b n
    · simp only [bernQ, hb, Bool.false_eq_true, if_false]; exact ih
    · have hin : i ≠ n := by omega
      simp [bernQ, hb, coeff_add, coeff_C_mul_X_pow, ih, hin]

theorem bernQ_nonneg (q : ℕ) (b : ℕ → Bool) (n m : ℕ) :
    0 ≤ (bernQ q b n).coeff m := by
  rcases lt_or_ge m n with h | h
  · rw [coeff_bernQ_lt q b m n h]; split_ifs <;> positivity
  · rw [coeff_bernQ_ge q b n m h]

theorem X_pow_dvd_bernQ_sub (q : ℕ) (b : ℕ → Bool) {R R' : ℕ} (h : R ≤ R') :
    (X : ℚ[X]) ^ R ∣ bernQ q b R' - bernQ q b R := by
  induction R', h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    cases hb : b n
    · simpa [bernQ, hb] using ih
    · simp only [bernQ, hb, if_true]
      rw [show bernQ q b n + C ((q : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n - bernQ q b R =
        (bernQ q b n - bernQ q b R) + C ((q : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n by ring]
      exact dvd_add ih (dvd_mul_of_dvd_right (pow_dvd_pow X hn) _)

theorem card_support_bernQ (q : ℕ) (b : ℕ → Bool) :
    ∀ n, (bernQ q b n).support.card ≤ ones b 0 n := by
  intro n
  induction n with
  | zero => simp [bernQ, ones_self]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bernQ, hb] using ih
    · simp only [bernQ, hb, if_true]
      have h1 : (C ((q : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n).support.card ≤ 1 :=
        (Finset.card_le_card (support_C_mul_X_pow_subset n _)).trans (by simp)
      exact (Finset.card_le_card support_add).trans
        ((Finset.card_union_le _ _).trans (by omega))

/-- The geometric identity controlling `bernQ q b n` at `1`. -/
theorem bernQ_eval_one (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool) : ∀ n,
    (bernQ q b n).eval 1 + ((q : ℚ) ^ ones b 0 n)⁻¹ / ((q : ℚ) - 1) =
      1 / ((q : ℚ) - 1) := by
  intro n
  induction n with
  | zero =>
    have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
    simp [bernQ, ones_self, hq1]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bernQ, hb] using ih
    · simp only [bernQ, hb, if_true, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        mul_one, Nat.add_zero]
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hq1 : (q : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : q ≠ 1))
      rw [pow_succ] at *
      field_simp [hq0, hq1] at ih ⊢
      nlinarith

theorem bernQ_eval_one_mem (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool) (n : ℕ) :
    0 ≤ (bernQ q b n).eval 1 ∧ (bernQ q b n).eval 1 ≤ 1 := by
  have h := bernQ_eval_one q hq b n
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqQ : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hres : 0 < ((q : ℚ) ^ ones b 0 n)⁻¹ / ((q : ℚ) - 1) := div_pos (by positivity) hden
  have htop : (1 : ℚ) / ((q : ℚ) - 1) ≤ 1 := by
    rw [div_le_one hden]
    linarith
  constructor
  · rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (bernQ_nonneg q b n j) (by positivity)
  · linarith

/-! ### Carry coefficients and denominator clearing -/

/-- Integer numerator polynomial for `bernQ`. -/
noncomputable def bernZQ (q : ℕ) (b : ℕ → Bool) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => if b n then (q : ℤ[X]) * bernZQ q b n + X ^ n else bernZQ q b n

/-- `F(bernQ q b R)`. -/
noncomputable def carryPolyQ (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  ∑ j ∈ range (F.natDegree + 1), C (F.coeff j : ℚ) * bernQ q b R ^ j

theorem carryPolyQ_nonneg (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool)
    (hF : ∀ j, 0 ≤ F.coeff j) (R n : ℕ) : 0 ≤ (carryPolyQ q F b R).coeff n := by
  unfold carryPolyQ
  rw [finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [coeff_C_mul]
  exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (bernQ_nonneg q b R) j n)

theorem X_pow_dvd_carryPolyQ_sub (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool)
    {R R' : ℕ} (h : R ≤ R') : (X : ℚ[X]) ^ R ∣ carryPolyQ q F b R' - carryPolyQ q F b R := by
  unfold carryPolyQ
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right ((X_pow_dvd_bernQ_sub q b h).trans (sub_dvd_pow_sub_pow _ _ _)) _

/-- Stable carry coefficient for the `q`-series. -/
noncomputable def carryCoeffQ (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) (e : ℕ) : ℚ :=
  (carryPolyQ q F b (e + 1)).coeff e

theorem carryCoeffQ_eq (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) {e R : ℕ} (h : e < R) :
    carryCoeffQ q F b e = (carryPolyQ q F b R).coeff e :=
  (coeff_eq_of_X_pow_dvd (X_pow_dvd_carryPolyQ_sub q F b (h : e + 1 ≤ R))
    (Nat.lt_succ_self e)).symm

theorem carryCoeffQ_nonneg (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool)
    (hF : ∀ j, 0 ≤ F.coeff j) (e : ℕ) : 0 ≤ carryCoeffQ q F b e :=
  carryPolyQ_nonneg q F b hF _ _

theorem carryCoeffQ_pos (q : ℕ) (hq : 1 ≤ q) (F : ℤ[X]) (b : ℕ → Bool)
    (hF : ∀ j, 0 ≤ F.coeff j) {k i : ℕ} (hk1 : 1 ≤ k) (hk : 0 < F.coeff k)
    (hi : b i = true) : 0 < carryCoeffQ q F b (k * i) := by
  unfold carryCoeffQ carryPolyQ
  rw [finsetSum_coeff]
  have hkmem : k ∈ range (F.natDegree + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk.ne'))
  have hb : 0 < (bernQ q b (k * i + 1)).coeff i := by
    rw [coeff_bernQ_lt q b i _ (by nlinarith), hi, if_pos rfl]
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
    positivity
  have hterm : 0 < (C (F.coeff k : ℚ) * bernQ q b (k * i + 1) ^ k).coeff (k * i) := by
    rw [coeff_C_mul]
    exact mul_pos (by exact_mod_cast hk)
      (lt_of_lt_of_le (pow_pos hb k) (coeff_pow_mul_ge (bernQ_nonneg q b _) i k))
  exact lt_of_lt_of_le hterm (single_le_sum
    (f := fun j => (C (F.coeff j : ℚ) * bernQ q b (k * i + 1) ^ j).coeff (k * i))
    (fun j _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (bernQ_nonneg q b _) j _)) hkmem)

theorem card_carry_supportQ (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun e => carryCoeffQ q F b e ≠ 0)).card ≤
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
  calc ((range N).filter (fun e => carryCoeffQ q F b e ≠ 0)).card
      ≤ (carryPolyQ q F b N).support.card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [mem_support_iff, ← carryCoeffQ_eq q F b he.1]
        exact he.2
    _ ≤ ∑ j ∈ range (F.natDegree + 1),
        (C (F.coeff j : ℚ) * bernQ q b N ^ j).support.card := hsum _ _
    _ ≤ ∑ j ∈ range (F.natDegree + 1), (ones b 0 N + 1) ^ F.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← smul_eq_C_mul]
        refine (Finset.card_le_card (support_smul _ _)).trans ((hpow _ j).trans ?_)
        calc (bernQ q b N).support.card ^ j ≤ (ones b 0 N + 1) ^ j :=
              Nat.pow_le_pow_left ((card_support_bernQ q b N).trans (Nat.le_succ _)) j
          _ ≤ (ones b 0 N + 1) ^ F.natDegree :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = (F.natDegree + 1) * (ones b 0 N + 1) ^ F.natDegree := by simp

theorem bernZQ_map (q : ℕ) (hq : 1 ≤ q) (b : ℕ → Bool) : ∀ n,
    (bernZQ q b n).map (Int.castRingHom ℚ) = C ((q : ℚ) ^ ones b 0 n) * bernQ q b n := by
  intro n
  induction n with
  | zero => simp [bernZQ, bernQ]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bernZQ, bernQ, hb] using ih
    · simp only [bernZQ, bernQ, hb, if_true, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, map_X, ih]
      have hqpoly : (q : ℤ[X]).map (Int.castRingHom ℚ) = C (q : ℚ) := by
        rw [show (q : ℤ[X]) = C (q : ℤ) by simp, map_C]
        simp
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hqpow0 : (q : ℚ) ^ ones b 0 n * q ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hq0) hq0
      rw [hqpoly, mul_add, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, pow_succ,
        mul_inv_cancel₀ hqpow0, C_1, one_mul]
      ring

theorem bernZQ_eval (q : ℕ) (b : ℕ → Bool) : ∀ n,
    (bernZQ q b n).eval 2 = (scQ q b n : ℤ) := by
  intro n
  induction n with
  | zero => simp [bernZQ, scQ]
  | succ n ih =>
    cases hb : b n
    · simpa [bernZQ, scQ, hb] using ih
    · simp only [bernZQ, scQ, hb, if_true, eval_add, eval_mul, eval_pow, eval_X, ih]
      push_cast
      simp

/-- Denominator-cleared carry polynomial. -/
noncomputable def carryZQ (q : ℕ) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℤ[X] :=
  ∑ j ∈ range (F.natDegree + 1),
    C (F.coeff j * q ^ (ones b 0 R * (F.natDegree - j))) * bernZQ q b R ^ j

theorem carryZQ_map (q : ℕ) (hq : 1 ≤ q) (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) :
    (carryZQ q F b R).map (Int.castRingHom ℚ) =
      C ((q : ℚ) ^ (F.natDegree * ones b 0 R)) * carryPolyQ q F b R := by
  unfold carryZQ carryPolyQ
  rw [Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjD : j ≤ F.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Polynomial.map_mul, Polynomial.map_pow, bernZQ_map q hq, map_C, mul_pow, ← C_pow,
    ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul]
  congr 2
  have e : ones b 0 R * (F.natDegree - j) + ones b 0 R * j =
      F.natDegree * ones b 0 R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjD, Nat.mul_comm]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  rw [← pow_mul, mul_assoc, ← pow_add, e]
  ring

theorem carryZQ_coeff (q : ℕ) (hq : 1 ≤ q) (F : ℤ[X]) (b : ℕ → Bool) (R e : ℕ) :
    ((carryZQ q F b R).coeff e : ℚ) =
      q ^ (F.natDegree * ones b 0 R) * (carryPolyQ q F b R).coeff e := by
  have := congrArg (fun p => p.coeff e) (carryZQ_map q hq F b R)
  simp only [coeff_map, coeff_C_mul, eq_intCast] at this
  exact this

/-- The orbit equation gives the denominator-cleared polynomial congruence modulo `2^R`. -/
theorem carryZQ_eval_cong (q : ℕ) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (F : ℤ[X]) (r : ℤ)
    (hroot : aeval (-o 0) F = (r : ℤ_[2])) (R : ℕ) :
    (2 : ℤ) ^ R ∣ (carryZQ q F b R).eval 2 - r * q ^ (F.natDegree * ones b 0 R) := by
  apply int_dvd_of_padic
  set t := ones b 0 R
  set D := F.natDegree
  have hsc : (scQ q b R : ℤ_[2]) = q ^ t * (-o 0) + 2 ^ R * o R := by
    have := scQ_affine q o b horb R
    linear_combination -this
  have hev : (((carryZQ q F b R).eval 2 : ℤ) : ℤ_[2]) = ∑ j ∈ range (D + 1),
      ((F.coeff j : ℤ_[2]) * q ^ (t * (D - j))) *
        (q ^ t * (-o 0) + 2 ^ R * o R) ^ j := by
    rw [carryZQ, eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, bernZQ_eval, ← hsc]
    push_cast
    ring
  have hr : ((r * q ^ (D * t) : ℤ) : ℤ_[2]) = ∑ j ∈ range (D + 1),
      ((F.coeff j : ℤ_[2]) * q ^ (t * (D - j))) * (q ^ t * (-o 0)) ^ j := by
    push_cast
    rw [← hroot, aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [zsmul_eq_mul, mul_pow, ← pow_mul]
    have : D * t = t * (D - j) + t * j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjD, mul_comm]
    rw [this, pow_add]
    ring
  push_cast at hev hr ⊢
  rw [hev, hr, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have := sub_dvd_pow_sub_pow (q ^ t * (-o 0) + 2 ^ R * o R) (q ^ t * (-o 0)) j
  rw [add_sub_cancel_left] at this
  exact (dvd_mul_right _ _).trans this

theorem carry_div_q (q : ℕ) (hq : 1 ≤ q) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (F : ℤ[X]) (r : ℤ)
    (hroot : aeval (-o 0) F = (r : ℤ_[2])) (R : ℕ) :
    ∃ m : ℤ, carrySum (carryCoeffQ q F b) r R *
      (q : ℚ) ^ (F.natDegree * ones b 0 R) = 2 ^ R * m := by
  set K := F.natDegree * ones b 0 R
  set P := carryZQ q F b R
  obtain ⟨m₁, hm₁⟩ := carryZQ_eval_cong q o b horb F r hroot R
  have hsplit : P.eval 2 = ∑ e ∈ range R, P.coeff e * 2 ^ e +
      2 ^ R * ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e := by
    rw [eval_eq_sum_range' (n := R + (P.natDegree + 1)) (by omega), sum_range_add, mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pow_add]
    ring
  refine ⟨m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e, ?_⟩
  have hS : carrySum (carryCoeffQ q F b) r R * (q : ℚ) ^ K =
      ((∑ e ∈ range R, P.coeff e * 2 ^ e - r * q ^ K : ℤ) : ℚ) := by
    unfold carrySum
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [carryCoeffQ_eq q F b (mem_range.mp he), carryZQ_coeff q hq]
    ring
  rw [hS]
  have : ∑ e ∈ range R, P.coeff e * 2 ^ e - r * q ^ K =
      2 ^ R * (m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e) := by
    rw [mul_sub, ← hm₁, hsplit]
    ring
  rw [this]
  push_cast
  ring

theorem carry_bound_q (q : ℕ) (hq : 2 ≤ q) (F : ℤ[X]) (b : ℕ → Bool)
    (hF : ∀ j, 0 ≤ F.coeff j) (r : ℤ) (R : ℕ) :
    |carrySum (carryCoeffQ q F b) r R| ≤ (((F.eval 1 : ℤ) : ℚ) + |(r : ℚ)|) * 2 ^ R := by
  set G := carryPolyQ q F b R
  have hG := carryPolyQ_nonneg q F b hF R
  have hsum0 : 0 ≤ ∑ e ∈ range R, carryCoeffQ q F b e * 2 ^ e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (carryCoeffQ_nonneg q F b hF e) (by positivity)
  have hsum1 : ∑ e ∈ range R, carryCoeffQ q F b e * 2 ^ e ≤
      2 ^ R * ∑ e ∈ range R, G.coeff e := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [carryCoeffQ_eq q F b (mem_range.mp he), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.mp he).le) (hG e)
  have hsum2 : ∑ e ∈ range R, G.coeff e ≤ G.eval 1 := by
    rw [eval_eq_sum_range' (n := R + (G.natDegree + 1)) (by omega)]
    simp only [one_pow, mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun e _ _ => hG e)
  have hsum3 : G.eval 1 ≤ ((F.eval 1 : ℤ) : ℚ) := by
    have hz := bernQ_eval_one_mem q hq b R
    rw [show G = carryPolyQ q F b R from rfl, carryPolyQ, eval_finsetSum, eval_eq_sum_range]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, one_pow, mul_one]
    exact mul_le_of_le_one_right (by exact_mod_cast hF j) (pow_le_one₀ hz.1 hz.2)
  have hF1 : (0 : ℚ) ≤ F.eval 1 := by
    rw [eval_eq_sum_range]
    push_cast
    exact Finset.sum_nonneg fun j _ => by
      simp only [one_pow, mul_one]
      exact_mod_cast hF j
  have h2R : (1 : ℚ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
  unfold carrySum
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]

/-- The positive-coefficient carry count for denominator base `q`. -/
theorem count_of_positive_q (q : ℕ) (hq : 2 ≤ q) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (F : ℤ[X]) (r : ℤ)
    (hF : ∀ j, 0 ≤ F.coeff j) (hdeg : 1 ≤ F.natDegree)
    (hroot : aeval (-o 0) F = (r : ℤ_[2])) (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (F.natDegree + 1) := by
  set D := F.natDegree with hD
  have hFD : 0 < F.coeff D := by
    refine lt_of_le_of_ne (hF D) (fun h => ?_)
    have h0 : F.leadingCoeff = 0 := h.symm
    rw [leadingCoeff_eq_zero] at h0
    rw [h0] at hD
    simp at hD
    omega
  have hinfγ : ∀ M, ∃ e, M ≤ e ∧ 0 < carryCoeffQ q F b e := by
    intro M
    obtain ⟨i, hi, hbi⟩ := hinf M
    exact ⟨D * i, by nlinarith, carryCoeffQ_pos q (by omega) F b hF hdeg hFD hbi⟩
  have hK : Monotone (fun R => D * ones b 0 R) := fun a c hac =>
    Nat.mul_le_mul_left _ (ones_mono b hac)
  set Cq : ℚ := ((F.eval 1 : ℤ) : ℚ) + |(r : ℚ)|
  obtain ⟨L, hL⟩ := carry_count_q q (by omega) (carryCoeffQ q F b) r Cq
    (fun R => D * ones b 0 R) hK (carryCoeffQ_nonneg q F b hF) hinfγ
    (carry_div_q q (by omega) o b horb F r hroot) (carry_bound_q q hq F b hF r)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, Cq < 2 ^ c₀ := pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨L, (D + 2) * (q * D + c₀), fun N => ?_⟩
  set t := ones b 0 N
  have hqpow : (q : ℚ) ≤ 2 ^ q := by
    have h : q < 2 ^ q := Nat.lt_two_pow_self
    exact_mod_cast h.le
  have hG : Cq * (q : ℚ) ^ (D * t) < 2 ^ (q * D * t + c₀) := by
    calc Cq * (q : ℚ) ^ (D * t) < 2 ^ c₀ * q ^ (D * t) :=
          mul_lt_mul_of_pos_right hc₀ (by positivity)
      _ ≤ 2 ^ c₀ * (2 ^ q) ^ (D * t) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqpow _) (by positivity)
      _ = 2 ^ (q * D * t + c₀) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h1 := hL N (q * D * t + c₀) hG
  have h2 := card_carry_supportQ q F b N
  set s := ((range N).filter (fun e => carryCoeffQ q F b e ≠ 0)).card
  have ht1 : 1 ≤ (t + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h3 : s + 1 ≤ (D + 2) * (t + 1) ^ D := by nlinarith
  have h4 : q * D * t + c₀ ≤ (q * D + c₀) * (t + 1) := by nlinarith
  have h5 : (s + 1) * (q * D * t + c₀) ≤
      (D + 2) * (q * D + c₀) * (t + 1) ^ (D + 1) := by
    calc (s + 1) * (q * D * t + c₀) ≤
          ((D + 2) * (t + 1) ^ D) * ((q * D + c₀) * (t + 1)) := Nat.mul_le_mul h3 h4
      _ = (D + 2) * (q * D + c₀) * (t + 1) ^ (D + 1) := by rw [pow_succ]; ring
  omega

/-! ### Removing the positivity hypothesis -/

/-- Shifting a `qx + 1` orbit makes the coefficients of an equation for the shifted point
positive once its truncated Bernstein numerator is large enough. -/
theorem shift_coeff_pos_q (q : ℕ) (hq : 2 ≤ q) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree)
    (hroot : aeval (o 0) P = 0) (n : ℕ)
    (hbig : (∑ j ∈ range (P.natDegree + 1), |P.coeff j|) * 2 ^ P.natDegree *
      q ^ ones b 0 n < (scQ q b n : ℤ)) :
    ∃ (F : ℤ[X]) (r : ℤ), (∀ j, 0 ≤ F.coeff j) ∧ F.natDegree = P.natDegree ∧
      aeval (-o n) F = (r : ℤ_[2]) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  set D := P.natDegree with hD
  set t := ones b 0 n
  set s : ℤ := (scQ q b n : ℤ)
  set u : ℤ := q ^ t
  set a : ℤ := 2 ^ n
  set H : ℤ := ∑ j ∈ range (D + 1), |P.coeff j|
  have hPD : P.coeff D ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  set ε : ℤ := if 0 < (-1) ^ D * P.coeff D then 1 else -1 with hε
  set p : ℕ → ℤ := fun j => ε * ((-1) ^ j * P.coeff j) with hp
  have hpD : 1 ≤ p D := by
    have hne : (-1 : ℤ) ^ D * P.coeff D ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hPD
    simp only [hp, hε]
    split_ifs with h
    · linarith
    · push_neg at h
      have := lt_of_le_of_ne h hne
      linarith
  have habs : ∀ j, |p j| = |P.coeff j| := by
    intro j
    simp only [hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hε]
    split_ifs <;> simp
  have hH : ∑ j ∈ range (D + 1), |p j| ≤ H :=
    le_of_eq (Finset.sum_congr rfl fun j _ => habs j)
  have hu : 1 ≤ u := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
  set T : ℕ → ℤ := fun k =>
    ∑ j ∈ range (D + 1), p j * u ^ (D - j) * s ^ (j - k) * (j.choose k) with hT
  have hTpos : ∀ k, k ≤ D → 0 < T k := shift_T_pos D p H u s hu hH hpD hbig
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
  · have haff := scQ_affine q o b horb n
    have hsum0 : ∑ k ∈ range (D + 1), ((a ^ k * T k : ℤ) : ℤ_[2]) * (-o n) ^ k = 0 := by
      have hbin : ∑ k ∈ range (D + 1), ((a ^ k * T k : ℤ) : ℤ_[2]) * (-o n) ^ k =
          ∑ j ∈ range (D + 1), (p j : ℤ_[2]) * (u : ℤ_[2]) ^ (D - j) *
            ((a : ℤ_[2]) * (-o n) + (s : ℤ_[2])) ^ j := by
        simp only [hT]
        push_cast
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← binom_range _ _ (Nat.lt_succ_iff.mp (mem_range.mp hj)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hlin : (a : ℤ_[2]) * (-o n) + (s : ℤ_[2]) = -((u : ℤ_[2]) * o 0) := by
        simp only [a, s, u]
        push_cast
        linear_combination -haff
      rw [hbin, hlin]
      have hroot' : ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j = 0 := by
        rw [← hroot, aeval_eq_sum_range, ← hD]
        simp [zsmul_eq_mul]
      have : ∑ j ∈ range (D + 1), (p j : ℤ_[2]) * (u : ℤ_[2]) ^ (D - j) *
          (-((u : ℤ_[2]) * o 0)) ^ j =
          (ε : ℤ_[2]) * (u : ℤ_[2]) ^ D *
            ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjD : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [hp]
        push_cast
        have e : (u : ℤ_[2]) ^ D = (u : ℤ_[2]) ^ (D - j) * (u : ℤ_[2]) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjD]
        have e2 : ((-1 : ℤ_[2]) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; simp
        have e3 : (-((u : ℤ_[2]) * o 0)) ^ j =
            (-1) ^ j * ((u : ℤ_[2]) ^ j * o 0 ^ j) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
        rw [e, e3]
        linear_combination ((ε : ℤ_[2]) * (P.coeff j : ℤ_[2]) * (u : ℤ_[2]) ^ (D - j) *
          (u : ℤ_[2]) ^ j * o 0 ^ j) * e2
      rw [this, hroot', mul_zero]
    rw [Finset.sum_range_succ'] at hsum0
    have hev : aeval (-o n) (∑ k ∈ range D, C (a ^ (k + 1) * T (k + 1)) * X ^ (k + 1)) =
        ∑ k ∈ range D, ((a ^ (k + 1) * T (k + 1) : ℤ) : ℤ_[2]) *
          (-o n) ^ (k + 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.map_mul, aeval_C, aeval_X_pow, algebraMap_int_eq, eq_intCast]
    rw [hev]
    simp only [pow_zero, one_mul, mul_one] at hsum0
    push_cast at hsum0 ⊢
    linear_combination hsum0

/-- If `scQ` never dominates a fixed multiple of `q^t`, the odd steps already have positive
density (in the weak quantitative form needed by the power-law assembly). -/
theorem count_of_bounded_q (q : ℕ) (hq : 2 ≤ q) (b : ℕ → Bool) (A : ℕ)
    (hA : ∀ n, scQ q b n ≤ A * q ^ ones b 0 n)
    (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L : ℕ, ∀ N, N ≤ L + q * ones b 0 N := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℕ, q * A < 2 ^ L := ⟨q * A, Nat.lt_two_pow_self⟩
  refine ⟨L, fun N => ?_⟩
  have hex : ∃ i, N ≤ i ∧ b i = true := by
    obtain ⟨i, hi, hbi⟩ := hinf N
    exact ⟨i, hi, hbi⟩
  set j := Nat.find hex
  have hj : N ≤ j ∧ b j = true := Nat.find_spec hex
  have hmin : ∀ i, N ≤ i → i < j → b i = false := by
    intro i h1 h2
    have := Nat.find_min hex h2
    cases hb : b i
    · rfl
    · exact absurd ⟨h1, hb⟩ this
  have hones : ones b 0 j = ones b 0 N := ones_eq_of_no_odd b hj.1 hmin
  have h1 : scQ q b (j + 1) = q * scQ q b j + 2 ^ j := by simp [scQ, hj.2]
  have h2 := hA (j + 1)
  rw [ones_zero_succ, if_pos hj.2, hones, h1, pow_succ] at h2
  set t := ones b 0 N
  have h3 : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
  have hqpow : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
  have h4 : q ^ t ≤ (2 ^ q) ^ t := Nat.pow_le_pow_left hqpow t
  have h5 : 2 ^ N ≤ q * A * (2 ^ q) ^ t := by
    calc 2 ^ N ≤ 2 ^ j := h3
      _ ≤ q * scQ q b j + 2 ^ j := Nat.le_add_left _ _
      _ ≤ A * (q ^ t * q) := h2
      _ = q * A * q ^ t := by ring
      _ ≤ q * A * (2 ^ q) ^ t := Nat.mul_le_mul_left _ h4
  by_contra hc
  push_neg at hc
  have h6 : 2 ^ (L + q * t) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ (L + q * t) = 2 ^ L * (2 ^ q) ^ t := by rw [pow_add, pow_mul]
  have h8 : 0 < (2 ^ q) ^ t := by positivity
  nlinarith

/-- The carry count for a root of an integer polynomial, uniformly in `q >= 2`. -/
theorem count_of_root_q (q : ℕ) (hq : 2 ≤ q) (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (q : ℤ_[2]) 1 o b) (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree)
    (hroot : aeval (o 0) P = 0) (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) := by
  set H : ℤ := ∑ j ∈ range (P.natDegree + 1), |P.coeff j|
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hpow1 : ∀ m k : ℕ, 1 ≤ k → m ≤ (m + 1) ^ k := fun m k hk =>
    (Nat.le_succ m).trans (Nat.le_self_pow (by omega) _)
  by_cases hA : ∃ n, H * 2 ^ P.natDegree * q ^ ones b 0 n < (scQ q b n : ℤ)
  · obtain ⟨n, hn⟩ := hA
    obtain ⟨F, r, hF, hFdeg, hFroot⟩ := shift_coeff_pos_q q hq o b horb P hdeg hroot n hn
    have horb' : IsOrbit (q : ℤ_[2]) 1 (fun k => o (n + k)) (fun k => b (n + k)) :=
      fun k => by simpa [add_assoc] using horb (n + k)
    obtain ⟨L, c, hLc⟩ := count_of_positive_q q hq (fun k => o (n + k))
      (fun k => b (n + k)) horb' F r hF (hFdeg ▸ hdeg) (by simpa using hFroot) (fun M => by
        obtain ⟨i, hi, hbi⟩ := hinf (n + M)
        exact ⟨i - n, by omega, by simpa [show n + (i - n) = i by omega] using hbi⟩)
    refine ⟨L + n, c, fun N => ?_⟩
    rw [hFdeg] at hLc
    rcases le_total N n with h | h
    · omega
    · have h1 := hLc (N - n)
      rw [ones_shift, show n + (N - n) = N by omega] at h1
      have h2 : ones b n N ≤ ones b 0 N := by rw [← ones_add b (Nat.zero_le n) h]; omega
      have h3 : (ones b n N + 1) ^ (P.natDegree + 1) ≤
          (ones b 0 N + 1) ^ (P.natDegree + 1) := Nat.pow_le_pow_left (by omega) _
      have h4 := Nat.mul_le_mul_left c h3
      omega
  · push_neg at hA
    obtain ⟨L, hL⟩ := count_of_bounded_q q hq b (H.toNat * 2 ^ P.natDegree) (fun n => by
      have := hA n
      zify
      rw [Int.toNat_of_nonneg hH0]
      linarith) hinf
    refine ⟨L, q, fun N => ?_⟩
    exact (hL N).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left q (hpow1 (ones b 0 N) (P.natDegree + 1) (by omega))) L)

/-- The polynomial count on the exact nonrepeating branch, for every `q >= 2`. -/
theorem count_of_algebraic_injective_q (q : ℕ) (hq : 2 ≤ q) (o : ℕ → ℤ_[2])
    (b : ℕ → Bool) (horb : IsOrbit (q : ℤ_[2]) 1 o b) (P : ℤ[X]) (hP : P ≠ 0)
    (hroot : aeval (o 0) P = 0) (hinj : Injective o) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) :=
  count_of_root_q q hq o b horb P (natDegree_pos_of_root P hP hroot) hroot
    (inf_odd_of_injective o b horb hinj)

/-- The headline-shaped power-law alternative at multiplier `q`.  Its left disjunct is literally
the left disjunct of `AlgebraicDichotomy q`. -/
def AlgebraicPowerLawDichotomyAt (q : ℕ) : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (q : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ Injective o ∨
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧
        ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones b 0 N : ℝ)

/-- **Power-law dichotomy for the whole expanding family.**  For every `q >= 2`, every algebraic
2-adic `qx + 1` orbit either repeats or takes power-law many odd steps.  In particular this holds
for every odd `q >= 3`, with exactly the same left branch as `AlgebraicDichotomy q`. -/
@[blueprint (title := "Every algebraic qx+1 orbit (q >= 2) repeats or takes power-law many odd steps")]
theorem algebraicPowerLawDichotomy_family (q : ℕ) (hq : 2 ≤ q) :
    AlgebraicPowerLawDichotomyAt q := by
  intro o b horb halg
  by_cases hinj : Injective o
  · right
    obtain ⟨P, hP, hroot⟩ := halg
    obtain ⟨L, c, h⟩ := count_of_algebraic_injective_q q hq o b horb P hP hroot hinj
    obtain ⟨c', N₀, hc', hpl⟩ := powerLaw_of_count (ones b 0) L c (P.natDegree + 1) (by omega) h
    exact ⟨(1 : ℝ) / (P.natDegree + 1 : ℕ), c', N₀, by positivity, hc', hpl⟩
  · exact Or.inl hinj

/-- Content locator: at `q = 3` the new family proposition is definitionally the existing frozen
headline-shaped proposition. -/
theorem algebraicPowerLawDichotomyAt_three_iff :
    AlgebraicPowerLawDichotomyAt 3 ↔ AlgebraicPowerLawDichotomy := Iff.rfl

/-- Degenerate-boundary verdict required for the family proposition: the first admitted
multiplier, `q = 2`, also satisfies it (vacuously on the injective branch of an actual orbit). -/
theorem algebraicPowerLawDichotomy_two : AlgebraicPowerLawDichotomyAt 2 :=
  algebraicPowerLawDichotomy_family 2 (by norm_num)

/-- At `q = 3` the family theorem proves the existing headline without changing its statement. -/
theorem algebraicPowerLawDichotomy_three : AlgebraicPowerLawDichotomy := by
  exact algebraicPowerLawDichotomyAt_three_iff.mp
    (algebraicPowerLawDichotomy_family 3 (by norm_num))

end NormalNumbers.ConjugateDrift.CollatzCarryFamily
