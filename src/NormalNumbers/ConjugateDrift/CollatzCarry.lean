/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.ConjugateDrift.CollatzLiouville

/-!
# Carries: a power law for the odd steps of an algebraic irrational

`CollatzLiouville.OddStepPowerLaw` asks for at least `c N^θ` odd steps among the first `N` steps of
the `3x + 1` orbit of an algebraic irrational 2-adic integer.  This file proves it, with
`θ = 1 / (D + 1)` for a root of an integer polynomial of degree `D`
(`count_of_algebraic`, `oddStepPowerLaw`).  The same argument is stronger on the route actually
used by `AlgebraicDichotomy 3`: `algebraicPowerLawDichotomy` says that every algebraic orbit either
repeats or has power-law many odd steps, with no rationality split.

**Bernstein's series.**  If the odd steps of the orbit of `x` are at times `d₀ < d₁ < ⋯`, then
`y = -x = ∑ᵢ 2^{dᵢ} / 3^{i+1}` (2-adically).  Truncated at time `R` this is the rational
`bern b R` evaluated at `2`, and `2^R o_R = 3^{t(R)} o₀ + sc b R` (`sc` the integer numerator).

**Carries.**  Let `F` have nonnegative integer coefficients, `F(y) = r ∈ ℤ`, `deg F = D`.
Expanding `F(∑ᵢ 2^{dᵢ} 3^{-(i+1)})` and collecting powers of `2` gives coefficients `γ_e ≥ 0`
(`carryCoeff`), nonzero only at sums of at most `D` odd times, so at most `(D+1)(t+1)^D` of them
below `N` (`t` the number of odd steps before `N`).  The partial sums
`S_R = ∑_{e < R} γ_e 2^e - r` satisfy:
* `3^{D t(R)} S_R` is an integer divisible by `2^R` (`F(y) = r` read modulo `2^R`);
* `|S_R| ≤ C 2^R`;
* `S_R` is nondecreasing, strictly increasing at every `e` with `γ_e > 0`, so it vanishes on at
  most one bounded interval.
On a run of `g` consecutive zero coefficients `S` is constant, so `S / 2^R` halves `g` times while
staying a nonzero element of `3^{-D t} ℤ` of size at most `C`: `2^g ≤ C 3^{D t}`.  Runs are
therefore at most linear in `t`, there are at most `(D+1)(t+1)^D + 1` of them, and
`N ≤ L + c (t + 1)^{D+1}` (`carry_count`, `count_of_positive`).

**Positivity.**  An arbitrary algebraic `x` need not satisfy an equation with nonnegative
coefficients in `-x`; the probe `experiments/conjugate_drift/carry_count.py` finds exact zeros of
`S_R` for a mixed-sign quadratic.  Shifting the orbit fixes this: `-o_n` is a root of
`3^{tD} P(-(sc + 2^n W) / 3^t)`, whose coefficients all have the sign of the leading one as soon as
`sc / 3^t > 2^D H(P)` (`shift_coeff_pos`).  If that never happens, then `2^N ≤ C 3^{t(N)}` for every
`N` and the odd steps have positive density (`count_of_bounded`).

**Weight.**  Elementary: the inputs are the affine form of an orbit and integrality.  The method is
the carry count of Bailey, Borwein, Crandall and Pomerance for the binary digits of real algebraic
numbers (J. Théor. Nombres Bordeaux 16, 2004; recalled, not re-read), adapted to Bernstein's series,
whose terms carry the denominators `3^{i+1}`: the denominators cost one factor `t` (exponent
`1/(D+1)` rather than `1/D`) and the sign problem is solved by shifting the orbit.  A literature
search (two web searches, 2026-12-05) found no statement of this kind for `3x + 1` parity
sequences; that search is not a novelty claim.
-/

namespace NormalNumbers.ConjugateDrift.CollatzCarry

open Function Finset Polynomial
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzStammer
  NormalNumbers.ConjugateDrift.CollatzRational NormalNumbers.ConjugateDrift.CollatzLiouville

/-! ### The abstract carry count -/

/-- Partial carry sum `S_R = ∑_{e < R} γ_e 2^e - r`. -/
def carrySum (γ : ℕ → ℚ) (r : ℚ) (R : ℕ) : ℚ := ∑ e ∈ range R, γ e * 2 ^ e - r

theorem carrySum_succ (γ : ℕ → ℚ) (r : ℚ) (R : ℕ) :
    carrySum γ r (R + 1) = carrySum γ r R + γ R * 2 ^ R := by
  unfold carrySum; rw [sum_range_succ]; ring

/-- Constant on a run of zero coefficients. -/
theorem carrySum_run (γ : ℕ → ℚ) (r : ℚ) (R₀ : ℕ) :
    ∀ g, (∀ e, R₀ ≤ e → e < R₀ + g → γ e = 0) → carrySum γ r (R₀ + g) = carrySum γ r R₀ := by
  intro g
  induction g with
  | zero => intro _; rfl
  | succ g ih =>
    intro h
    rw [← add_assoc, carrySum_succ, ih (fun e h1 h2 => h e h1 (by omega)),
      h (R₀ + g) (by omega) (by omega)]
    ring

theorem carrySum_mono (γ : ℕ → ℚ) (r : ℚ) (hγ : ∀ e, 0 ≤ γ e) : Monotone (carrySum γ r) := by
  refine monotone_nat_of_le_succ fun R => ?_
  rw [carrySum_succ]
  have := hγ R
  have : (0 : ℚ) ≤ γ R * 2 ^ R := mul_nonneg this (by positivity)
  linarith

/-- **Gap lemma.**  A run of `g` zero coefficients after a nonzero carry costs `2^g ≤ C 3^k`, when
`3^k S` is a multiple of `2^R` at the end of the run. -/
theorem gap_bound (γ : ℕ → ℚ) (r C : ℚ) (k R₀ g : ℕ)
    (hz : ∀ e, R₀ ≤ e → e < R₀ + g → γ e = 0) (hne : carrySum γ r R₀ ≠ 0)
    (hdiv : ∃ m : ℤ, carrySum γ r (R₀ + g) * 3 ^ k = 2 ^ (R₀ + g) * m)
    (hbd : |carrySum γ r R₀| ≤ C * 2 ^ R₀) : (2 : ℚ) ^ g ≤ C * 3 ^ k := by
  obtain ⟨m, hm⟩ := hdiv
  rw [carrySum_run γ r R₀ g hz] at hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    have h3 : (3 : ℚ) ^ k ≠ 0 := by positivity
    simp only [Int.cast_zero, mul_zero, mul_eq_zero, h3, or_false] at hm
    exact hne hm
  have h1 : (1 : ℚ) ≤ |(m : ℚ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    exact_mod_cast this
  have h2 : |carrySum γ r R₀| * 3 ^ k = 2 ^ (R₀ + g) * |(m : ℚ)| := by
    have := congrArg abs hm
    rwa [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 3 ^ k),
      abs_of_pos (by positivity : (0 : ℚ) < 2 ^ (R₀ + g))] at this
  have h3 : (2 : ℚ) ^ R₀ * 2 ^ g ≤ 2 ^ R₀ * (C * 3 ^ k) := by
    calc (2 : ℚ) ^ R₀ * 2 ^ g = 2 ^ (R₀ + g) := by rw [pow_add]
      _ ≤ 2 ^ (R₀ + g) * |(m : ℚ)| := le_mul_of_one_le_right (by positivity) h1
      _ = |carrySum γ r R₀| * 3 ^ k := h2.symm
      _ ≤ C * 2 ^ R₀ * 3 ^ k := mul_le_mul_of_nonneg_right hbd (by positivity)
      _ = 2 ^ R₀ * (C * 3 ^ k) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The carry sum vanishes only on a bounded set, when the coefficients are nonnegative and
infinitely many are positive. -/
theorem zero_set_bounded (γ : ℕ → ℚ) (r : ℚ) (hγ : ∀ e, 0 ≤ γ e)
    (hinf : ∀ M, ∃ e, M ≤ e ∧ 0 < γ e) : ∃ L, ∀ R, carrySum γ r R = 0 → R < L := by
  by_cases h : ∃ R₁, carrySum γ r R₁ = 0
  · obtain ⟨R₁, hR₁⟩ := h
    obtain ⟨e, he, hpos⟩ := hinf R₁
    refine ⟨e + 1, fun R hR => ?_⟩
    by_contra hlt
    push_neg at hlt
    have hm := carrySum_mono γ r hγ
    have h1 : carrySum γ r R₁ ≤ carrySum γ r e := hm he
    have h2 : carrySum γ r (e + 1) ≤ carrySum γ r R := hm hlt
    rw [carrySum_succ] at h2
    have : (0 : ℚ) < γ e * 2 ^ e := by positivity
    linarith
  · push_neg at h
    exact ⟨0, fun R hR => absurd hR (h R)⟩

/-- **Abstract carry count.**  Every window of length `G` past the zero set contains a positive
coefficient as soon as `C 3^{K N} < 2^G`; hence `N < L + (#{e < N : γ_e ≠ 0} + 1) G`. -/
theorem carry_count (γ : ℕ → ℚ) (r C : ℚ) (K : ℕ → ℕ) (hK : Monotone K)
    (hγ : ∀ e, 0 ≤ γ e) (hinf : ∀ M, ∃ e, M ≤ e ∧ 0 < γ e)
    (hdiv : ∀ R, ∃ m : ℤ, carrySum γ r R * 3 ^ K R = 2 ^ R * m)
    (hbd : ∀ R, |carrySum γ r R| ≤ C * 2 ^ R) :
    ∃ L : ℕ, ∀ N G : ℕ, C * 3 ^ K N < 2 ^ G →
      N < L + (((range N).filter (fun e => γ e ≠ 0)).card + 1) * G := by
  obtain ⟨L, hL⟩ := zero_set_bounded γ r hγ hinf
  refine ⟨L, fun N G hG => ?_⟩
  have hC : 0 ≤ C := by
    have := hbd 0
    simp only [pow_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  set f : ℕ → ℕ := fun n => ((range n).filter (fun e => γ e ≠ 0)).card with hf
  -- every window of length `G` in `[L, N]` holds a nonzero coefficient
  have hwin : ∀ R₀, L ≤ R₀ → R₀ + G ≤ N → ∃ e, R₀ ≤ e ∧ e < R₀ + G ∧ γ e ≠ 0 := by
    intro R₀ hR₀ hN
    by_contra hno
    push_neg at hno
    have hne : carrySum γ r R₀ ≠ 0 := fun h0 => absurd (hL R₀ h0) (not_lt.mpr hR₀)
    have hgap := gap_bound γ r C (K (R₀ + G)) R₀ G (fun e h1 h2 => hno e h1 h2) hne
      (hdiv (R₀ + G)) (hbd R₀)
    have hmono : C * 3 ^ K (R₀ + G) ≤ C * 3 ^ K N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hK hN)) hC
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

/-! ### Bernstein's series, truncated -/

/-- Integer numerator of the truncated series: `2^R o_R = 3^{t(R)} o₀ + sc b R`. -/
def sc (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if b n then 3 * sc b n + 2 ^ n else sc b n

theorem ones_zero_succ (b : ℕ → Bool) (n : ℕ) :
    ones b 0 (n + 1) = ones b 0 n + (if b n then 1 else 0) := ones_succ b (Nat.zero_le n)

theorem ones_le_self (b : ℕ → Bool) (n : ℕ) : ones b 0 n ≤ n := by
  unfold ones
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem ones_mono (b : ℕ → Bool) {m n : ℕ} (h : m ≤ n) : ones b 0 m ≤ ones b 0 n := by
  rw [← ones_add b (Nat.zero_le m) h]; omega

theorem ones_shift (b : ℕ → Bool) (n : ℕ) :
    ∀ m, ones (fun k => b (n + k)) 0 m = ones b n (n + m) := by
  intro m
  induction m with
  | zero => simp [ones_self]
  | succ m ih =>
    rw [ones_zero_succ, ih, show n + (m + 1) = n + m + 1 by omega, ones_succ b (by omega)]

theorem ones_eq_of_no_odd (b : ℕ → Bool) {m n : ℕ} (h : m ≤ n)
    (hno : ∀ i, m ≤ i → i < n → b i = false) : ones b 0 n = ones b 0 m := by
  rw [← ones_add b (Nat.zero_le m) h]
  have : ones b m n = 0 := by
    unfold ones
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    simp only [Finset.mem_Ico] at hx
    simp [hno x hx.1 hx.2]
  omega

theorem sc_affine (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (n : ℕ) :
    (2 : ℤ_[2]) ^ n * o n = 3 ^ ones b 0 n * o 0 + (sc b n : ℤ_[2]) := by
  induction n with
  | zero => simp [sc, ones_self]
  | succ n ih =>
    have hs := horb n
    rw [ones_zero_succ]
    cases hb : b n
    · simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      simp only [sc, hb, Bool.false_eq_true, if_false]
      rw [pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + ih
    · simp only [hb, if_true] at hs ⊢
      simp only [sc, hb, if_true]
      push_cast
      rw [pow_succ, pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + 3 * ih

/-- The truncated series as a polynomial in `T` (at `T = 2` it is `sc b R / 3^{t(R)}`). -/
noncomputable def bern (b : ℕ → Bool) : ℕ → ℚ[X]
  | 0 => 0
  | n + 1 => if b n then bern b n + C ((3 : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n else bern b n

theorem coeff_bern_ge (b : ℕ → Bool) : ∀ n m, n ≤ m → (bern b n).coeff m = 0 := by
  intro n
  induction n with
  | zero => intro m _; simp [bern]
  | succ n ih =>
    intro m hm
    cases hb : b n
    · simp only [bern, hb, Bool.false_eq_true, if_false]; exact ih m (by omega)
    · have hmn : m ≠ n := by omega
      simp [bern, hb, coeff_add, coeff_C_mul_X_pow, ih m (by omega), hmn]

theorem coeff_bern_lt (b : ℕ → Bool) (i : ℕ) :
    ∀ n, i < n → (bern b n).coeff i = if b i then ((3 : ℚ) ^ (ones b 0 i + 1))⁻¹ else 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    cases hb : b i
    · simp only [bern, hb, Bool.false_eq_true, if_false]; exact coeff_bern_ge b i i le_rfl
    · simp only [bern, hb, if_true, coeff_add, coeff_C_mul_X_pow, coeff_bern_ge b i i le_rfl]
      simp
  | succ n hn ih =>
    cases hb : b n
    · simp only [bern, hb, Bool.false_eq_true, if_false]; exact ih
    · have hin : i ≠ n := by omega
      simp [bern, hb, coeff_add, coeff_C_mul_X_pow, ih, hin]

theorem bern_nonneg (b : ℕ → Bool) (n m : ℕ) : 0 ≤ (bern b n).coeff m := by
  rcases lt_or_ge m n with h | h
  · rw [coeff_bern_lt b m n h]; split_ifs <;> positivity
  · rw [coeff_bern_ge b n m h]

theorem X_pow_dvd_bern_sub (b : ℕ → Bool) {R R' : ℕ} (h : R ≤ R') :
    (X : ℚ[X]) ^ R ∣ bern b R' - bern b R := by
  induction R', h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    cases hb : b n
    · simpa [bern, hb] using ih
    · simp only [bern, hb, if_true]
      rw [show bern b n + C ((3 : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n - bern b R =
        (bern b n - bern b R) + C ((3 : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n by ring]
      exact dvd_add ih (dvd_mul_of_dvd_right (pow_dvd_pow X hn) _)

theorem card_support_bern (b : ℕ → Bool) : ∀ n, (bern b n).support.card ≤ ones b 0 n := by
  intro n
  induction n with
  | zero => simp [bern, ones_self]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bern, hb] using ih
    · simp only [bern, hb, if_true]
      have h1 : (C ((3 : ℚ) ^ (ones b 0 n + 1))⁻¹ * X ^ n).support.card ≤ 1 :=
        (Finset.card_le_card (support_C_mul_X_pow_subset n _)).trans (by simp)
      exact (Finset.card_le_card (support_add)).trans
        ((Finset.card_union_le _ _).trans (by omega))

theorem bern_eval_one (b : ℕ → Bool) :
    ∀ n, (bern b n).eval 1 + ((3 : ℚ) ^ ones b 0 n)⁻¹ / 2 = 1 / 2 := by
  intro n
  induction n with
  | zero => simp [bern, ones_self]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bern, hb] using ih
    · simp only [bern, hb, if_true, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow,
        mul_one, Nat.add_zero]
      rw [pow_succ] at *
      field_simp at ih ⊢
      linarith

theorem bern_eval_one_mem (b : ℕ → Bool) (n : ℕ) :
    0 ≤ (bern b n).eval 1 ∧ (bern b n).eval 1 ≤ 1 := by
  have h := bern_eval_one b n
  have h1 : 0 < ((3 : ℚ) ^ ones b 0 n)⁻¹ := by positivity
  have h2 : ((3 : ℚ) ^ ones b 0 n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  constructor <;> linarith

/-- Its integer numerator. -/
noncomputable def bernZ (b : ℕ → Bool) : ℕ → ℤ[X]
  | 0 => 0
  | n + 1 => if b n then 3 * bernZ b n + X ^ n else bernZ b n

/-- The polynomial `F(bern b R)`, whose coefficient of `T^e` is the carry coefficient `γ_e` for
`e < R`. -/
noncomputable def carryPoly (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℚ[X] :=
  ∑ j ∈ range (F.natDegree + 1), C (F.coeff j : ℚ) * bern b R ^ j

theorem coeff_mul_nonneg {p q : ℚ[X]} (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n)
    (n : ℕ) : 0 ≤ (p * q).coeff n := by
  rw [coeff_mul]; exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem coeff_pow_nonneg {p : ℚ[X]} (hp : ∀ n, 0 ≤ p.coeff n) (k n : ℕ) : 0 ≤ (p ^ k).coeff n := by
  induction k generalizing n with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ]; exact coeff_mul_nonneg ih hp n

theorem coeff_pow_mul_ge {p : ℚ[X]} (hp : ∀ n, 0 ≤ p.coeff n) (i : ℕ) :
    ∀ k, (p.coeff i) ^ k ≤ (p ^ k).coeff (k * i) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hmem : (k * i, i) ∈ Finset.HasAntidiagonal.antidiagonal ((k + 1) * i) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; ring
    have hle : (p ^ k).coeff (k * i) * p.coeff i ≤ (p ^ k * p).coeff ((k + 1) * i) := by
      rw [coeff_mul]
      exact Finset.single_le_sum (f := fun x : ℕ × ℕ => (p ^ k).coeff x.1 * p.coeff x.2)
        (fun x _ => mul_nonneg (coeff_pow_nonneg hp k _) (hp _)) hmem
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (hp i)).trans hle

theorem carryPoly_nonneg (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) (R n : ℕ) :
    0 ≤ (carryPoly F b R).coeff n := by
  unfold carryPoly
  rw [finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [coeff_C_mul]
  exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (bern_nonneg b R) j n)

theorem X_pow_dvd_carryPoly_sub (F : ℤ[X]) (b : ℕ → Bool) {R R' : ℕ} (h : R ≤ R') :
    (X : ℚ[X]) ^ R ∣ carryPoly F b R' - carryPoly F b R := by
  unfold carryPoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  exact dvd_mul_of_dvd_right ((X_pow_dvd_bern_sub b h).trans (sub_dvd_pow_sub_pow _ _ _)) _

theorem coeff_eq_of_X_pow_dvd {p q : ℚ[X]} {R e : ℕ} (h : (X : ℚ[X]) ^ R ∣ p - q) (he : e < R) :
    p.coeff e = q.coeff e := by
  obtain ⟨r, hr⟩ := h
  have := congrArg (fun f => f.coeff e) hr
  simp only [coeff_sub, coeff_X_pow_mul'] at this
  rw [if_neg (by omega)] at this
  linarith

/-- The carry coefficients `γ_e`. -/
noncomputable def carryCoeff (F : ℤ[X]) (b : ℕ → Bool) (e : ℕ) : ℚ := (carryPoly F b (e + 1)).coeff e

theorem carryCoeff_eq (F : ℤ[X]) (b : ℕ → Bool) {e R : ℕ} (h : e < R) :
    carryCoeff F b e = (carryPoly F b R).coeff e :=
  (coeff_eq_of_X_pow_dvd (X_pow_dvd_carryPoly_sub F b (h : e + 1 ≤ R)) (Nat.lt_succ_self e)).symm

theorem carryCoeff_nonneg (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) (e : ℕ) :
    0 ≤ carryCoeff F b e := carryPoly_nonneg F b hF _ _

theorem carryCoeff_pos (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) {k i : ℕ}
    (hk1 : 1 ≤ k) (hk : 0 < F.coeff k) (hi : b i = true) : 0 < carryCoeff F b (k * i) := by
  unfold carryCoeff carryPoly
  rw [finsetSum_coeff]
  have hkmem : k ∈ range (F.natDegree + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hk.ne'))
  have hb : 0 < (bern b (k * i + 1)).coeff i := by
    rw [coeff_bern_lt b i _ (by nlinarith), hi, if_pos rfl]; positivity
  have hterm : 0 < (C (F.coeff k : ℚ) * bern b (k * i + 1) ^ k).coeff (k * i) := by
    rw [coeff_C_mul]
    exact mul_pos (by exact_mod_cast hk)
      (lt_of_lt_of_le (pow_pos hb k) (coeff_pow_mul_ge (bern_nonneg b _) i k))
  exact lt_of_lt_of_le hterm (single_le_sum
    (f := fun j => (C (F.coeff j : ℚ) * bern b (k * i + 1) ^ j).coeff (k * i))
    (fun j _ => by
      rw [coeff_C_mul]
      exact mul_nonneg (by exact_mod_cast hF j) (coeff_pow_nonneg (bern_nonneg b _) j _)) hkmem)

/-- At most `(D + 1)(t + 1)^D` carry coefficients below `N` are nonzero. -/
theorem card_carry_support (F : ℤ[X]) (b : ℕ → Bool) (N : ℕ) :
    ((range N).filter (fun e => carryCoeff F b e ≠ 0)).card ≤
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
  calc ((range N).filter (fun e => carryCoeff F b e ≠ 0)).card
      ≤ (carryPoly F b N).support.card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_range] at he
        rw [mem_support_iff, ← carryCoeff_eq F b he.1]
        exact he.2
    _ ≤ ∑ j ∈ range (F.natDegree + 1), (C (F.coeff j : ℚ) * bern b N ^ j).support.card :=
        hsum _ _
    _ ≤ ∑ j ∈ range (F.natDegree + 1), (ones b 0 N + 1) ^ F.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← smul_eq_C_mul]
        refine (Finset.card_le_card (support_smul _ _)).trans ((hpow _ j).trans ?_)
        calc (bern b N).support.card ^ j ≤ (ones b 0 N + 1) ^ j :=
              Nat.pow_le_pow_left ((card_support_bern b N).trans (Nat.le_succ _)) j
          _ ≤ (ones b 0 N + 1) ^ F.natDegree :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ = (F.natDegree + 1) * (ones b 0 N + 1) ^ F.natDegree := by simp

theorem bernZ_map (b : ℕ → Bool) :
    ∀ n, (bernZ b n).map (Int.castRingHom ℚ) = C ((3 : ℚ) ^ ones b 0 n) * bern b n := by
  intro n
  induction n with
  | zero => simp [bernZ, bern]
  | succ n ih =>
    rw [ones_zero_succ]
    cases hb : b n
    · simpa [bernZ, bern, hb] using ih
    · simp only [bernZ, bern, hb, if_true, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, map_X, ih]
      have h3 : (3 : ℤ[X]).map (Int.castRingHom ℚ) = C 3 := by
        rw [show (3 : ℤ[X]) = C 3 by simp, map_C]; simp
      rw [h3, mul_add, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul, pow_succ,
        mul_inv_cancel₀ (by positivity), C_1, one_mul]
      ring

theorem bernZ_eval (b : ℕ → Bool) : ∀ n, (bernZ b n).eval 2 = (sc b n : ℤ) := by
  intro n
  induction n with
  | zero => simp [bernZ, sc]
  | succ n ih =>
    cases hb : b n
    · simpa [bernZ, sc, hb] using ih
    · simp only [bernZ, sc, hb, if_true, eval_add, eval_mul, eval_pow, eval_X, ih]
      push_cast; simp

/-- The carry polynomial with the denominators cleared: `3^{D t} F(bern b R)`. -/
noncomputable def carryZ (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) : ℤ[X] :=
  ∑ j ∈ range (F.natDegree + 1),
    C (F.coeff j * 3 ^ (ones b 0 R * (F.natDegree - j))) * bernZ b R ^ j

theorem carryZ_map (F : ℤ[X]) (b : ℕ → Bool) (R : ℕ) :
    (carryZ F b R).map (Int.castRingHom ℚ) =
      C ((3 : ℚ) ^ (F.natDegree * ones b 0 R)) * carryPoly F b R := by
  unfold carryZ carryPoly
  rw [Polynomial.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjD : j ≤ F.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Polynomial.map_mul, Polynomial.map_pow, bernZ_map, map_C, mul_pow, ← C_pow, ← mul_assoc,
    ← C_mul, ← mul_assoc, ← C_mul]
  congr 2
  have e : ones b 0 R * (F.natDegree - j) + ones b 0 R * j = F.natDegree * ones b 0 R := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hjD, Nat.mul_comm]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [← pow_mul, mul_assoc, ← pow_add, e]; ring

theorem carryZ_coeff (F : ℤ[X]) (b : ℕ → Bool) (R e : ℕ) :
    ((carryZ F b R).coeff e : ℚ) = 3 ^ (F.natDegree * ones b 0 R) * (carryPoly F b R).coeff e := by
  have := congrArg (fun p => p.coeff e) (carryZ_map F b R)
  simp only [coeff_map, coeff_C_mul, eq_intCast] at this
  exact this

/-- An integer that is `2^R`-divisible in `ℤ₂` is `2^R`-divisible in `ℤ`. -/
theorem int_dvd_of_padic {z : ℤ} {R : ℕ} (h : (2 : ℤ_[2]) ^ R ∣ (z : ℤ_[2])) : (2 : ℤ) ^ R ∣ z := by
  obtain ⟨w, hw⟩ := h
  have hn : ‖(z : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(R : ℤ)) := by
    rw [hw, norm_mul]
    have h2 := PadicInt.norm_p_pow (p := 2) R
    simp only [Nat.cast_ofNat] at h2
    rw [h2]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have := (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (k := z) (n := R)).mp (by exact_mod_cast hn)
  simpa using this

/-- `3^{D t} F(y) ≡ carryZ(2)` modulo `2^R`, from the affine form of the orbit. -/
theorem carryZ_eval_cong (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (F : ℤ[X]) (r : ℤ) (hroot : aeval (-o 0) F = (r : ℤ_[2])) (R : ℕ) :
    (2 : ℤ) ^ R ∣ (carryZ F b R).eval 2 - r * 3 ^ (F.natDegree * ones b 0 R) := by
  apply int_dvd_of_padic
  set t := ones b 0 R
  set D := F.natDegree
  have hsc : (sc b R : ℤ_[2]) = 3 ^ t * (-o 0) + 2 ^ R * o R := by
    have := sc_affine o b horb R; linear_combination -this
  have hev : (((carryZ F b R).eval 2 : ℤ) : ℤ_[2]) = ∑ j ∈ range (D + 1),
      ((F.coeff j : ℤ_[2]) * 3 ^ (t * (D - j))) * (3 ^ t * (-o 0) + 2 ^ R * o R) ^ j := by
    rw [carryZ, eval_finsetSum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, bernZ_eval, ← hsc]
    push_cast; ring
  have hr : ((r * 3 ^ (D * t) : ℤ) : ℤ_[2]) = ∑ j ∈ range (D + 1),
      ((F.coeff j : ℤ_[2]) * 3 ^ (t * (D - j))) * (3 ^ t * (-o 0)) ^ j := by
    push_cast
    rw [← hroot, aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjD : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [zsmul_eq_mul, mul_pow, ← pow_mul]
    have : D * t = t * (D - j) + t * j := by rw [← Nat.mul_add, Nat.sub_add_cancel hjD, mul_comm]
    rw [this, pow_add]; ring
  push_cast at hev hr ⊢
  rw [hev, hr, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  have := sub_dvd_pow_sub_pow (3 ^ t * (-o 0) + 2 ^ R * o R) (3 ^ t * (-o 0)) j
  rw [add_sub_cancel_left] at this
  exact (dvd_mul_right _ _).trans this

/-- Integrality and the congruence `F(y) = r` modulo `2^R`. -/
theorem carry_div (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (F : ℤ[X]) (r : ℤ) (hroot : aeval (-o 0) F = (r : ℤ_[2])) (R : ℕ) :
    ∃ m : ℤ, carrySum (carryCoeff F b) r R * 3 ^ (F.natDegree * ones b 0 R) = 2 ^ R * m := by
  set K := F.natDegree * ones b 0 R
  set P := carryZ F b R
  obtain ⟨m₁, hm₁⟩ := carryZ_eval_cong o b horb F r hroot R
  have hsplit : P.eval 2 = ∑ e ∈ range R, P.coeff e * 2 ^ e +
      2 ^ R * ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e := by
    rw [eval_eq_sum_range' (n := R + (P.natDegree + 1)) (by omega), sum_range_add, mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [pow_add]; ring
  refine ⟨m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e, ?_⟩
  have hS : carrySum (carryCoeff F b) r R * 3 ^ K =
      ((∑ e ∈ range R, P.coeff e * 2 ^ e - r * 3 ^ K : ℤ) : ℚ) := by
    unfold carrySum
    push_cast
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [carryCoeff_eq F b (mem_range.mp he), carryZ_coeff]; ring
  rw [hS]
  have : ∑ e ∈ range R, P.coeff e * 2 ^ e - r * 3 ^ K =
      2 ^ R * (m₁ - ∑ e ∈ range (P.natDegree + 1), P.coeff (R + e) * 2 ^ e) := by
    rw [mul_sub, ← hm₁, hsplit]; ring
  rw [this]; push_cast; ring

theorem carry_bound (F : ℤ[X]) (b : ℕ → Bool) (hF : ∀ j, 0 ≤ F.coeff j) (r : ℤ) (R : ℕ) :
    |carrySum (carryCoeff F b) r R| ≤ (((F.eval 1 : ℤ) : ℚ) + |(r : ℚ)|) * 2 ^ R := by
  set G := carryPoly F b R
  have hG := carryPoly_nonneg F b hF R
  have hsum0 : 0 ≤ ∑ e ∈ range R, carryCoeff F b e * 2 ^ e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (carryCoeff_nonneg F b hF e) (by positivity)
  have hsum1 : ∑ e ∈ range R, carryCoeff F b e * 2 ^ e ≤ 2 ^ R * ∑ e ∈ range R, G.coeff e := by
    rw [mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    rw [carryCoeff_eq F b (mem_range.mp he), mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.mp he).le) (hG e)
  have hsum2 : ∑ e ∈ range R, G.coeff e ≤ G.eval 1 := by
    rw [eval_eq_sum_range' (n := R + (G.natDegree + 1)) (by omega)]
    simp only [one_pow, mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun e _ _ => hG e)
  have hsum3 : G.eval 1 ≤ ((F.eval 1 : ℤ) : ℚ) := by
    have hz := bern_eval_one_mem b R
    rw [show G = carryPoly F b R from rfl, carryPoly, eval_finsetSum, eval_eq_sum_range]
    push_cast
    refine Finset.sum_le_sum fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, one_pow, mul_one]
    exact mul_le_of_le_one_right (by exact_mod_cast hF j) (pow_le_one₀ hz.1 hz.2)
  have hF1 : (0 : ℚ) ≤ F.eval 1 := by
    rw [eval_eq_sum_range]; push_cast
    exact Finset.sum_nonneg fun j _ => by simp only [one_pow, mul_one]; exact_mod_cast hF j
  have h2R : (1 : ℚ) ≤ 2 ^ R := one_le_pow₀ (by norm_num)
  unfold carrySum
  rw [abs_le]
  constructor
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]
  · nlinarith [abs_nonneg (r : ℚ), le_abs_self (r : ℚ), neg_abs_le (r : ℚ)]

/-- **Carry count, positive model.**  If `-o₀` is a root of `F - r` with `F` having nonnegative
coefficients and degree `D ≥ 1`, and the orbit takes infinitely many odd steps, then
`N ≤ L + c (t(N) + 1)^{D+1}`. -/
theorem count_of_positive (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (F : ℤ[X]) (r : ℤ) (hF : ∀ j, 0 ≤ F.coeff j) (hdeg : 1 ≤ F.natDegree)
    (hroot : aeval (-o 0) F = (r : ℤ_[2])) (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (F.natDegree + 1) := by
  set D := F.natDegree with hD
  have hFD : 0 < F.coeff D := by
    refine lt_of_le_of_ne (hF D) (fun h => ?_)
    have h0 : F.leadingCoeff = 0 := h.symm
    rw [leadingCoeff_eq_zero] at h0
    rw [h0] at hD; simp at hD; omega
  have hinfγ : ∀ M, ∃ e, M ≤ e ∧ 0 < carryCoeff F b e := by
    intro M
    obtain ⟨i, hi, hbi⟩ := hinf M
    exact ⟨D * i, by nlinarith, carryCoeff_pos F b hF hdeg hFD hbi⟩
  have hK : Monotone (fun R => D * ones b 0 R) := fun a c hac =>
    Nat.mul_le_mul_left _ (ones_mono b hac)
  set Cq : ℚ := ((F.eval 1 : ℤ) : ℚ) + |(r : ℚ)|
  obtain ⟨L, hL⟩ := carry_count (carryCoeff F b) r Cq (fun R => D * ones b 0 R) hK
    (carryCoeff_nonneg F b hF) hinfγ (carry_div o b horb F r hroot) (carry_bound F b hF r)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, Cq < 2 ^ c₀ := pow_unbounded_of_one_lt _ (by norm_num)
  refine ⟨L, (D + 2) * (2 * D + c₀), fun N => ?_⟩
  set t := ones b 0 N
  have hG : Cq * 3 ^ (D * t) < 2 ^ (2 * D * t + c₀) := by
    calc Cq * 3 ^ (D * t) < 2 ^ c₀ * 3 ^ (D * t) := mul_lt_mul_of_pos_right hc₀ (by positivity)
      _ ≤ 2 ^ c₀ * 4 ^ (D * t) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ = 2 ^ (2 * D * t + c₀) := by
          rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
  have h1 := hL N (2 * D * t + c₀) hG
  have h2 := card_carry_support F b N
  set s := ((range N).filter (fun e => carryCoeff F b e ≠ 0)).card
  have ht1 : 1 ≤ (t + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h3 : s + 1 ≤ (D + 2) * (t + 1) ^ D := by nlinarith
  have h4 : 2 * D * t + c₀ ≤ (2 * D + c₀) * (t + 1) := by nlinarith
  have h5 : (s + 1) * (2 * D * t + c₀) ≤ (D + 2) * (2 * D + c₀) * (t + 1) ^ (D + 1) := by
    calc (s + 1) * (2 * D * t + c₀) ≤ ((D + 2) * (t + 1) ^ D) * ((2 * D + c₀) * (t + 1)) :=
          Nat.mul_le_mul h3 h4
      _ = (D + 2) * (2 * D + c₀) * (t + 1) ^ (D + 1) := by rw [pow_succ]; ring
  omega

/-! ### Positivity by shifting the orbit -/

theorem binom_range {A : Type*} [CommRing A] (x y : A) {j D : ℕ} (hj : j ≤ D) :
    ∑ k ∈ range (D + 1), x ^ k * y ^ (j - k) * (j.choose k : A) = (x + y) ^ j := by
  rw [add_pow, ← Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ D + 1)]
  rw [Finset.sum_eq_zero (s := Ico (j + 1) (D + 1)) (fun k hk => by
    rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_Ico] at hk; omega)]; simp), add_zero]

/-- The coefficient bound behind `shift_coeff_pos`: with `1 ≤ u`, `2^D H u < s`, every
`T_k = ∑_j p_j u^{D-j} s^{j-k} C(j,k)` (`k ≤ D`, `p_D ≥ 1`, `|p_j| ≤ |P_j|`) is positive. -/
theorem shift_T_pos (D : ℕ) (p : ℕ → ℤ) (H u s : ℤ) (hu : 1 ≤ u)
    (hH : ∑ j ∈ range (D + 1), |p j| ≤ H) (hpD : 1 ≤ p D) (hbig : H * 2 ^ D * u < s) (k : ℕ)
    (hk : k ≤ D) : 0 < ∑ j ∈ range (D + 1), p j * u ^ (D - j) * s ^ (j - k) * (j.choose k) := by
  have hH0 : 0 ≤ H := (Finset.sum_nonneg fun j _ => abs_nonneg (p j)).trans hH
  have hH1 : 1 ≤ H := by
    have := Finset.single_le_sum (f := fun j => |p j|) (fun j _ => abs_nonneg (p j))
      (Finset.self_mem_range_succ D)
    have h2 : (1 : ℤ) ≤ |p D| := hpD.trans (le_abs_self _)
    linarith
  have h2D : (1 : ℤ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hus : u ≤ s := by
    have h1 : (1 : ℤ) ≤ H * 2 ^ D := one_le_mul_of_one_le_of_one_le hH1 h2D
    have h2 : u ≤ H * 2 ^ D * u := le_mul_of_one_le_left (by linarith) h1
    linarith
  have hs0 : 0 ≤ s := by linarith
  rw [Finset.sum_range_succ]
  have hlast : s ^ (D - k) ≤ p D * u ^ (D - D) * s ^ (D - k) * (D.choose k) := by
    rw [Nat.sub_self, pow_zero, mul_one]
    have hc : (1 : ℤ) ≤ (D.choose k : ℤ) := by exact_mod_cast Nat.choose_pos hk
    have hsp : 0 ≤ s ^ (D - k) := pow_nonneg hs0 _
    have h1 := mul_le_mul_of_nonneg_right hpD hsp
    have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith : (0 : ℤ) ≤ p D) hsp)
    simp only [one_mul, mul_one] at h1 h2
    linarith
  have hspos : 0 < s ^ (D - k) := pow_pos (by linarith) _
  rcases Nat.lt_or_ge k D with hkD | hkD
  · have hterm : ∀ j ∈ range D, |p j * u ^ (D - j) * s ^ (j - k) * (j.choose k)| ≤
        |p j| * (2 ^ D * u * s ^ (D - k - 1)) := by
      intro j hj
      have hjD : j < D := mem_range.mp hj
      rcases Nat.lt_or_ge j k with hjk | hjk
      · rw [Nat.choose_eq_zero_of_lt hjk]; simp only [Nat.cast_zero, mul_zero, abs_zero]
        exact mul_nonneg (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (show (0 : ℤ) ≤ u by linarith) _),
          abs_of_nonneg (pow_nonneg hs0 _), Nat.abs_cast]
        have hc : ((j.choose k : ℕ) : ℤ) ≤ 2 ^ D := by
          exact_mod_cast (Nat.choose_le_two_pow j k).trans (Nat.pow_le_pow_right (by norm_num) hjD.le)
        have hus' : u ^ (D - j) * s ^ (j - k) ≤ u * s ^ (D - k - 1) := by
          have e1 : u ^ (D - j) = u * u ^ (D - j - 1) := by rw [← pow_succ']; congr 1; omega
          have e2 : s ^ (D - k - 1) = s ^ (D - j - 1) * s ^ (j - k) := by rw [← pow_add]; congr 1; omega
          rw [e1, e2, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by linarith) hus _) (pow_nonneg hs0 _)) (by linarith)
        have hA : 0 ≤ u ^ (D - j) * s ^ (j - k) := mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hs0 _)
        calc |p j| * u ^ (D - j) * s ^ (j - k) * (j.choose k : ℤ)
            = |p j| * (u ^ (D - j) * s ^ (j - k)) * (j.choose k : ℤ) := by ring
          _ ≤ |p j| * (u * s ^ (D - k - 1)) * 2 ^ D :=
            mul_le_mul (mul_le_mul_of_nonneg_left hus' (abs_nonneg _)) hc (by positivity)
              (mul_nonneg (abs_nonneg _) (by positivity))
          _ = |p j| * (2 ^ D * u * s ^ (D - k - 1)) := by ring
    have hrest : |∑ j ∈ range D, p j * u ^ (D - j) * s ^ (j - k) * (j.choose k)| ≤
        H * (2 ^ D * u * s ^ (D - k - 1)) := by
      calc _ ≤ ∑ j ∈ range D, |p j * u ^ (D - j) * s ^ (j - k) * (j.choose k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range D, |p j| * (2 ^ D * u * s ^ (D - k - 1)) := Finset.sum_le_sum hterm
        _ = (∑ j ∈ range D, |p j|) * (2 ^ D * u * s ^ (D - k - 1)) := by rw [Finset.sum_mul]
        _ ≤ H * (2 ^ D * u * s ^ (D - k - 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine le_trans ?_ hH
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
              (fun j _ _ => abs_nonneg _)
    have hlt : H * (2 ^ D * u * s ^ (D - k - 1)) < s ^ (D - k) := by
      have e : s ^ (D - k) = s * s ^ (D - k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e]
      have hp : 0 < s ^ (D - k - 1) := pow_pos (by linarith) _
      nlinarith
    have := neg_abs_le (∑ j ∈ range D, p j * u ^ (D - j) * s ^ (j - k) * (j.choose k))
    linarith
  · have hkD' : k = D := le_antisymm hk hkD
    subst hkD'
    rw [Finset.sum_eq_zero (fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]; simp)]
    linarith

/-- **Shift positivity.**  If `P(o₀) = 0`, `deg P = D ≥ 1`, and at time `n` the truncated series
exceeds `2^D H(P)` (`H` the sum of the absolute values of the coefficients), then `-o_n` is a root
of `F - r` for some `F` with nonnegative coefficients and degree `D`. -/
theorem shift_coeff_pos (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hroot : aeval (o 0) P = 0) (n : ℕ)
    (hbig : (∑ j ∈ range (P.natDegree + 1), |P.coeff j|) * 2 ^ P.natDegree * 3 ^ ones b 0 n <
      (sc b n : ℤ)) :
    ∃ (F : ℤ[X]) (r : ℤ), (∀ j, 0 ≤ F.coeff j) ∧ F.natDegree = P.natDegree ∧
      aeval (-o n) F = (r : ℤ_[2]) := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  set D := P.natDegree with hD
  set t := ones b 0 n
  set s : ℤ := (sc b n : ℤ)
  set u : ℤ := 3 ^ t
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
    · push_neg at h; have := lt_of_le_of_ne h hne; linarith
  have habs : ∀ j, |p j| = |P.coeff j| := by
    intro j
    simp only [hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hε]
    split_ifs <;> simp
  have hH : ∑ j ∈ range (D + 1), |p j| ≤ H := le_of_eq (Finset.sum_congr rfl fun j _ => habs j)
  have hu : 1 ≤ u := one_le_pow₀ (by norm_num)
  set T : ℕ → ℤ := fun k => ∑ j ∈ range (D + 1), p j * u ^ (D - j) * s ^ (j - k) * (j.choose k)
    with hT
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
  · -- evaluate: the full sum over `k ≤ D` vanishes
    have haff := sc_affine o b horb n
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
        simp only [a, s, u]; push_cast; linear_combination -haff
      rw [hbin, hlin]
      have hroot' : ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j = 0 := by
        rw [← hroot, aeval_eq_sum_range, ← hD]; simp [zsmul_eq_mul]
      have : ∑ j ∈ range (D + 1), (p j : ℤ_[2]) * (u : ℤ_[2]) ^ (D - j) * (-((u : ℤ_[2]) * o 0)) ^ j
          = (ε : ℤ_[2]) * (u : ℤ_[2]) ^ D * ∑ j ∈ range (D + 1), (P.coeff j : ℤ_[2]) * o 0 ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjD : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
        simp only [hp]; push_cast
        have e : (u : ℤ_[2]) ^ D = (u : ℤ_[2]) ^ (D - j) * (u : ℤ_[2]) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjD]
        have e2 : ((-1 : ℤ_[2]) ^ j) * ((-1) ^ j) = 1 := by rw [← mul_pow]; simp
        have e3 : (-((u : ℤ_[2]) * o 0)) ^ j = (-1) ^ j * ((u : ℤ_[2]) ^ j * o 0 ^ j) := by
          rw [neg_eq_neg_one_mul, mul_pow, mul_pow]
        rw [e, e3]
        linear_combination ((ε : ℤ_[2]) * (P.coeff j : ℤ_[2]) * (u : ℤ_[2]) ^ (D - j) *
          (u : ℤ_[2]) ^ j * o 0 ^ j) * e2
      rw [this, hroot', mul_zero]
    rw [Finset.sum_range_succ'] at hsum0
    have hev : aeval (-o n) (∑ k ∈ range D, C (a ^ (k + 1) * T (k + 1)) * X ^ (k + 1)) =
        ∑ k ∈ range D, ((a ^ (k + 1) * T (k + 1) : ℤ) : ℤ_[2]) * (-o n) ^ (k + 1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [_root_.map_mul, aeval_C, aeval_X_pow, algebraMap_int_eq, eq_intCast]
    rw [hev]
    simp only [pow_zero, one_mul, mul_one] at hsum0
    push_cast at hsum0 ⊢
    linear_combination hsum0

/-- If the truncated series stays below `A 3^{t}` forever, the odd steps have positive density. -/
theorem count_of_bounded (b : ℕ → Bool) (A : ℕ) (hA : ∀ n, sc b n ≤ A * 3 ^ ones b 0 n)
    (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L : ℕ, ∀ N, N ≤ L + 2 * ones b 0 N := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ℕ, 3 * A < 2 ^ L := ⟨3 * A, Nat.lt_two_pow_self⟩
  refine ⟨L, fun N => ?_⟩
  have hex : ∃ i, N ≤ i ∧ b i = true := by
    obtain ⟨i, hi, hbi⟩ := hinf N; exact ⟨i, hi, hbi⟩
  set j := Nat.find hex
  have hj : N ≤ j ∧ b j = true := Nat.find_spec hex
  have hmin : ∀ i, N ≤ i → i < j → b i = false := by
    intro i h1 h2
    have := Nat.find_min hex h2
    cases hb : b i
    · rfl
    · exact absurd ⟨h1, hb⟩ this
  have hones : ones b 0 j = ones b 0 N := ones_eq_of_no_odd b hj.1 hmin
  have h1 : sc b (j + 1) = 3 * sc b j + 2 ^ j := by simp [sc, hj.2]
  have h2 := hA (j + 1)
  rw [ones_zero_succ, if_pos hj.2, hones, h1, pow_succ] at h2
  set t := ones b 0 N
  have h3 : 2 ^ N ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
  have h4 : 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h5 : 2 ^ N ≤ 3 * A * 4 ^ t := by nlinarith
  by_contra hc
  push_neg at hc
  have h6 : 2 ^ (L + 2 * t) ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h7 : 2 ^ (L + 2 * t) = 2 ^ L * 4 ^ t := by rw [pow_add, pow_mul]; norm_num
  have h8 : 0 < 4 ^ t := by positivity
  nlinarith

/-- An injective 2-adic `qx + d` orbit takes infinitely many odd steps.  This is purely orbit-theoretic:
an all-even tail would make `o M` divisible by every power of `2`, hence zero, and then the next
state is also zero, contradicting injectivity. -/
theorem inf_odd_of_injective {q d : ℤ_[2]} (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit q d o b) (hinj : Injective o) :
    ∀ M, ∃ i, M ≤ i ∧ b i = true := by
  intro M
  by_contra h
  push_neg at h
  have hb : ∀ i, M ≤ i → b i = false := by
    intro i hi
    cases hbi : b i
    · rfl
    · exact absurd hbi (h i hi)
  have hmul : ∀ n, o M = (2 : ℤ_[2]) ^ n * o (M + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := horb (M + n)
      simp only [hb (M + n) (by omega), Bool.false_eq_true, if_false] at hs
      calc
        o M = (2 : ℤ_[2]) ^ n * o (M + n) := ih
        _ = (2 : ℤ_[2]) ^ n * (2 * o (M + n + 1)) := by rw [hs]
        _ = (2 : ℤ_[2]) ^ (n + 1) * o (M + (n + 1)) := by rw [pow_succ]; ring
  have hnorm : ∀ n, ‖o M‖ ≤ (2 : ℝ)⁻¹ ^ n := by
    intro n
    rw [hmul n, norm_mul, CollatzSubspace.norm_two_pow']
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hzero : o M = 0 := CollatzSubspace.eq_zero_of_norm_le _ hnorm
  have hs := horb M
  simp only [hb M le_rfl, Bool.false_eq_true, if_false, hzero] at hs
  have hzero' : o (M + 1) = 0 := (mul_eq_zero.mp hs).resolve_left two_ne_zero
  exact (Nat.ne_of_lt (Nat.lt_succ_self M)) (hinj (hzero.trans hzero'.symm))

/-- Every irrational 2-adic orbit takes infinitely many odd steps; algebraicity is not needed. -/
theorem inf_odd_of_not_isRat (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hirr : ¬ IsRat (o 0)) :
    ∀ M, ∃ i, M ≤ i ∧ b i = true := by
  apply inf_odd_of_injective o b horb
  by_contra hni
  exact hirr (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b horb hni)

/-- Compatibility wrapper for the algebraic-irrational carry count.  The algebraicity hypothesis
is retained in this established API, although `inf_odd_of_not_isRat` shows it is unnecessary for
this particular conclusion. -/
theorem inf_odd_of_irrational (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (_halg : IsAlgebraic ℤ (o 0)) (hirr : ¬ IsRat (o 0)) : ∀ M, ∃ i, M ≤ i ∧ b i = true :=
  inf_odd_of_not_isRat o b horb hirr

theorem natDegree_pos_of_root {x : ℤ_[2]} (P : ℤ[X]) (hP : P ≠ 0) (hroot : aeval x P = 0) :
    1 ≤ P.natDegree := by
  by_contra h
  push_neg at h
  have h0 : P.natDegree = 0 := by omega
  have hc0 : P.coeff 0 = 0 := by
    have h1 : aeval x P = (P.coeff 0 : ℤ_[2]) := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero h0]
      simp
    rw [h1] at hroot; exact_mod_cast hroot
  exact hP (by rw [eq_C_of_natDegree_eq_zero h0, hc0, C_0])

/-- **The count for any root with infinitely many odd steps** (rational roots included: then
`D = 1` and the floor is `c √N`).  If `o₀` is a root of `P ∈ ℤ[X]` of degree `D ≥ 1` and the orbit
takes infinitely many odd steps, then `N ≤ L + c (t(N) + 1)^{D+1}`. -/
theorem count_of_root (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (P : ℤ[X]) (hdeg : 1 ≤ P.natDegree) (hroot : aeval (o 0) P = 0)
    (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) := by
  set H : ℤ := ∑ j ∈ range (P.natDegree + 1), |P.coeff j|
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hpow1 : ∀ m k : ℕ, 1 ≤ k → m ≤ (m + 1) ^ k := fun m k hk =>
    (Nat.le_succ m).trans (Nat.le_self_pow (by omega) _)
  by_cases hA : ∃ n, H * 2 ^ P.natDegree * 3 ^ ones b 0 n < (sc b n : ℤ)
  · obtain ⟨n, hn⟩ := hA
    obtain ⟨F, r, hF, hFdeg, hFroot⟩ := shift_coeff_pos o b horb P hdeg hroot n hn
    have horb' : IsOrbit (3 : ℤ_[2]) 1 (fun k => o (n + k)) (fun k => b (n + k)) := fun k => by
      simpa [add_assoc] using horb (n + k)
    obtain ⟨L, c, hLc⟩ := count_of_positive (fun k => o (n + k)) (fun k => b (n + k)) horb' F r hF
      (hFdeg ▸ hdeg) (by simpa using hFroot) (fun M => by
        obtain ⟨i, hi, hbi⟩ := hinf (n + M)
        exact ⟨i - n, by omega, by simpa [show n + (i - n) = i by omega] using hbi⟩)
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
  · push_neg at hA
    obtain ⟨L, hL⟩ := count_of_bounded b (H.toNat * 2 ^ P.natDegree) (fun n => by
      have := hA n
      zify
      rw [Int.toNat_of_nonneg hH0]
      linarith) hinf
    refine ⟨L, 2, fun N => ?_⟩
    have := hL N
    have := hpow1 (ones b 0 N) (P.natDegree + 1) (by omega)
    omega

/-- **Odd steps of an algebraic irrational, counted.**  If `o₀` is an irrational root of a nonzero
`P ∈ ℤ[X]` of degree `D`, then `N ≤ L + c (t(N) + 1)^{D+1}`: at least `c' N^{1/(D+1)}` of the
first `N` steps are odd. -/
@[blueprint (title := "Carry count: an algebraic irrational of degree D takes at least c N^(1/(D+1)) odd 3x+1 steps among the first N")]
theorem count_of_algebraic (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b)
    (P : ℤ[X]) (hP : P ≠ 0) (hroot : aeval (o 0) P = 0) (hirr : ¬ IsRat (o 0)) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) :=
  count_of_root o b horb P (natDegree_pos_of_root P hP hroot) hroot
    (inf_odd_of_irrational o b horb ⟨P, hP, hroot⟩ hirr)

/-- **The carry count on the exact nonrepeating branch.**  Irrationality is not needed once the
orbit itself is assumed injective: injectivity supplies the infinitely many odd steps required by
`count_of_root`. -/
theorem count_of_algebraic_injective (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (P : ℤ[X]) (hP : P ≠ 0)
    (hroot : aeval (o 0) P = 0) (hinj : Injective o) :
    ∃ L c : ℕ, ∀ N, N ≤ L + c * (ones b 0 N + 1) ^ (P.natDegree + 1) :=
  count_of_root o b horb P (natDegree_pos_of_root P hP hroot) hroot
    (inf_odd_of_injective o b horb hinj)

/-- **Transcendence from sparse odd steps.**  If the orbit takes infinitely many odd steps but
fewer than any power `N^{1/k}` infinitely often (precisely: `N > L + c (t(N) + 1)^k` for some `N`,
for every `k, L, c`), then `o₀` is transcendental.  No rational qualifies either, by
`count_of_root` at `D = 1`. -/
theorem transcendental_of_sparse_odd (o : ℕ → ℤ_[2]) (b : ℕ → Bool)
    (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (hinf : ∀ M, ∃ i, M ≤ i ∧ b i = true)
    (hsparse : ∀ k L c : ℕ, ∃ N, L + c * (ones b 0 N + 1) ^ k < N) :
    Transcendental ℤ (o 0) := by
  rintro ⟨P, hP, hroot⟩
  obtain ⟨L, c, h⟩ := count_of_root o b horb P (natDegree_pos_of_root P hP hroot) hroot hinf
  obtain ⟨N, hN⟩ := hsparse (P.natDegree + 1) L c
  exact absurd (h N) (not_le.mpr hN)

/-- The itinerary with odd steps exactly at the times `1, 2, 4, 8, …`. -/
noncomputable def pow2 (k : ℕ) : Bool := by
  classical exact decide (∃ i : ℕ, k = 2 ^ i)

theorem pow2_iff (k : ℕ) : pow2 k = true ↔ ∃ i : ℕ, k = 2 ^ i := by
  unfold pow2; simp

theorem ones_pow2_le (m : ℕ) : ones pow2 0 (2 ^ m) ≤ m := by
  unfold ones
  have hsub : (Finset.Ico 0 (2 ^ m)).filter (fun k => pow2 k = true) ⊆
      (Finset.range m).image (fun i => 2 ^ i) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨i, rfl⟩ := (pow2_iff k).mp hk.2
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨i, (Nat.pow_lt_pow_iff_right (by norm_num)).mp hk.1.2, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Polynomials lose to `2^m`. -/
theorem exists_pow_lt (k L c : ℕ) : ∃ m : ℕ, L + c * (m + 1) ^ k < 2 ^ m := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k / 2 ^ n < 1 / (4 * (c + 1)) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M ≤ n ∧ 4 * L + 4 < 2 ^ n :=
    ⟨M + 4 * L + 4, by omega, (Nat.lt_two_pow_self).trans_le' (by omega)⟩
  refine ⟨n - 1, ?_⟩
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn
    · exact h
  rw [show n - 1 + 1 = n by omega]
  have h1 := hM n hn.1
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_iff₀ h2n] at h1
  have hc1 : (0 : ℝ) < 4 * (c + 1) := by positivity
  have h3 : (c : ℝ) * (n : ℝ) ^ k < 2 ^ n / 4 := by
    have : (4 * (c + 1) : ℝ) * (n : ℝ) ^ k < 2 ^ n := by
      have := mul_lt_mul_of_pos_left h1 hc1
      rw [show (4 * (c + 1) : ℝ) * (1 / (4 * (c + 1)) * 2 ^ n) = 2 ^ n by field_simp] at this
      exact this
    have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    nlinarith
  have h4 : (L : ℝ) < 2 ^ n / 4 := by
    have : ((4 * L + 4 : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hn.2
    push_cast at this
    linarith
  have h5 : ((2 ^ (n - 1) : ℕ) : ℝ) = 2 ^ n / 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by norm_num), ← pow_succ,
      show n - 1 + 1 = n by omega]
  have h6 : ((L + c * n ^ k : ℕ) : ℝ) < ((2 ^ (n - 1) : ℕ) : ℝ) := by
    rw [h5]; push_cast; linarith
  exact_mod_cast h6

/-- **An explicit transcendental point.**  Every 2-adic integer whose `3x + 1` itinerary has its
odd steps exactly at the times `1, 2, 4, 8, …` is transcendental; equivalently, the inverse of the
parity-vector map sends `∑ 2^(2^i)` to a transcendental number.  The repetition rungs do not reach
this (the Liouville rung excludes only rational points here; the Subspace rung would need its
hypotheses); the carry count does. -/
@[blueprint (title := "The 2-adic integer whose 3x+1 odd steps are at the powers of two is transcendental")]
theorem transcendental_of_pow2_itinerary (o : ℕ → ℤ_[2]) (horb : IsOrbit (3 : ℤ_[2]) 1 o pow2) :
    Transcendental ℤ (o 0) := by
  refine transcendental_of_sparse_odd o pow2 horb (fun M => ⟨2 ^ M, (Nat.lt_two_pow_self).le,
    (pow2_iff _).mpr ⟨M, rfl⟩⟩) (fun k L c => ?_)
  obtain ⟨m, hm⟩ := exists_pow_lt k L c
  refine ⟨2 ^ m, lt_of_le_of_lt ?_ hm⟩
  have := ones_pow2_le m
  have h1 : (ones pow2 0 (2 ^ m) + 1) ^ k ≤ (m + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h2 := Nat.mul_le_mul_left c h1
  omega

theorem exists_transcendental_pow2_point :
    ∃ o : ℕ → ℤ_[2], IsOrbit (3 : ℤ_[2]) 1 o pow2 ∧ Transcendental ℤ (o 0) := by
  obtain ⟨o, horb⟩ := CollatzItinerary.exists_orbit_of_itinerary pow2
  exact ⟨o, horb, transcendental_of_pow2_itinerary o horb⟩

/-- From `N ≤ L + c (f N + 1)^k` to a power law `c' N^{1/k} ≤ f N` for large `N`. -/
theorem powerLaw_of_count (f : ℕ → ℕ) (L c k : ℕ) (hk : 1 ≤ k)
    (h : ∀ N, N ≤ L + c * (f N + 1) ^ k) :
    ∃ (c' : ℝ) (N₀ : ℕ), 0 < c' ∧ ∀ N ≥ N₀, c' * (N : ℝ) ^ ((1 : ℝ) / k) ≤ (f N : ℝ) := by
  have hc : 1 ≤ c := by
    by_contra h0
    push_neg at h0
    have := h (L + 1)
    interval_cases c
    simp at this
  set κ : ℝ := (1 : ℝ) / k with hκ
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hκ' : κ = (k : ℝ)⁻¹ := by rw [hκ, one_div]
  have h2c : (0 : ℝ) < 2 * c := by positivity
  refine ⟨1 / (2 * (2 * (c : ℝ)) ^ κ), 2 * L + 2 * c + 1, by positivity, fun N hN => ?_⟩
  have hN' := h N
  have hNr : (N : ℝ) ≤ L + c * ((f N : ℝ) + 1) ^ k := by exact_mod_cast hN'
  have hNge : (2 * L + 2 * c + 1 : ℝ) ≤ N := by exact_mod_cast hN
  -- `(f N + 1)^k ≥ N / (2c)`
  have hpow : (N : ℝ) / (2 * c) ≤ ((f N : ℝ) + 1) ^ k := by
    rw [div_le_iff₀ h2c]
    have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hgt : 1 < (N : ℝ) / (2 * c) := by
    rw [lt_div_iff₀ h2c]; linarith
  have hroot : ((N : ℝ) / (2 * c)) ^ κ ≤ (f N : ℝ) + 1 := by
    calc ((N : ℝ) / (2 * c)) ^ κ ≤ (((f N : ℝ) + 1) ^ k) ^ κ :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = (f N : ℝ) + 1 := by rw [hκ']; exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
  have hf1 : (1 : ℝ) ≤ f N := by
    by_contra hlt
    push_neg at hlt
    have hf0 : f N = 0 := by
      have : (f N : ℝ) < 1 := hlt
      exact_mod_cast (show (f N : ℝ) = 0 by
        have h0 : f N < 1 := by exact_mod_cast this
        have : f N = 0 := by omega
        simp [this])
    rw [hf0] at hpow
    simp at hpow
    linarith
  have hsplit : (1 / (2 * (2 * (c : ℝ)) ^ κ)) * (N : ℝ) ^ κ = ((N : ℝ) / (2 * c)) ^ κ / 2 := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    field_simp
  rw [hsplit]
  linarith

/-- **A proved weak form of `AlgebraicDichotomy 3`.**  Every algebraic 2-adic `3x + 1` orbit
either repeats or its number of odd steps obeys a power law.  Unlike `OddStepPowerLaw`, this
statement needs no rational/irrational split: on its right branch, injectivity itself supplies
infinitely many odd steps. -/
def AlgebraicPowerLawDichotomy : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ Injective o ∨
      ∃ (θ c : ℝ) (N₀ : ℕ), 0 < θ ∧ 0 < c ∧ ∀ N ≥ N₀, c * (N : ℝ) ^ θ ≤ (ones b 0 N : ℝ)

@[blueprint (title := "Every algebraic 3x+1 orbit repeats or takes power-law many odd steps")]
theorem algebraicPowerLawDichotomy : AlgebraicPowerLawDichotomy := by
  intro o b horb halg
  by_cases hinj : Injective o
  · right
    obtain ⟨P, hP, hroot⟩ := halg
    obtain ⟨L, c, h⟩ := count_of_algebraic_injective o b horb P hP hroot hinj
    obtain ⟨c', N₀, hc', hpl⟩ := powerLaw_of_count (ones b 0) L c (P.natDegree + 1) (by omega) h
    exact ⟨(1 : ℝ) / (P.natDegree + 1 : ℕ), c', N₀, by positivity, hc', hpl⟩
  · exact Or.inl hinj

/-- **`OddStepPowerLaw` holds** (the open node of `CollatzLiouville`), with `θ = 1/(D+1)`. -/
@[blueprint (title := "OddStepPowerLaw is a theorem: odd 3x+1 steps of an algebraic irrational obey a power law")]
theorem oddStepPowerLaw : OddStepPowerLaw := by
  intro o b horb halg hirr
  rcases algebraicPowerLawDichotomy o b horb halg with hrep | hpow
  · exact absurd (rational_of_not_injective (R := ℤ_[2]) 3 1 (by decide) o b horb hrep) hirr
  · exact hpow

/-! ### Even steps: the dual series -/

/-- Integer numerator of the dual series, built on the even steps:
`2^n (o_n + 1) = 3^{t(n)} (o₀ + 1) + ec b n`. -/
def ec (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if b n then 3 * ec b n else ec b n + 2 ^ n

/-- **The dual affine form.**  In the coordinate `z = x + 1` (the odd fixed point `-1` moved to
`0`) an odd step is `z ↦ 3z/2` and an even step is `z ↦ (z + 1)/2`, so
`-(x + 1) = ∑_{even i} 2^i / 3^{t(i)}` 2-adically: the even steps are the support of this series.

Why the carry count does not transfer (paper argument, not a theorem here): its
denominators are `3^{t(i)}` with `t` the number of *odd* steps, so the run bound becomes
`2^g ≤ C 3^{D t}`, which is vacuous when the even steps are rare (then `t ≈ N`).  A power law for
the even steps needs a different input. -/
theorem ec_affine (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ_[2]) 1 o b) (n : ℕ) :
    (2 : ℤ_[2]) ^ n * (o n + 1) = 3 ^ ones b 0 n * (o 0 + 1) + (ec b n : ℤ_[2]) := by
  induction n with
  | zero => simp [ec, ones_self]
  | succ n ih =>
    have hs := horb n
    rw [ones_zero_succ]
    cases hb : b n
    · simp only [hb, Bool.false_eq_true, if_false, add_zero] at hs ⊢
      simp only [ec, hb, Bool.false_eq_true, if_false]
      push_cast
      rw [pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + ih
    · simp only [hb, if_true] at hs ⊢
      simp only [ec, hb, if_true]
      push_cast
      rw [pow_succ, pow_succ]
      linear_combination (2 : ℤ_[2]) ^ n * hs + 3 * ih

/-! ### Where the count stops -/

/-- **Open node: positive density of odd steps.**  The `3x + 1` orbit of an algebraic irrational
2-adic integer takes at least `c N` odd steps among its first `N`.

Believed true (it follows from `IrrationalCollatzBorel`, `oddStepPositiveDensity_of_irrationalCase`).
The carry count stops at `N^{1/(D+1)}`
(`count_of_algebraic`): each of the up to `(D + 1)(t + 1)^D` nonzero carry coefficients below `N`
may be followed by a run of `D t log₂ 3` zeros.  Its binary ancestor stops at `N^{1/D}` for the
same reason, and positive lower density of ones in the binary expansion of `√2` is open, so
this node is at least as hard as a statement about binary digits that nobody can prove.  What
would be needed: a lower bound for the carries `S_R / 2^R` far above `3^{-D t}`, or a count of
runs that does not charge every coefficient. -/
def OddStepPositiveDensity : Prop :=
  ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool), IsOrbit (3 : ℤ_[2]) 1 o b → IsAlgebraic ℤ (o 0) →
    ¬ IsRat (o 0) → ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ ∀ N ≥ N₀, c * N ≤ (ones b 0 N : ℝ)

/-- Edge: the irrational half of the dichotomy gives positive density (`c = 1/4`). -/
theorem oddStepPositiveDensity_of_irrationalCase (h : IrrationalCollatzBorel) :
    OddStepPositiveDensity := by
  intro o b horb halg hirr
  have hlim := h o b horb halg hirr [1] (by simp) (by simp)
  simp only [List.length_singleton, pow_one, Nat.cast_ofNat] at hlim
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (1 : ℝ) / 4 < (countOccurrences [1] ((List.range n).map (bits b)) : ℝ) / n :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1 / 4, max N₀ 1, by norm_num, fun N hN' => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h1 := hN₀ N ((le_max_left _ _).trans hN')
  rw [count_one_eq_ones, lt_div_iff₀ hNpos] at h1
  exact h1.le

/-- Positive density implies the power law (with `θ = 1`): the new node sits above the proved
one, so `oddStepPowerLaw` is the weaker statement. -/
theorem oddStepPowerLaw_of_positiveDensity (h : OddStepPositiveDensity) : OddStepPowerLaw := by
  intro o b horb halg hirr
  obtain ⟨c, N₀, hc, hN⟩ := h o b horb halg hirr
  exact ⟨1, c, N₀, one_pos, hc, fun N hN' => by rw [Real.rpow_one]; exact hN N hN'⟩

end NormalNumbers.ConjugateDrift.CollatzCarry
