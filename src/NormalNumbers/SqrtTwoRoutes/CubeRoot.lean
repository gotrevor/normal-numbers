/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ExpCorridor
import NormalNumbers.PadicValNatBridge

/-!
# A cubic family: the binomial coefficients of `1 - (1 - x)^(1/3)`

Read `../../../MAZE.md` (row "Cubic family").

The sign-uniform variant.  The Taylor coefficients of
`1 - (1 - x)^(1/3)` are `c_n = ∏_{k<n-1} (3k+2) / (3^n n!) > 0`.  Their denominators are pure
powers of `3`: `A_n = ∏_{k<n-1} (3k+2) / ordCompl₃ (n!)` is an integer (`f3_dvd_cnum`, by counting
`p`-adic valuations along the progression `3k + 2` for every prime `p ≠ 3`), and it is a `3`-adic
unit (`A_coprime`).  So `c_n = A_n / 3^(n + v₃ n!)` (`c_eq`), with no cofactor prime to `6`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CubeRoot

open Finset

/-- `∏_{k<n-1} (3k+2) = ∏_{k=1}^{n-1} (3k - 1)`. -/
def cnum (n : ℕ) : ℕ := ∏ k ∈ range (n - 1), (3 * k + 2)

/-- The `3`-free part of `n!`. -/
def f3 (n : ℕ) : ℕ := n.factorial / 3 ^ n.factorial.factorization 3

theorem cnum_ne (n : ℕ) : cnum n ≠ 0 := prod_ne_zero_iff.2 fun _ _ => by omega

theorem f3_ne (n : ℕ) : f3 n ≠ 0 :=
  Nat.pos_iff_ne_zero.1 (Nat.ordCompl_pos 3 (Nat.factorial_ne_zero n))

/-- Along `3k + 2`, every modulus `M` prime to `3` divides at least `⌊n/M⌋` of the first
`n - 1` terms. -/
theorem count_ge (M n : ℕ) (hM : 2 ≤ M) (hc : Nat.Coprime 3 M) :
    n / M ≤ ((range (n - 1)).filter fun k => M ∣ 3 * k + 2).card := by
  obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  set r := u * (M - 2) % M
  have hrM : r < M := Nat.mod_lt _ (by omega)
  have hr : M ∣ 3 * r + 2 := by
    have h1 : 3 * r ≡ 3 * u * (M - 2) [MOD M] := by
      rw [mul_assoc]; exact Nat.ModEq.mul_left 3 (Nat.mod_modEq _ _)
    have h2 : 3 * u * (M - 2) ≡ 1 * (M - 2) [MOD M] :=
      Nat.ModEq.mul_right _ (by rw [Nat.ModEq, hu, Nat.mod_eq_of_lt (by omega)])
    have h3 : 3 * r + 2 ≡ M - 2 + 2 [MOD M] := Nat.ModEq.add_right 2 (by simpa using h1.trans h2)
    rw [Nat.sub_add_cancel hM] at h3
    exact (Nat.modEq_zero_iff_dvd).1 (h3.trans (by simp [Nat.ModEq]))
  have hr2 : r + 2 ≤ M := by
    by_contra h
    have hr1 : r = M - 1 := by omega
    rw [hr1] at hr
    have : M ∣ 3 * M := dvd_mul_left M 3
    have h3 : 3 * (M - 1) + 2 + 1 = 3 * M := by omega
    have : M ∣ 1 := by
      have := (Nat.dvd_add_right hr).1 (h3 ▸ this)
      exact this
    have := Nat.le_of_dvd one_pos this
    omega
  rw [← card_range (n / M)]
  refine card_le_card_of_injOn (fun m => m * M + r) (fun m hm => ?_) ?_
  · rw [mem_coe, mem_range] at hm
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 ?_, ?_⟩)
    · have h1 : (m + 1) * M ≤ n / M * M := Nat.mul_le_mul_right _ hm
      have h2 : n / M * M ≤ n := Nat.div_mul_le_self n M
      have h3 : (m + 1) * M = m * M + M := by ring
      show m * M + r < n - 1
      have := hr2
      omega
    · have : 3 * (m * M + r) + 2 = M * (3 * m) + (3 * r + 2) := by ring
      rw [this]; exact dvd_add (dvd_mul_right _ _) hr
  · intro m _ m' _ h
    simp only at h
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by omega)

theorem padic_prod (p : ℕ) [Fact p.Prime] (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ k ∈ s, f k ≠ 0) :
    padicValNat p (∏ k ∈ s, f k) = ∑ k ∈ s, padicValNat p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, padicValNat.mul (h a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun k hk => h k (mem_insert_of_mem hk)),
      ih fun k hk => h k (mem_insert_of_mem hk)]

/-- **`p`-adic valuations along the progression.**  For a prime `p ≠ 3`,
`v_p (n!) ≤ v_p (∏_{k<n-1} (3k+2))`. -/
theorem padic_le (p n : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    padicValNat p n.factorial ≤ padicValNat p (cnum n) := by
  have : Fact p.Prime := ⟨hp⟩
  set b := 3 * n + 3
  rw [padicValNat_factorial (b := b) (by have := Nat.log_le_self p n; omega)]
  have hval : ∀ k ∈ range (n - 1),
      padicValNat p (3 * k + 2) = ((Ico 1 b).filter fun e => p ^ e ∣ 3 * k + 2).card := by
    intro k hk
    have hk := mem_range.1 hk
    have h1 := padicValNat_eq_emultiplicity (p := p) (n := 3 * k + 2) (by omega)
    rw [Nat.emultiplicity_eq_card_pow_dvd (b := b) hp.ne_one (by omega)
      (by have := Nat.log_le_self p (3 * k + 2); omega)] at h1
    exact_mod_cast h1
  rw [cnum, padic_prod p _ _ (fun _ _ => by omega), sum_congr rfl hval]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  have he1 := (mem_Ico.1 he).1
  rw [← card_filter]
  have hM : 2 ≤ p ^ e :=
    le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hc : Nat.Coprime 3 (p ^ e) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3))
  exact count_ge (p ^ e) n hM hc

/-- **Integrality.**  The `3`-free part of `n!` divides `∏_{k<n-1} (3k+2)`. -/
theorem f3_dvd_cnum (n : ℕ) : f3 n ∣ cnum n := by
  rw [← Nat.factorization_le_iff_dvd (f3_ne n) (cnum_ne n), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases h3 : p = 3
    · subst h3; rw [f3, Nat.factorization_ordCompl, Finsupp.erase_same]; exact Nat.zero_le _
    rw [f3, Nat.factorization_ordCompl, Finsupp.erase_ne h3, factorization_def_padic _ hp,
      factorization_def_padic _ hp]
    exact padic_le p n hp h3
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The integer numerator `A_n = ∏_{k<n-1} (3k+2) / ordCompl₃ (n!)`. -/
def A (n : ℕ) : ℕ := cnum n / f3 n

/-- The exact `3`-adic exponent `a_n = n + v₃ (n!)` of the denominator of `c_n`. -/
def a3 (n : ℕ) : ℕ := n + n.factorial.factorization 3

theorem A_mul (n : ℕ) : A n * f3 n = cnum n := Nat.div_mul_cancel (f3_dvd_cnum n)

theorem cnum_coprime (n : ℕ) : Nat.Coprime (cnum n) 3 :=
  Nat.Coprime.prod_left fun k _ => by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega

/-- `A_n` is a `3`-adic unit. -/
theorem A_coprime (n : ℕ) : Nat.Coprime (A n) 3 :=
  Nat.Coprime.coprime_dvd_left (Dvd.intro _ (A_mul n)) (cnum_coprime n)

theorem fact_eq_f3 (n : ℕ) : n.factorial = 3 ^ n.factorial.factorization 3 * f3 n :=
  (Nat.ordProj_mul_ordCompl_eq_self _ _).symm

/-- **The coefficient** `c_n = ∏_{k<n-1} (3k+2) / (3^n n!) = A_n / 3^(a_n)`. -/
theorem c_eq (n : ℕ) :
    (cnum n : ℝ) / (3 ^ n * n.factorial) = (A n : ℝ) / 3 ^ a3 n := by
  have hf : (f3 n : ℝ) ≠ 0 := by exact_mod_cast f3_ne n
  rw [← A_mul n, fact_eq_f3 n, a3, pow_add]
  push_cast
  field_simp

/-! ## The binomial series -/

theorem descPoch_eq (a : ℝ) (n : ℕ) : (descPochhammer ℤ n).smeval a = ∏ k ∈ range n, (a - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
    simp [Polynomial.smeval_X, Polynomial.smeval_natCast, Polynomial.smeval_sub]

theorem fact_mul_choose (a : ℝ) (n : ℕ) :
    (n.factorial : ℝ) * Ring.choose a n = ∏ k ∈ range n, (a - k) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, descPoch_eq]

theorem poch_third (n : ℕ) (hn : 1 ≤ n) :
    (∏ k ∈ range n, ((1 : ℝ) / 3 - k)) * ((-1) ^ n * 3 ^ n) = -(cnum n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [cnum]
  | succ n hn ih =>
    have hc : cnum (n + 1) = cnum n * (3 * (n - 1) + 2) := by
      rw [cnum, cnum, show n + 1 - 1 = (n - 1) + 1 by omega, prod_range_succ]
    rw [prod_range_succ, hc]
    have e : (∏ k ∈ range n, ((1 : ℝ) / 3 - k)) * ((1 : ℝ) / 3 - n) * ((-1) ^ (n + 1) * 3 ^ (n + 1))
        = ((∏ k ∈ range n, ((1 : ℝ) / 3 - k)) * ((-1) ^ n * 3 ^ n)) * (3 * n - 1) := by ring
    rw [e, ih]
    push_cast [Nat.cast_sub hn]
    ring

/-- **The coefficients.**  For `n ≥ 1`, `-C(1/3, n) (-1)^n = ∏_{k<n-1} (3k+2) / (3^n n!)`. -/
theorem coeff_eq (n : ℕ) (hn : 1 ≤ n) :
    -(Ring.choose ((1 : ℝ) / 3) n) * (-1) ^ n = (cnum n : ℝ) / (3 ^ n * n.factorial) := by
  have h1 := fact_mul_choose ((1 : ℝ) / 3) n
  have h2 := poch_third n hn
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  rw [← h1] at h2
  have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  nlinarith [h2]

theorem cnum_le (n : ℕ) : (cnum n : ℝ) ≤ 3 ^ n * n.factorial := by
  have h : cnum n ≤ 3 ^ n * n.factorial := by
    induction n with
    | zero => simp [cnum]
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [cnum]
      have hc : cnum (n + 1) = cnum n * (3 * (n - 1) + 2) := by
        rw [cnum, cnum, show n + 1 - 1 = (n - 1) + 1 by omega, prod_range_succ]
      rw [hc, Nat.factorial_succ, pow_succ]
      have : 3 * (n - 1) + 2 ≤ 3 * (n + 1) := by omega
      calc cnum n * (3 * (n - 1) + 2) ≤ 3 ^ n * n.factorial * (3 * (n + 1)) :=
            Nat.mul_le_mul ih this
        _ = 3 ^ n * 3 * ((n + 1) * n.factorial) := by ring
  exact_mod_cast h

/-- The cubic family `z_L = 1 - (1 - 2^-L)^(1/3)`. -/
noncomputable def z (L : ℕ) : ℝ := 1 - (1 - 1 / 2 ^ L) ^ ((1 : ℝ) / 3)

/-- The Taylor terms of `1 - (1 - x)^(1/3)`. -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ := -(Ring.choose ((1 : ℝ) / 3) n) * (-x) ^ n

theorem term_hasSum (x : ℝ) (hx : |x| < 1) :
    HasSum (term x) (-(1 - x) ^ ((1 : ℝ) / 3)) := by
  have hmem : -x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_one_iff,
      ← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs, abs_neg]
    simpa using hx
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 3 : ℝ))).hasSum hmem
  simp only [zero_add] at h
  have e : (fun n => binomialSeries ℝ (1 / 3 : ℝ) n (fun _ => -x))
      = fun n => Ring.choose (1 / 3 : ℝ) n * (-x) ^ n := by
    funext n
    rw [binomialSeries_apply, List.prod_ofFn, Fin.prod_const, smul_eq_mul]
  rw [e, ← sub_eq_add_neg] at h
  have e2 : term x = fun b => -(Ring.choose (1 / 3 : ℝ) b * (-x) ^ b) := by
    funext b; rw [term, neg_mul]
  rw [e2]; exact h.neg

theorem term_pos (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    term x n = (cnum n : ℝ) / (3 ^ n * n.factorial) * x ^ n := by
  rw [term, neg_pow, ← coeff_eq n hn]; ring

/-- **Tail bound.**  For `0 ≤ x ≤ 1/2`, `0 ≤ z(x) - T_j(x) ≤ 2 x^(j+1)`. -/
theorem tail_bounds (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (j : ℕ) :
    0 ≤ (1 - (1 - x) ^ ((1 : ℝ) / 3)) - ∑ n ∈ Ico 1 (j + 1), term x n ∧
      (1 - (1 - x) ^ ((1 : ℝ) / 3)) - ∑ n ∈ Ico 1 (j + 1), term x n ≤ 2 * x ^ (j + 1) := by
  have hx : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hs := term_hasSum x hx
  have htail := (hasSum_nat_add_iff' (j + 1)).2 hs
  have h0 : term x 0 = -1 := by simp [term]
  have hsplit : ∑ n ∈ range (j + 1), term x n = -1 + ∑ n ∈ Ico 1 (j + 1), term x n := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), h0]
  have hT : (1 - (1 - x) ^ ((1 : ℝ) / 3)) - ∑ n ∈ Ico 1 (j + 1), term x n
      = -(1 - x) ^ ((1 : ℝ) / 3) - ∑ n ∈ range (j + 1), term x n := by rw [hsplit]; ring
  rw [hT]
  have hnn : ∀ n, 0 ≤ term x (n + (j + 1)) ∧ term x (n + (j + 1)) ≤ x ^ (n + (j + 1)) := by
    intro n
    rw [term_pos x hx0 _ (by omega)]
    have hc0 : (0 : ℝ) ≤ (cnum (n + (j + 1)) : ℝ) / (3 ^ (n + (j + 1)) * (n + (j + 1)).factorial) :=
      by positivity
    have hc1 : (cnum (n + (j + 1)) : ℝ) / (3 ^ (n + (j + 1)) * (n + (j + 1)).factorial) ≤ 1 :=
      (div_le_one (by positivity)).2 (cnum_le _)
    exact ⟨by positivity, by
      have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hx0 (n + (j + 1))); linarith⟩
  have hgeo : HasSum (fun n => x ^ (n + (j + 1))) (x ^ (j + 1) / (1 - x)) := by
    have := (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (x ^ (j + 1))
    have e : (fun n => x ^ (n + (j + 1))) = fun i => x ^ (j + 1) * x ^ i := by
      funext n; rw [pow_add, mul_comm]
    rw [e, div_eq_mul_inv]; exact this
  constructor
  · exact hasSum_le (fun n => (hnn n).1) hasSum_zero htail
  · have := hasSum_le (fun n => (hnn n).2) htail hgeo
    have h2 : x ^ (j + 1) / (1 - x) ≤ 2 * x ^ (j + 1) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ x ^ (j + 1) := pow_nonneg hx0 _
      nlinarith
    linarith

end NormalNumbers.SqrtTwoRoutes.CubeRoot
