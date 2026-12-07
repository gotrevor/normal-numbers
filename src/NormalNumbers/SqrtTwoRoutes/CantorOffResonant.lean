/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ChangeRecip

/-!
# Off-resonant Fourier decay on the base-4 Cantor set, uniformly in `h / (d √2)` 🎼

The off-resonant Fourier input to the all-late-cuts sieve.

`C_L` = the `2^L` subset sums `F_S = Σ_{j ∈ S} 4^j`, `S ⊆ [0, L)`.

* `cantorMean L β = 2^(-L) Σ_S e(β F_S)`; **`mean_prod`**: it factors exactly as
  `Π_{j<L} (1 + e(4^j β)) / 2`.
* `factor_eq`, **`mean_norm_eq`**: `‖cantorMean L β‖ = Π_{j<L} |cos (π 4^j β)|`.
* `bigSet L β`: the `j < L` with `‖4^j β‖ ≥ 1/8` (circle norm `cnorm t = |t - round t|`);
  `G L β` its size.  **`mean_norm_le`**: `‖cantorMean L β‖ ≤ cos (π/8)^(G L β)`, every real `β`.
* **`big_count`** (the reusable finite inequality): for odd `d`, `d ∤ h`, `2h ≤ 2^s`,
  `2^(2s+1) d² < 2^b`, and `β = h / (d √2)`:
  `s + 2L ≤ 11 b (s + 2 G L β + 1)²`, for EVERY `L`.  `u = β / 2^s < 1/2` has
  `u² = h² / (2^(2s+1) d²)`, non-dyadic because `d² ∣ h² 2^n` forces `d ∣ h` (`d` odd);
  `ChangeRecip.changes_of_sq` at `s + 2L` bits; a change at bit `n = s + m` keeps `2^m β` a
  quarter from the integers (`ChangeTransfer.quarter_of_change`), so `‖4^(m/2) β‖ ≥ 1/8`; at most
  `s` changes lie below bit `s`, and at most two changes share one `j`.
* `cos_pi_div_eight_pow`: `cos (π/8)^12 ≤ 1/2` (from `cos² (π/8) = (2 + √2)/4 ≤ 7/8`).
* **`mean_uniform`**: for all `C K`, eventually in `L`, with `ℓ = log₂ L`: every odd `d` and
  every integer `h` with `d ∤ h`, `|h|, d ≤ 2^(C ℓ²)`, has
  `‖cantorMean L (h / (d √2))‖ ≤ (1/2)^(K ℓ²)`.  (`2^(C ℓ²)` vs `exp (C (log L)²)` changes only
  the constants, which are universally quantified.)  Negative `h` by `mean_neg`.

Weight.  The product formula and the per-factor bound are classical (Bernoulli-convolution /
Cantor-measure Fourier products).  The change-count input is prior art in method: Kaneko,
J. Aust. Math. Soc. 2010, Thm 1.1, here through the elementary `changes_of_sq`.  New is only the
assembly with explicit uniformity in `h, d` (the sieve needs exactly that).  SCOPE: resonant
frequencies (`d ∣ h`) are excluded, as the sieve's exact cancellation requires; nothing is said
about the sieve itself, the smooth truncation, or the large-prime packing (other lanes).  The
decay is only `exp (-c √(L / (log d + s)))`-type, far from the conjectured positive proportion.
Numerically `G / L ≥ 0.65` on every tested off-resonant frequency (linear; not proved).
Numeric check: `experiments/cantor_offresonant_check.py`.
-/

namespace NormalNumbers.SqrtTwoRoutes.CantorOffResonant

open NormalNumbers TriplePin ChangeTransfer ChangeSqrt ChangeRecip Complex Finset
open scoped Real Classical

/-! ## The exact product -/

/-- The Fourier mean of the base-4 Cantor set `C_L` at frequency `β`. -/
noncomputable def cantorMean (L : ℕ) (β : ℝ) : ℂ :=
  ((2 : ℂ) ^ L)⁻¹ * ∑ S ∈ (range L).powerset,
    cexp (((2 * π * β * ∑ j ∈ S, (4 : ℝ) ^ j : ℝ) : ℂ) * I)

/-- The `j`-th factor `(1 + e(4^j β)) / 2`. -/
noncomputable def fac (β : ℝ) (j : ℕ) : ℂ := (1 + cexp (((2 * π * β * (4 : ℝ) ^ j : ℝ) : ℂ) * I)) / 2

theorem mean_prod (L : ℕ) (β : ℝ) : cantorMean L β = ∏ j ∈ range L, fac β j := by
  unfold cantorMean fac
  have h1 : ∀ S ∈ (range L).powerset, cexp (((2 * π * β * ∑ j ∈ S, (4 : ℝ) ^ j : ℝ) : ℂ) * I) =
      ∏ j ∈ S, cexp (((2 * π * β * (4 : ℝ) ^ j : ℝ) : ℂ) * I) := by
    intro S _
    rw [← Complex.exp_sum]; congr 1
    rw [Finset.mul_sum]; push_cast; rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_one_add, Finset.prod_div_distrib,
    Finset.prod_const, card_range, div_eq_inv_mul]

/-! ## One factor -/

/-- Circle norm. -/
noncomputable def cnorm (t : ℝ) : ℝ := |t - round t|

lemma factor_eq (t : ℝ) :
    (1 + cexp (((2 * π * t : ℝ) : ℂ) * I)) / 2 =
      cexp (((π * t : ℝ) : ℂ) * I) * ((Real.cos (π * t) : ℝ) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : cexp (((2 * π * t : ℝ) : ℂ) * I) =
      cexp (((π * t : ℝ) : ℂ) * I) * cexp (((π * t : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (((π * t : ℝ) : ℂ) * I) * cexp (-((π * t : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [e1]
  linear_combination (-1 / 2 : ℂ) * e2

lemma norm_fac (β : ℝ) (j : ℕ) : ‖fac β j‖ = |Real.cos (π * ((4 : ℝ) ^ j * β))| := by
  unfold fac
  rw [show (2 * π * β * (4 : ℝ) ^ j : ℝ) = 2 * π * ((4 : ℝ) ^ j * β) by ring, factor_eq,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem mean_norm_eq (L : ℕ) (β : ℝ) :
    ‖cantorMean L β‖ = ∏ j ∈ range L, |Real.cos (π * ((4 : ℝ) ^ j * β))| := by
  rw [mean_prod, norm_prod]
  exact Finset.prod_congr rfl fun j _ => norm_fac β j

/-- Negative frequencies by symmetry. -/
theorem mean_neg (L : ℕ) (β : ℝ) : ‖cantorMean L (-β)‖ = ‖cantorMean L β‖ := by
  rw [mean_norm_eq, mean_norm_eq]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show π * ((4 : ℝ) ^ j * -β) = -(π * ((4 : ℝ) ^ j * β)) by ring, Real.cos_neg]

lemma abs_cos_le (t : ℝ) (h : 1 / 8 ≤ cnorm t) : |Real.cos (π * t)| ≤ Real.cos (π / 8) := by
  set r := round t
  set δ := t - r
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round t
  have hδ8 : 1 / 8 ≤ |δ| := h
  have hsplit : π * t = π * δ + (r : ℝ) * π := by simp only [δ]; ring
  have hcos : |Real.cos (π * t)| = |Real.cos (π * δ)| := by
    rw [hsplit, Real.cos_add, Real.sin_int_mul_pi, mul_zero, sub_zero, abs_mul]
    have : Real.cos ((r : ℝ) * π) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((r : ℝ) * π)
      rw [Real.sin_int_mul_pi] at this; linarith
    have h1 : |Real.cos ((r : ℝ) * π)| = 1 := by
      have h2 : |Real.cos ((r : ℝ) * π)| ^ 2 = 1 := by rw [sq_abs]; exact this
      have h3 : 0 ≤ |Real.cos ((r : ℝ) * π)| := abs_nonneg _
      nlinarith
    rw [h1, mul_one]
  rw [hcos, show π * δ = (if 0 ≤ δ then 1 else -1) * (π * |δ|) by
    split_ifs with hd
    · rw [abs_of_nonneg hd]; ring
    · rw [abs_of_neg (by linarith)]; ring]
  have hpos : 0 ≤ Real.cos (π * |δ|) := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [Real.pi_pos, abs_nonneg δ]
  have hcabs : |Real.cos ((if 0 ≤ δ then 1 else -1) * (π * |δ|))| = Real.cos (π * |δ|) := by
    split_ifs
    · rw [one_mul, abs_of_nonneg hpos]
    · rw [neg_one_mul, Real.cos_neg, abs_of_nonneg hpos]
  rw [hcabs]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-! ## The contraction count -/

/-- The `j < L` where `4^j β` is at least `1/8` from the integers. -/
noncomputable def bigSet (L : ℕ) (β : ℝ) : Finset ℕ :=
  (range L).filter fun j => 1 / 8 ≤ cnorm ((4 : ℝ) ^ j * β)

/-- The number of contracting factors. -/
noncomputable def G (L : ℕ) (β : ℝ) : ℕ := (bigSet L β).card

/-- **`‖cantorMean L β‖ ≤ cos (π/8)^G`**, every real `β`. -/
theorem mean_norm_le (L : ℕ) (β : ℝ) : ‖cantorMean L β‖ ≤ Real.cos (π / 8) ^ G L β := by
  rw [mean_norm_eq]
  have hc0 : 0 ≤ Real.cos (π / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  calc ∏ j ∈ range L, |Real.cos (π * ((4 : ℝ) ^ j * β))|
      ≤ ∏ j ∈ range L, (if 1 / 8 ≤ cnorm ((4 : ℝ) ^ j * β) then Real.cos (π / 8) else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro j _
        split_ifs with h
        · exact abs_cos_le _ h
        · exact Real.abs_cos_le_one _
    _ = Real.cos (π / 8) ^ G L β := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]; rfl

/-- A change at bit `n ≥ s` of `β / 2^s` puts `j = (n - s)/2` in `bigSet`. -/
lemma big_of_change {β : ℝ} {s n : ℕ} (hn : s ≤ n)
    (h : dg (β / 2 ^ s) n ≠ dg (β / 2 ^ s) (n + 1)) :
    1 / 8 ≤ cnorm ((4 : ℝ) ^ ((n - s) / 2) * β) := by
  set j := (n - s) / 2
  have hq := quarter_of_change h
  have hpow : (2 : ℝ) ^ n * (β / 2 ^ s) = 2 ^ (n - s) * β := by
    have e : (2 : ℝ) ^ n = 2 ^ (n - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    rw [e]; field_simp
  rw [hpow] at hq
  have h4 : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  unfold cnorm
  rcases Nat.even_or_odd (n - s) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hj : n - s = 2 * j := by simp only [j]; omega
    have := hq (round ((4 : ℝ) ^ j * β))
    rw [hj, ← h4] at this; linarith
  · have hj : n - s = 2 * j + 1 := by simp only [j]; omega
    have := hq (2 * round ((4 : ℝ) ^ j * β))
    rw [hj, pow_succ, ← h4] at this
    push_cast at this
    have e : (4 : ℝ) ^ j * 2 * β - 2 * (round ((4 : ℝ) ^ j * β) : ℝ) =
        2 * ((4 : ℝ) ^ j * β - round ((4 : ℝ) ^ j * β)) := by ring
    rw [e, abs_mul] at this; norm_num at this; linarith

/-- The digit changes of `β / 2^s` among the first `s + 2L` pairs are at most `s + 2 G`. -/
lemma change_le_big (β : ℝ) (s L : ℕ) :
    changeCount (β / 2 ^ s) (s + 2 * L) ≤ s + 2 * G L β := by
  set u := β / 2 ^ s
  set Ch := (range (s + 2 * L)).filter fun n => dg u n ≠ dg u (n + 1)
  set Lt := Ch.filter fun n => s ≤ n
  have hsplit : Ch.card ≤ s + Lt.card := by
    have h1 : Lt.card + (Ch.filter fun n => ¬ s ≤ n).card = Ch.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : (Ch.filter fun n => ¬ s ≤ n).card ≤ s := by
      calc _ ≤ (range s).card := by
            apply Finset.card_le_card; intro n hn
            simp only [Finset.mem_filter] at hn; simp only [Finset.mem_range]; omega
        _ = s := card_range s
    omega
  have himg : Lt.image (fun n => (n - s) / 2) ⊆ bigSet L β := by
    intro j hj
    simp only [Finset.mem_image] at hj
    obtain ⟨n, hn, rfl⟩ := hj
    simp only [Lt, Ch, Finset.mem_filter, Finset.mem_range] at hn
    simp only [bigSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, big_of_change hn.2 hn.1.2⟩
  have hfib : Lt.card ≤ 2 * (Lt.image fun n => (n - s) / 2).card := by
    apply Finset.card_le_mul_card_image
    intro j _
    calc _ ≤ ({s + 2 * j, s + 2 * j + 1} : Finset ℕ).card := by
          apply Finset.card_le_card; intro n hn
          simp only [Finset.mem_filter, Lt] at hn
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      _ ≤ 2 := Finset.card_le_two
  have := Finset.card_le_card himg
  have hC : changeCount u (s + 2 * L) = Ch.card := rfl
  have hG : G L β = (bigSet L β).card := rfl
  rw [hC, hG]
  omega

/-- **The finite off-resonant count.**  For odd `d`, `d ∤ h`, `2 h ≤ 2^s`, `2^(2s+1) d² < 2^b`:
`s + 2L ≤ 11 b (s + 2 G L (h / (d √2)) + 1)²` for every `L`. -/
theorem big_count {h d s b : ℕ} (hd : Odd d) (hdh : ¬ d ∣ h) (hs : 2 * h ≤ 2 ^ s)
    (hb : 2 ^ (2 * s + 1) * d ^ 2 < 2 ^ b) (L : ℕ) :
    s + 2 * L ≤ 11 * b * (s + 2 * G L ((h : ℝ) / (d * Real.sqrt 2)) + 1) ^ 2 := by
  set β : ℝ := (h : ℝ) / (d * Real.sqrt 2)
  have hh : 0 < h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; exact absurd (dvd_zero d) hdh
    · exact h0
  have hd1 : 1 ≤ d := hd.pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hs2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hden : (1 : ℝ) < d * Real.sqrt 2 := by nlinarith
  have hch := change_le_big β s L
  set u : ℝ := β / 2 ^ s
  have hu0 : 0 ≤ u := by positivity
  have hβ : β < h := by
    simp only [β]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hsR : 2 * (h : ℝ) ≤ 2 ^ s := by exact_mod_cast hs
  have hu : u < 1 / 2 := by
    simp only [u]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hB : 0 < 2 ^ (2 * s + 1) * d ^ 2 := by positivity
  have hsq : u ^ 2 = ((h ^ 2 : ℕ) : ℝ) / ((2 ^ (2 * s + 1) * d ^ 2 : ℕ) : ℝ) := by
    simp only [u, β]; push_cast
    rw [div_pow, div_pow, mul_pow, hsq2]
    field_simp; ring
  have hnd : ∀ n, ¬ 2 ^ (2 * s + 1) * d ^ 2 ∣ h ^ 2 * 2 ^ n := by
    intro n hdvd
    have h1 : d ^ 2 ∣ h ^ 2 * 2 ^ n := (Dvd.intro_left _ rfl).trans hdvd
    have hcop : Nat.Coprime (d ^ 2) (2 ^ n) :=
      Nat.Coprime.pow _ _ (Nat.coprime_two_right.2 hd)
    have h2 : d ^ 2 ∣ h ^ 2 := hcop.dvd_of_dvd_mul_right h1
    exact hdh ((Nat.pow_dvd_pow_iff (by norm_num)).1 h2)
  have key := changes_of_sq hu0 hu hB hb hsq hnd (s + 2 * L)
  calc s + 2 * L ≤ 11 * b * (changeCount u (s + 2 * L) + 1) ^ 2 := key
    _ ≤ 11 * b * (s + 2 * G L β + 1) ^ 2 := by
        apply Nat.mul_le_mul_left; exact Nat.pow_le_pow_left (by omega) 2

/-! ## Uniform decay -/

lemma cos_pi_div_eight_nonneg : 0 ≤ Real.cos (π / 8) :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma cos_pi_div_eight_le_one : Real.cos (π / 8) ≤ 1 := Real.cos_le_one _

/-- `cos (π/8)^12 ≤ 1/2`. -/
lemma cos_pi_div_eight_pow : Real.cos (π / 8) ^ 12 ≤ 1 / 2 := by
  have hsq : Real.cos (π / 8) ^ 2 ≤ 7 / 8 := by
    rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
    have : Real.sqrt 2 < 3 / 2 := by
      rw [show (3 : ℝ) / 2 = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h0 : 0 ≤ Real.cos (π / 8) ^ 2 := sq_nonneg _
  calc Real.cos (π / 8) ^ 12 = (Real.cos (π / 8) ^ 2) ^ 6 := by ring
    _ ≤ (7 / 8) ^ 6 := pow_le_pow_left₀ h0 hsq 6
    _ ≤ 1 / 2 := by norm_num

/-- `M n^k < 2^n` eventually. -/
lemma poly_lt_two_pow (M k : ℕ) : ∃ n0, ∀ n ≥ n0, M * n ^ k < 2 ^ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hM : (0 : ℝ) < 1 / (M + 1) := by positivity
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hM))
  refine ⟨n0, fun n hn => ?_⟩
  have h := hn0 n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_lt_div_iff₀ h2 (by positivity), one_mul] at h
  have hk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  have h3 : (M : ℝ) * (n : ℝ) ^ k < 2 ^ n := by nlinarith
  exact_mod_cast h3

/-- **Uniform off-resonant decay.**  For all `C K`, for all large `L` (`ℓ = log₂ L`): every odd
`d` and integer `h` with `d ∤ h`, `|h| ≤ 2^(C ℓ²)`, `d ≤ 2^(C ℓ²)` has
`‖cantorMean L (h / (d √2))‖ ≤ (1/2)^(K ℓ²)`. -/
theorem mean_uniform (C K : ℕ) : ∃ L0 : ℕ, ∀ L ≥ L0, ∀ (h : ℤ) (d : ℕ), Odd d →
    ¬ (d : ℤ) ∣ h → h.natAbs ≤ 2 ^ (C * Nat.log 2 L ^ 2) → d ≤ 2 ^ (C * Nat.log 2 L ^ 2) →
    ‖cantorMean L ((h : ℝ) / (d * Real.sqrt 2))‖ ≤ (1 / 2) ^ (K * Nat.log 2 L ^ 2) := by
  set M := 11 * (4 * C + 4) * (C + 24 * K + 2) ^ 2
  obtain ⟨n0, hn0⟩ := poly_lt_two_pow M 6
  refine ⟨2 ^ n0, fun L hL h d hd hdh hh hdb => ?_⟩
  have hL0 : L ≠ 0 := by have := Nat.one_le_two_pow (n := n0); omega
  set ℓ := Nat.log 2 L
  have hℓ : n0 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hL
  have hLℓ : 2 ^ ℓ ≤ L := Nat.pow_log_le_self 2 hL0
  set m := C * ℓ ^ 2
  set h' := h.natAbs
  have hdh' : ¬ d ∣ h' := fun hc => hdh (Int.natCast_dvd.2 hc)
  -- reduce to `h' = |h|`
  have hred : ‖cantorMean L ((h : ℝ) / (d * Real.sqrt 2))‖ =
      ‖cantorMean L ((h' : ℝ) / (d * Real.sqrt 2))‖ := by
    rcases Int.natAbs_eq h with e | e
    · have hR : (h : ℝ) = ((h' : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) e
        simp only [Int.cast_natCast] at this; exact this
      rw [hR]
    · have hR : (h : ℝ) = -((h' : ℕ) : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) e
        simp only [Int.cast_neg, Int.cast_natCast] at this; exact this
      rw [hR, neg_div, mean_neg]
  rw [hred]
  have hs : 2 * h' ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
  have hb : 2 ^ (2 * (m + 1) + 1) * d ^ 2 < 2 ^ (4 * m + 4) := by
    have hd2 : d ^ 2 ≤ 2 ^ (2 * m) := by
      rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
      calc d ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left hdb 2
        _ = 4 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc 2 ^ (2 * (m + 1) + 1) * d ^ 2 ≤ 2 ^ (2 * (m + 1) + 1) * 2 ^ (2 * m) :=
          Nat.mul_le_mul_left _ hd2
      _ = 2 ^ (4 * m + 3) := by rw [← pow_add]; congr 1; ring
      _ < 2 ^ (4 * m + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have key := big_count hd hdh' hs hb L
  set g := G L ((h' : ℝ) / (d * Real.sqrt 2))
  -- enough contracting factors
  have hg : 12 * (K * ℓ ^ 2) ≤ g := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    have hq : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ (ℓ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hb' : 4 * m + 4 ≤ (4 * C + 4) * (ℓ + 1) ^ 2 := by
      simp only [m]; nlinarith
    have hs' : m + 1 + 2 * g + 1 ≤ (C + 24 * K + 2) * (ℓ + 1) ^ 2 := by
      simp only [m]; nlinarith
    have hP : 11 * (4 * m + 4) * (m + 1 + 2 * g + 1) ^ 2 ≤ M * (ℓ + 1) ^ 6 := by
      calc 11 * (4 * m + 4) * (m + 1 + 2 * g + 1) ^ 2
          ≤ 11 * ((4 * C + 4) * (ℓ + 1) ^ 2) * ((C + 24 * K + 2) * (ℓ + 1) ^ 2) ^ 2 := by
            gcongr
        _ = M * (ℓ + 1) ^ 6 := by simp only [M]; ring
    have hlt2 := hn0 (ℓ + 1) (by omega)
    have hchain : 2 ^ (ℓ + 1) ≤ M * (ℓ + 1) ^ 6 :=
      calc 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
        _ ≤ m + 1 + 2 * L := by omega
        _ ≤ _ := key
        _ ≤ _ := hP
    omega
  calc ‖cantorMean L ((h' : ℝ) / (d * Real.sqrt 2))‖ ≤ Real.cos (π / 8) ^ g := mean_norm_le L _
    _ ≤ Real.cos (π / 8) ^ (12 * (K * ℓ ^ 2)) :=
        pow_le_pow_of_le_one cos_pi_div_eight_nonneg cos_pi_div_eight_le_one hg
    _ = (Real.cos (π / 8) ^ 12) ^ (K * ℓ ^ 2) := by rw [pow_mul]
    _ ≤ (1 / 2) ^ (K * ℓ ^ 2) :=
        pow_le_pow_left₀ (pow_nonneg cos_pi_div_eight_nonneg _) cos_pi_div_eight_pow _

end NormalNumbers.SqrtTwoRoutes.CantorOffResonant

#print axioms NormalNumbers.SqrtTwoRoutes.CantorOffResonant.mean_norm_le
#print axioms NormalNumbers.SqrtTwoRoutes.CantorOffResonant.big_count
#print axioms NormalNumbers.SqrtTwoRoutes.CantorOffResonant.mean_uniform
