/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolCollatzFourier
import NormalNumbers.CantorLiouvilleAll
-- v4.36 port: the v4.33.1 padicValNat-valued lemma statements
import NormalNumbers.PadicValNatBridge

/-!
# Bases prime to 6: Parseval on the depth-`n` word expansion of `ν̂`

Lane G, lap 12.

Unroll the self-similarity `ν̂(ξ) = ½ν̂(ξ/2) + ½e(ξ/6)ν̂(ξ/6)` to depth `n`.  A word with `j`
letters `e` contributes the phase `e(ξ Z/(2^n 3^j))` and the factor `ν̂(ξ/(2^n 3^j))`, where `Z` is
an integer; prepending a letter gives `Z ↦ Z` (for `d`) and `Z ↦ Z + 2^n 3^j` (for `e`).  So

    ν̂(ξ) = 2^{-n} Σ_{j ≤ n} Ψ_{n,j}(ξ) ν̂(ξ/(2^n 3^j)),   Ψ_{n,j}(ξ) = Σ_{Z ∈ S(n,j)} e(ξZ/(2^n3^j)),

with `S(n, j)` a set of `C(n, j)` integers in `[0, 2^n 3^j/5)` (`nuHat_word_expansion`,
`card_wordSet`, `five_mul_lt_of_mem_wordSet`).  At an integer `ξ`, `Ψ_{n,j}(ξ)` depends on
`ξ mod 2^n 3^j`, and Parseval on `ℤ/2^n3^j` is exact: `Σ_r |Ψ_{n,j}(r)|² = 2^n 3^j C(n,j)`
(`sum_sq_norm_wordPsi`).

For `b` prime to 6 the residues `K b^m mod 2^n 3^j` are spread out: by the upper LTE bounds
`v_2(b^e - 1) ≤ v_2(b² - 1) + v_2(e)` and `v_3(b^e - 1) ≤ v_3(b² - 1) + v_3(e)`, two exponents
with the same residue differ by a multiple of `2^{n-a} 3^{j-c}` (`dvd_of_modEq_pow`), where
`2^a 3^c = G_K` collects the valuations of `K` and of `b² - 1`.  One Cauchy–Schwarz gives the
headline `sum_nuHat_coprime_pow_sq_le`: for `6^n ≤ N`,

    (Σ_{m<N} ‖ν̂(K b^m)‖)² ≤ N² (n + 1) (G_K + 1) / 2^n.

No Tao-type input is used: the average over `m` replaces any pointwise decay estimate.
-/

namespace NormalNumbers.CollatzMirror

open MeasureTheory Finset
open NormalNumbers.DecayAeNormal (ee norm_ee ee_add conj_ee)

/-! ### The word integers -/

/-- `wordSet n j`: the integers `Z_w = Σ_i 2^{n-p_i} 3^{j-i}` over the words `w ∈ {d, e}^n` with
`j` letters `e` at positions `p_1 < ⋯ < p_j`, by the prepend recursion. -/
def wordSet : ℕ → ℕ → Finset ℕ
  | 0, 0 => {0}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => {0}
  | n + 1, j + 1 => wordSet n (j + 1) ∪ (wordSet n j).image (· + 2 ^ n * 3 ^ j)

theorem wordSet_zero_right (n : ℕ) : wordSet n 0 = {0} := by
  cases n <;> rfl

theorem five_mul_lt_of_mem_wordSet : ∀ {n j Z : ℕ}, Z ∈ wordSet n j → 5 * Z < 2 ^ n * 3 ^ j
  | 0, 0, Z, hZ => by
      simp only [wordSet, mem_singleton] at hZ
      subst hZ; norm_num
  | 0, _ + 1, Z, hZ => by simp [wordSet] at hZ
  | n + 1, 0, Z, hZ => by
      simp only [wordSet, mem_singleton] at hZ
      subst hZ; positivity
  | n + 1, j + 1, Z, hZ => by
      simp only [wordSet, mem_union, mem_image] at hZ
      have h6 : 2 ^ (n + 1) * 3 ^ (j + 1) = 6 * (2 ^ n * 3 ^ j) := by ring
      have h3 : 2 ^ n * 3 ^ (j + 1) = 3 * (2 ^ n * 3 ^ j) := by ring
      rcases hZ with hZ | ⟨Z', hZ', rfl⟩
      · have := five_mul_lt_of_mem_wordSet hZ
        rw [h3] at this
        rw [h6]; omega
      · have := five_mul_lt_of_mem_wordSet hZ'
        rw [h6]; omega

theorem wordSet_disjoint (n j : ℕ) :
    Disjoint (wordSet n (j + 1)) ((wordSet n j).image (· + 2 ^ n * 3 ^ j)) := by
  rw [Finset.disjoint_left]
  intro Z hZ hZ'
  obtain ⟨Z', -, rfl⟩ := mem_image.mp hZ'
  have h1 := five_mul_lt_of_mem_wordSet hZ
  have : 2 ^ n * 3 ^ (j + 1) = 3 * (2 ^ n * 3 ^ j) := by ring
  omega

theorem card_wordSet : ∀ n j : ℕ, (wordSet n j).card = n.choose j
  | 0, 0 => by simp [wordSet]
  | 0, _ + 1 => by simp [wordSet]
  | n + 1, 0 => by simp [wordSet]
  | n + 1, j + 1 => by
      rw [wordSet, card_union_of_disjoint (wordSet_disjoint n j),
        card_image_of_injective _ (add_left_injective _), card_wordSet n (j + 1),
        card_wordSet n j, Nat.choose_succ_succ', add_comm]

theorem wordSet_eq_empty {n j : ℕ} (h : n < j) : wordSet n j = ∅ :=
  Finset.card_eq_zero.mp (by rw [card_wordSet, Nat.choose_eq_zero_of_lt h])

/-! ### The word sums -/

/-- `Ψ_{n,j}(ξ) = Σ_{Z ∈ S(n,j)} e(ξZ/(2^n 3^j))`. -/
noncomputable def wordPsi (n j : ℕ) (ξ : ℝ) : ℂ :=
  ∑ Z ∈ wordSet n j, ee (ξ * Z / (2 ^ n * 3 ^ j))

theorem wordPsi_zero_right (n : ℕ) (ξ : ℝ) : wordPsi n 0 ξ = 1 := by
  simp [wordPsi, wordSet_zero_right, ee]

theorem wordPsi_eq_zero {n j : ℕ} (h : n < j) (ξ : ℝ) : wordPsi n j ξ = 0 := by
  simp [wordPsi, wordSet_eq_empty h]

theorem wordPsi_succ_succ (n j : ℕ) (ξ : ℝ) :
    wordPsi (n + 1) (j + 1) ξ = wordPsi n (j + 1) (ξ / 2) + ee (ξ / 6) * wordPsi n j (ξ / 6) := by
  rw [wordPsi, wordSet, sum_union (wordSet_disjoint n j),
    sum_image (fun a _ b _ h => add_right_cancel h), wordPsi, wordPsi, mul_sum]
  -- v4.36 port: `congr 1` unfolds the real arithmetic; name the congruences instead
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun Z _ => ?_
    refine congrArg ee ?_
    field_simp
    ring
  · refine sum_congr rfl fun Z _ => ?_
    rw [← ee_add]
    refine congrArg ee ?_
    push_cast
    field_simp
    ring

/-- **The depth-`n` word expansion of `ν̂`.** -/
theorem nuHat_word_expansion {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) :
    ∀ (n : ℕ) (ξ : ℝ), nuHat ν ξ = (1 / 2 ^ n : ℂ) *
      ∑ j ∈ range (n + 1), wordPsi n j ξ * nuHat ν (ξ / (2 ^ n * 3 ^ j))
  | 0, ξ => by simp [wordPsi_zero_right]
  | n + 1, ξ => by
    have ih2 := nuHat_word_expansion hν n (ξ / 2)
    have ih6 := nuHat_word_expansion hν n (ξ / 6)
    have hf2 : ∀ j : ℕ, ξ / 2 / (2 ^ n * 3 ^ j) = ξ / (2 ^ (n + 1) * 3 ^ j) := fun j => by
      rw [pow_succ]; field_simp
    have hf6 : ∀ j : ℕ, ξ / 6 / (2 ^ n * 3 ^ j) = ξ / (2 ^ (n + 1) * 3 ^ (j + 1)) := fun j => by
      rw [pow_succ, pow_succ]; field_simp; ring
    simp_rw [hf2] at ih2
    simp_rw [hf6] at ih6
    have hss : nuHat ν ξ = (1 / 2 : ℂ) * nuHat ν (ξ / 2)
        + (1 / 2 : ℂ) * ee (ξ / 6) * nuHat ν (ξ / 6) := nuHat_selfSimilar hν ξ
    set A : ℕ → ℂ := fun j => wordPsi n j (ξ / 2) * nuHat ν (ξ / (2 ^ (n + 1) * 3 ^ j)) with hA
    set B : ℕ → ℂ := fun j => wordPsi n j (ξ / 6) * nuHat ν (ξ / (2 ^ (n + 1) * 3 ^ (j + 1)))
      with hB
    have hAsplit : ∑ j ∈ range (n + 1), A j = ∑ j ∈ range (n + 1), A (j + 1) + A 0 := by
      rw [← sum_range_succ' A (n + 1), sum_range_succ A (n + 1)]
      have : A (n + 1) = 0 := by simp [hA, wordPsi_eq_zero (Nat.lt_succ_self n)]
      rw [this, add_zero]
    have hR : ∑ j ∈ range (n + 1 + 1), wordPsi (n + 1) j ξ *
        nuHat ν (ξ / (2 ^ (n + 1) * 3 ^ j)) =
        (∑ j ∈ range (n + 1), A (j + 1) + A 0) + ee (ξ / 6) * ∑ j ∈ range (n + 1), B j := by
      rw [sum_range_succ', mul_sum]
      have hterm : ∀ j : ℕ, wordPsi (n + 1) (j + 1) ξ * nuHat ν (ξ / (2 ^ (n + 1) * 3 ^ (j + 1)))
          = A (j + 1) + ee (ξ / 6) * B j := fun j => by
        rw [wordPsi_succ_succ]; simp only [hA, hB]; ring
      rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib]
      simp only [hA, wordPsi_zero_right]
      ring
    rw [hss, ih2, ih6, hR, ← hAsplit]
    simp only [hA, hB]
    rw [pow_succ]
    ring

/-! ### Parseval on `ℤ/M` -/

theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (2 * Real.pi * Complex.I * (((k : ℝ)) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Orthogonality: `Σ_{r<M} e(r k/M) = 0` for an integer `k` with `M ∤ k`. -/
theorem sum_range_ee_int_div {M : ℕ} (hM : 0 < M) {k : ℤ} (hk : ¬ (M : ℤ) ∣ k) :
    ∑ r ∈ range M, ee (r * k / M) = 0 := by
  set ζ := ee (k / M) with hζ
  have hpow : ∀ r : ℕ, ee (r * k / M) = ζ ^ r := fun r => by
    rw [hζ, ee, ee, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hζM : ζ ^ M = 1 := by
    rw [← hpow, show ((M : ℕ) : ℝ) * k / M = (k : ℝ) by field_simp]
    exact ee_int k
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [hζ, ee, Complex.exp_eq_one_iff] at h
    obtain ⟨t, ht⟩ := h
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 : (((k : ℝ) / M : ℝ) : ℂ) = ((t : ℝ) : ℂ) := by
      rw [mul_comm (t : ℂ)] at ht
      push_cast at ht ⊢
      exact mul_left_cancel₀ h2 ht
    have h4 : (k : ℝ) / M = t := by exact_mod_cast h3
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have h5 : (k : ℝ) = (M : ℝ) * t := by field_simp at h4; linarith
    exact hk ⟨t, by exact_mod_cast h5⟩
  rw [geom_sum_eq hζ1, hζM, sub_self, zero_div]

/-- **Parseval** for a set of distinct residues. -/
theorem sum_sq_norm_sum_ee {M : ℕ} (hM : 0 < M) (S : Finset ℕ) (hS : ∀ Z ∈ S, Z < M) :
    ∑ r ∈ range M, ‖∑ Z ∈ S, ee (r * Z / M)‖ ^ 2 = (M : ℝ) * S.card := by
  have hexp : ∀ r : ℕ, ((‖∑ Z ∈ S, ee (r * Z / M)‖ ^ 2 : ℝ) : ℂ) =
      ∑ Z ∈ S, ∑ Z' ∈ S, ee (r * ((Z : ℤ) - Z' : ℤ) / M) := fun r => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Z' _ => ?_
    rw [conj_ee, ← ee_add]
    congr 1
    push_cast
    ring
  have hinner : ∀ Z ∈ S, ∑ Z' ∈ S, ∑ r ∈ range M, ee (r * ((Z : ℤ) - Z' : ℤ) / M) = M := by
    intro Z hZ
    rw [Finset.sum_eq_single Z]
    · simp [ee]
    · intro Z' hZ' hne
      refine sum_range_ee_int_div hM fun ⟨t, ht⟩ => hne ?_
      have h1 := hS Z hZ
      have h2 := hS Z' hZ'
      have : t = 0 := by
        rcases lt_trichotomy t 0 with h | h | h
        · have : (M : ℤ) * t ≤ -M := by nlinarith
          omega
        · exact h
        · have : (M : ℤ) ≤ M * t := by nlinarith
          omega
      subst this
      omega
    · intro h; exact absurd hZ h
  apply Complex.ofReal_injective
  push_cast
  rw [show ∑ r ∈ range M, ((‖∑ Z ∈ S, ee (r * Z / M)‖ : ℂ)) ^ 2 =
      ∑ r ∈ range M, (((‖∑ Z ∈ S, ee (r * Z / M)‖ ^ 2 : ℝ)) : ℂ) by push_cast; rfl]
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun Z _ => Finset.sum_comm,
    Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Parseval for the word sums**: `Σ_{r < 2^n 3^j} ‖Ψ_{n,j}(r)‖² = 2^n 3^j C(n, j)`. -/
theorem sum_sq_norm_wordPsi (n j : ℕ) :
    ∑ r ∈ range (2 ^ n * 3 ^ j), ‖wordPsi n j r‖ ^ 2 = (2 ^ n * 3 ^ j : ℕ) * (n.choose j : ℝ) := by
  have hM : 0 < 2 ^ n * 3 ^ j := by positivity
  have h := sum_sq_norm_sum_ee hM (wordSet n j) fun Z hZ => by
    have := five_mul_lt_of_mem_wordSet hZ; omega
  rw [card_wordSet] at h
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  congr 2
  refine sum_congr rfl fun Z _ => ?_
  congr 1
  push_cast
  ring

/-- `Ψ_{n,j}` at a natural number depends only on its residue mod `2^n 3^j`. -/
theorem wordPsi_natCast_mod (n j z : ℕ) :
    wordPsi n j z = wordPsi n j ((z % (2 ^ n * 3 ^ j) : ℕ) : ℝ) := by
  unfold wordPsi
  refine sum_congr rfl fun Z _ => ?_
  set M := 2 ^ n * 3 ^ j with hM
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hz := Nat.div_add_mod z M
  generalize z / M = q at hz
  generalize hr : z % M = r at hz
  have : (z : ℝ) * Z / (2 ^ n * 3 ^ j) =
      (((q * Z : ℕ) : ℤ) : ℝ) + (r : ℝ) * Z / (2 ^ n * 3 ^ j) := by
    have hMr : ((2 : ℝ) ^ n * 3 ^ j) = (M : ℝ) := by rw [hM]; push_cast; ring
    have hzR : (z : ℝ) = M * q + r := by exact_mod_cast hz.symm
    rw [hMr, hzR]
    push_cast
    field_simp
  rw [this, ee_add, ee_int, one_mul]

/-! ### Upper LTE and the residue fibres -/

/-- **Upper LTE at 2**: `v_2(b^e - 1) ≤ v_2(b² - 1) + v_2(e)` for odd `b ≥ 3`, `e ≥ 1`. -/
theorem padicValNat_two_pow_sub_one_le {b e : ℕ} (hb : 3 ≤ b) (hodd : ¬ 2 ∣ b) (he : e ≠ 0) :
    padicValNat 2 (b ^ e - 1) ≤ padicValNat 2 (b ^ 2 - 1) + padicValNat 2 e := by
  have hlte := padicValNat.pow_two_sub_one (x := b) (n := 2 * e) (by omega) hodd (by omega)
    (even_two_mul e)
  have hsq : b ^ 2 - 1 = (b + 1) * (b - 1) := by
    have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [this, (by omega : 1 ≤ b)]
    ring
  have hv : padicValNat 2 (b ^ 2 - 1) = padicValNat 2 (b + 1) + padicValNat 2 (b - 1) := by
    rw [hsq, padicValNat.mul (by omega) (by omega)]
  have h2e : padicValNat 2 (2 * e) = 1 + padicValNat 2 e := by
    rw [padicValNat.mul (by norm_num) he, padicValNat.self (by norm_num)]
  rw [h2e] at hlte
  have hne : b ^ (2 * e) - 1 ≠ 0 := by
    have : 3 ≤ b ^ (2 * e) := le_trans hb (Nat.le_self_pow (by omega) b)
    omega
  have hdvd : b ^ e - 1 ∣ b ^ (2 * e) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (x := b ^ e) (y := 1) (n := 2)
    rwa [one_pow, ← pow_mul, mul_comm] at this
  have hle : padicValNat 2 (b ^ e - 1) ≤ padicValNat 2 (b ^ (2 * e) - 1) := by
    rw [← padicValNat_dvd_iff_le hne]
    exact pow_padicValNat_dvd.trans hdvd
  omega

/-- **Residue fibres of `m ↦ K b^m` are arithmetic progressions.** -/
theorem dvd_of_modEq_pow {b K n j m m' : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime b 6) (hK : K ≠ 0)
    (hmm : m ≤ m') (h : K * b ^ m ≡ K * b ^ m' [MOD 2 ^ n * 3 ^ j]) :
    2 ^ (n - (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1))) *
      3 ^ (j - (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1))) ∣ m' - m := by
  have h2b : ¬ 2 ∣ b := fun h2 => by
    have := Nat.Coprime.coprime_dvd_right (show 2 ∣ 6 by norm_num) hcop
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
    exact this h2
  have h3b : ¬ 3 ∣ b := fun h3 => by
    have := Nat.Coprime.coprime_dvd_right (show 3 ∣ 6 by norm_num) hcop
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this
    exact this h3
  have hb3 : 3 ≤ b := by
    rcases Nat.lt_or_ge b 3 with h | h
    · exact absurd (show 2 ∣ b by interval_cases b; norm_num) h2b
    · exact h
  set e := m' - m with he
  rcases Nat.eq_zero_or_pos e with he0 | he0
  · rw [he0]; exact dvd_zero _
  have he0' : e ≠ 0 := he0.ne'
  have hbm : b ^ m' = b ^ m * b ^ e := by rw [← pow_add]; congr 1; omega
  have hle : K * b ^ m ≤ K * b ^ m' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmm)
  have hdiff : K * b ^ m' - K * b ^ m = K * b ^ m * (b ^ e - 1) := by
    rw [hbm, Nat.mul_sub_one, mul_assoc]
  have hdvd : 2 ^ n * 3 ^ j ∣ K * b ^ m * (b ^ e - 1) := by
    rw [← hdiff]; exact (Nat.modEq_iff_dvd' hle).mp h
  have hbe : b ^ e - 1 ≠ 0 := by
    have : 3 ≤ b ^ e := le_trans hb3 (Nat.le_self_pow he0' b)
    omega
  have hX : K * b ^ m * (b ^ e - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hK (pow_ne_zero _ (by omega))) hbe
  -- the 2-part
  have h2 : 2 ^ (n - (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1))) ∣ e := by
    have hn : n ≤ padicValNat 2 (K * b ^ m * (b ^ e - 1)) :=
      (padicValNat_dvd_iff_le hX).mp (dvd_trans (Dvd.intro _ rfl) hdvd)
    rw [padicValNat.mul (mul_ne_zero hK (pow_ne_zero _ (by omega))) hbe,
      padicValNat.mul hK (pow_ne_zero _ (by omega)), padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd h2b, mul_zero, add_zero] at hn
    have := padicValNat_two_pow_sub_one_le hb3 h2b he0'
    exact (padicValNat_dvd_iff_le he0').mpr (by omega)
  have h3 : 3 ^ (j - (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1))) ∣ e := by
    have hn : j ≤ padicValNat 3 (K * b ^ m * (b ^ e - 1)) :=
      (padicValNat_dvd_iff_le hX).mp (dvd_trans (Dvd.intro_left _ rfl) hdvd)
    rw [padicValNat.mul (mul_ne_zero hK (pow_ne_zero _ (by omega))) hbe,
      padicValNat.mul hK (pow_ne_zero _ (by omega)), padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd h3b, mul_zero, add_zero] at hn
    have := NormalNumbers.CantorLiouvilleAll.padicValNat_pow_sub_one_le hb h3b he0'
    unfold NormalNumbers.CantorLiouvilleAll.tb at this
    exact (padicValNat_dvd_iff_le he0').mpr (by omega)
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)) h2 h3

/-- A set of naturals below `N` whose pairwise differences are multiples of `D` has at most
`N / D + 1` elements. -/
theorem card_le_of_dvd_sub {N D : ℕ} (hD : 0 < D) (s : Finset ℕ) (hs : ∀ m ∈ s, m < N)
    (h : ∀ m ∈ s, ∀ m' ∈ s, m ≤ m' → D ∣ m' - m) : s.card ≤ N / D + 1 := by
  have := Finset.card_le_card_of_injOn (f := fun m => m / D) (t := range (N / D + 1))
    (fun m hm => by
      simp only [coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := D) (hs m hm).le
      omega)
    (fun m hm m' hm' hq => by
      simp only at hq
      rcases le_total m m' with hle | hle
      · obtain ⟨t, ht⟩ := h m hm m' hm' hle
        have h1 := Nat.div_add_mod m D
        have h2 := Nat.div_add_mod m' D
        have h3 := Nat.mod_lt m hD
        have h4 := Nat.mod_lt m' hD
        rcases t with _ | t
        · omega
        · have : D * (t + 1) ≥ D := Nat.le_mul_of_pos_right _ (by omega)
          rw [hq] at h1
          omega
      · obtain ⟨t, ht⟩ := h m' hm' m hm hle
        have h1 := Nat.div_add_mod m D
        have h2 := Nat.div_add_mod m' D
        have h3 := Nat.mod_lt m hD
        have h4 := Nat.mod_lt m' hD
        rcases t with _ | t
        · omega
        · have : D * (t + 1) ≥ D := Nat.le_mul_of_pos_right _ (by omega)
          rw [hq] at h1
          omega)
  simpa using this

/-- **One depth, one `j`: the averaged square.** -/
theorem sum_sq_norm_wordPsi_pow_le {b K n j N : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime b 6)
    (hK : K ≠ 0) (hjn : j ≤ n) (hnN : 6 ^ n ≤ N) :
    ∑ m ∈ range N, ‖wordPsi n j ((K : ℝ) * (b : ℝ) ^ m)‖ ^ 2 ≤
      (N : ℝ) * (2 ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
        3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1)) + 1) * n.choose j := by
  set a := padicValNat 2 K + padicValNat 2 (b ^ 2 - 1) with ha
  set c := padicValNat 3 K + padicValNat 3 (b ^ 2 - 1) with hc
  set M := 2 ^ n * 3 ^ j with hM
  set D := 2 ^ (n - a) * 3 ^ (j - c) with hD
  have hM0 : 0 < M := by positivity
  have hD0 : 0 < D := by positivity
  set g : ℕ → ℕ := fun m => K * b ^ m % M with hg
  have hpt : ∀ m : ℕ, ‖wordPsi n j ((K : ℝ) * (b : ℝ) ^ m)‖ ^ 2 = ‖wordPsi n j (g m)‖ ^ 2 := by
    intro m
    have := wordPsi_natCast_mod n j (K * b ^ m)
    push_cast at this
    rw [this]
  simp_rw [hpt]
  have hmaps : ∀ m ∈ range N, g m ∈ range M := fun m _ => mem_range.mpr (Nat.mod_lt _ hM0)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r ∈ range M, ∑ m ∈ (range N).filter (fun m => g m = r), ‖wordPsi n j (g m)‖ ^ 2 ≤
      ((N / D + 1 : ℕ) : ℝ) * ‖wordPsi n j r‖ ^ 2 := by
    intro r _
    rw [sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2]]
    rw [sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_le_of_dvd_sub hD0 _ (fun m hm => mem_range.mp (mem_filter.mp hm).1)
      fun m hm m' hm' hle => by
        have e1 : g m = r := (mem_filter.mp hm).2
        have e2 : g m' = r := (mem_filter.mp hm').2
        exact dvd_of_modEq_pow hb hcop hK hle (show K * b ^ m ≡ K * b ^ m' [MOD 2 ^ n * 3 ^ j]
          from e1.trans e2.symm)
  refine (sum_le_sum hfib).trans ?_
  rw [← mul_sum, sum_sq_norm_wordPsi]
  -- (N/D + 1) M ≤ N (2^a 3^c + 1)
  have hMD : M ≤ D * (2 ^ a * 3 ^ c) := by
    rw [hM, hD]
    have h2 : 2 ^ n ≤ 2 ^ (n - a) * 2 ^ a := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ^ j ≤ 3 ^ (j - c) * 3 ^ c := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ n * 3 ^ j ≤ (2 ^ (n - a) * 2 ^ a) * (3 ^ (j - c) * 3 ^ c) := Nat.mul_le_mul h2 h3
      _ = 2 ^ (n - a) * 3 ^ (j - c) * (2 ^ a * 3 ^ c) := by ring
  have hMN : M ≤ N := by
    refine le_trans ?_ hnN
    rw [hM, show (6 : ℕ) ^ n = 2 ^ n * 3 ^ n by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hjn)
  have hkey : (N / D + 1) * M ≤ N * (2 ^ a * 3 ^ c + 1) := by
    have h1 : N / D * M ≤ N * (2 ^ a * 3 ^ c) :=
      calc N / D * M ≤ N / D * (D * (2 ^ a * 3 ^ c)) := Nat.mul_le_mul_left _ hMD
        _ = N / D * D * (2 ^ a * 3 ^ c) := by ring
        _ ≤ N * (2 ^ a * 3 ^ c) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self N D)
    nlinarith
  have hkeyR : ((N / D + 1 : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) * (2 ^ a * 3 ^ c + 1) := by
    exact_mod_cast hkey
  calc ((N / D + 1 : ℕ) : ℝ) * ((M : ℕ) * (n.choose j : ℝ))
      = (((N / D + 1 : ℕ) : ℝ) * (M : ℝ)) * (n.choose j : ℝ) := by ring
    _ ≤ (N : ℝ) * (2 ^ a * 3 ^ c + 1) * (n.choose j : ℝ) := by gcongr

/-- **Averaged decay along `b^m`, `b` prime to 6.**  For `6^n ≤ N`,
`(Σ_{m<N} ‖ν̂(K b^m)‖)² ≤ N² (n + 1) (G_K + 1) / 2^n`, with
`G_K = 2^{v_2 K + v_2(b²-1)} 3^{v_3 K + v_3(b²-1)}`. -/
@[blueprint (title := "Collatz mirror: averaged Fourier decay of the two-map measure along b^m for b prime to 6")]
theorem sum_nuHat_coprime_pow_sq_le {ν : Measure ℝ} (hν : IsTwoMapMeasure ν) {b : ℕ} (hb : 2 ≤ b)
    (hcop : Nat.Coprime b 6) {K : ℕ} (hK : K ≠ 0) {n N : ℕ} (hnN : 6 ^ n ≤ N) :
    (∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖) ^ 2 ≤
      (N : ℝ) ^ 2 * (n + 1) * (2 ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
        3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1)) + 1) / 2 ^ n := by
  set G : ℝ := 2 ^ (padicValNat 2 K + padicValNat 2 (b ^ 2 - 1)) *
    3 ^ (padicValNat 3 K + padicValNat 3 (b ^ 2 - 1)) with hG
  set a : ℕ → ℕ → ℝ := fun m j => ‖wordPsi n j ((K : ℝ) * (b : ℝ) ^ m)‖ with ha
  have hpt : ∀ m : ℕ, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ ≤
      (1 / 2 ^ n : ℝ) * ∑ j ∈ range (n + 1), a m j := by
    intro m
    rw [nuHat_word_expansion hν n, norm_mul]
    have h1 : ‖(1 / 2 ^ n : ℂ)‖ = (1 / 2 ^ n : ℝ) := by simp
    rw [h1]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    calc ‖wordPsi n j ((K : ℝ) * (b : ℝ) ^ m)‖ *
          ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m / (2 ^ n * 3 ^ j))‖
        ≤ ‖wordPsi n j ((K : ℝ) * (b : ℝ) ^ m)‖ * 1 := by
          gcongr; exact ConjecturePoolCollatzFourier.norm_nuHat_le_one hν _
      _ = a m j := by rw [mul_one]
  have hsum : ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ ≤
      (1 / 2 ^ n : ℝ) * ∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2 := by
    rw [sum_product, mul_sum]
    exact sum_le_sum fun m _ => hpt m
  have hcs : (∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2) ^ 2 ≤
      ((N * (n + 1) : ℕ) : ℝ) * ∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2 ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range N ×ˢ range (n + 1)) (f := fun p => a p.1 p.2)
    simpa [card_product] using this
  have hsq : ∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2 ^ 2 ≤ (N : ℝ) * (G + 1) * 2 ^ n := by
    rw [sum_product_right]
    calc ∑ j ∈ range (n + 1), ∑ m ∈ range N, a m j ^ 2
        ≤ ∑ j ∈ range (n + 1), (N : ℝ) * (G + 1) * n.choose j :=
          sum_le_sum fun j hj => sum_sq_norm_wordPsi_pow_le hb hcop hK
            (Nat.lt_succ_iff.mp (mem_range.mp hj)) hnN
      _ = (N : ℝ) * (G + 1) * 2 ^ n := by
          rw [← mul_sum]
          congr 1
          exact_mod_cast Nat.sum_range_choose n
  have h0 : 0 ≤ ∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc (∑ m ∈ range N, ‖nuHat ν ((K : ℝ) * (b : ℝ) ^ m)‖) ^ 2
      ≤ ((1 / 2 ^ n : ℝ) * ∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2) ^ 2 :=
        pow_le_pow_left₀ h0 hsum 2
    _ = (1 / 2 ^ n : ℝ) ^ 2 * (∑ p ∈ range N ×ˢ range (n + 1), a p.1 p.2) ^ 2 := by ring
    _ ≤ (1 / 2 ^ n : ℝ) ^ 2 * (((N * (n + 1) : ℕ) : ℝ) * ((N : ℝ) * (G + 1) * 2 ^ n)) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = (N : ℝ) ^ 2 * (n + 1) * (G + 1) / 2 ^ n := by
        push_cast
        field_simp

end NormalNumbers.CollatzMirror
