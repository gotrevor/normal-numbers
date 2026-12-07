/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CellVariance
import NormalNumbers.BorelClass.CellSieve

/-!
# The cell variance from a second moment of `∑ e(h √a)`

Two cited inputs about `S(h, n) = ∑_{n/2 ≤ a ≤ n} e(h √a)`: a second moment over `h ∼ H`
(a 2026 preprint) and the classical second-derivative bound.  From them, the premise
`CellVariance` at depth `¾ log₂ X` with exponent `1 + ε`, and so an exponent below `0.847` for
the non-square `D < X` whose `√D` has no `11` in its first `¾ log₂ X` binary digits.

**Weight.**  Conditional on a cited preprint.  A
statement about the family `√D`; nothing about any single `D`.
-/

namespace NormalNumbers.BorelClass.SqrtBlock

open NormalNumbers

/-- `S(h, n) = ∑_{n/2 ≤ a ≤ n} e(h √a)`. -/
noncomputable def sqrtSum (h n : ℕ) : ℂ :=
  ∑ a ∈ Finset.Icc ((n + 1) / 2) n,
    Complex.exp (2 * Real.pi * Complex.I * ((h : ℝ) * Real.sqrt a : ℝ))

/-- **Cited (preprint): Y. Xiao, *Moment estimates and discrepancy for sums of square
roots modulo one*, arXiv:2606.28986v1, Theorem 1.1**: "For every fixed `δ > 0` and every fixed
`ε > 0`, uniformly for `H ≥ n^(1/2+δ)`, one has `M₂(H, n) ≪_{ε,δ} H n^(1+ε)`", where
`M₂(H, n) = ∑_{h ∼ H} |S(h, n)|²`, `S(h, n) = ∑_{a ∼ n} e(h √a)` and `x ∼ X` means
`X/2 ≤ x ≤ X`.  Statement as in the arXiv text (read 2026-11-25). -/
def XiaoSecondMoment : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n H : ℕ, 1 ≤ n → (n : ℝ) ^ (1 / 2 + δ) ≤ H →
    ∑ h ∈ Finset.Icc ((H + 1) / 2) H, ‖sqrtSum h n‖ ^ 2 ≤ C * H * (n : ℝ) ^ (1 + ε)

/-- **Cited (classical): van der Corput's second-derivative test** for the phase `h √x` on
`x ∼ n`, as in Iwaniec–Kowalski, *Analytic Number Theory*, Corollary 8.13, and recorded as
Lemma 2.4 of arXiv:2606.28986v1: "For any integer `h ≠ 0` we have
`S(h, n) ≪ |h|^(1/2) n^(1/4) + |h|^(-1/2) n^(3/4)`."  Lemma re-read in the arXiv text on
2026-11-25; the book was not opened. -/
def VanDerCorputSqrt : Prop :=
  ∃ C : ℝ, ∀ n h : ℕ, 1 ≤ n → 1 ≤ h →
    ‖sqrtSum h n‖ ≤ C * ((h : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
      + (h : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ))

/-! ### The weighted moment `∑_h min (2/Q) (1/h) |S(h, n)|²` -/

/-- **Large frequencies** (`h > n^(5/8)`): Xiao's moment on the dyadic blocks
`Icc ((2^i + 1)/2) (2^i)`, each with weight at most `2 / 2^i`. -/
theorem large_freq_le (C : ℝ) (ε : ℝ) (n M : ℕ) (hn : 1 ≤ n) (w : ℕ → ℝ)
    (hw0 : ∀ h, 0 ≤ w h) (hw : ∀ h, 1 ≤ h → w h ≤ 1 / h)
    (hC : ∀ H : ℕ, (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ H →
      ∑ h ∈ Finset.Icc ((H + 1) / 2) H, ‖sqrtSum h n‖ ^ 2 ≤ C * H * (n : ℝ) ^ (1 + ε)) :
    ∑ h ∈ (Finset.Icc 1 M).filter (fun h : ℕ => (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) < h),
        w h * ‖sqrtSum h n‖ ^ 2
      ≤ 2 * max C 0 * (Nat.log 2 M + 2) * (n : ℝ) ^ (1 + ε) := by
  classical
  set s := (Finset.Icc 1 M).filter (fun h : ℕ => (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) < h)
  set t := (Finset.range (Nat.log 2 M + 2)).filter
    (fun i : ℕ => (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ))
  have hmaps : ∀ h ∈ s, Nat.clog 2 h ∈ t := by
    intro h hh
    simp only [s, Finset.mem_filter, Finset.mem_Icc] at hh
    simp only [t, Finset.mem_filter, Finset.mem_range]
    constructor
    · have h1 : Nat.clog 2 h ≤ Nat.clog 2 M := Nat.clog_mono_right 2 hh.1.2
      have h2 : Nat.clog 2 M ≤ Nat.log 2 M + 1 := by
        apply Nat.clog_le_of_le_pow
        exact (Nat.lt_pow_succ_log_self (by norm_num) M).le
      omega
    · refine hh.2.le.trans ?_
      exact_mod_cast Nat.le_pow_clog (by norm_num) h
  have hblock : ∀ i ∈ t, ∑ h ∈ s.filter (fun h => Nat.clog 2 h = i), w h * ‖sqrtSum h n‖ ^ 2
      ≤ 2 * max C 0 * (n : ℝ) ^ (1 + ε) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have hsub : s.filter (fun h => Nat.clog 2 h = i) ⊆ Finset.Icc ((2 ^ i + 1) / 2) (2 ^ i) := by
      intro h hh
      simp only [s, Finset.mem_filter, Finset.mem_Icc] at hh
      obtain ⟨⟨⟨h1, -⟩, -⟩, rfl⟩ := hh
      simp only [Finset.mem_Icc]
      refine ⟨?_, Nat.le_pow_clog (by norm_num) h⟩
      rcases Nat.lt_or_ge 1 h with h2 | h2
      · have := Nat.pow_pred_clog_lt_self 2 h2
        have hc : 1 ≤ Nat.clog 2 h := Nat.clog_pos (by norm_num) h2
        have : 2 ^ Nat.clog 2 h = 2 * 2 ^ (Nat.clog 2 h).pred := by
          rw [← pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos hc).symm
        omega
      · have : h = 1 := by omega
        subst this; simp
    have hpt : ∀ h ∈ Finset.Icc ((2 ^ i + 1) / 2) (2 ^ i),
        w h * ‖sqrtSum h n‖ ^ 2 ≤ (2 / ((2 ^ i : ℕ) : ℝ)) * ‖sqrtSum h n‖ ^ 2 := by
      intro h hh
      have hh' := Finset.mem_Icc.mp hh
      have h1 : 1 ≤ h := by
        have : 1 ≤ (2 ^ i + 1) / 2 := by
          have := Nat.one_le_two_pow (n := i); omega
        omega
      refine mul_le_mul_of_nonneg_right ((hw h h1).trans ?_) (by positivity)
      have h2 : 2 ^ i ≤ 2 * h := by omega
      have hhpos : (0 : ℝ) < h := by exact_mod_cast h1
      rw [div_le_div_iff₀ hhpos (by positivity)]
      have : ((2 ^ i : ℕ) : ℝ) ≤ 2 * h := by exact_mod_cast h2
      linarith
    calc ∑ h ∈ s.filter (fun h => Nat.clog 2 h = i), w h * ‖sqrtSum h n‖ ^ 2
        ≤ ∑ h ∈ Finset.Icc ((2 ^ i + 1) / 2) (2 ^ i), w h * ‖sqrtSum h n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun h _ _ => mul_nonneg (hw0 h) (by positivity)
      _ ≤ ∑ h ∈ Finset.Icc ((2 ^ i + 1) / 2) (2 ^ i), (2 / ((2 ^ i : ℕ) : ℝ)) * ‖sqrtSum h n‖ ^ 2 :=
          Finset.sum_le_sum hpt
      _ = (2 / ((2 ^ i : ℕ) : ℝ)) * ∑ h ∈ Finset.Icc ((2 ^ i + 1) / 2) (2 ^ i), ‖sqrtSum h n‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (2 / ((2 ^ i : ℕ) : ℝ)) * (max C 0 * ((2 ^ i : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε)) := by
          refine mul_le_mul_of_nonneg_left ((hC (2 ^ i) hi').trans ?_) (by positivity)
          gcongr
          exact le_max_left _ _
      _ = 2 * max C 0 * (n : ℝ) ^ (1 + ε) := by
          have : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ i ∈ t, ∑ h ∈ s.filter (fun h => Nat.clog 2 h = i), w h * ‖sqrtSum h n‖ ^ 2
      ≤ ∑ i ∈ t, 2 * max C 0 * (n : ℝ) ^ (1 + ε) := Finset.sum_le_sum hblock
    _ = t.card * (2 * max C 0 * (n : ℝ) ^ (1 + ε)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.log 2 M + 2 : ℕ) * (2 * max C 0 * (n : ℝ) ^ (1 + ε)) := by
        gcongr
        exact (Finset.card_filter_le _ _).trans (by simp)
    _ = 2 * max C 0 * (Nat.log 2 M + 2) * (n : ℝ) ^ (1 + ε) := by push_cast; ring

private lemma rpow_sq' (x r : ℝ) (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; ring_nf

/-- The squared van der Corput bound: `|S|² ≤ 2 C² (h √n + n^(3/2) / h)`. -/
lemma vdc_sq_le (C : ℝ) (n h : ℕ) (hh : 1 ≤ h)
    (hS : ‖sqrtSum h n‖ ≤ C * ((h : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
      + (h : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ))) :
    ‖sqrtSum h n‖ ^ 2 ≤ 2 * C ^ 2 * (h * (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) / h) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a := (h : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
  set b := (h : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
  have ha : a ^ 2 = h * (n : ℝ) ^ (1 / 2 : ℝ) := by
    simp only [a]
    rw [mul_pow, rpow_sq' _ _ hh0.le, rpow_sq' _ _ hn0]; norm_num
  have hb : b ^ 2 = (n : ℝ) ^ (3 / 2 : ℝ) / h := by
    simp only [b]
    rw [mul_pow, rpow_sq' _ _ hh0.le, rpow_sq' _ _ hn0]; norm_num
    rw [Real.rpow_neg_one]; ring
  have h0 : 0 ≤ ‖sqrtSum h n‖ := norm_nonneg _
  have hab : 0 ≤ C * (a + b) := h0.trans hS
  have h1 : ‖sqrtSum h n‖ ^ 2 ≤ (C * (a + b)) ^ 2 := pow_le_pow_left₀ h0 hS 2
  rw [← ha, ← hb]
  nlinarith [sq_nonneg (a - b), sq_nonneg C]

/-- **Small frequencies** (`h ≤ n^(5/8)`): van der Corput, weight `≤ 2/Q`, `n^(3/4) ≤ 4 Q`. -/
theorem small_freq_le (C : ℝ) (n Q M : ℕ) (hn : 1 ≤ n) (hQ0 : 0 < Q)
    (hQ : (n : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * Q) (w : ℕ → ℝ) (hw : ∀ h, w h ≤ 2 / Q)
    (hV : ∀ h : ℕ, 1 ≤ h → ‖sqrtSum h n‖ ≤ C * ((h : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)
      + (h : ℝ) ^ (-(1 / 2) : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ))) :
    ∑ h ∈ (Finset.Icc 1 M).filter (fun h : ℕ => ¬ (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) < h),
        w h * ‖sqrtSum h n‖ ^ 2
      ≤ 16 * C ^ 2 * n * (2 + Real.log n) := by
  classical
  set s := (Finset.Icc 1 M).filter (fun h : ℕ => ¬ (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) < h)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hQ0' : (0 : ℝ) < Q := by exact_mod_cast hQ0
  set r := (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hrn : r ≤ n := by
    simp only [r]
    calc (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
      _ = n := Real.rpow_one _
  have hmem : ∀ h ∈ s, 1 ≤ h ∧ (h : ℝ) ≤ r := by
    intro h hh
    simp only [s, Finset.mem_filter, Finset.mem_Icc] at hh
    exact ⟨hh.1.1, not_lt.mp hh.2⟩
  -- pointwise
  have hpt : ∀ h ∈ s, w h * ‖sqrtSum h n‖ ^ 2 ≤
      (2 / Q) * (2 * C ^ 2) * (r * (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) * (1 / h)) := by
    intro h hh
    obtain ⟨h1, h2⟩ := hmem h hh
    have hv := vdc_sq_le C n h h1 (hV h h1)
    calc w h * ‖sqrtSum h n‖ ^ 2 ≤ (2 / Q) * (2 * C ^ 2 * (h * (n : ℝ) ^ (1 / 2 : ℝ)
          + (n : ℝ) ^ (3 / 2 : ℝ) / h)) := mul_le_mul (hw h) hv (by positivity) (by positivity)
      _ ≤ (2 / Q) * (2 * C ^ 2) * (r * (n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) ^ (3 / 2 : ℝ) * (1 / h)) := by
          rw [mul_assoc (2 / (Q : ℝ))]
          gcongr
          rw [div_eq_mul_one_div]
  have hcard : (s.card : ℝ) ≤ r := by
    have hsub : s ⊆ Finset.Icc 1 ⌊r⌋₊ := by
      intro h hh
      obtain ⟨h1, h2⟩ := hmem h hh
      simp only [Finset.mem_Icc]
      exact ⟨h1, Nat.le_floor h2⟩
    calc (s.card : ℝ) ≤ (Finset.Icc 1 ⌊r⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊r⌋₊ := by simp
      _ ≤ r := Nat.floor_le hr0
  have hharm : ∑ h ∈ s, (1 : ℝ) / h ≤ 1 + Real.log n := by
    have hsub : s ⊆ Finset.Icc 1 n := by
      intro h hh
      obtain ⟨h1, h2⟩ := hmem h hh
      simp only [Finset.mem_Icc]
      exact ⟨h1, by exact_mod_cast h2.trans hrn⟩
    calc ∑ h ∈ s, (1 : ℝ) / h ≤ ∑ h ∈ Finset.Icc 1 n, (1 : ℝ) / h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (harmonic n : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
      _ ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  -- the two exponent identities
  have e1 : r * r * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    simp only [r]
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
    have : (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ ((1 : ℝ) + 3 / 4) := by
      rw [Real.rpow_add hn0, Real.rpow_one]
    rw [this]; norm_num
  have e2 : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hq : (n : ℝ) ^ (3 / 4 : ℝ) / Q ≤ 4 := by rw [div_le_iff₀ hQ0']; linarith
  have hn34 : (n : ℝ) ^ (3 / 4 : ℝ) ≤ n := by
    calc (n : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
      _ = n := Real.rpow_one _
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hA : (s.card : ℝ) * (r * (n : ℝ) ^ (1 / 2 : ℝ)) ≤ (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← e1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hr0) (by positivity)
  have hB : (n : ℝ) ^ (3 / 2 : ℝ) * ∑ h ∈ s, (1 : ℝ) / h ≤
      (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log n) := by
    rw [e2]; exact mul_le_mul_of_nonneg_left hharm (by positivity)
  calc _ ≤ (2 / Q) * (2 * C ^ 2) * ((s.card : ℝ) * (r * (n : ℝ) ^ (1 / 2 : ℝ)) +
        (n : ℝ) ^ (3 / 2 : ℝ) * ∑ h ∈ s, (1 : ℝ) / h) := hsum
    _ ≤ (2 / Q) * (2 * C ^ 2) * ((n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) +
        (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log n)) := by gcongr
    _ = 4 * C ^ 2 * ((n : ℝ) ^ (3 / 4 : ℝ) / Q) * ((n : ℝ) +
        (n : ℝ) ^ (3 / 4 : ℝ) * (1 + Real.log n)) := by ring
    _ ≤ 4 * C ^ 2 * 4 * ((n : ℝ) + (n : ℝ) * (1 + Real.log n)) := by
        gcongr
    _ = 16 * C ^ 2 * n * (2 + Real.log n) := by ring

/-! ### One dyadic block -/

/-- The cell of `fract √a` at depth `ℓ` is the low `ℓ` bits of `Nat.sqrt (a · 4^ℓ)`. -/
lemma floor_two_pow_mul_fract_sqrt (a ℓ : ℕ) :
    ⌊((2 ^ ℓ : ℕ) : ℝ) * Int.fract (Real.sqrt a)⌋₊ = Nat.sqrt (a * 4 ^ ℓ) % 2 ^ ℓ := by
  set q := Nat.sqrt (a * 4 ^ ℓ)
  set t := Nat.sqrt a
  have hfl := floor_two_pow_mul_sqrt a ℓ
  have hfr : Int.fract (Real.sqrt a) = Real.sqrt a - t := by
    rw [Int.fract, Real.floor_real_sqrt_eq_nat_sqrt]; simp [t]
  have hval : ((2 ^ ℓ : ℕ) : ℝ) * Int.fract (Real.sqrt a) =
      (2 : ℝ) ^ ℓ * Real.sqrt a - ((2 ^ ℓ * t : ℕ) : ℤ) := by
    rw [hfr]; push_cast; ring
  have hfl2 : ⌊((2 ^ ℓ : ℕ) : ℝ) * Int.fract (Real.sqrt a)⌋ = (q : ℤ) - ((2 ^ ℓ * t : ℕ) : ℤ) := by
    rw [hval, Int.floor_sub_intCast, hfl]
  have h0 : 0 ≤ ((2 ^ ℓ : ℕ) : ℝ) * Int.fract (Real.sqrt a) :=
    mul_nonneg (by positivity) (Int.fract_nonneg _)
  have h1 : ((2 ^ ℓ : ℕ) : ℝ) * Int.fract (Real.sqrt a) < (2 ^ ℓ : ℕ) := by
    have := Int.fract_lt_one (Real.sqrt a)
    have hp : (0 : ℝ) < (2 ^ ℓ : ℕ) := by positivity
    nlinarith
  have hlo : 0 ≤ (q : ℤ) - ((2 ^ ℓ * t : ℕ) : ℤ) := by
    rw [← hfl2]; exact Int.floor_nonneg.mpr h0
  have hhi : (q : ℤ) - ((2 ^ ℓ * t : ℕ) : ℤ) < (2 ^ ℓ : ℕ) := by
    rw [← hfl2]; exact Int.floor_lt.mpr (by exact_mod_cast h1)
  have hq : q = 2 ^ ℓ * t + (q - 2 ^ ℓ * t) := by omega
  have hr : q - 2 ^ ℓ * t < 2 ^ ℓ := by omega
  rw [← Int.floor_toNat, hfl2]
  rw [hq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr]
  omega

lemma sum_ee_fract_sqrt (h n : ℕ) :
    ∑ a ∈ Finset.Icc ((n + 1) / 2) n, CellSieve.ee (h * Int.fract (Real.sqrt a)) = sqrtSum h n := by
  unfold sqrtSum
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Int.fract, mul_sub, show (h : ℝ) * (⌊Real.sqrt a⌋ : ℝ) = ((h * ⌊Real.sqrt a⌋ : ℤ) : ℝ) by
    push_cast; ring, sub_eq_add_neg, ← Int.cast_neg, CellSieve.ee_add, CellSieve.ee_intCast, mul_one]
  rfl

lemma mul_two_add_log_le (ε : ℝ) (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (2 + Real.log n) ≤ (2 + 1 / ε) * (n : ℝ) ^ (1 + ε) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_le_rpow_div hn0.le hε
  have hpow : (n : ℝ) ^ (1 + ε) = n * (n : ℝ) ^ ε := by rw [Real.rpow_add hn0, Real.rpow_one]
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hn) hε.le
  rw [hpow]
  have : 2 + Real.log n ≤ (2 + 1 / ε) * (n : ℝ) ^ ε := by
    have : (n : ℝ) ^ ε / ε = (1 / ε) * (n : ℝ) ^ ε := by ring
    nlinarith
  nlinarith

open Classical in
/-- **One dyadic block.**  For `a ∈ [n/2, n]`, `n < 2^(m+1)` and `n^(3/4) ≤ 4 · 2^ℓ`, the cell
counts at depth `ℓ` have second moment `O((ℓ + m + 1)² n^(1+ε))` about their mean. -/
theorem block_variance_le (hX : XiaoSecondMoment) (hV : VanDerCorputSqrt) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n ℓ m : ℕ, 1 ≤ n → n < 2 ^ (m + 1) → (n : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * 2 ^ ℓ →
      ∑ k ∈ Finset.range (2 ^ ℓ),
        ((((Finset.Icc ((n + 1) / 2) n).filter fun a => Nat.sqrt (a * 4 ^ ℓ) % 2 ^ ℓ = k).card : ℝ)
          - (Finset.Icc ((n + 1) / 2) n).card / (2 ^ ℓ : ℕ)) ^ 2
        ≤ K * ((ℓ + m + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨CX, hCX⟩ := hX ε hε (1 / 8) (by norm_num)
  obtain ⟨CV, hCV⟩ := hV
  set K1 : ℝ := 10 * max CX 0 + 16 * CV ^ 2 * (2 + 1 / ε)
  have hK1 : 0 ≤ K1 := by simp only [K1]; positivity
  refine ⟨48 * (4 * K1 + 23), by positivity, fun n ℓ m hn hnm hQ => ?_⟩
  have hsieve := CellSieve.cell_sieve (Finset.Icc ((n + 1) / 2) n)
    (fun a => Int.fract (Real.sqrt a))
    (fun a _ => Int.fract_nonneg _) (fun a _ => Int.fract_lt_one _) (2 ^ ℓ) (8 ^ (m + 1))
    (4 ^ (m + 1)) (by positivity) (by positivity) (Nat.pow_le_pow_left (by norm_num) _)
  simp only [floor_two_pow_mul_fract_sqrt, sum_ee_fract_sqrt] at hsieve
  refine hsieve.trans ?_
  set A := Finset.Icc ((n + 1) / 2) n
  set Q := 2 ^ ℓ
  set P := 8 ^ (m + 1)
  set W := 4 ^ (m + 1)
  have hQpos : 0 < Q := by positivity
  have hWpos : 0 < W := by positivity
  -- the weighted moment
  set M := Q * P / 2
  set E := ∑ h ∈ Finset.Icc 1 M, min (2 / (Q : ℝ)) (1 / h) * ‖sqrtSum h n‖ ^ 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) := Real.one_le_rpow (by exact_mod_cast hn) (by linarith)
  have hlogM : (Nat.log 2 M : ℝ) + 2 ≤ 5 * ((ℓ + m + 1 : ℕ) : ℝ) := by
    have : Nat.log 2 M < ℓ + 3 * (m + 1) := by
      have : Q * P = 2 ^ (ℓ + 3 * (m + 1)) := by
        simp only [Q, P]; rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
      apply Nat.log_lt_of_lt_pow (by
        simp only [M]; rw [this]
        have : 2 ≤ 2 ^ (ℓ + 3 * (m + 1)) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
      simp only [M]; rw [this]
      exact Nat.div_lt_self (by positivity) (by norm_num)
    have : (Nat.log 2 M : ℝ) + 1 ≤ ℓ + 3 * (m + 1) := by exact_mod_cast this
    push_cast; linarith
  have hE : E ≤ K1 * ((ℓ + m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) := by
    simp only [E]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun h : ℕ => (n : ℝ) ^ (1 / 2 + 1 / 8 : ℝ) < h)]
    have hlarge := large_freq_le CX ε n M hn (fun h => min (2 / (Q : ℝ)) (1 / h))
      (fun h => le_min (by positivity) (by positivity)) (fun h _ => min_le_right _ _)
      (fun H hH => hCX n H hn hH)
    have hsmall := small_freq_le CV n Q M hn hQpos (by push_cast [Q]; exact hQ)
      (fun h => min (2 / (Q : ℝ)) (1 / h)) (fun h => min_le_left _ _)
      (fun h hh => hCV n h hn hh)
    have hlog := mul_two_add_log_le ε hε n hn
    have hl1 : (1 : ℝ) ≤ ((ℓ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + m + 1)
    have hC0 : 0 ≤ max CX 0 := le_max_right _ _
    calc _ ≤ 2 * max CX 0 * (Nat.log 2 M + 2) * (n : ℝ) ^ (1 + ε) +
          16 * CV ^ 2 * ((n : ℝ) * (2 + Real.log n)) := by
          have := add_le_add hlarge hsmall
          linarith
      _ ≤ 2 * max CX 0 * (5 * ((ℓ + m + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (1 + ε) +
          16 * CV ^ 2 * ((2 + 1 / ε) * (n : ℝ) ^ (1 + ε)) := by gcongr
      _ ≤ K1 * ((ℓ + m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 + ε) := by
          simp only [K1]
          have h3 : 0 ≤ 16 * CV ^ 2 * (2 + 1 / ε) * (n : ℝ) ^ (1 + ε) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hl1 h3]
  -- the parameters
  have hlogP : 30 + 6 * Real.log P ≤ 48 * ((ℓ + m + 1 : ℕ) : ℝ) := by
    have : Real.log P = (m + 1 : ℕ) * Real.log 8 := by
      simp only [P]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have h8 : Real.log 8 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 2 ^ 3 + 0 by norm_num)
      have h2 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    rw [this]
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    have : ((m + 1 : ℕ) : ℝ) ≤ ((ℓ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ ℓ + m + 1)
    have hl1 : (1 : ℝ) ≤ ((ℓ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + m + 1)
    nlinarith
  have hAcard : A.card ≤ n := by simp only [A, Nat.card_Icc]; omega
  have hN2 : (A.card : ℝ) ^ 2 ≤ W := by
    have : A.card ^ 2 ≤ W := by
      simp only [W]
      calc A.card ^ 2 ≤ (2 ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 ^ (m + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact_mod_cast this
  have hNW : (A.card : ℝ) * W ≤ P := by
    have : A.card * W ≤ P := by
      simp only [W, P]
      calc A.card * 4 ^ (m + 1) ≤ 2 ^ (m + 1) * 4 ^ (m + 1) := by gcongr; omega
        _ = 8 ^ (m + 1) := by rw [← mul_pow]; norm_num
    exact_mod_cast this
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hP0 : (0 : ℝ) < P := by positivity
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
  have hterm2 : 20 * (A.card : ℝ) ^ 2 / W ≤ 20 := by
    rw [div_le_iff₀ hW0]; linarith
  have hterm3 : 3 * (Q : ℝ) * ((A.card : ℝ) * W / (Q * P)) ^ 2 ≤ 3 := by
    have h1 : (A.card : ℝ) * W / (Q * P) ≤ 1 / Q := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h0 : 0 ≤ (A.card : ℝ) * W / (Q * P) := by positivity
    have h2 : ((A.card : ℝ) * W / (Q * P)) ^ 2 ≤ 1 / Q := by
      calc ((A.card : ℝ) * W / (Q * P)) ^ 2 ≤ (1 / Q) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ ≤ 1 / Q := by
          rw [sq]; exact mul_le_of_le_one_left (by positivity)
            (by rw [div_le_one (by positivity)]; exact hQ1)
    calc 3 * (Q : ℝ) * ((A.card : ℝ) * W / (Q * P)) ^ 2 ≤ 3 * Q * (1 / Q) := by gcongr
      _ = 3 := by field_simp
  have hl1 : (1 : ℝ) ≤ ((ℓ + m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + m + 1)
  set L1 : ℝ := ((ℓ + m + 1 : ℕ) : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun h _ =>
    mul_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  have hlogP0 : 0 ≤ 30 + 6 * Real.log P := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
    linarith
  calc (30 + 6 * Real.log P) * (4 * E + 20 * (A.card : ℝ) ^ 2 / W) +
        3 * (Q : ℝ) * ((A.card : ℝ) * W / (Q * P)) ^ 2
      ≤ (48 * L1) * (4 * (K1 * L1 * (n : ℝ) ^ (1 + ε)) + 20) + 3 := by
        gcongr
    _ ≤ 48 * (4 * K1 + 23) * L1 ^ 2 * (n : ℝ) ^ (1 + ε) := by
        have h1 : L1 ≤ L1 ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ L1 ^ 2 * (n : ℝ) ^ (1 + ε) := by nlinarith
        have h3 : L1 * 20 ≤ 20 * L1 ^ 2 * (n : ℝ) ^ (1 + ε) := by nlinarith
        nlinarith

/-! ### Assembly over the dyadic blocks of `[1, X)` -/

/-- `[X / 2^j, X)` is the union of the blocks `[X / 2^(i+1), X / 2^i)`, `i < j`. -/
lemma sum_Ico_div_pow (X : ℕ) (f : ℕ → ℝ) : ∀ j : ℕ,
    ∑ D ∈ Finset.Ico (X / 2 ^ j) X, f D =
      ∑ i ∈ Finset.range j, ∑ D ∈ Finset.Ico (X / 2 ^ (i + 1)) (X / 2 ^ i), f D
  | 0 => by simp
  | j + 1 => by
      rw [Finset.sum_range_succ, ← sum_Ico_div_pow X f j,
        add_comm (∑ D ∈ Finset.Ico (X / 2 ^ j) X, f D)]
      symm
      apply Finset.sum_Ico_consecutive
      · rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
      · exact Nat.div_le_self _ _

/-- The blocks are Xiao's `Icc ((n + 1)/2) n` with `n = X / 2^i - 1 ≥ 1` for `i < log₂ X`. -/
lemma sum_Ico_one_eq_blocks (X : ℕ) (hX : 1 ≤ X) (f : ℕ → ℝ) :
    ∑ D ∈ Finset.Ico 1 X, f D = ∑ i ∈ Finset.range (Nat.log 2 X),
      ∑ D ∈ Finset.Icc ((X / 2 ^ i - 1 + 1) / 2) (X / 2 ^ i - 1), f D := by
  have hL : X / 2 ^ Nat.log 2 X = 1 := by
    have h1 := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    rw [pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have := sum_Ico_div_pow X f (Nat.log 2 X)
  rw [hL] at this
  rw [this]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hpos : 1 ≤ X / 2 ^ i := by
    rw [Nat.one_le_div_iff (by positivity)]
    exact (Nat.pow_le_pow_right (by norm_num) hi'.le).trans (Nat.pow_log_le_self 2 (by omega))
  have e1 : (X / 2 ^ i - 1 + 1) / 2 = X / 2 ^ (i + 1) := by
    rw [Nat.sub_add_cancel hpos, pow_succ, Nat.div_div_eq_div_mul]
  rw [e1]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext D; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

lemma card_squares_Ico_le (X : ℕ) :
    ((Finset.Ico 1 X).filter fun D => IsSquare D).card ≤ Nat.sqrt X := by
  classical
  calc ((Finset.Ico 1 X).filter fun D => IsSquare D).card
      ≤ (Finset.Icc 1 (Nat.sqrt X)).card := by
        apply Finset.card_le_card_of_injOn Nat.sqrt
        · intro D hD
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hD
          obtain ⟨⟨h1, h2⟩, r, rfl⟩ := hD
          simp only [Finset.coe_Icc, Set.mem_Icc, Nat.sqrt_eq]
          refine ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos r with h | h
            · subst h; simp at h1
            · exact h
          · exact Nat.le_sqrt.mpr h2.le
        · intro D hD E hE hDE
          simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at hD hE
          obtain ⟨-, r, rfl⟩ := hD
          obtain ⟨-, t, rfl⟩ := hE
          simp only [Nat.sqrt_eq] at hDE
          rw [hDE]
    _ = Nat.sqrt X := by simp

lemma log_add_one_pow_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X → ((Nat.log 2 X : ℝ) + 1) ^ 4 ≤ c * (X : ℝ) ^ δ := by
  set a : ℝ := 4 / (δ * Real.log 2) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 ≤ a := by simp only [a]; positivity
  refine ⟨a ^ 4, by positivity, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hpow : (1 : ℝ) ≤ (X : ℝ) ^ (δ / 4) := Real.one_le_rpow (by exact_mod_cast hX) (by positivity)
  have hL : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hlx := Real.log_le_rpow_div hX0.le (show 0 < δ / 4 by positivity)
  have hL2 : (Nat.log 2 X : ℝ) ≤ 4 / (δ * Real.log 2) * (X : ℝ) ^ (δ / 4) := by
    calc (Nat.log 2 X : ℝ) ≤ Real.log X / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact hL
      _ ≤ ((X : ℝ) ^ (δ / 4) / (δ / 4)) / Real.log 2 := by gcongr
      _ = 4 / (δ * Real.log 2) * (X : ℝ) ^ (δ / 4) := by field_simp
  have h1 : (Nat.log 2 X : ℝ) + 1 ≤ a * (X : ℝ) ^ (δ / 4) := by
    simp only [a]; nlinarith
  have h0 : (0 : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by positivity
  calc ((Nat.log 2 X : ℝ) + 1) ^ 4 ≤ (a * (X : ℝ) ^ (δ / 4)) ^ 4 := pow_le_pow_left₀ h0 h1 4
    _ = a ^ 4 * (X : ℝ) ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (δ / 4)), ← Real.rpow_mul hX0.le]
        norm_num

lemma rpow_three_quarters_le (X n : ℕ) (hn : n ≤ X) :
    (n : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * 2 ^ (Nat.log 2 X * 3 / 4) := by
  set L := Nat.log 2 X
  set ℓ := L * 3 / 4
  have hXL : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
  have hnat : n ^ 3 ≤ 256 * (2 ^ ℓ) ^ 4 := by
    have h4 : 3 * L + 3 ≤ 4 * ℓ + 8 := by simp only [ℓ]; omega
    calc n ^ 3 ≤ (2 ^ (L + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 2 ^ (3 * L + 3) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (4 * ℓ + 8) := Nat.pow_le_pow_right (by norm_num) h4
      _ = 256 * (2 ^ ℓ) ^ 4 := by rw [← pow_mul]; ring_nf
  have hreal : ((n : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (4 * 2 ^ ℓ : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
    rw [mul_pow]
    norm_num
    exact_mod_cast hnat
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hreal

/-- **DRAFT (headline of the lane: `CellVariance` at depth `¾ log₂ X`).** -/
theorem cellVariance_of_xiao (hX : XiaoSecondMoment) (hV : VanDerCorputSqrt)
    (ε : ℝ) (hε : 0 < ε) : CellVariance (fun X => Nat.log 2 X * 3 / 4) (1 + ε) := by
  classical
  obtain ⟨K, hK0, hK⟩ := block_variance_le hX hV (ε / 2) (by linarith)
  obtain ⟨c, hc0, hc⟩ := log_add_one_pow_le (ε / 2) (by linarith)
  refine ⟨8 * K * c + 8, fun X => ?_⟩
  rcases Nat.eq_zero_or_pos X with hX0 | hX
  · subst hX0
    simp [cellCount, Real.zero_rpow (show (1 + ε) ≠ 0 by linarith)]
  set L := Nat.log 2 X with hLdef
  set ℓ := L * 3 / 4 with hℓdef
  show ∑ k ∈ Finset.range (2 ^ ℓ), ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2 ≤ _
  set cell : ℕ → ℕ := fun D => Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ with hcell
  set blk : ℕ → Finset ℕ := fun i => Finset.Icc ((X / 2 ^ i - 1 + 1) / 2) (X / 2 ^ i - 1)
  set d : ℕ → ℕ → ℝ := fun i k =>
    (((blk i).filter fun a => cell a = k).card : ℝ) - (blk i).card / (2 : ℝ) ^ ℓ
  set sqs := (Finset.Ico 1 X).filter fun D => IsSquare D
  set sq : ℕ → ℝ := fun k => ((sqs.filter fun D => cell D = k).card : ℝ)
  have hQ0 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
  -- the per-cell identity
  have hid : ∀ k, (cellCount X ℓ k : ℝ) - X / 2 ^ ℓ =
      ∑ i ∈ Finset.range L, d i k - (sq k + 1 / 2 ^ ℓ) := by
    intro k
    have h1 : (cellCount X ℓ k : ℝ) = ∑ D ∈ Finset.Ico 1 X,
        ((if cell D = k then (1 : ℝ) else 0) - (if IsSquare D ∧ cell D = k then (1 : ℝ) else 0)) := by
      unfold cellCount
      rw [Finset.card_filter, Nat.cast_sum, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot hX]
      have h0 : IsSquare 0 := ⟨0, rfl⟩
      simp only [h0, not_true_eq_false, false_and, if_false, Nat.cast_zero, zero_add]
      refine Finset.sum_congr rfl fun D _ => ?_
      by_cases hs : IsSquare D <;> by_cases hc : cell D = k <;> simp [hs, hc, cell] at *
    have h2 : ∑ D ∈ Finset.Ico 1 X, (if cell D = k then (1 : ℝ) else 0) =
        ∑ i ∈ Finset.range L, (((blk i).filter fun a => cell a = k).card : ℝ) := by
      rw [sum_Ico_one_eq_blocks X hX]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole]
    have h3 : (X : ℝ) = 1 + ∑ i ∈ Finset.range L, ((blk i).card : ℝ) := by
      have := sum_Ico_one_eq_blocks X hX (fun _ => 1)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at this
      rw [← this, Nat.cast_sub hX]; ring
    have h4 : ∑ D ∈ Finset.Ico 1 X, (if IsSquare D ∧ cell D = k then (1 : ℝ) else 0) = sq k := by
      rw [Finset.sum_boole]; simp only [sq, sqs, Finset.filter_filter]
    rw [h1, Finset.sum_sub_distrib, h2, h4, h3]
    simp only [d]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp
    ring
  -- pointwise square bound
  have hpt : ∀ k, ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2 ≤
      2 * L * ∑ i ∈ Finset.range L, d i k ^ 2 + 4 * sq k ^ 2 + 4 / (2 ^ ℓ) ^ 2 := by
    intro k
    rw [hid k]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range L) (f := fun i => d i k)
    rw [Finset.card_range] at hcs
    set A := ∑ i ∈ Finset.range L, d i k
    set B := sq k + 1 / (2 : ℝ) ^ ℓ
    have e : (4 : ℝ) / (2 ^ ℓ) ^ 2 = 4 * (1 / (2 : ℝ) ^ ℓ) ^ 2 := by ring
    have hAB : (A - B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A + B)]
    have hB : B ^ 2 ≤ 2 * sq k ^ 2 + 2 * (1 / (2 : ℝ) ^ ℓ) ^ 2 := by
      simp only [B]; nlinarith [sq_nonneg (sq k - 1 / (2 : ℝ) ^ ℓ)]
    rw [e]
    nlinarith
  -- the block variances
  have hblock : ∀ i ∈ Finset.range L, ∑ k ∈ Finset.range (2 ^ ℓ), d i k ^ 2 ≤
      K * (4 * ((L : ℝ) + 1) ^ 2) * (X : ℝ) ^ (1 + ε / 2) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hpowi : 2 * 2 ^ i ≤ X := by
      calc 2 * 2 ^ i = 2 ^ (i + 1) := by ring
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hi'
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hn1 : 1 ≤ X / 2 ^ i - 1 := by
      have : 2 ≤ X / 2 ^ i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      omega
    have hnX : X / 2 ^ i - 1 ≤ X := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    have hXL : X < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    have hb := hK (X / 2 ^ i - 1) ℓ L hn1 (by omega) (rpow_three_quarters_le X _ hnX)
    have hcast : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by push_cast; rfl
    simp only [hcast] at hb
    refine hb.trans ?_
    have hl : ((ℓ + L + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((L : ℝ) + 1) ^ 2 := by
      have : ℓ ≤ L := by omega
      have : ((ℓ + L + 1 : ℕ) : ℝ) ≤ 2 * ((L : ℝ) + 1) := by
        have : ((ℓ : ℕ) : ℝ) ≤ L := by exact_mod_cast this
        push_cast; linarith
      nlinarith [show (0 : ℝ) ≤ ((ℓ + L + 1 : ℕ) : ℝ) by positivity]
    have hn : ((X / 2 ^ i - 1 : ℕ) : ℝ) ^ (1 + ε / 2) ≤ (X : ℝ) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnX) (by linarith)
    gcongr
  have hsqsum : ∑ k ∈ Finset.range (2 ^ ℓ), sq k ^ 2 ≤ X := by
    have hfib : sqs.card = ∑ k ∈ Finset.range (2 ^ ℓ), (sqs.filter fun D => cell D = k).card :=
      Finset.card_eq_sum_card_fiberwise fun D _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    calc ∑ k ∈ Finset.range (2 ^ ℓ), sq k ^ 2 ≤ (∑ k ∈ Finset.range (2 ^ ℓ), sq k) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => by positivity
      _ = (sqs.card : ℝ) ^ 2 := by rw [hfib, Nat.cast_sum]
      _ ≤ ((Nat.sqrt X : ℕ) : ℝ) ^ 2 := by
          gcongr; exact_mod_cast card_squares_Ico_le X
      _ ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXε : (X : ℝ) ≤ (X : ℝ) ^ (1 + ε) := by
    conv_lhs => rw [← Real.rpow_one (X : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hXr (by linarith)
  have hsplit : (X : ℝ) ^ (1 + ε) = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (1 + ε / 2) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have hlogc : ((L : ℝ) + 1) ^ 4 ≤ c * (X : ℝ) ^ (ε / 2) := hc X hX
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc ∑ k ∈ Finset.range (2 ^ ℓ), ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2
      ≤ ∑ k ∈ Finset.range (2 ^ ℓ),
          (2 * L * ∑ i ∈ Finset.range L, d i k ^ 2 + 4 * sq k ^ 2 + 4 / (2 ^ ℓ) ^ 2) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = 2 * L * ∑ i ∈ Finset.range L, ∑ k ∈ Finset.range (2 ^ ℓ), d i k ^ 2 +
          4 * ∑ k ∈ Finset.range (2 ^ ℓ), sq k ^ 2 + (2 : ℝ) ^ ℓ * (4 / (2 ^ ℓ) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 2 * L * ∑ i ∈ Finset.range L, K * (4 * ((L : ℝ) + 1) ^ 2) * (X : ℝ) ^ (1 + ε / 2) +
          4 * X + 4 := by
        have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hblock)
          (show (0 : ℝ) ≤ 2 * L by positivity)
        have h2 : (2 : ℝ) ^ ℓ * (4 / (2 ^ ℓ) ^ 2) ≤ 4 := by
          rw [show (2 : ℝ) ^ ℓ * (4 / (2 ^ ℓ) ^ 2) = 4 / 2 ^ ℓ by field_simp]
          rw [div_le_iff₀ hQ0]; nlinarith
        linarith
    _ = 8 * K * (L ^ 2 * ((L : ℝ) + 1) ^ 2) * (X : ℝ) ^ (1 + ε / 2) + 4 * X + 4 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ 8 * K * (((L : ℝ) + 1) ^ 4) * (X : ℝ) ^ (1 + ε / 2) + 4 * X + 4 * X := by
        have hL2 : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
        have : (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 4 := by
          calc (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_right hL2 (by positivity)
            _ = ((L : ℝ) + 1) ^ 4 := by ring
        have hXp : (0 : ℝ) ≤ (X : ℝ) ^ (1 + ε / 2) := by positivity
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this
          (show (0 : ℝ) ≤ 8 * K by positivity)) hXp
        linarith
    _ ≤ 8 * K * (c * (X : ℝ) ^ (ε / 2)) * (X : ℝ) ^ (1 + ε / 2) + 8 * X := by
        have : 8 * K * (((L : ℝ) + 1) ^ 4) * (X : ℝ) ^ (1 + ε / 2) ≤
            8 * K * (c * (X : ℝ) ^ (ε / 2)) * (X : ℝ) ^ (1 + ε / 2) := by gcongr
        linarith
    _ ≤ (8 * K * c + 8) * (X : ℝ) ^ (1 + ε) := by
        rw [hsplit]; nlinarith

private theorem sqrtMoment_fib_four_mul_add_two_le : ∀ k : ℕ,
    Nat.fib (4 * k + 2) ≤ 2 * 8 ^ k := by
  have hdouble : ∀ s : ℕ, 1 ≤ s → Nat.fib (s + 1) ≤ 2 * Nat.fib s := by
    intro s hs
    cases s with
    | zero => omega
    | succ t =>
        rw [show t.succ + 1 = t + 2 by omega, Nat.fib_add_two]
        have hmono : Nat.fib t ≤ Nat.fib (t + 1) := by
          simpa only [Nat.succ_eq_add_one] using Nat.fib_mono (Nat.le_succ t)
        omega
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hstep : Nat.fib (4 * k + 2 + 4) ≤ 8 * Nat.fib (4 * k + 2) := by
        have hd := hdouble (4 * k + 2) (by omega)
        simp only [show 4 * k + 2 + 4 = ((4 * k + 2) + 2) + 2 by omega,
          Nat.fib_add_two]
        omega
      rw [Nat.mul_succ, pow_succ]
      nlinarith

/-- **DRAFT.**
Conditional on the two cited inputs, non-square `D < X` with no `11` in the first `¾ log₂ X`
binary digits of `√D` number `O(X^(13/16))`. -/
theorem deepPrefixNonsquare_of_xiao (hX : XiaoSecondMoment) (hV : VanDerCorputSqrt) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 3 / 4) (13 / 16) := by
  classical
  rcases cellVariance_of_xiao hX hV (1 / 16) (by norm_num) with ⟨C, hC⟩
  let C₀ : ℝ := max C 0
  let K : ℝ := 67108864 + Real.sqrt (134217728 * C₀)
  refine ⟨K, fun X => ?_⟩
  by_cases hX0 : X = 0
  · simp [hX0]
  let L := Nat.log 2 X
  let ℓ := L * 3 / 4
  let n := L / 16
  have hLlow : 16 * n ≤ L := by
    dsimp [n]
    have := Nat.div_mul_le_self L 16
    omega
  have hLhigh : L < 16 * (n + 1) := by
    dsimp [n]
    omega
  have hℓlow : 12 * n ≤ ℓ := by
    dsimp [ℓ]
    omega
  have hℓhigh : ℓ ≤ 12 * (n + 1) := by
    dsimp [ℓ]
    omega
  have hXlow : 65536 ^ n ≤ X := by
    calc
      65536 ^ n = 2 ^ (16 * n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hLlow
      _ ≤ X := by simpa [L] using Nat.pow_log_le_self 2 hX0
  have hXhigh2 : X ≤ 2 ^ (16 * (n + 1)) := by
    have hlog : X < 2 ^ (L + 1) := by
      simpa [L] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
    have hp : 2 ^ (L + 1) ≤ 2 ^ (16 * (n + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hXhigh : X ≤ 65536 * 65536 ^ n := by
    calc X ≤ 2 ^ (16 * (n + 1)) := hXhigh2
      _ = 65536 * 65536 ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have hden : 4096 ^ n ≤ 2 ^ ℓ := by
    calc
      4096 ^ n = 2 ^ (12 * n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓlow
  have hF : Nat.fib (ℓ + 2) ≤ 1024 * 512 ^ n := by
    calc
      Nat.fib (ℓ + 2) ≤ Nat.fib (4 * (3 * (n + 1)) + 2) :=
        Nat.fib_mono (by omega)
      _ ≤ 2 * 8 ^ (3 * (n + 1)) := sqrtMoment_fib_four_mul_add_two_le _
      _ = 1024 * 512 ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have hC₀0 : 0 ≤ C₀ := le_max_right _ _
  have hXκ : (X : ℝ) ^ (1 + 1 / 16 : ℝ) ≤ 131072 * (131072 : ℝ) ^ n := by
    have h1 : (X : ℝ) ≤ (2 : ℝ) ^ (16 * (n + 1)) := by exact_mod_cast hXhigh2
    calc (X : ℝ) ^ (1 + 1 / 16 : ℝ) ≤ ((2 : ℝ) ^ (16 * (n + 1))) ^ (1 + 1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = (2 : ℝ) ^ (17 * (n + 1)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
          congr 1; push_cast; ring
      _ = 131072 * (131072 : ℝ) ^ n := by rw [pow_mul, pow_succ]; norm_num; ring
  have hvariance :
      ∑ k ∈ Finset.range (2 ^ ℓ), ((cellCount X ℓ k : ℝ) - X / 2 ^ ℓ) ^ 2 ≤
        C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ) := by
    apply (hC X).trans
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  have htransfer := prefixFree_count_le_of_variance X ℓ (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ)) hvariance
  have hFR : (Nat.fib (ℓ + 2) : ℝ) ≤ 1024 * (512 : ℝ) ^ n := by
    exact_mod_cast hF
  have hXR : (X : ℝ) ≤ 65536 * (65536 : ℝ) ^ n := by
    exact_mod_cast hXhigh
  have hdenR : (4096 : ℝ) ^ n ≤ (2 : ℝ) ^ ℓ := by
    exact_mod_cast hden
  have hfirst :
      (Nat.fib (ℓ + 2) : ℝ) * (X / 2 ^ ℓ) ≤ 67108864 * (8192 : ℝ) ^ n := by
    rw [show (Nat.fib (ℓ + 2) : ℝ) * (X / 2 ^ ℓ) =
      ((Nat.fib (ℓ + 2) : ℝ) * X) / 2 ^ ℓ by ring]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)).2
    calc
      (Nat.fib (ℓ + 2) : ℝ) * X ≤
          (1024 * (512 : ℝ) ^ n) * (65536 * (65536 : ℝ) ^ n) :=
        mul_le_mul hFR hXR (Nat.cast_nonneg X) (by positivity)
      _ = 67108864 * ((512 : ℝ) ^ n * 65536 ^ n) := by ring
      _ = 67108864 * (33554432 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      _ = 67108864 * ((8192 : ℝ) ^ n * 4096 ^ n) := by rw [← mul_pow]; norm_num
      _ = (67108864 * (8192 : ℝ) ^ n) * (4096 : ℝ) ^ n := by ring
      _ ≤ (67108864 * (8192 : ℝ) ^ n) * (2 : ℝ) ^ ℓ :=
        mul_le_mul_of_nonneg_left hdenR (by positivity)
  have hinside :
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ)) ≤
        (134217728 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := by
    calc
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ)) =
          C₀ * ((Nat.fib (ℓ + 2) : ℝ) * (X : ℝ) ^ (1 + 1 / 16 : ℝ)) := by ring
      _ ≤ C₀ * ((1024 * (512 : ℝ) ^ n) * (131072 * (131072 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hFR hXκ (by positivity) (by positivity)) hC₀0
      _ = (134217728 * C₀) * ((512 : ℝ) ^ n * 131072 ^ n) := by ring
      _ = (134217728 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := by
        rw [← mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
  have hsecond :
      Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ))) ≤
        Real.sqrt (134217728 * C₀) * (8192 : ℝ) ^ n := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      (Nat.fib (ℓ + 2) : ℝ) * (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ)) ≤
          (134217728 * C₀) * ((8192 : ℝ) ^ n) ^ 2 := hinside
      _ = (Real.sqrt (134217728 * C₀) * (8192 : ℝ) ^ n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hC₀0)]
  have hscale : (8192 : ℝ) ^ n ≤ (X : ℝ) ^ (13 / 16 : ℝ) := by
    calc
      (8192 : ℝ) ^ n = (((65536 : ℝ) ^ n) ^ (13 / 16 : ℝ)) := by
        rw [← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ 65536)]
        norm_num
      _ ≤ (X : ℝ) ^ (13 / 16 : ℝ) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hXlow) (by norm_num)
  change (((Finset.range X).filter fun D : ℕ =>
    ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤ K * (X : ℝ) ^ (13 / 16 : ℝ)
  calc
    (((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
        ≤ Nat.fib (ℓ + 2) * (X / 2 ^ ℓ) +
          Real.sqrt (Nat.fib (ℓ + 2) * (C₀ * (X : ℝ) ^ (1 + 1 / 16 : ℝ))) := htransfer
    _ ≤ 67108864 * (8192 : ℝ) ^ n +
          Real.sqrt (134217728 * C₀) * (8192 : ℝ) ^ n := add_le_add hfirst hsecond
    _ = K * (8192 : ℝ) ^ n := by simp only [K]; ring
    _ ≤ K * (X : ℝ) ^ (13 / 16 : ℝ) :=
      mul_le_mul_of_nonneg_left hscale (by simp only [K]; positivity)

end NormalNumbers.BorelClass.SqrtBlock
