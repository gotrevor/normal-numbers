/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.CellVariance
import NormalNumbers.BorelClass.CellSieve

/-!
# Cells of `√D` by blocks: an `L¹` discrepancy, unconditionally

Lane D.

Write `Q = 2^ℓ`.  The first `ℓ` fractional digits of `√D` are the cell
`k = ⌊Q √D⌋ mod Q` (`floor_two_pow_mul_sqrt`).  Put `n = ⌊√(D Q²)⌋ = m Q + k`.  The `D` with a
given `n` form the integer interval `[⌈n²/Q²⌉, ⌈(n+1)²/Q²⌉)`, so

`Q² · #{D < M² : cell ∈ S} = ∑_{m < M, k ∈ S} ((2n + 1) + ρ(n+1) - ρ(n))`,  `ρ(n) = (-n²) mod Q²`.

Since `n² = m² Q² + 2 m k Q + k²`, `ρ(m Q + k) = Q · ((A_k - 2 k m) mod Q) + B_k` with
`A_k, B_k` depending on `k` only.  So the error of the count is a sum over `k ∈ S` of the
discrepancies of the arithmetic progressions `m ↦ 2 k m mod Q`, `m < M`.  Finite Fourier
analysis on `ℤ/Q` (the sawtooth has coefficients `1/(e(-h/Q) - 1)`) and the geometric-sum bound
give, summed over **all** `k < Q`, `O((M + Q) log² Q)`.

**Result** (`card_cells_le`): for every set `S` of depth-`ℓ` cells,
`#{D < M² : cell ∈ S} ≤ |S| M (M+1) / 2^ℓ + 2 (M + 2^ℓ) (ℓ + 2)²`.

For the `11`-free cells (`|S| = fib (ℓ + 2)`) this reaches the exponent `≈ 0.766` that the
second-moment route reached only conditionally on `XiaoSecondMoment`, and with no hypothesis:
`deepPrefixNonsquare_block : DeepPrefixNonsquare (¾ log₂ X) (25/32)`.

**Beyond.**  The bound above throws away the shape of `S`.  For the `11`-free cells the numerics
(`experiments/borel_class/block_discrepancy_probe.py`) show
`∑_{k ∈ S} |E(k)| ≈ 1.4 · fib(ℓ+2) · M^(1 - log₂ φ)` instead of `≈ 1.75 Q`: the bad progressions
are those with `2k/Q` near a rational of small height *inside the fibbinary Cantor set*.  That is
the named open node `FibbinaryAPDiscrepancy`; it would give the exponent `(1 + (log₂ φ)²)/2 ≈ 0.741`.

**Weight.**  A family statement about `√D`, `D < X`.  Nothing about a single `D`.
-/

namespace NormalNumbers.BorelClass.BlockDiscrepancy

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve

/-! ### The block identity -/

/-- `⌈a / b⌉` for `b > 0`, written with floor division of integers. -/
def cdiv (a b : ℤ) : ℤ := -((-a) / b)

/-- `ρ`: the gap from `a` up to the next multiple of `b`. -/
lemma mul_cdiv_sub (a b : ℤ) : b * cdiv a b - a = (-a) % b := by
  have := Int.emod_add_mul_ediv (-a) b
  unfold cdiv
  linarith

lemma le_mul_iff_cdiv_le (a b D : ℤ) (hb : 0 < b) : a ≤ D * b ↔ cdiv a b ≤ D := by
  unfold cdiv
  rw [neg_le, Int.le_ediv_iff_mul_le hb]
  constructor <;> intro h <;> linarith

lemma lt_cdiv_iff (a b D : ℤ) (hb : 0 < b) : D < cdiv a b ↔ D * b < a := by
  rw [← not_le, ← le_mul_iff_cdiv_le _ _ _ hb, not_le]

lemma cdiv_nonneg (a b : ℤ) (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ cdiv a b := by
  by_contra h
  push_neg at h
  have h1 : cdiv a b ≤ -1 := by omega
  rw [← le_mul_iff_cdiv_le _ _ _ hb] at h1
  linarith

lemma cdiv_mono (a a' b : ℤ) (h : a ≤ a') (hb : 0 < b) : cdiv a b ≤ cdiv a' b := by
  rw [← le_mul_iff_cdiv_le _ _ _ hb]
  have := (le_mul_iff_cdiv_le a' b (cdiv a' b) hb).mpr le_rfl
  linarith

/-- **Fibres of the scaled root.** -/
theorem sqrt_mul_sq_eq_iff (Q n D : ℕ) (hQ : 0 < Q) :
    Nat.sqrt (D * Q ^ 2) = n ↔
      cdiv ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2) ≤ D ∧ (D : ℤ) < cdiv (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2) := by
  have hQ2 : (0 : ℤ) < (Q : ℤ) ^ 2 := by positivity
  rw [eq_comm, Nat.eq_sqrt, ← le_mul_iff_cdiv_le _ _ _ hQ2, lt_cdiv_iff _ _ _ hQ2]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((n * n : ℕ) : ℤ) ≤ ((D * Q ^ 2 : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at this; nlinarith
    · have : ((D * Q ^ 2 : ℕ) : ℤ) < (((n + 1) * (n + 1) : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at this; nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((n * n : ℕ) : ℤ) ≤ ((D * Q ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
      exact_mod_cast this
    · have : ((D * Q ^ 2 : ℕ) : ℤ) < (((n + 1) * (n + 1) : ℕ) : ℤ) := by push_cast; nlinarith
      exact_mod_cast this

/-- The fibre of `n` (with `n < M Q`) inside `D < M²` has `⌈(n+1)²/Q²⌉ - ⌈n²/Q²⌉` elements. -/
lemma card_fibre (Q M n : ℕ) (hQ : 0 < Q) (hn : n < M * Q) :
    (((range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) = n).card : ℤ) =
      cdiv (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2) - cdiv ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2) := by
  have hQ2 : (0 : ℤ) < (Q : ℤ) ^ 2 := by positivity
  set c₀ := cdiv ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2)
  set c₁ := cdiv (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2)
  have h0 : 0 ≤ c₀ := cdiv_nonneg _ _ (by positivity) hQ2
  have h01 : c₀ ≤ c₁ := cdiv_mono _ _ _ (by nlinarith) hQ2
  have hset : ((range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) = n) =
      Finset.Ico c₀.toNat c₁.toNat := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, sqrt_mul_sq_eq_iff Q n D hQ]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      have h1' : c₀ ≤ D := by omega
      have h2' : (D : ℤ) < c₁ := by omega
      refine ⟨?_, h1', h2'⟩
      have h3 := (lt_cdiv_iff _ _ _ hQ2).mp h2'
      have hnQ : (n : ℤ) + 1 ≤ (M : ℤ) * Q := by exact_mod_cast hn
      have : (D : ℤ) < (M : ℤ) ^ 2 := by
        by_contra hc
        push_neg at hc
        have hQ1 : (1 : ℤ) ≤ Q := by exact_mod_cast hQ
        nlinarith
      exact_mod_cast this
  rw [hset, Nat.card_Ico]
  omega

/-- `ρ(n) = (-n²) mod Q²`, as a real number. -/
noncomputable def rho (Q n : ℕ) : ℝ := (((-((n : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) : ℤ) : ℝ)

lemma fibre_real (Q n : ℕ) (hQ : 0 < Q) :
    ((cdiv (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2) - cdiv ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2) : ℤ) : ℝ) =
      ((2 * n + 1) + rho Q (n + 1) - rho Q n) / (Q : ℝ) ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e0 := mul_cdiv_sub ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2)
  have e1 := mul_cdiv_sub (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2)
  unfold rho
  rw [eq_div_iff (by positivity)]
  have e0' : (((Q : ℤ) ^ 2 * cdiv ((n : ℤ) ^ 2) ((Q : ℤ) ^ 2) - (n : ℤ) ^ 2 : ℤ) : ℝ) =
      (((-((n : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) : ℤ) : ℝ) := by rw [e0]
  have e1' : (((Q : ℤ) ^ 2 * cdiv (((n : ℤ) + 1) ^ 2) ((Q : ℤ) ^ 2) - ((n : ℤ) + 1) ^ 2 : ℤ) : ℝ) =
      (((-((((n + 1 : ℕ) : ℤ)) ^ 2)) % ((Q : ℤ) ^ 2) : ℤ) : ℝ) := by rw [e1]; push_cast; ring_nf
  push_cast at e0' e1' ⊢
  linarith

/-- The scaled error of the progression `m ↦ m Q + k`, `m < M`. -/
noncomputable def blockDisc (Q M k : ℕ) : ℝ :=
  ∑ m ∈ range M, (rho Q (m * Q + k) - ((Q : ℝ) ^ 2 - 1) / 2)

lemma sum_range_affine (Q M : ℕ) :
    ∑ m ∈ range M, (2 * (Q : ℝ) * m + 2 * Q) = Q * M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **The block count.**  Exact up to the discrepancy terms. -/
theorem card_cells_le_disc (Q M : ℕ) (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ range Q) :
    (((range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) % Q ∈ S).card : ℝ) ≤
      S.card * M * (M + 1) / Q +
        (∑ k ∈ S, (|blockDisc Q M (k + 1)| + |blockDisc Q M k|)) / (Q : ℝ) ^ 2 := by
  classical
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set A := (range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) % Q ∈ S
  set T := (range (M * Q)).filter fun n => n % Q ∈ S
  have hmaps : ∀ D ∈ A, Nat.sqrt (D * Q ^ 2) ∈ T := by
    intro D hD
    obtain ⟨hDM, hDS⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hDS⟩
    rw [Nat.sqrt_lt']
    have := Finset.mem_range.mp hDM
    have hQ1 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
    calc D * Q ^ 2 < M ^ 2 * Q ^ 2 := Nat.mul_lt_mul_of_pos_right this (by positivity)
      _ = (M * Q) ^ 2 := by ring
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ n ∈ T, ((A.filter fun D => Nat.sqrt (D * Q ^ 2) = n).card : ℝ) =
      ((2 * n + 1) + rho Q (n + 1) - rho Q n) / (Q : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨hnM, hnS⟩ := Finset.mem_filter.mp hn
    have hA : (A.filter fun D => Nat.sqrt (D * Q ^ 2) = n) =
        (range (M ^ 2)).filter fun D => Nat.sqrt (D * Q ^ 2) = n := by
      ext D
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact hnS⟩, h2⟩
    rw [hA, ← fibre_real Q n hQ]
    have := card_fibre Q M n hQ (Finset.mem_range.mp hnM)
    exact_mod_cast this
  push_cast
  rw [Finset.sum_congr rfl hfib]
  -- reindex `n = k + Q m`
  have hre : ∀ g : ℕ → ℝ, ∑ n ∈ T, g n = ∑ k ∈ S, ∑ m ∈ range M, g (k + Q * m) := by
    intro g
    rw [Finset.sum_filter, mul_comm M Q, sum_range_mul_eq Q M]
    rw [← Finset.sum_filter_add_sum_filter_not (range Q) (· ∈ S)]
    have h1 : (range Q).filter (· ∈ S) = S := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hS h), h⟩⟩
    rw [h1]
    have h2 : ∑ r ∈ (range Q).filter (fun r => ¬ r ∈ S),
        ∑ j ∈ range M, (if (r + Q * j) % Q ∈ S then g (r + Q * j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
      rw [if_neg]
      rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1)]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
    rw [if_pos]
    rwa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hk))]
  rw [hre]
  have hsplit : ∀ k ∈ S, ∑ m ∈ range M,
      ((2 * ((k + Q * m : ℕ) : ℝ) + 1) + rho Q (k + Q * m + 1) - rho Q (k + Q * m)) / (Q : ℝ) ^ 2
      = (∑ m ∈ range M, (2 * ((k + Q * m : ℕ) : ℝ) + 1)) / (Q : ℝ) ^ 2 +
        (blockDisc Q M (k + 1) - blockDisc Q M k) / (Q : ℝ) ^ 2 := by
    intro k hk
    rw [← add_div, ← Finset.sum_div]
    congr 1
    unfold blockDisc
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show m * Q + (k + 1) = k + Q * m + 1 by ring, show m * Q + k = k + Q * m by ring]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have hmain : ∑ k ∈ S, ∑ m ∈ range M, (2 * ((k + Q * m : ℕ) : ℝ) + 1) ≤
      S.card * (Q * M * (M + 1)) := by
    rw [← sum_range_affine Q M, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun m _ => ?_
    have hkQ : (k : ℝ) + 1 ≤ Q := by
      have := Finset.mem_range.mp (hS hk); exact_mod_cast this
    push_cast; linarith
  have hdisc : ∑ k ∈ S, (blockDisc Q M (k + 1) - blockDisc Q M k) ≤
      ∑ k ∈ S, (|blockDisc Q M (k + 1)| + |blockDisc Q M k|) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have := le_abs_self (blockDisc Q M (k + 1))
    have := neg_abs_le (blockDisc Q M k)
    linarith
  have hQ2 : (0 : ℝ) < (Q : ℝ) ^ 2 := by positivity
  calc (∑ k ∈ S, ∑ m ∈ range M, (2 * ((k + Q * m : ℕ) : ℝ) + 1)) / (Q : ℝ) ^ 2 +
        (∑ k ∈ S, (blockDisc Q M (k + 1) - blockDisc Q M k)) / (Q : ℝ) ^ 2
      ≤ S.card * (Q * M * (M + 1)) / (Q : ℝ) ^ 2 +
        (∑ k ∈ S, (|blockDisc Q M (k + 1)| + |blockDisc Q M k|)) / (Q : ℝ) ^ 2 := by
        gcongr
    _ = _ := by field_simp

/-! ### Fourier analysis of the sawtooth on `ℤ/Q` -/

lemma sum_mul_pow_mul_sub_one (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ v ∈ range n, (v : ℂ) * z ^ v = n * z ^ n - z * ∑ v ∈ range n, z ^ v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_range_cast_two (n : ℕ) : ∑ v ∈ range n, (v : ℂ) * 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **The sawtooth on `ℤ/Q`.** -/
theorem sawtooth_fourier (Q : ℕ) (hQ : 0 < Q) (u : ℤ) :
    (((u % (Q : ℤ) : ℤ) : ℂ) - ((Q : ℂ) - 1) / 2) =
      ∑ h ∈ (range Q).erase 0, (ee (-((h : ℝ) / Q)) - 1)⁻¹ * ee ((h : ℝ) * u / Q) := by
  classical
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hQZ : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  set f : ℕ → ℂ := fun v => (v : ℂ) - ((Q : ℂ) - 1) / 2 with hf
  set fh : ℕ → ℂ := fun h => ∑ v ∈ range Q, f v * ee (-((h : ℝ) * v / Q)) with hfh
  set t : ℕ := (u % (Q : ℤ)).toNat with ht
  have hnn : 0 ≤ u % (Q : ℤ) := Int.emod_nonneg _ hQZ
  have htZ : (t : ℤ) = u % (Q : ℤ) := Int.toNat_of_nonneg hnn
  have htQ : t < Q := by
    have := Int.emod_lt_of_pos u (by exact_mod_cast hQ : (0 : ℤ) < Q)
    omega
  -- Fourier inversion on `ℤ/Q`
  have hinv : ∑ h ∈ range Q, fh h * ee ((h : ℝ) * u / Q) = Q * f t := by
    simp only [hfh, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hstep : ∀ v ∈ range Q, ∑ h ∈ range Q, f v * ee (-((h : ℝ) * v / Q)) * ee ((h : ℝ) * u / Q)
        = if v = t then f v * Q else 0 := by
      intro v hv
      have hdvd : (Q : ℤ) ∣ (u - v) ↔ v = t := by
        have hvQ : (v : ℤ) < Q := by exact_mod_cast Finset.mem_range.mp hv
        constructor
        · intro hd
          have hm : (v : ℤ) ≡ u [ZMOD Q] := (Int.modEq_iff_dvd).mpr hd
          have h1 : (v : ℤ) % Q = (v : ℤ) := Int.emod_eq_of_lt (by positivity) hvQ
          have h2 : (v : ℤ) = u % Q := by rw [← h1]; exact hm
          omega
        · intro hvt
          have h2 : (v : ℤ) = u % Q := by rw [hvt, htZ]
          rw [h2, Int.emod_def]
          exact ⟨u / Q, by ring⟩
      have hsum := sum_ee_mul_div Q hQ (u - v)
      have : ∑ h ∈ range Q, ee (-((h : ℝ) * v / Q)) * ee ((h : ℝ) * u / Q) =
          ∑ h ∈ range Q, ee ((h : ℝ) * ((u - v : ℤ) : ℝ) / Q) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← ee_add]; congr 1; push_cast; ring
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, this, hsum]
      by_cases hvt : v = t
      · rw [if_pos (hdvd.mpr hvt), if_pos hvt]
      · rw [if_neg (fun h => hvt (hdvd.mp h)), if_neg hvt, mul_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' (range Q) t, if_pos (Finset.mem_range.mpr htQ),
      mul_comm]
  -- the coefficients
  have hf0 : fh 0 = 0 := by
    simp only [hfh, hf, Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := sum_range_cast_two Q
    rw [← Finset.sum_mul] at this
    have h2 : ∑ v ∈ range Q, (v : ℂ) = Q * (Q - 1) / 2 := by
      rw [eq_div_iff two_ne_zero, this]
    rw [h2]; ring
  have hfh_ne : ∀ h ∈ (range Q).erase 0, fh h = Q * (ee (-((h : ℝ) / Q)) - 1)⁻¹ := by
    intro h hh
    obtain ⟨hh0, hhQ⟩ := Finset.mem_erase.mp hh
    have hhQ' := Finset.mem_range.mp hhQ
    set z := ee (-((h : ℝ) / Q)) with hz
    have hpow : ∀ v : ℕ, ee (-((h : ℝ) * v / Q)) = z ^ v := by
      intro v; rw [hz, ← ee_nat_mul]; congr 1; ring
    have hz1 : z ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (ee_eq_one_iff _).mp h1
      have : (h : ℝ) = -(m * Q) := by
        field_simp at hm; linarith
      have hZ : (h : ℤ) = -(m * Q) := by exact_mod_cast this
      have hpos : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero hh0
      have hlt : (h : ℤ) < Q := by exact_mod_cast hhQ'
      have hQpos : (0 : ℤ) < Q := by exact_mod_cast hQ
      rcases lt_trichotomy m 0 with hm0 | hm0 | hm0
      · have : m ≤ -1 := by omega
        nlinarith
      · rw [hm0] at hZ; simp at hZ; omega
      · nlinarith
    have hzQ : z ^ Q = 1 := by
      rw [hz, ← ee_nat_mul, show (Q : ℝ) * -((h : ℝ) / Q) = ((-(h : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp]
      exact ee_intCast _
    have hgeom : ∑ v ∈ range Q, z ^ v = 0 := by
      rw [geom_sum_eq hz1, hzQ]; simp
    have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    simp only [hfh, hf]
    simp_rw [hpow, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hgeom, mul_zero, sub_zero]
    have key := sum_mul_pow_mul_sub_one z Q
    rw [hgeom, hzQ, mul_zero, sub_zero, mul_one] at key
    rw [eq_mul_inv_iff_mul_eq₀ hz0, mul_comm, key]
  have htot : (Q : ℂ) * f t = (Q : ℂ) *
      ∑ h ∈ (range Q).erase 0, (ee (-((h : ℝ) / Q)) - 1)⁻¹ * ee ((h : ℝ) * u / Q) := by
    rw [← hinv, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hQ), hf0, zero_mul, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [hfh_ne h hh]; ring
  have := mul_left_cancel₀ hQC htot
  rw [← this, hf]
  simp only
  rw [show ((t : ℕ) : ℂ) = (((u % (Q : ℤ) : ℤ)) : ℂ) by rw [← htZ]; push_cast; rfl]

lemma four_min_div_le_norm (Q h : ℕ) (hh : 0 < h) (hhQ : h < Q) :
    4 * ((min h (Q - h) : ℕ) : ℝ) / Q ≤ ‖ee (-((h : ℝ) / Q)) - 1‖ := by
  have hQ : 0 < Q := by omega
  have hsin := two_mul_min_le_abs_sin Q h hQ hhQ.le
  have hsq := norm_ee_sub_one_sq (-((h : ℝ) / Q))
  rw [show Real.pi * -((h : ℝ) / Q) = -(Real.pi * (h / Q)) by ring, Real.sin_neg,
    neg_sq] at hsq
  have h0 : 0 ≤ 2 * ((min h (Q - h) : ℕ) : ℝ) / Q := by positivity
  have : (4 * ((min h (Q - h) : ℕ) : ℝ) / Q) ^ 2 ≤ ‖ee (-((h : ℝ) / Q)) - 1‖ ^ 2 := by
    rw [hsq]
    have := mul_le_mul hsin hsin h0 (abs_nonneg _)
    rw [abs_mul_abs_self] at this
    rw [show (4 * ((min h (Q - h) : ℕ) : ℝ) / Q) ^ 2 =
      4 * (2 * ((min h (Q - h) : ℕ) : ℝ) / Q * (2 * ((min h (Q - h) : ℕ) : ℝ) / Q)) by ring,
      sq (Real.sin _)]
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp this

lemma norm_sawtooth_coef_le (Q h : ℕ) (hh : 0 < h) (hhQ : h < Q) :
    ‖(ee (-((h : ℝ) / Q)) - 1)⁻¹‖ ≤ Q / (4 * (min h (Q - h) : ℕ)) := by
  have hQ : 0 < Q := by omega
  have hd : 0 < min h (Q - h) := by omega
  have hpos : (0 : ℝ) < 4 * ((min h (Q - h) : ℕ) : ℝ) / Q := by positivity
  rw [norm_inv]
  calc ‖ee (-((h : ℝ) / Q)) - 1‖⁻¹ ≤ (4 * ((min h (Q - h) : ℕ) : ℝ) / Q)⁻¹ :=
        inv_anti₀ hpos (four_min_div_le_norm Q h hh hhQ)
    _ = _ := by rw [inv_div]

lemma sum_reflect_erase (Q : ℕ) (g : ℕ → ℝ) :
    ∑ h ∈ (range Q).erase 0, g (Q - h) = ∑ h ∈ (range Q).erase 0, g h := by
  refine Finset.sum_nbij' (fun h => Q - h) (fun h => Q - h) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at ha ⊢; omega
  · intro a ha; simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at ha ⊢; omega
  · intro a _; rfl

lemma sum_Icc_inv_le (n : ℕ) : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using this

lemma erase_range_eq_Icc (Q : ℕ) : (range Q).erase 0 = Icc 1 (Q - 1) := by
  ext h; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega

lemma log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

lemma inv_min_le (Q h : ℕ) (hh : h ∈ (range Q).erase 0) :
    (1 : ℝ) / (min h (Q - h) : ℕ) ≤ (h : ℝ)⁻¹ + ((Q - h : ℕ) : ℝ)⁻¹ := by
  obtain ⟨h0, hQ⟩ := Finset.mem_erase.mp hh
  have hQ' := Finset.mem_range.mp hQ
  have a : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero h0
  have b : (0 : ℝ) < ((Q - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Q - h)
  rcases min_choice h (Q - h) with hm | hm <;> rw [hm, one_div]
  · have := inv_pos.mpr b; linarith
  · have := inv_pos.mpr a; linarith

/-- `∑_{0<h<Q} 1 / min(h, Q - h) ≤ 2 (1 + log Q)`. -/
theorem sum_one_div_min_le (Q : ℕ) (hQ : 0 < Q) :
    ∑ h ∈ (range Q).erase 0, (1 : ℝ) / (min h (Q - h) : ℕ) ≤ 2 * (1 + Real.log Q) := by
  calc _ ≤ ∑ h ∈ (range Q).erase 0, ((h : ℝ)⁻¹ + ((Q - h : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun h hh => inv_min_le Q h hh
    _ = 2 * ∑ h ∈ (range Q).erase 0, (h : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, sum_reflect_erase Q (fun h => (h : ℝ)⁻¹)]; ring
    _ ≤ 2 * (1 + Real.log Q) := by
        rw [erase_range_eq_Icc]
        have := sum_Icc_inv_le (Q - 1)
        have := log_nat_mono (Nat.sub_le Q 1)
        linarith

lemma gcd_two_mul_le (h Q : ℕ) (hQ : 0 < Q) : Nat.gcd (2 * h) Q ≤ 2 * Nat.gcd h Q := by
  have hd : Nat.gcd (2 * h) Q ∣ 2 * Nat.gcd h Q := by
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left Q 2))
  exact Nat.le_of_dvd (by have := Nat.gcd_pos_of_pos_right h hQ; omega) hd

/-- `∑_{1 ≤ h ≤ N} gcd(h, Q) / h ≤ τ(Q) (1 + log N)`. -/
theorem sum_gcd_div_le (Q N : ℕ) (hQ : 0 < Q) :
    ∑ h ∈ Icc 1 N, (Nat.gcd h Q : ℝ) / h ≤ Q.divisors.card * (1 + Real.log N) := by
  classical
  have hpt : ∀ h ∈ Icc 1 N, (Nat.gcd h Q : ℝ) / h ≤
      ∑ d ∈ Q.divisors, if d ∣ h then (d : ℝ) / h else 0 := by
    intro h _
    have hmem : Nat.gcd h Q ∈ Q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hQ.ne'⟩
    have := Finset.single_le_sum (f := fun d => if d ∣ h then (d : ℝ) / h else 0)
      (fun d _ => by positivity) hmem
    simpa [Nat.gcd_dvd_left] using this
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  have himg : (Icc 1 N).filter (fun h => d ∣ h) = (Icc 1 (N / d)).image (fun j => d * j) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp at h1
        · exact hj
      · exact (Nat.le_div_iff_mul_le hd0).mpr (by linarith [mul_comm d j])
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d j⟩
      · nlinarith
      · have := (Nat.le_div_iff_mul_le hd0).mp h2; linarith [mul_comm d j]
  rw [himg, Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd0 hab)]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have : ∀ j ∈ Icc 1 (N / d), (d : ℝ) / ((d * j : ℕ) : ℝ) = (j : ℝ)⁻¹ := by
    intro j _; push_cast; field_simp
  rw [Finset.sum_congr rfl this]
  have := sum_Icc_inv_le (N / d)
  have := log_nat_mono (Nat.div_le_self N d)
  linarith

/-- `∑_{0<h<Q} gcd(2h, Q) / min(h, Q - h) ≤ 4 τ(Q) (1 + log Q)`. -/
theorem sum_gcd_div_min_le (Q : ℕ) (hQ : 0 < Q) :
    ∑ h ∈ (range Q).erase 0, (Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ) ≤
      4 * Q.divisors.card * (1 + Real.log Q) := by
  have hpt : ∀ h ∈ (range Q).erase 0, (Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ) ≤
      2 * ((Nat.gcd h Q : ℝ) / h) + 2 * ((Nat.gcd (Q - h) Q : ℝ) / ((Q - h : ℕ) : ℝ)) := by
    intro h hh
    have hQh : h ≤ Q := (Finset.mem_range.mp (Finset.mem_erase.mp hh).2).le
    have hg : (Nat.gcd (2 * h) Q : ℝ) ≤ 2 * Nat.gcd h Q := by exact_mod_cast gcd_two_mul_le h Q hQ
    have hg' : Nat.gcd (Q - h) Q = Nat.gcd h Q := Nat.gcd_self_sub_left hQh
    rw [hg', div_eq_mul_one_div]
    have := inv_min_le Q h hh
    have h0 : (0 : ℝ) ≤ Nat.gcd h Q := by positivity
    calc (Nat.gcd (2 * h) Q : ℝ) * (1 / (min h (Q - h) : ℕ))
        ≤ (2 * Nat.gcd h Q) * ((h : ℝ)⁻¹ + ((Q - h : ℕ) : ℝ)⁻¹) :=
          mul_le_mul hg this (by positivity) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_reflect_erase Q (fun h => (Nat.gcd h Q : ℝ) / h)]
  have h1 := sum_gcd_div_le Q (Q - 1) hQ
  have h2 := log_nat_mono (Nat.sub_le Q 1)
  rw [erase_range_eq_Icc]
  have : (0 : ℝ) ≤ Q.divisors.card := by positivity
  nlinarith

/-- **Progressions along all steps.**  For `0 < h < Q`, summing the geometric sums with ratio
`e(-2hk/Q)` over every `k < Q` costs `gcd(2h, Q) M + Q (1 + log Q)`. -/
theorem sum_norm_geom_steps_le (Q M h : ℕ) (hQ : 0 < Q) :
    ∑ k ∈ range Q, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ ≤
      Nat.gcd (2 * h) Q * M + Q * (1 + Real.log Q) := by
  classical
  set g := Nat.gcd (2 * h) Q with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hQ
  have hgQ : g ∣ Q := Nat.gcd_dvd_right _ _
  set d := Q / g with hd
  have hQgd : Q = g * d := (Nat.mul_div_cancel' hgQ).symm
  have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hQ hgQ) hg0
  set φ : ℕ → ℝ := fun w => if w = 0 then (M : ℝ) else Q / (2 * (min w (Q - w) : ℕ)) with hφ
  have hφ0 : ∀ w, 0 ≤ φ w := by intro w; simp only [hφ]; split_ifs <;> positivity
  set f : ℕ → ℕ := fun k => (2 * h * k) % Q with hf
  -- reduce each geometric sum to its residue
  have hred : ∀ k ∈ range Q, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ ≤ φ (f k) := by
    intro k _
    have hfQ : f k < Q := Nat.mod_lt _ hQ
    have heq : ∀ m : ℕ, ee (-((2 * h * k : ℕ) : ℝ) * m / Q) = ee (-((f k : ℝ) * m / Q)) := by
      intro m
      obtain ⟨c, hc⟩ : ∃ c, 2 * h * k = f k + Q * c := ⟨_, (Nat.mod_add_div _ _).symm⟩
      have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
      rw [show -((2 * h * k : ℕ) : ℝ) * m / Q =
          -((f k : ℝ) * m / Q) + ((-(c : ℤ) * m : ℤ) : ℝ) by
        rw [hc]; push_cast; field_simp; ring]
      rw [ee_add, ee_intCast, mul_one]
    simp_rw [heq]
    simp only [hφ]
    split_ifs with hw
    · rw [hw]; simpa using norm_geom_le_card Q M 0
    · exact norm_geom_le Q M (f k) (Nat.pos_of_ne_zero hw) hfQ
  refine (Finset.sum_le_sum hred).trans ?_
  -- fibres have at most `g` elements
  rw [Finset.sum_comp (f := φ) (g := f)]
  have hfib : ∀ w ∈ (range Q).image f, ((range Q).filter fun k => f k = w).card ≤ g := by
    intro w _
    have hmaps : ∀ k ∈ (range Q).filter (fun k => f k = w), k / d ∈ range g := by
      intro k hk
      have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd0).mpr (by rw [← hQgd]; exact this))
    have hinj : Set.InjOn (fun k => k / d) ((range Q).filter (fun k => f k = w)) := by
      intro k1 hk1 k2 hk2 heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hk1 hk2
      have hmod : 2 * h * k1 ≡ 2 * h * k2 [MOD Q] := by
        unfold Nat.ModEq; rw [← hk2.2] at hk1; exact hk1.2
      have hc := Nat.ModEq.cancel_left_div_gcd hQ hmod
      rw [Nat.gcd_comm, ← hg, ← hd] at hc
      simp only at heq
      rw [← Nat.div_add_mod k1 d, ← Nat.div_add_mod k2 d, heq, hc]
    simpa using Finset.card_le_card_of_injOn _ hmaps hinj
  have himg : (range Q).image f ⊆ (range d).image (fun j => g * j) := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    have hdvd : g ∣ f k := (Nat.dvd_mod_iff hgQ).mpr
      ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _))
    obtain ⟨j, hj⟩ := hdvd
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, hj.symm⟩
    have : f k < Q := Nat.mod_lt _ hQ
    rw [hj, hQgd] at this
    exact Nat.lt_of_mul_lt_mul_left this
  calc ∑ w ∈ (range Q).image f, ((range Q).filter fun k => f k = w).card • φ w
      ≤ ∑ w ∈ (range Q).image f, (g : ℝ) * φ w := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib w hw) (hφ0 w)
    _ ≤ ∑ w ∈ (range d).image (fun j => g * j), (g : ℝ) * φ w :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun w _ _ => mul_nonneg (by positivity) (hφ0 w)
    _ = ∑ j ∈ range d, (g : ℝ) * φ (g * j) :=
        Finset.sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hg0 hab
    _ = (g : ℝ) * M + ∑ j ∈ (range d).erase 0, (Q : ℝ) / 2 * (1 / (min j (d - j) : ℕ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hd0)]
        refine congrArg₂ (· + ·) (by simp [hφ]) ?_
        · refine Finset.sum_congr rfl fun j hj => ?_
          obtain ⟨hj0, hjd⟩ := Finset.mem_erase.mp hj
          have hj0' : g * j ≠ 0 := Nat.mul_ne_zero hg0.ne' hj0
          simp only [hφ, if_neg hj0']
          have hmin : min (g * j) (Q - g * j) = g * min j (d - j) := by
            rw [hQgd, ← Nat.mul_sub, Nat.mul_min_mul_left]
          rw [hmin]
          have hm0 : 0 < min j (d - j) := by
            have := Finset.mem_range.mp hjd; omega
          have : (0 : ℝ) < (min j (d - j) : ℕ) := by exact_mod_cast hm0
          have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
          push_cast
          field_simp
    _ ≤ (g : ℝ) * M + (Q : ℝ) / 2 * (2 * (1 + Real.log Q)) := by
        rw [← Finset.mul_sum]
        gcongr
        refine (sum_one_div_min_le d hd0).trans ?_
        have := log_nat_mono (show d ≤ Q from Nat.div_le_self Q g)
        linarith
    _ = _ := by ring

/-- `ρ(m Q + k) = Q ((A - 2 k m) mod Q) + B`, with `A Q + B = (-k²) mod Q²`. -/
lemma rho_block (Q m k : ℕ) (hQ : 0 < Q) :
    rho Q (m * Q + k) =
      Q * (((((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q - 2 * k * m) % Q : ℤ) : ℝ) +
        ((((-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) % Q : ℤ) : ℝ) := by
  unfold rho
  set q : ℤ := (Q : ℤ) with hqdef
  have hq : 0 < q := by rw [hqdef]; exact_mod_cast hQ
  set r := (-((k : ℤ) ^ 2)) % (q ^ 2)
  set a := r / q
  set b := r % q
  set x := a - 2 * k * m
  have e1 : r + q ^ 2 * ((-((k : ℤ) ^ 2)) / q ^ 2) = -((k : ℤ) ^ 2) := Int.emod_add_mul_ediv _ _
  have e2 : b + q * a = r := Int.emod_add_mul_ediv _ _
  have e3 : x % q + q * (x / q) = x := Int.emod_add_mul_ediv _ _
  have hb0 : 0 ≤ b := Int.emod_nonneg _ hq.ne'
  have hb1 : b < q := Int.emod_lt_of_pos _ hq
  have hx0 : 0 ≤ x % q := Int.emod_nonneg _ hq.ne'
  have hx1 : x % q < q := Int.emod_lt_of_pos _ hq
  have hkey : -(((m * Q + k : ℕ) : ℤ) ^ 2) =
      (q * (x % q) + b) + q ^ 2 * (x / q + (-((k : ℤ) ^ 2)) / q ^ 2 - (m : ℤ) ^ 2) := by
    have : ((m * Q + k : ℕ) : ℤ) = m * q + k := by rw [hqdef]; push_cast; ring
    rw [this]
    have hx : x = a - 2 * k * m := rfl
    linear_combination (-1 : ℤ) * e1 - e2 - q * e3 - q * hx
  have hlt : q * (x % q) + b < q ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show x % q ≤ q - 1 by omega) hq.le]
  rw [hkey, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hlt]
  simp only [hqdef]; push_cast; ring

/-- One progression, by the sawtooth expansion. -/
lemma abs_sum_sawtooth_le (Q M k : ℕ) (hQ : 0 < Q) (a : ℤ) :
    |∑ m ∈ range M, ((((a - 2 * k * m) % Q : ℤ) : ℝ) - ((Q : ℝ) - 1) / 2)| ≤
      ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
        ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hC : ((∑ m ∈ range M, ((((a - 2 * k * m) % Q : ℤ) : ℝ) - ((Q : ℝ) - 1) / 2) : ℝ) : ℂ) =
      ∑ h ∈ (range Q).erase 0, ((ee (-((h : ℝ) / Q)) - 1)⁻¹ * ee ((h : ℝ) * a / Q)) *
        ∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q) := by
    push_cast
    have hs : ∀ m ∈ range M, ((((a - 2 * k * m) % Q : ℤ) : ℂ) - ((Q : ℂ) - 1) / 2) =
        ∑ h ∈ (range Q).erase 0, (ee (-((h : ℝ) / Q)) - 1)⁻¹ * ee ((h : ℝ) * a / Q) *
          ee (-((2 * h * k : ℕ) : ℝ) * m / Q) := by
      intro m _
      rw [sawtooth_fourier Q hQ]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [mul_assoc, ← ee_add]
      congr 2
      push_cast; ring
    rw [Finset.sum_congr rfl hs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    push_cast; ring_nf
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hC]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  obtain ⟨h0, hQh⟩ := Finset.mem_erase.mp hh
  rw [norm_mul, norm_mul, norm_ee, mul_one]
  exact mul_le_mul_of_nonneg_right
    (norm_sawtooth_coef_le Q h (Nat.pos_of_ne_zero h0) (Finset.mem_range.mp hQh)) (norm_nonneg _)

lemma abs_blockDisc_le (Q M k : ℕ) (hQ : 0 < Q) :
    |blockDisc Q M k| ≤
      Q * ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
        ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ + M * Q / 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set r := (-((k : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)
  set b : ℝ := ((r % Q : ℤ) : ℝ)
  have hb0 : 0 ≤ b := by
    simp only [b]; exact_mod_cast Int.emod_nonneg _ (by exact_mod_cast hQ.ne')
  have hb1 : b ≤ Q - 1 := by
    simp only [b]
    have : r % Q < Q := Int.emod_lt_of_pos _ (by exact_mod_cast hQ)
    have : r % Q ≤ Q - 1 := by omega
    exact_mod_cast this
  have hsplit : blockDisc Q M k =
      Q * ∑ m ∈ range M, (((((r / Q) - 2 * k * m) % Q : ℤ) : ℝ) - ((Q : ℝ) - 1) / 2) +
        M * (b - ((Q : ℝ) - 1) / 2) := by
    unfold blockDisc
    simp_rw [rho_block Q _ k hQ]
    rw [Finset.mul_sum, show (M : ℝ) * (b - ((Q : ℝ) - 1) / 2) =
        ∑ m ∈ range M, (b - ((Q : ℝ) - 1) / 2) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [b, r]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hQ0]
    exact mul_le_mul_of_nonneg_left (abs_sum_sawtooth_le Q M k hQ (r / Q)) hQ0.le
  · rw [abs_mul, Nat.abs_cast]
    have : |b - ((Q : ℝ) - 1) / 2| ≤ Q / 2 := by rw [abs_le]; constructor <;> linarith
    calc (M : ℝ) * |b - ((Q : ℝ) - 1) / 2| ≤ M * (Q / 2) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

/-- **All progressions at once.**  `∑_{k ≤ Q} |blockDisc Q M k| ≤ Q² (M + Q) (ℓ + 2)²`
for `Q = 2^ℓ`. -/
theorem sum_abs_blockDisc_le (ℓ M : ℕ) :
    ∑ k ∈ range (2 ^ ℓ + 1), |blockDisc (2 ^ ℓ) M k| ≤
      ((2 : ℝ) ^ ℓ) ^ 2 * ((M + 2 ^ ℓ) * (ℓ + 2) ^ 2) := by
  set Q := 2 ^ ℓ with hQdef
  have hQ : 0 < Q := by positivity
  have hQR : (Q : ℝ) = (2 : ℝ) ^ ℓ := by simp [hQdef]
  rw [← hQR]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set L := Real.log Q
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg Q
  have hLℓ : L ≤ ℓ := by
    simp only [L, hQR, Real.log_pow]
    have := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  have hτ : (Q.divisors.card : ℝ) = ℓ + 1 := by
    rw [hQdef, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
    push_cast; ring
  -- the `k = Q` term
  have hlast : |blockDisc Q M Q| ≤ M * (Q : ℝ) ^ 2 / 2 := by
    have hrho : ∀ m : ℕ, rho Q (m * Q + Q) = 0 := by
      intro m
      unfold rho
      have : (-(((m * Q + Q : ℕ) : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) = 0 := by
        apply Int.emod_eq_zero_of_dvd
        exact ⟨-((m : ℤ) + 1) ^ 2, by push_cast; ring⟩
      rw [this]; simp
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      nlinarith
    unfold blockDisc
    simp_rw [hrho]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_mul, Nat.abs_cast,
      abs_of_nonpos (by linarith)]
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith
  -- the other terms
  have hk : ∀ k ∈ range Q, |blockDisc Q M k| ≤
      Q * ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
        ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ + M * Q / 2 :=
    fun k _ => abs_blockDisc_le Q M k hQ
  have hsumk := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hsumk
  have hinner : ∑ h ∈ (range Q).erase 0, ∑ k ∈ range Q, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
        ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ ≤
      ∑ h ∈ (range Q).erase 0, (Q : ℝ) / 4 * ((Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ) * M) +
        ∑ h ∈ (range Q).erase 0, (Q : ℝ) / 4 * ((1 : ℝ) / (min h (Q - h) : ℕ) * (Q * (1 + L))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [← Finset.mul_sum]
    have hm : (0 : ℝ) < (min h (Q - h) : ℕ) := by
      obtain ⟨h0, hQh⟩ := Finset.mem_erase.mp hh
      have := Finset.mem_range.mp hQh
      exact_mod_cast (by omega : 0 < min h (Q - h))
    calc (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          ∑ k ∈ range Q, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖
        ≤ (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) * (Nat.gcd (2 * h) Q * M + Q * (1 + L)) :=
          mul_le_mul_of_nonneg_left (sum_norm_geom_steps_le Q M h hQ) (by positivity)
      _ = _ := by field_simp
  have hA : ∑ h ∈ (range Q).erase 0, (Q : ℝ) / 4 *
      ((Nat.gcd (2 * h) Q : ℝ) / (min h (Q - h) : ℕ) * M) ≤ Q / 4 * (4 * (ℓ + 1) * (1 + L)) * M := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    gcongr
    have := sum_gcd_div_min_le Q hQ
    rw [hτ] at this; exact this
  have hB : ∑ h ∈ (range Q).erase 0, (Q : ℝ) / 4 *
      ((1 : ℝ) / (min h (Q - h) : ℕ) * (Q * (1 + L))) ≤ Q / 4 * (2 * (1 + L)) * (Q * (1 + L)) := by
    have := sum_one_div_min_le Q hQ
    calc ∑ h ∈ (range Q).erase 0, (Q : ℝ) / 4 * ((1 : ℝ) / (min h (Q - h) : ℕ) * (Q * (1 + L)))
        = Q / 4 * (Q * (1 + L)) * ∑ h ∈ (range Q).erase 0, (1 : ℝ) / (min h (Q - h) : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
      _ ≤ Q / 4 * (Q * (1 + L)) * (2 * (1 + L)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rw [Finset.sum_range_succ]
  have hM0 : (0 : ℝ) ≤ M := by positivity
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have h1L : 1 + L ≤ ℓ + 1 := by linarith
  have key : (Q : ℝ) * (Q / 4 * (4 * (ℓ + 1) * (1 + L)) * M + Q / 4 * (2 * (1 + L)) * (Q * (1 + L)))
      + Q * (M * Q / 2) + M * (Q : ℝ) ^ 2 / 2 ≤ (Q : ℝ) ^ 2 * ((M + Q) * (ℓ + 2) ^ 2) := by
    have e1 : (1 + L) * (ℓ + 1) ≤ (ℓ + 1) ^ 2 := by nlinarith
    have e2 : (1 + L) ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith
    have hQ2 : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
    have : (Q : ℝ) * (Q / 4 * (4 * (ℓ + 1) * (1 + L)) * M + Q / 4 * (2 * (1 + L)) * (Q * (1 + L)))
        + Q * (M * Q / 2) + M * (Q : ℝ) ^ 2 / 2 =
        (Q : ℝ) ^ 2 * (M * ((1 + L) * (ℓ + 1)) + Q * (1 + L) ^ 2 / 2 + M) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hQ2
    nlinarith
  calc ∑ k ∈ range Q, |blockDisc Q M k| + |blockDisc Q M Q|
      ≤ (Q * ∑ h ∈ (range Q).erase 0, ∑ k ∈ range Q, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ + Q * (M * Q / 2))
        + M * (Q : ℝ) ^ 2 / 2 := add_le_add hsumk hlast
    _ ≤ (Q : ℝ) * (Q / 4 * (4 * (ℓ + 1) * (1 + L)) * M + Q / 4 * (2 * (1 + L)) * (Q * (1 + L)))
        + Q * (M * Q / 2) + M * (Q : ℝ) ^ 2 / 2 := by
        gcongr
        linarith
    _ ≤ _ := key

/-- **The `L¹` cell bound.**  For every set `S` of depth-`ℓ` cells of `√D`, `D < M²`. -/
theorem card_cells_le (ℓ M : ℕ) (S : Finset ℕ) (hS : S ⊆ range (2 ^ ℓ)) :
    (((range (M ^ 2)).filter fun D => Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ ∈ S).card : ℝ) ≤
      S.card * M * (M + 1) / 2 ^ ℓ + 2 * ((M + 2 ^ ℓ) * (ℓ + 2) ^ 2) := by
  have hQ : 0 < 2 ^ ℓ := by positivity
  have h4 : (4 : ℕ) ^ ℓ = (2 ^ ℓ) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hdisc := card_cells_le_disc (2 ^ ℓ) M hQ S hS
  simp_rw [h4]
  have hsum := sum_abs_blockDisc_le ℓ M
  have hb : ∑ k ∈ S, (|blockDisc (2 ^ ℓ) M (k + 1)| + |blockDisc (2 ^ ℓ) M k|) ≤
      2 * ∑ k ∈ range (2 ^ ℓ + 1), |blockDisc (2 ^ ℓ) M k| := by
    rw [Finset.sum_add_distrib, two_mul]
    refine add_le_add ?_ ?_
    · calc ∑ k ∈ S, |blockDisc (2 ^ ℓ) M (k + 1)|
          ≤ ∑ k ∈ range (2 ^ ℓ), |blockDisc (2 ^ ℓ) M (k + 1)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hS
              fun i _ _ => abs_nonneg (blockDisc (2 ^ ℓ) M (i + 1))
        _ ≤ ∑ k ∈ range (2 ^ ℓ), |blockDisc (2 ^ ℓ) M (k + 1)| + |blockDisc (2 ^ ℓ) M 0| :=
            le_add_of_nonneg_right (abs_nonneg _)
        _ = _ := (Finset.sum_range_succ' (fun k => |blockDisc (2 ^ ℓ) M k|) (2 ^ ℓ)).symm
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (hS.trans (Finset.range_subset_range.mpr (Nat.le_succ _)))
        fun i _ _ => abs_nonneg (blockDisc (2 ^ ℓ) M i)
  have hQ2 : (0 : ℝ) < ((2 : ℝ) ^ ℓ) ^ 2 := by positivity
  refine hdisc.trans ?_
  push_cast
  gcongr
  rw [div_le_iff₀ hQ2]
  nlinarith

open Classical in
/-- The `11`-free `ℓ`-bit words. -/
noncomputable def freeWords (ℓ : ℕ) : Finset ℕ :=
  (range (2 ^ ℓ)).filter fun k => ∀ i, i + 1 < ℓ → ¬ (k.testBit i ∧ k.testBit (i + 1))

open Classical in
/-- **The `11`-free count**, unconditionally. -/
theorem prefixFree_card_le (ℓ M : ℕ) :
    (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      Nat.fib (ℓ + 2) * M * (M + 1) / 2 ^ ℓ + 2 * ((M + 2 ^ ℓ) * (ℓ + 2) ^ 2) := by
  classical
  have hset : ((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)) =
      (range (M ^ 2)).filter fun D => Nat.sqrt (D * 4 ^ ℓ) % 2 ^ ℓ ∈ freeWords ℓ := by
    refine Finset.filter_congr fun D _ => ?_
    rw [prefixFree_iff_word]
    simp only [freeWords, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Nat.mod_lt _ (by positivity), h⟩, fun h => h.2⟩
  have hcard : (freeWords ℓ).card = Nat.fib (ℓ + 2) := by
    unfold freeWords; convert card_free_words ℓ
  rw [hset]
  have := card_cells_le ℓ M (freeWords ℓ) (Finset.filter_subset _ _)
  rwa [hcard] at this

lemma fib_add_seven_le (m : ℕ) : Nat.fib (m + 7) ≤ 7 * Nat.fib (m + 3) := by
  have e2 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
  have e3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have e4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  have e5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  have e6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have e7 : Nat.fib (m + 7) = Nat.fib (m + 5) + Nat.fib (m + 6) := Nat.fib_add_two
  have hm : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (Nat.le_succ m)
  omega

lemma fib_four_mul_add_six_le (k : ℕ) : Nat.fib (4 * k + 6) ≤ 8 * 7 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := fib_add_seven_le (4 * k + 3)
    rw [show 4 * (k + 1) + 6 = 4 * k + 3 + 7 by ring, pow_succ]
    rw [show 4 * k + 3 + 3 = 4 * k + 6 by ring] at this
    nlinarith

lemma sqrt_succ_facts (X : ℕ) (hX : 1 ≤ X) :
    X ≤ (Nat.sqrt X + 1) ^ 2 ∧ (Nat.sqrt X + 1) * (Nat.sqrt X + 1 + 1) ≤ 6 * X := by
  have h1 := Nat.lt_succ_sqrt X
  have h2 := Nat.sqrt_le X
  have h3 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
  constructor
  · rw [sq]; exact h1.le
  · nlinarith

/-- **DRAFT (the sharp value of the exponent is about `0.766`).**  Unconditionally, the non-square
`D < X` whose `√D` has no `11` in its first `¾ log₂ X` binary digits number `O(X^(25/32))`.
Compare `deepPrefixNonsquare_of_xiao` (same depth, exponent `13/16`, conditional on two cited
hypotheses) and `deepPrefix_seventeen_twentieths` (depth `½ log₂ X`, exponent `7/8`). -/
theorem deepPrefixNonsquare_block :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 3 / 4) (25 / 32) := by
  classical
  -- constants: main term `C₁ 2^(50 n)`, error `C₂ 2^(50 n)`, with `n = log₂ X / 64`
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, C = 48 * 7 ^ 11 * 2 ^ 64 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C : ℝ, C = 2 * 2 ^ 48 * 2401 := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  refine ⟨C₁ + C₂, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  set L := Nat.log 2 X
  set ℓ := L * 3 / 4
  set n := L / 64
  have hL1 : 64 * n ≤ L := by omega
  have hL2 : L < 64 * (n + 1) := by omega
  have hℓ1 : 48 * n ≤ ℓ := by omega
  have hℓ2 : ℓ + 2 ≤ 48 * n + 49 := by omega
  have hℓ3 : ℓ ≤ 48 * n + 47 := by omega
  have hXlow : 2 ^ (64 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) hL1).trans (Nat.pow_log_le_self 2 hX0)
  have hXhigh : X < 2 ^ (64 * n + 64) :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  set s := Nat.sqrt X
  set M := s + 1
  have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsX : s * s ≤ X := Nat.sqrt_le X
  have hXM : X ≤ M ^ 2 := (sqrt_succ_facts X (by omega)).1
  have hMM : M * (M + 1) ≤ 6 * X := (sqrt_succ_facts X (by omega)).2
  have hsM : M ≤ 2 ^ (32 * n + 32) := by
    have : s < 2 ^ (32 * n + 32) := by
      by_contra hc
      push_neg at hc
      have h2 := Nat.mul_le_mul hc hc
      rw [← pow_add, show 32 * n + 32 + (32 * n + 32) = 64 * n + 64 by ring] at h2
      omega
    omega
  -- the count, through `prefixFree_card_le`
  have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
      (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
  have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans
    (prefixFree_card_le ℓ M)
  -- main term
  have hfib : Nat.fib (ℓ + 2) ≤ 8 * 7 ^ (12 * n + 11) :=
    (Nat.fib_mono (by omega : ℓ + 2 ≤ 4 * (12 * n + 11) + 6)).trans
      (fib_four_mul_add_six_le _)
  have hfibR : (Nat.fib (ℓ + 2) : ℝ) ≤ 8 * 7 ^ 11 * ((7 : ℝ) ^ 12) ^ n := by
    have := Nat.cast_le (α := ℝ).mpr hfib
    push_cast at this
    calc (Nat.fib (ℓ + 2) : ℝ) ≤ 8 * 7 ^ (12 * n + 11) := this
      _ = 8 * 7 ^ 11 * ((7 : ℝ) ^ 12) ^ n := by rw [← pow_mul, pow_add]; ring
  have hMMR : (M : ℝ) * (M + 1) ≤ 6 * 2 ^ 64 * ((2 : ℝ) ^ 64) ^ n := by
    have h1 := Nat.cast_le (α := ℝ).mpr hMM
    have h2 := Nat.cast_le (α := ℝ).mpr hXhigh.le
    push_cast at h1 h2
    calc (M : ℝ) * (M + 1) ≤ 6 * X := h1
      _ ≤ 6 * 2 ^ (64 * n + 64) := by linarith
      _ = 6 * 2 ^ 64 * ((2 : ℝ) ^ 64) ^ n := by rw [← pow_mul, pow_add]; ring
  have h7 : (7 : ℝ) ^ 12 * 2 ^ 64 ≤ 2 ^ 98 := by norm_num
  have hmain : (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) / 2 ^ ℓ ≤ C₁ * (2 : ℝ) ^ (50 * n) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ (48 * n) ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ1
    have hprod : ((7 : ℝ) ^ 12) ^ n * ((2 : ℝ) ^ 64) ^ n ≤ (2 : ℝ) ^ (50 * n) * 2 ^ (48 * n) := by
      rw [← mul_pow, ← pow_add, show 50 * n + 48 * n = 98 * n by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h7 n
    calc (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) = (Nat.fib (ℓ + 2) : ℝ) * (M * (M + 1)) := by ring
      _ ≤ (8 * 7 ^ 11 * ((7 : ℝ) ^ 12) ^ n) * (6 * 2 ^ 64 * ((2 : ℝ) ^ 64) ^ n) :=
          mul_le_mul hfibR hMMR (by positivity) (by positivity)
      _ = C₁ * (((7 : ℝ) ^ 12) ^ n * ((2 : ℝ) ^ 64) ^ n) := by rw [hC₁]; ring
      _ ≤ C₁ * ((2 : ℝ) ^ (50 * n) * 2 ^ (48 * n)) := mul_le_mul_of_nonneg_left hprod hC₁0
      _ ≤ C₁ * (2 : ℝ) ^ (50 * n) * 2 ^ ℓ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  -- error term
  have herr : 2 * (((M : ℝ) + 2 ^ ℓ) * ((ℓ : ℝ) + 2) ^ 2) ≤ C₂ * (2 : ℝ) ^ (50 * n) := by
    have hM : (M : ℝ) ≤ 2 ^ (32 * n + 32) := by exact_mod_cast hsM
    have hQ : (2 : ℝ) ^ ℓ ≤ 2 ^ (48 * n + 47) := pow_le_pow_right₀ (by norm_num) hℓ3
    have ha : (2 : ℝ) ^ (32 * n + 32) ≤ 2 ^ (48 * n + 47) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hb : (2 : ℝ) ^ (48 * n + 47) = 2 ^ 47 * 2 ^ (48 * n) := by rw [pow_add]; ring
    have hsum : (M : ℝ) + 2 ^ ℓ ≤ 2 ^ 48 * 2 ^ (48 * n) := by
      calc (M : ℝ) + 2 ^ ℓ ≤ 2 ^ (48 * n + 47) + 2 ^ (48 * n + 47) := by linarith
        _ = 2 ^ 48 * 2 ^ (48 * n) := by rw [hb]; ring
    have hn : ((n : ℝ) + 1) ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have hpoly : ((ℓ : ℝ) + 2) ^ 2 ≤ 2401 * (2 : ℝ) ^ (2 * n) := by
      have h1 : (ℓ : ℝ) + 2 ≤ 49 * ((n : ℝ) + 1) := by
        have : ℓ + 2 ≤ 49 * (n + 1) := by omega
        exact_mod_cast this
      have h2 : (2 : ℝ) ^ (2 * n) = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h2]
      have h0 : (0 : ℝ) ≤ (ℓ : ℝ) + 2 := by positivity
      calc ((ℓ : ℝ) + 2) ^ 2 ≤ (49 * ((n : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ ≤ (49 * 2 ^ n) ^ 2 := by gcongr
        _ = _ := by ring
    calc 2 * (((M : ℝ) + 2 ^ ℓ) * ((ℓ : ℝ) + 2) ^ 2)
        ≤ 2 * ((2 ^ 48 * 2 ^ (48 * n)) * (2401 * (2 : ℝ) ^ (2 * n))) := by
          gcongr
      _ = C₂ * 2 ^ (50 * n) := by
          rw [hC₂, show 50 * n = 48 * n + 2 * n by ring, pow_add]; ring
  -- `2^(50 n) ≤ X^(25/32)`
  have hscale : (2 : ℝ) ^ (50 * n) ≤ (X : ℝ) ^ (25 / 32 : ℝ) := by
    have h1 : (2 : ℝ) ^ (50 * n) = (((2 : ℝ) ^ (64 * n)) ^ (25 / 32 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXlow) (by norm_num)
  change (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
    (C₁ + C₂) * (X : ℝ) ^ (25 / 32 : ℝ)
  have hcount' : (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card
      : ℝ) ≤ (Nat.fib (ℓ + 2) : ℝ) * M * (M + 1) / 2 ^ ℓ + 2 * (((M : ℝ) + 2 ^ ℓ) * ((ℓ : ℝ) + 2) ^ 2) :=
    hcount
  calc _ ≤ _ := hcount'
    _ ≤ C₁ * (2 : ℝ) ^ (50 * n) + C₂ * (2 : ℝ) ^ (50 * n) := add_le_add hmain herr
    _ = (C₁ + C₂) * (2 : ℝ) ^ (50 * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

/-! ### Beyond `0.766`: the shape of the `11`-free set -/

/-- **Node, proved for every `β ≥ log₂(2/φ) ≈ 0.306`** (from `FibbinaryGeomSum` by
`fibbinaryAPDiscrepancy_of_geomSum`; instances `FibbinaryGeom.fibbinaryAPDiscrepancy_third`,
`FibbinaryGeom.fibbinaryAPDiscrepancy_five_sixteenths`).  Along the `11`-free cells the progression discrepancies
are small: `∑_{k ∈ free} (|E(k)| + |E(k+1)|) ≤ C · fib(ℓ+2) · M^β · (ℓ+2)²`, scaled by `Q²`.

First conjectured for every `β > 1 - log₂ φ ≈ 0.3058`; proved at `β ≥ 1 - log₂ φ`.  Heuristic: `E(k)` is the
discrepancy of `{2km/Q}`, `m < M`, of size about `M/b` when `2k/Q` lies within `1/(bM)` of a
rational `a/b`, and `O(log)` otherwise.  The `11`-free `k/Q` fill a Cantor set of dimension
`log₂ φ`; the rationals `a/b` inside it (fibbinary periodic expansions, e.g. `0, 1/3, 1/7`) each
carry mass `(1/(bM))^(log₂ φ)` within `1/(bM)`, contributing `M^(1 - log₂ φ) b^(-1-log₂ φ)`,
summable over `b`.  Numerics (exact integer sums, `ℓ = 14`, `M = 64 … 1024`): the ratio to
`fib(ℓ+2) M^0.3058` is `1.24, 1.32, 1.37, 1.40, 1.41`, flattening.  Control: the same sum over
all `k < Q` grows like `Q`, not like `fib(ℓ+2)`. -/
def FibbinaryAPDiscrepancy (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ℓ M : ℕ, 1 ≤ M →
    ∑ k ∈ freeWords ℓ, (|blockDisc (2 ^ ℓ) M (k + 1)| + |blockDisc (2 ^ ℓ) M k|) ≤
      C * ((2 : ℝ) ^ ℓ) ^ 2 * (Nat.fib (ℓ + 2) * (M : ℝ) ^ β + M) * (ℓ + 2) ^ 2

/-- **Node, level 2 in pure form: proved** for every `β ≥ log₂(2/φ)`
(`FibbinaryGeom.fibbinaryGeomSum_of_le`, lap 2).  The Fourier majorant of
`FibbinaryAPDiscrepancy`: geometric sums `G_M(2hk) = ∑_{m<M} e(-2hkm/Q)` weighted by the
sawtooth coefficients, summed along the `11`-free `k` (and `k + 1`).  No `√D` is left: it is a
statement about the fibbinary set and rational approximation of `2k/Q`.  Numerics
(`ℓ = 10, 12`, `M = 64 … 512`): the `k`-half of the sum is `≈ 4 … 5 · Q · fib(ℓ+2) · M^0.306`
with a slow logarithmic drift. -/
def FibbinaryGeomSum (β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ℓ M : ℕ, 1 ≤ M →
    ∑ k ∈ freeWords ℓ, ∑ h ∈ (range (2 ^ ℓ)).erase 0,
        ((2 ^ ℓ : ℕ) : ℝ) / (4 * (min h (2 ^ ℓ - h) : ℕ)) *
          (‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ +
            ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖) ≤
      C * (2 : ℝ) ^ ℓ * (Nat.fib (ℓ + 2) * (M : ℝ) ^ β + M) * (ℓ + 2) ^ 2

lemma fib_add_two_le_two_pow (ℓ : ℕ) : Nat.fib (ℓ + 2) ≤ 2 ^ ℓ := by
  induction ℓ using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      have e : Nat.fib (n + 1 + 1 + 2) = Nat.fib (n + 2) + Nat.fib (n + 1 + 2) := Nat.fib_add_two
      rw [e]
      have : 2 ^ (n + 1 + 1) = 2 ^ n * 4 := by rw [pow_succ, pow_succ]; ring
      have : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega

/-- **The reduction is proved**: the pure fibbinary statement implies the progression bound. -/
theorem fibbinaryAPDiscrepancy_of_geomSum {β : ℝ} (h : FibbinaryGeomSum β) :
    FibbinaryAPDiscrepancy β := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0 + 1, fun ℓ M hM => ?_⟩
  set Q := 2 ^ ℓ with hQdef
  have hQ : 0 < Q := by positivity
  have hQR : (Q : ℝ) = (2 : ℝ) ^ ℓ := by simp [hQdef]
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set F := freeWords ℓ
  have hFcard : (F.card : ℝ) ≤ Q := by
    have h1 : F.card = Nat.fib (ℓ + 2) := by
      simp only [F]; unfold freeWords; convert card_free_words ℓ
    rw [h1]; exact_mod_cast fib_add_two_le_two_pow ℓ
  have hpt : ∀ k ∈ F, |blockDisc Q M (k + 1)| + |blockDisc Q M k| ≤
      Q * ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          (‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / Q)‖ +
            ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖) + M * Q := by
    intro k _
    have a := abs_blockDisc_le Q M (k + 1) hQ
    have b := abs_blockDisc_le Q M k hQ
    have e : ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          (‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / Q)‖ +
            ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖) =
        ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          ‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / Q)‖ +
        ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun h _ => by ring
    rw [e]; nlinarith
  have hsum : ∑ k ∈ F, (|blockDisc Q M (k + 1)| + |blockDisc Q M k|) ≤
      Q * ∑ k ∈ F, ∑ h ∈ (range Q).erase 0, (Q : ℝ) / (4 * (min h (Q - h) : ℕ)) *
          (‖∑ m ∈ range M, ee (-((2 * h * (k + 1) : ℕ) : ℝ) * m / Q)‖ +
            ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / Q)‖) + F.card * (M * Q) := by
    refine (Finset.sum_le_sum hpt).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hG := hC ℓ M hM
  rw [← hQdef] at hG
  rw [← hQR] at hG ⊢
  have hfib0 : (0 : ℝ) ≤ Nat.fib (ℓ + 2) * (M : ℝ) ^ β := by positivity
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL : (1 : ℝ) ≤ ((ℓ : ℝ) + 2) ^ 2 := by nlinarith [(by positivity : (0 : ℝ) ≤ ℓ)]
  set W := (Nat.fib (ℓ + 2) * (M : ℝ) ^ β + M) * ((ℓ : ℝ) + 2) ^ 2
  have hW : (M : ℝ) ≤ W := by simp only [W]; nlinarith
  have hW0 : 0 ≤ W := by linarith
  have hCW : C * Q * W ≤ max C 0 * Q * W := by
    apply mul_le_mul_of_nonneg_right _ hW0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0.le
  calc _ ≤ Q * (C * Q * W) + F.card * (M * Q) := by
        refine hsum.trans (add_le_add ?_ le_rfl)
        refine mul_le_mul_of_nonneg_left ?_ hQ0.le
        calc _ ≤ _ := hG
          _ = C * Q * W := by simp only [W]; ring
    _ ≤ Q * (max C 0 * Q * W) + Q * (W * Q) := by
        gcongr
    _ = (max C 0 + 1) * (Q : ℝ) ^ 2 * W := by ring
    _ = _ := by simp only [W]; ring

-- `deepPrefixNonsquare_of_fibbinary` (the edge from the node at `β = 1/3` to
-- `DeepPrefixNonsquare (⅘ log₂ X) (19/25)`) is proved in `FibbinaryGeom.lean`, which has the
-- bookkeeping lemmas; its full name stays `BlockDiscrepancy.deepPrefixNonsquare_of_fibbinary`.

/-- **Open node, level 3 (conjectural): Poisson-size error per `11`-free cell.**  The cell
errors themselves, not the progressions: `|E(k+1) - E(k)|` is the deviation of the count of
cell `k` from its mean `≈ M²/Q`.  Numerics (`ℓ = 10 … 14`, `M = 256 … 1024`, exact):
`∑_{k ∈ free, k ≠ 0} |E(k+1) - E(k)| / fib(ℓ+2) ≈ 0.4 … 0.7 · √(M²/Q)`, Poisson size, while
`∑ |E(k)| + |E(k+1)|` is 2 to 5 times larger.  `k = 0` is excluded: the squares sit there.
It would carry the count to depth `log₂ X` with exponent near `log₂ φ ≈ 0.694`.  Deep: it is
equidistribution of `√D` in a fractal union of cells at scale `1/Q`, `Q` up to `X^(1-ε)`. -/
def FibbinaryCellPoisson (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ ℓ M : ℕ, 1 ≤ M →
    ∑ k ∈ (freeWords ℓ).erase 0, |blockDisc (2 ^ ℓ) M (k + 1) - blockDisc (2 ^ ℓ) M k| ≤
      C * ((2 : ℝ) ^ ℓ) ^ 2 *
        (Nat.fib (ℓ + 2) * (M / Real.sqrt (2 ^ ℓ) + 1) + M) * (M : ℝ) ^ δ

end NormalNumbers.BorelClass.BlockDiscrepancy
