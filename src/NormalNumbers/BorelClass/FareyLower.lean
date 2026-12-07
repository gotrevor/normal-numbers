/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FareyCell

/-!
# The matching lower bound for the `11`-free prefixes of `√D`

Lane D, lap 4.

`FareyCell.prefixFree_card_le_farey` bounds `#{D < M² : first ℓ digits of √D are 11-free}` above
by the random-model count `F M²/2^ℓ` (`F = fib (ℓ+2)`) times `(ℓ+1)²`.  This file runs the same
machinery with the trapezoid **minorant** (`CellSieve.smooth_le_card_cell`) on the blocks
`M ≤ m < 2M`.  There a grid point `(k, m)` (`k ∈ F`) whose residue `(A_k - 2km) mod Q` is below
`2M ≤ 2m` always carries a `D`: `ρ(n) = Q y + B < 2mQ ≤ 2n` for `n = mQ + k`, so the interval
`[n², (n+1)²)` holds a multiple `D Q²` of `Q²` (`gridCountHi_le_card_prefixFree`).

The error of the minorant is the same weighted sum of geometric sums as for the majorant, bounded
through `FareyCell.gridErr_le_nearPairs` and the Farey-packing crux `FareyCell.nearPairs_le`.
For a lower bound the factor `(ℓ+1)²` must sit on a term smaller than the main term, so the dyadic
bound is re-run keeping the balance factor `(2/φ)^(2p-ℓ)` instead of rounding it up to
`4^p/2^ℓ + 1` (`dyadic_sum_le_sharp`).  The error is then
`C F (ℓ+1)² ((2/φ)^(2p+2-ℓ) + 1)` against the main term `F 4^p/2^ℓ`: a ratio
`≈ (ℓ+1)² (φ^(ℓ-2p) + 2^(ℓ-2p))`, small as soon as `2p - ℓ ≫ log ℓ`.
-/

namespace NormalNumbers.BorelClass.FareyLower

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom
  NormalNumbers.BorelClass.FareyCell

/-! ### The dyadic sum, keeping the balance factor -/

open Real in
/-- `FareyCell.dyadic_term_le` with the balance factor `4^p φ^ℓ / (φ^(2p) 2^ℓ)` kept. -/
theorem dyadic_term_le_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p c J : ℕ, p + 1 ≤ ℓ → c < ℓ → J ≤ p →
    wtMax ℓ p c * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1))) ≤
      C * Nat.fib (ℓ + 2) *
        ((4 : ℝ) ^ p * goldenRatio ^ ℓ / (goldenRatio ^ (2 * p) * 2 ^ ℓ) + 1) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := nearPairs_le
  refine ⟨4 * C₀, by positivity, fun ℓ p c J hpℓ hcℓ hJp => ?_⟩
  set J' := min J (ℓ - c - 1) with hJ'
  have hN := hC₀ ℓ (c + 1) J' (by omega)
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set W := wtMax ℓ p c with hWdef
  have hW0 : 0 ≤ W := by unfold W wtMax; exact le_min (by positivity) (by positivity)
  have hW1 : W * 2 ^ ℓ ≤ 2 * 2 ^ p := by
    have := min_le_left (2 * 2 ^ p / (2 : ℝ) ^ ℓ) ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c))
    rw [← le_div_iff₀ (by positivity)]; exact this
  have hW2 : W * 2 ^ (2 + p + 2 * c) ≤ 2 ^ ℓ := by
    have h' : W ≤ (2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h'
    have e : (4 : ℝ) * 2 ^ p * 4 ^ c = 2 ^ (2 + p + 2 * c) := by
      rw [pow_add, pow_add, pow_mul]; norm_num
    rwa [e] at h'
  obtain ⟨hX, hY⟩ := dyadic_core ℓ p c J W hW0 hW1 hW2 hJp hcℓ
  rw [← hJ'] at hX hY
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  set B : ℝ := (4 : ℝ) ^ p * goldenRatio ^ ℓ / (goldenRatio ^ (2 * p) * 2 ^ ℓ) with hB
  have hB0 : 0 ≤ B := by positivity
  set V : ℝ := B + 1 with hV
  have hXd : W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J')) ≤ 2 := by
    rw [show W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J')) = W * 2 ^ J * 2 ^ (c + 1) / 2 ^ J' by ring,
      div_le_iff₀ (by positivity)]
    exact hX
  have hYd : W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) ≤ 2 * V := by
    have hden : 0 < goldenRatio ^ J' * (goldenRatio ^ (2 * p) * 2 ^ ℓ) := by positivity
    have step : W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) ≤ 2 * B := by
      rw [show W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) =
          W * 2 ^ J * goldenRatio ^ (c + 1) * (goldenRatio ^ (2 * p) * 2 ^ ℓ) /
            (goldenRatio ^ J' * (goldenRatio ^ (2 * p) * 2 ^ ℓ)) by
          field_simp]
      rw [div_le_iff₀ hden]
      refine hY.trans (le_of_eq ?_)
      rw [hB]
      field_simp
    rw [hV]; linarith
  calc W * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) J')
      ≤ W * (2 ^ J * (C₀ * F * (goldenRatio ^ (c + 1) / goldenRatio ^ J' +
          2 ^ (c + 1) / 2 ^ J'))) := by gcongr
    _ = C₀ * F * (W * (2 ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J')) +
          W * (2 ^ J * (2 ^ (c + 1) / 2 ^ J'))) := by ring
    _ ≤ C₀ * F * (2 * V + 2) := by gcongr
    _ ≤ 4 * C₀ * F * V := by
        have : 0 ≤ C₀ * F := by positivity
        nlinarith

open Real in
/-- **The dyadic sum, sharp form**: `C F (ℓ+1)² ((2/φ)^(2p-ℓ) + 1)`. -/
theorem dyadic_sum_le_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p : ℕ, p + 1 ≤ ℓ →
    2 * ∑ c ∈ range ℓ, wtMax ℓ p c *
        ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) ≤
      C * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 *
        ((4 : ℝ) ^ p * goldenRatio ^ ℓ / (goldenRatio ^ (2 * p) * 2 ^ ℓ) + 1) := by
  obtain ⟨C, hC0, hC⟩ := dyadic_term_le_sharp
  refine ⟨2 * C, by positivity, fun ℓ p hpℓ => ?_⟩
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ)
  set V : ℝ := (4 : ℝ) ^ p * goldenRatio ^ ℓ / (goldenRatio ^ (2 * p) * 2 ^ ℓ) + 1
  have hF0 : 0 ≤ F := by positivity
  have hV0 : 0 ≤ V := by have := goldenRatio_pos; positivity
  have hsum : ∑ c ∈ range ℓ, wtMax ℓ p c *
      ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) ≤
      ∑ c ∈ range ℓ, ∑ J ∈ range (p + 1), C * F * V := by
    refine Finset.sum_le_sum fun c hc => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun J hJ =>
      hC ℓ p c J hpℓ (Finset.mem_range.mp hc) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))
  have hcount : ∑ c ∈ range ℓ, ∑ J ∈ range (p + 1), C * F * V = ℓ * (p + 1) * (C * F * V) := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hlp : (ℓ : ℝ) * (p + 1) ≤ (ℓ + 1) ^ 2 := by
    have : (p : ℝ) + 1 ≤ ℓ := by exact_mod_cast hpℓ
    nlinarith
  have hCFV : 0 ≤ C * F * V := by positivity
  calc 2 * ∑ c ∈ range ℓ, wtMax ℓ p c *
        ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1))
      ≤ 2 * (ℓ * (p + 1) * (C * F * V)) := by rw [← hcount]; gcongr
    _ ≤ 2 * ((ℓ + 1) ^ 2 * (C * F * V)) := by gcongr
    _ = 2 * C * F * (ℓ + 1) ^ 2 * V := by ring

/-! ### From grid points to `√D`: the upper blocks always carry a `D` -/

/-- Grid points `(k, m')`, `k ∈ freeWords ℓ`, `m' < M`, in block `m = M + m'`, with residue
`(A_k - 2km) mod Q < L`. -/
noncomputable def gridCountHi (ℓ M L : ℕ) : ℕ :=
  ((freeWords ℓ ×ˢ range M).filter fun a =>
    (gridA (2 ^ ℓ) a.1 - 2 * a.1 * (M + a.2)) % (2 ^ ℓ : ℤ) < L).card

open Classical in
/-- **The reverse reduction.**  A grid point `(k, m')` of the upper blocks with residue below
`2M` carries the `D = ⌈n²/Q²⌉`, `n = (M + m') Q + k`: then `⌊Q √D⌋ = n`, so the first `ℓ` digits
of `√D` are the word `k`, and `D < 4M²`.  Distinct grid points give distinct `n`, hence distinct
`D`. -/
theorem gridCountHi_le_card_prefixFree (ℓ M : ℕ) :
    gridCountHi ℓ M (2 * M) ≤
      ((range (4 * M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ ℓ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQZ' : ((Q : ℕ) : ℤ) = (2 : ℤ) ^ ℓ := by rw [hQ]; push_cast; ring
  have h4 : (4 : ℕ) ^ ℓ = Q ^ 2 := by rw [hQ, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hQ2 : 0 < Q ^ 2 := by positivity
  set S := (freeWords ℓ ×ˢ range M).filter (fun a : ℕ × ℕ =>
      (gridA Q a.1 - 2 * a.1 * (M + a.2)) % (Q : ℤ) < 2 * M) with hS
  set f : ℕ × ℕ → ℕ := fun a => (((M + a.2) * Q + a.1) ^ 2 + Q ^ 2 - 1) / Q ^ 2 with hf
  have key : ∀ a ∈ S, ((M + a.2) * Q + a.1) ^ 2 ≤ f a * Q ^ 2 ∧
      f a * Q ^ 2 < ((M + a.2) * Q + a.1 + 1) ^ 2 := by
    intro a ha
    obtain ⟨hA, hy⟩ := Finset.mem_filter.mp ha
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hA
    obtain ⟨n, hn⟩ : ∃ n, n = (M + a.2) * Q + a.1 := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D, D = f a := ⟨_, rfl⟩
    rw [← hn, ← hD]
    have d1 : D * Q ^ 2 ≤ n ^ 2 + Q ^ 2 - 1 := by
      rw [hD, hf]; dsimp only; rw [← hn]; exact Nat.div_mul_le_self _ _
    have d2 : n ^ 2 + Q ^ 2 - 1 < D * Q ^ 2 + Q ^ 2 := by
      rw [hD, hf]; dsimp only; rw [← hn]; exact Nat.lt_div_mul_add hQ2
    have e1 : n ^ 2 ≤ D * Q ^ 2 := by omega
    have e2 : D * Q ^ 2 < n ^ 2 + Q ^ 2 := by omega
    refine ⟨e1, ?_⟩
    have hrho := rho_block Q (M + a.2) a.1 hQ0
    rw [← hn] at hrho
    have ht : (-((n : ℤ) ^ 2)) % ((Q : ℤ) ^ 2) = (D : ℤ) * Q ^ 2 - n ^ 2 := by
      have a1 : ((n ^ 2 : ℕ) : ℤ) ≤ ((D * Q ^ 2 : ℕ) : ℤ) := by exact_mod_cast e1
      have a2 : ((D * Q ^ 2 : ℕ) : ℤ) < ((n ^ 2 + Q ^ 2 : ℕ) : ℤ) := by exact_mod_cast e2
      push_cast at a1 a2
      rw [show -((n : ℤ) ^ 2) = ((D : ℤ) * Q ^ 2 - n ^ 2) + (-(D : ℤ)) * Q ^ 2 by ring,
        Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by linarith) (by linarith)
    unfold rho at hrho
    rw [ht] at hrho
    have hrhoZ : (D : ℤ) * Q ^ 2 - n ^ 2 =
        Q * ((((-((a.1 : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q - 2 * a.1 * ((M : ℤ) + a.2)) % Q) +
          ((-((a.1 : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) % Q := by
      have := hrho
      push_cast at this ⊢
      exact_mod_cast this
    set y : ℤ := (gridA Q a.1 - 2 * a.1 * (M + a.2)) % (Q : ℤ) with hydef
    have hyeq : y = (((-((a.1 : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) / Q - 2 * a.1 * ((M : ℤ) + a.2)) % Q := by
      rw [hydef, gridA]
    rw [← hyeq] at hrhoZ
    have hB : ((-((a.1 : ℤ) ^ 2)) % ((Q : ℤ) ^ 2)) % Q < Q :=
      Int.emod_lt_of_pos _ (by exact_mod_cast hQ0)
    have hy' : y ≤ 2 * M - 1 := by have : y < 2 * M := hy; omega
    have hnMQ : ((M : ℤ) * Q) ≤ n := by
      have : M * Q ≤ n := by rw [hn]; nlinarith
      exact_mod_cast this
    have hQZ : (0 : ℤ) < Q := by exact_mod_cast hQ0
    have hlt : (D : ℤ) * Q ^ 2 < ((n : ℤ) + 1) ^ 2 := by
      have : (Q : ℤ) * y ≤ Q * (2 * M - 1) := mul_le_mul_of_nonneg_left hy' hQZ.le
      nlinarith
    exact_mod_cast hlt
  have hsq : ∀ a ∈ S, Nat.sqrt (f a * Q ^ 2) = (M + a.2) * Q + a.1 := fun a ha =>
    (Nat.eq_sqrt'.mpr (key a ha)).symm
  have hmaps : ∀ a ∈ S, f a ∈ (range (4 * M ^ 2)).filter (fun D : ℕ =>
      PrefixFree ℓ (Real.sqrt D)) := by
    intro a ha
    obtain ⟨k1, k2⟩ := key a ha
    obtain ⟨hA, -⟩ := Finset.mem_filter.mp ha
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hA
    have hkQ : a.1 < Q := by rw [hQ]; exact (mem_freeWords.mp hk).1
    have hm' := Finset.mem_range.mp hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have hn1 : (M + a.2) * Q + a.1 + 1 ≤ 2 * M * Q := by nlinarith
      have : f a * Q ^ 2 < (2 * M * Q) ^ 2 :=
        lt_of_lt_of_le k2 (Nat.pow_le_pow_left hn1 2)
      have : f a * Q ^ 2 < (4 * M ^ 2) * Q ^ 2 := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
    · rw [prefixFree_iff_word, h4, hsq a ha]
      have : ((M + a.2) * Q + a.1) % Q = a.1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hkQ]
      rw [← hQ, this]
      exact (mem_freeWords.mp hk).2
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have h1 := hsq a ha
    have h2 := hsq b hb
    rw [show f a = f b from hab] at h1
    rw [h1] at h2
    obtain ⟨hA, -⟩ := Finset.mem_filter.mp ha
    obtain ⟨hB, -⟩ := Finset.mem_filter.mp hb
    have hka : a.1 < Q := by rw [hQ]; exact (mem_freeWords.mp (Finset.mem_product.mp hA).1).1
    have hkb : b.1 < Q := by rw [hQ]; exact (mem_freeWords.mp (Finset.mem_product.mp hB).1).1
    have hmod : a.1 = b.1 := by
      have := congrArg (· % Q) h2
      simp only [Nat.add_mod, Nat.mul_mod_left, zero_add,
        Nat.mod_eq_of_lt hka, Nat.mod_eq_of_lt hkb] at this
      exact this
    have hdiv : a.2 = b.2 := by
      rw [hmod] at h2
      have : (M + a.2) * Q = (M + b.2) * Q := by omega
      have := Nat.eq_of_mul_eq_mul_right hQ0 this
      omega
    exact Prod.ext hmod hdiv
  have := Finset.card_le_card_of_injOn f hmaps hinj
  unfold gridCountHi
  rw [← hQ, ← hQZ']
  exact this

/-! ### The trapezoid minorant -/

/-- **The trapezoid minorant on `ℤ/Q`**, upper blocks `2^p ≤ m < 2^(p+1)`, cell `[0, 2^(p+1))`,
ramps `2^p`.  Main term `4^p F / 2^ℓ`; the error is twice the majorant's weighted sum. -/
theorem gridCountHi_ge (ℓ p : ℕ) (hpℓ : p + 2 ≤ ℓ) :
    (2 : ℝ) ^ p * 2 ^ p * Nat.fib (ℓ + 2) / 2 ^ ℓ -
      2 * ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ (p + 1) h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range (2 ^ p), ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ ≤
      gridCountHi ℓ (2 ^ p) (2 * 2 ^ p) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (p + 1) := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc, Qc = 2 ^ (ℓ - (p + 1)) := ⟨_, rfl⟩
  have hRQ : Qc * P = 2 ^ ℓ := by rw [hQc, hP, ← pow_add]; congr 1; omega
  have hPM : P = M + M := by rw [hP, hM, pow_succ]; ring
  have hM0 : 0 < M := by rw [hM]; positivity
  have hP0 : 0 < P := by omega
  have hQc0 : 0 < Qc := by rw [hQc]; positivity
  have hR0 : 0 < Qc * P := Nat.mul_pos hQc0 hP0
  have hQZ : (0 : ℤ) < 2 ^ ℓ := by positivity
  have hPMM : P - M = M := by omega
  rw [← hM]
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℕ), A = freeWords ℓ ×ˢ range M := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ × ℕ → ℕ,
      y = fun a => ((gridA (2 ^ ℓ) a.1 - 2 * a.1 * (M + a.2)) % (2 ^ ℓ : ℤ)).toNat := ⟨_, rfl⟩
  have hyZ : ∀ a : ℕ × ℕ, ((y a : ℕ) : ℤ) = (gridA (2 ^ ℓ) a.1 - 2 * a.1 * (M + a.2)) % (2 ^ ℓ : ℤ) := by
    intro a
    rw [hy]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ.ne')
  have hyR : ∀ a ∈ A, y a < Qc * P := by
    intro a _
    have h1 := Int.emod_lt_of_pos (gridA (2 ^ ℓ) a.1 - 2 * a.1 * (M + a.2)) hQZ
    rw [← hyZ a] at h1
    rw [hRQ]
    exact_mod_cast h1
  -- the cell `[0, P)` lies below `2M`
  have h1 : ((A.filter fun a => y a / P = 0).card : ℝ) ≤ gridCountHi ℓ M (2 * M) := by
    unfold gridCountHi
    rw [← hA]
    refine Nat.cast_le.mpr (Finset.card_le_card fun a ha => ?_)
    obtain ⟨haA, hay⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, ?_⟩
    have hlt : y a < P := by
      by_contra hc
      push_neg at hc
      have := Nat.div_pos hc hP0
      omega
    have : ((y a : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) := by exact_mod_cast (show y a < 2 * M by omega)
    rwa [hyZ a] at this
  have h2 := smooth_le_card_cell A y Qc P M 0 hQc0 hM0 (by omega) hyR
  have h3 := smooth_fourier A y Qc P M (P - M) hQc0 hP0 (0 : ℤ) 0
  have h3' : ((smooth A y (Qc * P) P M (P - M) 0 0 : ℝ) : ℂ) =
      ∑ h ∈ range (Qc * P), coef (Qc * P) M (P - M) 0 h * TT A y (Qc * P) h := by
    rw [h3]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [coef, Int.cast_zero, Nat.cast_zero, mul_zero, zero_div, neg_zero, ee_zero, mul_one]
  have hT0 : TT A y (Qc * P) 0 = (A.card : ℂ) := by
    simp [TT, ee_zero]
  have hc0 : coef (Qc * P) M (P - M) 0 0 = ((P - M : ℕ) : ℂ) / (Qc * P : ℕ) :=
    coef_zero (Qc * P) M (P - M) hR0 hM0 _
  have hsplit := Finset.add_sum_erase (range (Qc * P))
    (fun h => coef (Qc * P) M (P - M) 0 h * TT A y (Qc * P) h) (Finset.mem_range.mpr hR0)
  have hre : ((P - M : ℕ) : ℝ) * A.card / (Qc * P : ℕ) -
        ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) M (P - M) 0 h‖ * ‖TT A y (Qc * P) h‖ ≤
      smooth A y (Qc * P) P M (P - M) 0 0 := by
    have e1 : (smooth A y (Qc * P) P M (P - M) 0 0 : ℝ) =
        (((P - M : ℕ) : ℂ) / (Qc * P : ℕ) * (A.card : ℂ) +
          ∑ h ∈ (range (Qc * P)).erase 0, coef (Qc * P) M (P - M) 0 h * TT A y (Qc * P) h).re := by
      rw [← hc0, ← hT0]
      rw [hsplit, ← h3', Complex.ofReal_re]
    rw [e1, Complex.add_re]
    have e2 : (((P - M : ℕ) : ℂ) / (Qc * P : ℕ) * (A.card : ℂ)).re =
        ((P - M : ℕ) : ℝ) * A.card / (Qc * P : ℕ) := by
      rw [show (((P - M : ℕ) : ℂ) / (Qc * P : ℕ) * (A.card : ℂ)) =
        ((((P - M : ℕ) : ℝ) * A.card / (Qc * P : ℕ) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_re _
    rw [e2]
    have hn := (abs_le.mp (Complex.abs_re_le_norm (∑ h ∈ (range (Qc * P)).erase 0,
      coef (Qc * P) M (P - M) 0 h * TT A y (Qc * P) h))).1
    have hb : ‖∑ h ∈ (range (Qc * P)).erase 0, coef (Qc * P) M (P - M) 0 h * TT A y (Qc * P) h‖ ≤
        ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) M (P - M) 0 h‖ * ‖TT A y (Qc * P) h‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => le_of_eq (norm_mul _ _))
    linarith
  have hAcard : (A.card : ℝ) = Nat.fib (ℓ + 2) * M := by
    rw [hA, Finset.card_product, card_freeWords, card_range]; push_cast; ring
  have hRR : ((Qc * P : ℕ) : ℝ) = 2 ^ ℓ := by rw [hRQ]; push_cast; ring
  -- the weights: the ramps are half the cell, so twice the majorant's weight
  have hcw : ∀ h ∈ (range (Qc * P)).erase 0,
      ‖coef (Qc * P) M (P - M) 0 h‖ ≤ 2 * wt ℓ (p + 1) h := by
    intro h hh
    obtain ⟨hh0, hhR⟩ := Finset.mem_erase.mp hh
    have hb := norm_coef_le Qc P M (P - M) hQc0 hP0 hM0 (by omega) 0 h
      (Nat.pos_of_ne_zero hh0) (Finset.mem_range.mp hhR)
    unfold wt
    have e1 : (2 : ℝ) / (Qc : ℝ) = 2 * 2 ^ (p + 1) / (2 : ℝ) ^ ℓ := by
      rw [hQc, show (2 : ℝ) ^ ℓ = 2 ^ (ℓ - (p + 1)) * 2 ^ (p + 1) by
        rw [← pow_add]; congr 1; omega]
      push_cast
      field_simp
    have hmin : min h (Qc * P - h) = min h (2 ^ ℓ - h) := by rw [hRQ]
    have hMR : (M : ℝ) = 2 ^ p := by rw [hM]; push_cast; ring
    have e2 : ((Qc * P : ℕ) : ℝ) / (4 * (M : ℝ) * ((min h (Qc * P - h) : ℕ) : ℝ) ^ 2) =
        2 * ((2 : ℝ) ^ ℓ / (4 * 2 ^ (p + 1) * ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2)) := by
      rw [hmin, hRR, hMR, pow_succ]
      field_simp
      ring
    have ha0 : (0 : ℝ) ≤ 2 * 2 ^ (p + 1) / (2 : ℝ) ^ ℓ := by positivity
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    refine le_min ?_ (hb.2.trans_eq e2)
    calc ‖coef (Qc * P) M (P - M) 0 h‖ ≤ 2 / (Qc : ℝ) := hb.1.trans (min_le_left _ _)
      _ = 2 * 2 ^ (p + 1) / (2 : ℝ) ^ ℓ := e1
      _ ≤ 2 * (2 * 2 ^ (p + 1) / (2 : ℝ) ^ ℓ) := by linarith
  -- the exponential sums of the grid
  have hTw : ∀ h, ‖TT A y (Qc * P) h‖ ≤
      ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
    intro h
    unfold TT
    rw [hA, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    have hterm : ∀ m ∈ range M, ee ((h : ℝ) * y (k, m) / (Qc * P : ℕ)) =
        ee ((h : ℝ) * ((gridA (2 ^ ℓ) k : ℝ) - 2 * k * M) / (2 ^ ℓ : ℕ)) *
          ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) := by
      intro m _
      rw [← ee_add]
      obtain ⟨z, hz⟩ : ∃ z : ℤ, z = gridA (2 ^ ℓ) k - 2 * k * (M + m) := ⟨_, rfl⟩
      have hzmod := Int.emod_add_mul_ediv z (2 ^ ℓ)
      have hy' : ((y (k, m) : ℕ) : ℤ) = z % 2 ^ ℓ := by rw [hyZ, hz]
      have hyR' : ((y (k, m) : ℕ) : ℝ) = (z : ℝ) - 2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ) := by
        have : ((y (k, m) : ℕ) : ℤ) = z - 2 ^ ℓ * (z / 2 ^ ℓ) := by rw [hy']; linarith
        exact_mod_cast this
      have hzR : (z : ℝ) = ((gridA (2 ^ ℓ) k : ℝ) - 2 * k * M) - 2 * k * m := by
        rw [hz]; push_cast; ring
      rw [hyR', hRR, hzR]
      have e : (h : ℝ) * ((((gridA (2 ^ ℓ) k : ℝ) - 2 * k * M) - 2 * k * m) -
            2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ)) / 2 ^ ℓ =
          ((h : ℝ) * ((gridA (2 ^ ℓ) k : ℝ) - 2 * k * M) / (2 ^ ℓ : ℕ) +
            -((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) + ((-((h : ℤ) * (z / 2 ^ ℓ))) : ℤ) := by
        push_cast; field_simp; ring
      rw [e, ee_add, ee_intCast, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, norm_mul, norm_ee, one_mul]
  have hmain : ((P - M : ℕ) : ℝ) * A.card / (Qc * P : ℕ) =
      (2 : ℝ) ^ p * 2 ^ p * Nat.fib (ℓ + 2) / 2 ^ ℓ := by
    rw [hPMM, hAcard, hRR, hM]; push_cast; ring
  have hsum : ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) M (P - M) 0 h‖ *
        ‖TT A y (Qc * P) h‖ ≤
      2 * ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ (p + 1) h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
    have hrange : (range (Qc * P)).erase 0 = (range (2 ^ ℓ)).erase 0 := by rw [hRQ]
    rw [Finset.mul_sum, ← hrange]
    refine Finset.sum_le_sum fun h hh => ?_
    rw [← mul_assoc]
    exact mul_le_mul (hcw h hh) (hTw h) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hcw h hh))
  calc (2 : ℝ) ^ p * 2 ^ p * Nat.fib (ℓ + 2) / 2 ^ ℓ -
        2 * ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ (p + 1) h *
          ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖
      ≤ ((P - M : ℕ) : ℝ) * A.card / (Qc * P : ℕ) -
          ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) M (P - M) 0 h‖ *
            ‖TT A y (Qc * P) h‖ := by rw [hmain]; linarith
    _ ≤ smooth A y (Qc * P) P M (P - M) 0 0 := hre
    _ ≤ ((A.filter fun a => y a / P = 0).card : ℝ) := h2
    _ ≤ gridCountHi ℓ M (2 * M) := h1

/-! ### The count from below -/

open Classical in
open Real in
/-- **The `11`-free count from below.**  `F 4^p / 2^ℓ`, the random-model count of the
`D < 4^(p+1)` with `11`-free first `ℓ` digits (up to a constant), is at most that count plus
`C F (ℓ+1)² ((2/φ)^(2p+2-ℓ) + 1)`. -/
theorem prefixFree_card_ge_farey : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p : ℕ, p + 2 ≤ ℓ →
    (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / 2 ^ ℓ ≤
      (((range (4 ^ (p + 1))).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) +
        C * Nat.fib (ℓ + 2) * (ℓ + 1) ^ 2 *
          ((4 : ℝ) ^ (p + 1) * goldenRatio ^ ℓ / (goldenRatio ^ (2 * (p + 1)) * 2 ^ ℓ) + 1) := by
  obtain ⟨Cd, hCd0, hCd⟩ := dyadic_sum_le_sharp
  refine ⟨2 * Cd, by positivity, fun ℓ p hpℓ => ?_⟩
  have hlow := gridCountHi_ge ℓ p hpℓ
  have herr := gridErr_le_nearPairs ℓ (2 ^ p) (p + 1) (by rw [pow_succ]; omega) (by omega)
    (by omega)
  have hdy := hCd ℓ (p + 1) (by omega)
  have hinj := gridCountHi_le_card_prefixFree ℓ (2 ^ p)
  have h4' : (2 ^ p) ^ 2 = 4 ^ p := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : 4 * (2 ^ p) ^ 2 = 4 ^ (p + 1) := by rw [h4', pow_succ, mul_comm]
  rw [h4] at hinj
  have hc : (gridCountHi ℓ (2 ^ p) (2 * 2 ^ p) : ℝ) ≤
      (((range (4 ^ (p + 1))).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast hinj
  have e1 : (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / 2 ^ ℓ =
      (2 : ℝ) ^ p * 2 ^ p * Nat.fib (ℓ + 2) / 2 ^ ℓ := by
    rw [show (4 : ℝ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow]; norm_num]; ring
  rw [e1]
  linarith

open Classical in
open Real in
/-- **Half the random model, from below.**  When the gap `g = 2p + 2 - ℓ` between depth and
`log₂ 4^(p+1)` beats the logs (`K (ℓ+1)² ≤ φ^g`), at least half of `F 4^p / 2^ℓ` of the
`D < 4^(p+1)` have `11`-free first `ℓ` digits. -/
theorem prefixFree_card_ge_half : ∃ K : ℝ, 0 < K ∧ ∀ ℓ g p : ℕ, ℓ + g = 2 * p + 2 → p + 2 ≤ ℓ →
    K * ((ℓ : ℝ) + 1) ^ 2 ≤ goldenRatio ^ g →
    (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) ≤
      (((range (4 ^ (p + 1))).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := prefixFree_card_ge_farey
  refine ⟨16 * C + 16, by positivity, fun ℓ g p hg hpℓ hK => ?_⟩
  have h := hC ℓ p hpℓ
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set E : ℝ := ((ℓ : ℝ) + 1) ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hφg : goldenRatio ^ g ≤ 2 ^ g := pow_le_pow_left₀ hφ0.le goldenRatio_lt_two.le g
  have e4 : (4 : ℝ) ^ (p + 1) = 2 ^ ℓ * 2 ^ g := by
    rw [← pow_add, hg, show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul]; norm_num
  have e4' : (4 : ℝ) ^ p * 4 = 2 ^ ℓ * 2 ^ g := by rw [← pow_succ, e4]
  have eφ : goldenRatio ^ (2 * (p + 1)) = goldenRatio ^ ℓ * goldenRatio ^ g := by
    rw [← pow_add, hg]; ring_nf
  -- the balance term
  have t1 : (4 : ℝ) ^ (p + 1) * goldenRatio ^ ℓ / (goldenRatio ^ (2 * (p + 1)) * 2 ^ ℓ) =
      2 ^ g / goldenRatio ^ g := by
    rw [e4, eφ]; field_simp
  rw [t1] at h
  have hgpos : (0 : ℝ) < goldenRatio ^ g := by positivity
  -- `C E 2^g/φ^g ≤ 2^g/16` and `C E ≤ 2^g/16`
  have hCE : 16 * C * E ≤ goldenRatio ^ g := by
    have : 16 * C * E ≤ (16 * C + 16) * E := by nlinarith
    linarith
  have hb1 : C * E * (2 ^ g / goldenRatio ^ g) ≤ 2 ^ g / 16 := by
    rw [show C * E * (2 ^ g / goldenRatio ^ g) = (16 * C * E) * 2 ^ g / (16 * goldenRatio ^ g) by
      field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ 2 ^ g := by positivity
    nlinarith
  have hb2 : C * E ≤ 2 ^ g / 16 := by linarith
  have hmain : F * 4 ^ p / 2 ^ ℓ = F * 2 ^ g / 4 := by
    rw [div_eq_div_iff h2.ne' (by norm_num)]; linear_combination F * e4'
  have herr : C * F * E * (2 ^ g / goldenRatio ^ g + 1) ≤ F * 2 ^ g / 8 := by
    have : C * F * E * (2 ^ g / goldenRatio ^ g + 1) =
        F * (C * E * (2 ^ g / goldenRatio ^ g) + C * E) := by ring
    rw [this]
    have : F * (C * E * (2 ^ g / goldenRatio ^ g) + C * E) ≤ F * (2 ^ g / 16 + 2 ^ g / 16) :=
      mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hF0
    linarith
  have hgoal : F * 4 ^ p / (2 * 2 ^ ℓ) = F * 2 ^ g / 8 := by
    rw [show F * 4 ^ p / (2 * 2 ^ ℓ) = (F * 4 ^ p / 2 ^ ℓ) / 2 by field_simp, hmain]; ring
  rw [hgoal]
  rw [hmain] at h
  linarith

/-! ### The exponent form: a two-sided count at depth `0.99 log₂ X` -/

open Classical in
/-- **Lower-bound node.**  At least `c X^θ` of the non-square `D < X` have `11`-free first `ℓ X`
binary digits of `√D` (for all large `X`).  The companion of `DeepPrefixNonsquare`. -/
def DeepPrefixLower (ℓ : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * (X : ℝ) ^ θ ≤ (((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree (ℓ X) (Real.sqrt D)).card : ℝ)

open Real in
lemma goldenRatio_ge_1618 : (1.618 : ℝ) ≤ goldenRatio := by
  have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  rw [goldenRatio]; nlinarith

open Classical in
lemma card_squares_le (X : ℕ) :
    ((range X).filter fun D : ℕ => IsSquare D).card ≤ Nat.sqrt X + 1 := by
  calc ((range X).filter fun D : ℕ => IsSquare D).card
      ≤ ((range (Nat.sqrt X + 1)).image fun j => j * j).card := by
        refine Finset.card_le_card fun D hD => ?_
        obtain ⟨hDX, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hD
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        have : j * j ≤ X := (Finset.mem_range.mp hDX).le
        exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr this)
    _ ≤ (range (Nat.sqrt X + 1)).card := Finset.card_image_le
    _ = Nat.sqrt X + 1 := Finset.card_range _

open Classical in
lemma card_prefixFree_le_nonsquare_add (X ℓ : ℕ) :
    ((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card ≤
      ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card +
        (Nat.sqrt X + 1) := by
  refine (Finset.card_le_card (t := ((range X).filter fun D : ℕ =>
      ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ∪ (range X).filter fun D : ℕ => IsSquare D)
    ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_squares_le X) _))
  intro D hD
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hD
  by_cases hs : IsSquare D
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hs⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hs, h2⟩)

set_option maxHeartbeats 1000000 in
open Classical in
open Real in
/-- **At least `X^(69/100)` of the non-square `D < X` have no `11` in the first
`0.99 log₂ X` binary digits of `√D`.**  The random model predicts `X^(1 - 0.99 (1 - log₂ φ))
= X^0.6973`; with `FareyCell` the count at this depth is `X^(0.6973 + o(1))` from both sides
(see `deepPrefixNonsquare_ninety_nine`). -/
theorem deepPrefixLower_ninety_nine :
    DeepPrefixLower (fun X => Nat.log 2 X * 99 / 100) (69 / 100) := by
  obtain ⟨K, hK0, hK⟩ := prefixFree_card_ge_half
  obtain ⟨K', hK'⟩ := sq_le_const_mul_pow (6 / 5) (by norm_num)
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hφ2 : goldenRatio < 2 := goldenRatio_lt_two
  have hφ16 := goldenRatio_ge_16
  have hcert : (2 : ℝ) ^ 68 ≤ goldenRatio ^ 99 := by
    have h1 : (1.618 : ℝ) ^ 99 ≤ goldenRatio ^ 99 :=
      pow_le_pow_left₀ (by norm_num) goldenRatio_ge_1618 99
    have h2 : (2 : ℝ) ^ 68 ≤ (1.618 : ℝ) ^ 99 := by norm_num
    linarith
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (goldenRatio / 2) ^ 99 / 16 := ⟨_, rfl⟩
  have hc00 : 0 < c0 := by rw [hc0]; positivity
  have h56 : (1 : ℝ) < 5 * goldenRatio / 6 := by linarith
  obtain ⟨N1, hN1⟩ := pow_unbounded_of_one_lt (goldenRatio * K * 10000 * K') h56
  obtain ⟨N2, hN2⟩ := pow_unbounded_of_one_lt (2 ^ 51 / c0) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨c0 / 2 ^ 70, by positivity, 2 ^ (100 * (N1 + N2 + 1)), fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ (100 * (N1 + N2 + 1)) := by positivity
    omega
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  obtain ⟨n, hn⟩ : ∃ n, n = L / 100 := ⟨_, rfl⟩
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hLN : 100 * (N1 + N2 + 1) ≤ L := by rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) hX
  have hnN : N1 + N2 + 1 ≤ n := by omega
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * 99 / 100 := ⟨_, rfl⟩
  simp only [← hℓ]
  obtain ⟨p, hp⟩ : ∃ p, p = L / 2 - 1 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 2 * p + 2 - ℓ := ⟨_, rfl⟩
  have hg' : ℓ + g = 2 * p + 2 := by omega
  have hpℓ : p + 2 ≤ ℓ := by omega
  have hgn : n ≤ g + 1 := by omega
  have hℓn : ℓ + 1 ≤ 100 * (n + 1) := by omega
  have hℓn2 : ℓ ≤ 99 * n + 99 := by omega
  have h2p : 100 * n ≤ 2 * p + 3 := by omega
  have h2p' : 2 * p + 2 ≤ L := by omega
  -- the gap beats the logs
  have hcond : K * ((ℓ : ℝ) + 1) ^ 2 ≤ goldenRatio ^ g := by
    have hE : ((ℓ : ℝ) + 1) ^ 2 ≤ 10000 * (K' * (6 / 5) ^ n) := by
      have h1 : (ℓ : ℝ) + 1 ≤ 100 * ((n : ℝ) + 1) := by exact_mod_cast hℓn
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ (100 * ((n : ℝ) + 1)) ^ 2 := by gcongr
        _ = 10000 * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ 10000 * (K' * (6 / 5) ^ n) := by gcongr; exact hK' n
    have hA : goldenRatio * K * 10000 * K' ≤ (5 * goldenRatio / 6) ^ n :=
      hN1.le.trans (pow_le_pow_right₀ h56.le (by omega))
    have hpow : (5 * goldenRatio / 6) ^ n * (6 / 5) ^ n = goldenRatio ^ n := by
      rw [← mul_pow]; congr 1; ring
    have hφn : goldenRatio ^ n ≤ goldenRatio * goldenRatio ^ g := by
      rw [← pow_succ']; exact pow_le_pow_right₀ hφ1.le (by omega)
    have h65 : (0 : ℝ) ≤ (6 / 5) ^ n := by positivity
    have : goldenRatio * (K * ((ℓ : ℝ) + 1) ^ 2) ≤ goldenRatio * goldenRatio ^ g := by
      calc goldenRatio * (K * ((ℓ : ℝ) + 1) ^ 2)
          ≤ goldenRatio * (K * (10000 * (K' * (6 / 5) ^ n))) := by gcongr
        _ = (goldenRatio * K * 10000 * K') * (6 / 5) ^ n := by ring
        _ ≤ (5 * goldenRatio / 6) ^ n * (6 / 5) ^ n := mul_le_mul_of_nonneg_right hA h65
        _ = goldenRatio ^ n := hpow
        _ ≤ _ := hφn
    exact le_of_mul_le_mul_left this hφ0
  have hhalf := hK ℓ g p hg' hpℓ hcond
  have hsub : ((range (4 ^ (p + 1))).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)) ⊆
      (range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
    intro D hD
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hD
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp h1).trans_le ?_), h2⟩
    calc 4 ^ (p + 1) = 2 ^ (2 * p + 2) := by
          rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul]; norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) h2p'
      _ ≤ X := hpl
  have hall := card_prefixFree_le_nonsquare_add X ℓ
  -- the main term from below
  have hF : goldenRatio ^ ℓ ≤ (Nat.fib (ℓ + 2) : ℝ) := goldenRatio_pow_le_fib ℓ
  have h4p : (2 : ℝ) ^ (100 * n) ≤ 8 * 4 ^ p := by
    calc (2 : ℝ) ^ (100 * n) ≤ 2 ^ (2 * p + 3) := pow_le_pow_right₀ (by norm_num) h2p
      _ = 8 * 4 ^ p := by rw [pow_add, pow_mul]; ring
  have hq : (goldenRatio / 2) ^ (99 * n + 99) ≤ goldenRatio ^ ℓ / 2 ^ ℓ := by
    rw [← div_pow]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by norm_num)).mpr hφ2.le) hℓn2
  have h269 : (2 : ℝ) ^ (69 * n) ≤ (2 * goldenRatio ^ 99) ^ n := by
    have e : (2 : ℝ) ^ (69 * n) = (2 * 2 ^ 68) ^ n := by
      rw [show (2 : ℝ) * 2 ^ 68 = 2 ^ 69 by norm_num, ← pow_mul]
    rw [e]; gcongr
  have he : c0 * (2 * goldenRatio ^ 99) ^ n =
      (2 ^ (100 * n) / 8) * ((goldenRatio / 2) ^ (99 * n + 99)) / 2 := by
    obtain ⟨t, ht⟩ : ∃ t, t = goldenRatio / 2 := ⟨_, rfl⟩
    have hφt : goldenRatio = 2 * t := by rw [ht]; ring
    rw [hc0, ← ht, hφt, show (2 : ℝ) * (2 * t) ^ 99 = 2 ^ 100 * t ^ 99 by ring, mul_pow,
      ← pow_mul, ← pow_mul]
    ring
  have hmain : c0 * (2 : ℝ) ^ (69 * n) ≤ (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) := by
    calc c0 * (2 : ℝ) ^ (69 * n) ≤ c0 * (2 * goldenRatio ^ 99) ^ n :=
          mul_le_mul_of_nonneg_left h269 hc00.le
      _ = (2 ^ (100 * n) / 8) * ((goldenRatio / 2) ^ (99 * n + 99)) / 2 := he
      _ ≤ (4 ^ p) * (goldenRatio ^ ℓ / 2 ^ ℓ) / 2 := by
          have h8 : (2 : ℝ) ^ (100 * n) / 8 ≤ 4 ^ p := by linarith
          have := mul_le_mul h8 hq (by positivity) (by positivity)
          linarith
      _ = goldenRatio ^ ℓ * 4 ^ p / (2 * 2 ^ ℓ) := by field_simp
      _ ≤ (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) := by gcongr
  -- the squares are negligible
  have hsqX : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ 2 ^ (50 * n + 50) := by
    have hs : Nat.sqrt X < 2 ^ (50 * n + 50) := by
      rw [Nat.sqrt_lt']
      have e : (2 ^ (50 * n + 50)) ^ 2 = 2 ^ (100 * n + 100) := by
        rw [← pow_mul]; ring_nf
      rw [e]; exact hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast hs
  have hN2' : (2 : ℝ) ^ 51 ≤ c0 * 2 ^ (19 * n) := by
    have h1 : 2 ^ 51 / c0 < 2 ^ (19 * n) :=
      hN2.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [div_lt_iff₀ hc00] at h1; linarith
  have hsq2 : (2 : ℝ) ^ (50 * n + 50) ≤ c0 * 2 ^ (69 * n) / 2 := by
    have e1 : (2 : ℝ) ^ (50 * n + 50) * 2 = 2 ^ 51 * 2 ^ (50 * n) := by ring
    have e2 : c0 * (2 : ℝ) ^ (69 * n) = c0 * 2 ^ (19 * n) * 2 ^ (50 * n) := by ring
    have := mul_le_mul_of_nonneg_right hN2' (show (0 : ℝ) ≤ 2 ^ (50 * n) by positivity)
    linarith
  have hXr : (X : ℝ) ^ (69 / 100 : ℝ) ≤ 2 ^ (69 * n + 69) := by
    have hXhR : (X : ℝ) ≤ 2 ^ (100 * n + 100) := by
      have : X ≤ 2 ^ (100 * n + 100) :=
        (hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))).le
      exact_mod_cast this
    have e : (2 : ℝ) ^ (69 * n + 69) = ((2 : ℝ) ^ (100 * n + 100)) ^ (69 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show ((100 * n + 100 : ℕ) : ℝ) * (69 / 100) = ((69 * n + 69 : ℕ) : ℝ) by
        push_cast; ring]
    rw [e]
    exact Real.rpow_le_rpow (by positivity) hXhR (by norm_num)
  have hcnt : (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
      (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ) +
        ((Nat.sqrt X + 1 : ℕ) : ℝ) := by
    exact_mod_cast hall
  have hsubR : (Nat.fib (ℓ + 2) : ℝ) * 4 ^ p / (2 * 2 ^ ℓ) ≤
      (((range X).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) :=
    hhalf.trans (by exact_mod_cast Finset.card_le_card hsub)
  calc c0 / 2 ^ 70 * (X : ℝ) ^ (69 / 100 : ℝ) ≤ c0 / 2 ^ 70 * 2 ^ (69 * n + 69) := by gcongr
    _ = c0 * 2 ^ (69 * n) / 2 := by ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
open Classical in
open Real in
/-- **The matching upper bound at the same depth**: at most `O(X^(7/10))` of the non-square
`D < X` have no `11` in the first `0.99 log₂ X` digits of `√D` (`FareyCell`'s argument, run at
depth `0.99 log₂ X` itself).  With `deepPrefixLower_ninety_nine`: the count is between
`X^0.69` and `X^0.70`; the random model says `X^0.6973`. -/
theorem deepPrefixNonsquare_ninety_nine :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 99 / 100) (7 / 10) := by
  classical
  obtain ⟨Cf, hCf0, hCf⟩ := prefixFree_card_le_farey
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 106 / 100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := sq_le_const_mul_pow r (by rw [hr]; norm_num)
  have hK0 : 0 ≤ K := by have := hK 0; simp at this; linarith
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hcert : 2 * goldenRatio ^ 99 * r ≤ 2 ^ 70 := by
    have h1 : goldenRatio ^ 99 ≤ (1.62 : ℝ) ^ 99 := pow_le_pow_left₀ hφ0.le goldenRatio_le_162 99
    have h2 : 2 * (1.62 : ℝ) ^ 99 * (106 / 100) ≤ 2 ^ 70 := by norm_num
    rw [hr]; nlinarith
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ,
      C₁ = Cf * (10000 * K) * (6 * goldenRatio * 2 ^ 100 + goldenRatio ^ 100) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 ^ 300 := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  refine ⟨C₁ + B₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  simp only [← hL]
  obtain ⟨n, hn⟩ : ∃ n, n = L / 100 := ⟨_, rfl⟩
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hXlow : 2 ^ (100 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 100 * n ≤ L)).trans hpl
  have hXhigh : X < 2 ^ (100 * n + 100) :=
    hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : L + 1 ≤ 100 * n + 100))
  have hXR : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero hX0
  have hscale : (2 : ℝ) ^ (70 * n) ≤ (X : ℝ) ^ (7 / 10 : ℝ) := by
    have h1 : (2 : ℝ) ^ (70 * n) = ((2 : ℝ) ^ (100 * n)) ^ (7 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    have : ((2 ^ (100 * n) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXlow
    push_cast at this
    exact Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hX7 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 10 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
  have hXhR : (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := by
    have : ((X : ℕ) : ℝ) ≤ ((2 ^ (100 * n + 100) : ℕ) : ℝ) := by exact_mod_cast hXhigh.le
    push_cast at this
    calc (X : ℝ) ≤ 2 ^ (100 * n + 100) := this
      _ = 2 ^ 100 * 2 ^ (100 * n) := by rw [pow_add]; ring
  by_cases hn2 : n < 2
  · -- small `X`: the trivial bound
    have hcard : (((range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree (L * 99 / 100) (Real.sqrt D)).card : ℝ) ≤ X := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range X).le
    have hXs : (X : ℝ) ≤ B₀ := by
      rw [hB₀]
      calc (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := hXhR
        _ = 2 ^ (100 + 100 * n) := by rw [pow_add]
        _ ≤ 2 ^ 300 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := mul_le_mul_of_nonneg_left hX7 (show (0 : ℝ) ≤ C₁ + B₀ by positivity)
    calc _ ≤ (X : ℝ) := hcard
      _ ≤ B₀ := hXs
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (7 / 10 : ℝ) := by linarith
  · push_neg at hn2
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * 99 / 100 := ⟨_, rfl⟩
    simp only [← hℓ]
    obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt X + 1 := ⟨_, rfl⟩
    have hℓ1 : 99 * n ≤ ℓ := by omega
    have hℓ2 : ℓ ≤ 99 * n + 99 := by omega
    have hℓL : ℓ ≤ L := by omega
    obtain ⟨hXM, hMM⟩ := sqrt_succ_facts X hX1
    rw [← hM] at hXM hMM
    have hM1 : 1 ≤ M := by omega
    have hs : Nat.sqrt X < 2 ^ (50 * n + 50) := by
      rw [Nat.sqrt_lt']
      have e : (2 ^ (50 * n + 50)) ^ 2 = 2 ^ (100 * n + 100) := by
        rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      rw [e]; exact hXhigh
    have h8 : 8 * M ≤ 2 ^ ℓ := by
      have h1 : 2 ^ (50 * n + 54) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e : 2 ^ (50 * n + 54) = 16 * 2 ^ (50 * n + 50) := by
        rw [show 50 * n + 54 = 50 * n + 50 + 4 by ring, pow_add]; ring
      omega
    have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
        (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
      intro D hD
      obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
    have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (hCf ℓ M hM1 h8)
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Nat.fib (ℓ + 2) : ℝ) := ⟨_, rfl⟩
    rw [← hF] at hcount
    have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := by rw [hF]; exact fib_succ_le_goldenRatio_pow (ℓ + 1)
    have hF0 : 0 ≤ F := by rw [hF]; positivity
    have hM2 : (M : ℝ) ^ 2 ≤ 6 * X := by
      have hsq : M ^ 2 ≤ M * (M + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      have : M ^ 2 ≤ 6 * X := hsq.trans hMM
      exact_mod_cast this
    have hpoly : ((ℓ : ℝ) + 1) ^ 2 ≤ 10000 * (K * r ^ n) := by
      have h1 : (ℓ : ℝ) + 1 ≤ 100 * ((n : ℝ) + 1) := by
        have : ℓ + 1 ≤ 100 * (n + 1) := by omega
        exact_mod_cast this
      calc ((ℓ : ℝ) + 1) ^ 2 ≤ (100 * ((n : ℝ) + 1)) ^ 2 := by gcongr
        _ = 10000 * ((n : ℝ) + 1) ^ 2 := by ring
        _ ≤ 10000 * (K * r ^ n) := by gcongr; exact hK n
    have hq : goldenRatio ^ ℓ / 2 ^ ℓ ≤ goldenRatio ^ (99 * n) / 2 ^ (99 * n) := by
      rw [← div_pow, ← div_pow]
      exact pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by norm_num)).mpr goldenRatio_lt_two.le) hℓ1
    have hA : goldenRatio ^ (ℓ + 1) * (6 * X / 2 ^ ℓ) ≤
        6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by
      have e1 : goldenRatio ^ (ℓ + 1) * (6 * (X : ℝ) / 2 ^ ℓ) =
          6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ) := by rw [pow_succ]; ring
      have e2 : (2 : ℝ) ^ 100 * 2 ^ (100 * n) * (goldenRatio ^ (99 * n) / 2 ^ (99 * n)) =
          2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by
        rw [mul_pow, ← pow_mul, show 100 * n = n + 99 * n by ring, pow_add, mul_comm 99 n,
          pow_mul, pow_mul]
        field_simp
      rw [e1]
      calc 6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ)
          ≤ 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n)) *
              (goldenRatio ^ (99 * n) / 2 ^ (99 * n)) := by gcongr
        _ = 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n) *
              (goldenRatio ^ (99 * n) / 2 ^ (99 * n))) := by ring
        _ = 6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n := by rw [e2]; ring
    have hB : goldenRatio ^ (ℓ + 1) ≤ goldenRatio ^ 100 * (goldenRatio ^ 99) ^ n := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ hφ1.le (by omega)
    have hφ99 : goldenRatio ^ 99 ≤ 2 * goldenRatio ^ 99 :=
      le_mul_of_one_le_left (by positivity) (by norm_num)
    have hgrowth : (2 * goldenRatio ^ 99) ^ n * r ^ n ≤ (2 : ℝ) ^ (70 * n) := by
      have h0 : 0 ≤ 2 * goldenRatio ^ 99 * r := by rw [hr]; positivity
      calc (2 * goldenRatio ^ 99) ^ n * r ^ n = (2 * goldenRatio ^ 99 * r) ^ n :=
            (mul_pow _ _ _).symm
        _ ≤ ((2 : ℝ) ^ 70) ^ n := pow_le_pow_left₀ h0 hcert n
        _ = (2 : ℝ) ^ (70 * n) := (pow_mul _ _ _).symm
    have hr0 : 0 ≤ r := by rw [hr]; norm_num
    calc (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
        ≤ Cf * F * ((ℓ : ℝ) + 1) ^ 2 * ((M : ℝ) ^ 2 / 2 ^ ℓ + 1) := hcount
      _ ≤ Cf * goldenRatio ^ (ℓ + 1) * (10000 * (K * r ^ n)) * (6 * X / 2 ^ ℓ + 1) := by
          gcongr
      _ = Cf * (10000 * K) * r ^ n *
            (goldenRatio ^ (ℓ + 1) * (6 * X / 2 ^ ℓ) + goldenRatio ^ (ℓ + 1)) := by ring
      _ ≤ Cf * (10000 * K) * r ^ n *
            (6 * goldenRatio * 2 ^ 100 * (2 * goldenRatio ^ 99) ^ n +
              goldenRatio ^ 100 * (2 * goldenRatio ^ 99) ^ n) := by
          gcongr
          exact hB.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hφ99 n)
            (by positivity))
      _ = C₁ * ((2 * goldenRatio ^ 99) ^ n * r ^ n) := by
          rw [hC₁]
          generalize (2 * goldenRatio ^ 99) ^ n = G
          generalize r ^ n = R
          generalize 6 * goldenRatio * 2 ^ 100 = U
          generalize goldenRatio ^ 100 = V
          ring
      _ ≤ C₁ * (2 : ℝ) ^ (70 * n) := mul_le_mul_of_nonneg_left hgrowth hC₁0
      _ ≤ C₁ * (X : ℝ) ^ (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left hscale hC₁0
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (7 / 10 : ℝ) := by
          have : (0 : ℝ) ≤ B₀ * (X : ℝ) ^ (7 / 10 : ℝ) :=
            mul_nonneg hB₀0 (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          rw [add_mul]
          exact le_add_of_nonneg_right this


/-- **Two-sided count at depth `0.99 log₂ X`.**  For all large `X`, the number of non-square
`D < X` whose `√D` has no `11` in its first `⌊0.99 log₂ X⌋` binary digits lies between
`c X^(69/100)` and `C X^(7/10)`.  The random model predicts `X^(0.6973…)`. -/
theorem deepPrefix_two_sided_ninety_nine :
    DeepPrefixLower (fun X => Nat.log 2 X * 99 / 100) (69 / 100) ∧
      DeepPrefixNonsquare (fun X => Nat.log 2 X * 99 / 100) (7 / 10) :=
  ⟨deepPrefixLower_ninety_nine, deepPrefixNonsquare_ninety_nine⟩

end NormalNumbers.BorelClass.FareyLower
