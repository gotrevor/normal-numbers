/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SubCellPow

/-!
# The edge from a power saving in the sub-cell grid sums

Lane D, laps 6–7.  Split out of `SubCellPow.lean`
(lap 7): `deepPrefixNonsquare_of_pow : SubCellWeylPow (1/20) κ →
DeepPrefixNonsquare (⌊1.04 log₂ X⌋) (69/100)` and `deepPrefixNonsquare_of_subCellWeyl_via_pow`.
-/

namespace NormalNumbers.BorelClass.SubCellPow

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom
  NormalNumbers.BorelClass.FareyCell NormalNumbers.BorelClass.FareyLower
  NormalNumbers.BorelClass.SubCell NormalNumbers.BorelClass.SubCellWeyl

/-! ### The edge: a power saving `1/20` passes depth `log₂ X` -/

/-- Exponent bookkeeping for the edge at depth `1.04 log₂ X`. -/
lemma aux_pow_eq104 (a r : ℝ) (n : ℕ) :
    (2 : ℝ) ^ 100 * 2 ^ (100 * n) * (a ^ (104 * n) / 2 ^ (104 * n)) * r ^ n =
      2 ^ 100 * (a ^ 104 * r / 2 ^ 4) ^ n := by
  have h1 : (a ^ 104 * r / 2 ^ 4) ^ n = a ^ (104 * n) * r ^ n / 2 ^ (4 * n) := by
    rw [div_pow, mul_pow, pow_mul, pow_mul]
  have h2 : (2 : ℝ) ^ (104 * n) = 2 ^ (100 * n) * 2 ^ (4 * n) := by
    rw [← pow_add]; congr 1; ring
  rw [h1, h2]
  field_simp

open Real in
/-- `φ^104 ≤ 1.31 · 2^72` (numerically `φ^104 = 1.1497 · 2^72`). -/
lemma goldenRatio_pow_104_le : goldenRatio ^ 104 ≤ (131 / 100 : ℝ) * 2 ^ 72 := by
  have h162 : goldenRatio ^ 104 ≤ (1.62 : ℝ) ^ 104 :=
    pow_le_pow_left₀ goldenRatio_pos.le goldenRatio_le_162 104
  have h2 : (1.62 : ℝ) ^ 104 ≤ (131 / 100 : ℝ) * 2 ^ 72 := by norm_num
  linarith

set_option maxHeartbeats 1000000 in
open Real in
/-- **The edge from a power saving.**  `SubCellWeylPow (1/20) κ` (any `κ`) gives: all but
`O(X^(69/100))` of the non-square `D < X` have `11` in the first `⌊1.04 log₂ X⌋` binary digits
of `√D`.  This is past depth `log₂ X` with an exponent below `log₂ φ ≈ 0.6942` and below the
unconditional `7/10` (`FareyCell.deepPrefixNonsquare_log_seven_tenths`, depth `log₂ X`).  The
count at depth `0.99 log₂ X` lies between `X^0.69` and `X^0.70`
(`FareyLower.deepPrefix_two_sided_ninety_nine`; random model `X^0.6973` there), so a bound
`X^0.69` at depth `1.04 log₂ X` is not a consequence of the depth-`0.99` count unless the latter
sits at its proved floor.  Random model at depth `1.04 log₂ X`: `X^0.6820`;
error term `F^(19/20) = X^0.6859`.  Certificates: `φ^104 ≤ 1.31 · 2^72` (both terms),
`1.31 · 1.01 ≤ 2` (main term) and `1.31^19 · 1.01^20 ≤ 2^12` (error term, raised to the 20th
power). -/
theorem deepPrefixNonsquare_of_pow {κ : ℕ} (hW : SubCellWeylPow (1 / 20) κ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 26 / 25) (69 / 100) := by
  classical
  have hB0 : ∀ ℓ M : ℕ, 0 ≤ (fun ℓ (_ : ℕ) => (Nat.fib (ℓ + 2) : ℝ) ^ (1 - 1 / 20 : ℝ)) ℓ M :=
    fun ℓ M => Real.rpow_nonneg (by positivity) _
  obtain ⟨Cc, hCc0, hCc⟩ := prefixFree_card_le_bound hB0 hW
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 101 / 100 := ⟨_, rfl⟩
  obtain ⟨K, hK0, hK⟩ := pow_le_const_mul_pow (κ + 2) r (by rw [hr]; norm_num)
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hr0 : 0 ≤ r := by rw [hr]; norm_num
  have h104 := goldenRatio_pow_104_le
  have hcert1 : goldenRatio ^ 104 * r ≤ 2 ^ 73 := by
    calc goldenRatio ^ 104 * r ≤ (131 / 100 : ℝ) * 2 ^ 72 * r := by gcongr
      _ ≤ 2 ^ 73 := by rw [hr]; norm_num
  have hcert2 : (goldenRatio ^ 104) ^ 19 * r ^ 20 ≤ 2 ^ 1380 := by
    calc (goldenRatio ^ 104) ^ 19 * r ^ 20 ≤ ((131 / 100 : ℝ) * 2 ^ 72) ^ 19 * r ^ 20 := by
          gcongr
      _ ≤ 2 ^ 1380 := by
          have c : (131 / 100 : ℝ) ^ 19 * (101 / 100) ^ 20 ≤ 2 ^ 12 := by norm_num
          have e1 : ((131 / 100 : ℝ) * 2 ^ 72) ^ 19 * r ^ 20 =
              ((131 / 100 : ℝ) ^ 19 * (101 / 100) ^ 20) * (2 : ℝ) ^ 1368 := by
            rw [hr, mul_pow, ← pow_mul, show 72 * 19 = 1368 by norm_num, mul_right_comm]
          have e2 : (2 : ℝ) ^ 1380 = 2 ^ 12 * 2 ^ 1368 := by rw [← pow_add]
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right c (by positivity)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 6 * goldenRatio * 2 ^ 100 := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = goldenRatio ^ 98 := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Cc * (105 ^ (κ + 2) * K) * (A₁ + A₂) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 ^ 2700 := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  refine ⟨C₁ + B₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  show (((range X).filter fun D : ℕ =>
      ¬ IsSquare D ∧ PrefixFree (Nat.log 2 X * 26 / 25) (Real.sqrt D)).card : ℝ) ≤
    (C₁ + B₀) * (X : ℝ) ^ (69 / 100 : ℝ)
  rw [← hL]
  obtain ⟨n, hn⟩ : ∃ n, n = L / 100 := ⟨_, rfl⟩
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hXlow : 2 ^ (100 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 100 * n ≤ L)).trans hpl
  have hXhigh : X < 2 ^ (100 * n + 100) :=
    hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : L + 1 ≤ 100 * n + 100))
  have hscale : (2 : ℝ) ^ (69 * n) ≤ (X : ℝ) ^ (69 / 100 : ℝ) := by
    have h1 : (2 : ℝ) ^ (69 * n) = ((2 : ℝ) ^ (100 * n)) ^ (69 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    have : ((2 ^ (100 * n) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXlow
    push_cast at this
    exact Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hX69 : (1 : ℝ) ≤ (X : ℝ) ^ (69 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
  have hXhR : (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := by
    have : ((X : ℕ) : ℝ) ≤ ((2 ^ (100 * n + 100) : ℕ) : ℝ) := by exact_mod_cast hXhigh.le
    push_cast at this
    calc (X : ℝ) ≤ 2 ^ (100 * n + 100) := this
      _ = 2 ^ 100 * 2 ^ (100 * n) := by rw [pow_add]; ring
  by_cases hn26 : n < 26
  · -- small `X`: the trivial bound
    have hcard : (((range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree (L * 26 / 25) (Real.sqrt D)).card : ℝ) ≤ X := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range X).le
    have hXs : (X : ℝ) ≤ B₀ := by
      rw [hB₀]
      calc (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := hXhR
        _ = 2 ^ (100 + 100 * n) := by rw [pow_add]
        _ ≤ 2 ^ 2700 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := mul_le_mul_of_nonneg_left hX69 (show (0 : ℝ) ≤ C₁ + B₀ by positivity)
    calc _ ≤ (X : ℝ) := hcard
      _ ≤ B₀ := hXs
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (69 / 100 : ℝ) := by linarith
  · push Not at hn26
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * 26 / 25 := ⟨_, rfl⟩
    rw [← hℓ]
    obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt X + 1 := ⟨_, rfl⟩
    have hℓ1 : 104 * n ≤ ℓ := by omega
    have hℓ2 : ℓ ≤ 104 * n + 102 := by omega
    obtain ⟨hXM, hMM⟩ := sqrt_succ_facts X hX1
    rw [← hM] at hXM hMM
    have hM1 : 1 ≤ M := by omega
    have hs : Nat.sqrt X < 2 ^ (50 * n + 50) := by
      rw [Nat.sqrt_lt']
      have e : (2 ^ (50 * n + 50)) ^ 2 = 2 ^ (100 * n + 100) := by
        rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      rw [e]; exact hXhigh
    have hMle : M ≤ 2 ^ (50 * n + 50) := by omega
    have h16 : 16 * M ^ 2 ≤ 2 ^ ℓ := by
      have h1 : M ^ 2 ≤ 2 ^ (100 * n + 100) := by
        calc M ^ 2 ≤ (2 ^ (50 * n + 50)) ^ 2 := Nat.pow_le_pow_left hMle 2
          _ = 2 ^ (100 * n + 100) := by
            rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      have h2 : 16 * 2 ^ (100 * n + 100) = 2 ^ (100 * n + 104) := by
        rw [show 100 * n + 104 = 100 * n + 100 + 4 by ring, pow_add]; ring
      have h3 : 2 ^ (100 * n + 104) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
        (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
      intro D hD
      obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
    have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (hCc ℓ M hM1 h16)
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Nat.fib (ℓ + 2) : ℝ) := ⟨_, rfl⟩
    rw [← hF] at hcount
    have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := by rw [hF]; exact fib_succ_le_goldenRatio_pow (ℓ + 1)
    have hF0 : 0 ≤ F := by rw [hF]; positivity
    have hM2 : (M : ℝ) ^ 2 ≤ 6 * X := by
      have hsq : M ^ 2 ≤ M * (M + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      have : M ^ 2 ≤ 6 * X := hsq.trans hMM
      exact_mod_cast this
    have hpoly : ((ℓ : ℝ) + 1) ^ (κ + 2) ≤ 105 ^ (κ + 2) * K * r ^ n := by
      have h1 : (ℓ : ℝ) + 1 ≤ 105 * ((n : ℝ) + 1) := by
        have : ℓ + 1 ≤ 105 * (n + 1) := by omega
        exact_mod_cast this
      calc ((ℓ : ℝ) + 1) ^ (κ + 2) ≤ (105 * ((n : ℝ) + 1)) ^ (κ + 2) := by gcongr
        _ = 105 ^ (κ + 2) * ((n : ℝ) + 1) ^ (κ + 2) := by rw [mul_pow]
        _ ≤ 105 ^ (κ + 2) * (K * r ^ n) := by gcongr; exact hK n
        _ = 105 ^ (κ + 2) * K * r ^ n := by ring
    have hq : goldenRatio ^ ℓ / 2 ^ ℓ ≤ goldenRatio ^ (104 * n) / 2 ^ (104 * n) := by
      rw [← div_pow, ← div_pow]
      exact pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by norm_num)).mpr goldenRatio_lt_two.le) hℓ1
    -- the main term
    have hY : F * (M : ℝ) ^ 2 / 2 ^ ℓ * r ^ n ≤ A₁ * (2 : ℝ) ^ (69 * n) := by
      have e2 := aux_pow_eq104 goldenRatio r n
      have hbase : goldenRatio ^ 104 * r / 2 ^ 4 ≤ 2 ^ 69 := by
        rw [div_le_iff₀ (by norm_num)]
        calc goldenRatio ^ 104 * r ≤ 2 ^ 73 := hcert1
          _ = 2 ^ 69 * 2 ^ 4 := by norm_num
      have hb0 : 0 ≤ goldenRatio ^ 104 * r / 2 ^ 4 := by positivity
      calc F * (M : ℝ) ^ 2 / 2 ^ ℓ * r ^ n
          ≤ goldenRatio ^ (ℓ + 1) * (6 * X) / 2 ^ ℓ * r ^ n := by gcongr
        _ = 6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ) * r ^ n := by rw [pow_succ]; ring
        _ ≤ 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n)) *
              (goldenRatio ^ (104 * n) / 2 ^ (104 * n)) * r ^ n := by gcongr
        _ = 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n) *
              (goldenRatio ^ (104 * n) / 2 ^ (104 * n)) * r ^ n) := by ring
        _ = 6 * goldenRatio * (2 ^ 100 * (goldenRatio ^ 104 * r / 2 ^ 4) ^ n) := by rw [e2]
        _ ≤ 6 * goldenRatio * (2 ^ 100 * ((2 : ℝ) ^ 69) ^ n) := by
            gcongr
        _ = A₁ * (2 : ℝ) ^ (69 * n) := by rw [hA₁, pow_mul]; ring
    -- the error term, through its 20th power
    have hR : F ^ (1 - 1 / 20 : ℝ) * r ^ n ≤ A₂ * (2 : ℝ) ^ (69 * n) := by
      have hx0 : 0 ≤ F ^ (1 - 1 / 20 : ℝ) * r ^ n := by positivity
      have hy0 : 0 ≤ A₂ * (2 : ℝ) ^ (69 * n) := by positivity
      have hF' : F ≤ goldenRatio ^ 103 * (goldenRatio ^ 104) ^ n := by
        refine hFφ.trans ?_
        rw [← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hφ1.le (by omega)
      have ex : (F ^ (1 - 1 / 20 : ℝ) * r ^ n) ^ 20 = F ^ 19 * (r ^ 20) ^ n := by
        rw [mul_pow, ← Real.rpow_natCast (F ^ (1 - 1 / 20 : ℝ)), ← Real.rpow_mul hF0,
          ← pow_mul, ← pow_mul, mul_comm n 20]
        norm_num
      have ey : (A₂ * (2 : ℝ) ^ (69 * n)) ^ 20 = goldenRatio ^ 1960 * ((2 : ℝ) ^ 1380) ^ n := by
        rw [hA₂, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, show 98 * 20 = 1960 by norm_num,
          show 69 * n * 20 = 1380 * n by ring]
      have hb : ((goldenRatio ^ 104) ^ 19 * r ^ 20) ^ n ≤ ((2 : ℝ) ^ 1380) ^ n :=
        pow_le_pow_left₀ (by positivity) hcert2 n
      have h20 : (F ^ (1 - 1 / 20 : ℝ) * r ^ n) ^ 20 ≤ (A₂ * (2 : ℝ) ^ (69 * n)) ^ 20 := by
        rw [ex, ey]
        calc F ^ 19 * (r ^ 20) ^ n
            ≤ (goldenRatio ^ 103 * (goldenRatio ^ 104) ^ n) ^ 19 * (r ^ 20) ^ n := by gcongr
          _ = goldenRatio ^ 1957 * ((goldenRatio ^ 104) ^ 19 * r ^ 20) ^ n := by
              have e3 : ((goldenRatio ^ 104) ^ n) ^ 19 = ((goldenRatio ^ 104) ^ 19) ^ n :=
                pow_right_comm _ _ _
              have e4 : (goldenRatio ^ 103) ^ 19 = goldenRatio ^ 1957 := by
                rw [← pow_mul]
              rw [mul_pow (goldenRatio ^ 103) ((goldenRatio ^ 104) ^ n) 19,
                mul_pow ((goldenRatio ^ 104) ^ 19) (r ^ 20) n, e3, e4, mul_assoc]
          _ ≤ goldenRatio ^ 1960 * ((goldenRatio ^ 104) ^ 19 * r ^ 20) ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hφ1.le (by norm_num))
                (by positivity)
          _ ≤ goldenRatio ^ 1960 * ((2 : ℝ) ^ 1380) ^ n := by gcongr
      exact (pow_le_pow_iff_left₀ hx0 hy0 (by norm_num)).mp h20
    have hY0 : 0 ≤ F * (M : ℝ) ^ 2 / 2 ^ ℓ := by positivity
    have hRt0 : 0 ≤ F ^ (1 - 1 / 20 : ℝ) := Real.rpow_nonneg hF0 _
    calc (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
        ≤ Cc * ((ℓ : ℝ) + 1) ^ (κ + 2) * (F * M ^ 2 / 2 ^ ℓ + F ^ (1 - 1 / 20 : ℝ)) := hcount
      _ ≤ Cc * (105 ^ (κ + 2) * K * r ^ n) * (F * M ^ 2 / 2 ^ ℓ + F ^ (1 - 1 / 20 : ℝ)) := by
          gcongr
      _ = Cc * (105 ^ (κ + 2) * K) *
            (F * M ^ 2 / 2 ^ ℓ * r ^ n + F ^ (1 - 1 / 20 : ℝ) * r ^ n) := by ring
      _ ≤ Cc * (105 ^ (κ + 2) * K) * (A₁ * (2 : ℝ) ^ (69 * n) + A₂ * (2 : ℝ) ^ (69 * n)) := by
          gcongr
      _ = C₁ * (2 : ℝ) ^ (69 * n) := by rw [hC₁]; ring
      _ ≤ C₁ * (X : ℝ) ^ (69 / 100 : ℝ) := mul_le_mul_of_nonneg_left hscale hC₁0
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (69 / 100 : ℝ) := by
          have : (0 : ℝ) ≤ B₀ * (X : ℝ) ^ (69 / 100 : ℝ) :=
            mul_nonneg hB₀0 (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          rw [add_mul]
          exact le_add_of_nonneg_right this

/-- **Headline (conditional, lap 6).**  Square-root cancellation is not needed to pass depth
`log₂ X`: `SubCellWeyl κ` gives `SubCellWeylPow (1/20) κ`, and any power saving `1/20` gives
`DeepPrefixNonsquare (⌊1.04 log₂ X⌋) (69/100)`. -/
theorem deepPrefixNonsquare_of_subCellWeyl_via_pow {κ : ℕ} (hW : SubCellWeyl κ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 26 / 25) (69 / 100) :=
  deepPrefixNonsquare_of_pow (subCellWeylPow_twentieth_of_subCellWeyl hW)

end NormalNumbers.BorelClass.SubCellPow
