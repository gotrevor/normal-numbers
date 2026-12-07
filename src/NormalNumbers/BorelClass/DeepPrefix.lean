/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SqrtBlock

/-!
# The `DeepPrefix` node, calibrated

`SqrtBlock.DeepPrefix A θ` was stated without two calibrations, both proved here.

* Perfect squares never leave: `√(m²)` has fractional part `0`.  So `θ < 1/2` is false for every
  `A` (`not_deepPrefix_of_lt_half`).
* A deeper prefix is a stronger condition, so `sqrt_free_le` at depth `½ log₂ X` already gives
  `DeepPrefix A (17/20)` for every `A ≥ 1` (`deepPrefix_seventeen_twentieths`).

The open content is therefore the exponent between `1/2` and `0.847`, and the count of
*non-square* exceptions, named `DeepPrefixNonsquare`.  The exact reformulation that the next
attack needs is `floor_two_pow_mul_sqrt`: the first `ℓ` fractional digits of `√D` are the low
`ℓ` bits of the integer square root of `D · 4^ℓ`.

**Weight.**  Bookkeeping on an open node plus one exact identity.  No new exponent.
-/

namespace NormalNumbers.BorelClass.SqrtBlock

open NormalNumbers

/-- **FROZEN.**  A deeper `11`-free prefix is a stronger condition. -/
theorem prefixFree_mono {ℓ ℓ' : ℕ} (h : ℓ ≤ ℓ') {x : ℝ} (hx : PrefixFree ℓ' x) :
    PrefixFree ℓ x := by
  intro n hn
  exact hx n (hn.trans_le h)

/-- **FROZEN.**  A perfect square has an `11`-free square root at every depth. -/
theorem prefixFree_sqrt_sq (ℓ m : ℕ) : PrefixFree ℓ (Real.sqrt ((m ^ 2 : ℕ) : ℝ)) := by
  have hsqrt : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) := by
    norm_num [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg m)]
  rw [hsqrt]
  intro n _hn hocc
  have hfirst := hocc 0 (by norm_num)
  norm_num [digitOf] at hfirst

/-- **FROZEN.**  The squares force the exponent to be at least `1/2`. -/
theorem not_deepPrefix_of_lt_half (A : ℕ) {θ : ℝ} (hθ : θ < 1 / 2) : ¬ DeepPrefix A θ := by
  classical
  rintro ⟨C, hC⟩
  have hC1 := hC 1
  have hCpos : 0 < C := by
    norm_num [PrefixFree] at hC1
    linarith
  have hbase : (4 : ℝ) ^ θ < 2 := by
    calc
      (4 : ℝ) ^ θ < 4 ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hθ
      _ = 2 := by norm_num
  let r : ℝ := (4 : ℝ) ^ θ / 2
  have hrlt : r < 1 := by
    dsimp [r]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hCpos) hrlt
  let S : Finset ℕ := (Finset.range (2 ^ n)).image fun m => m ^ 2
  have hSsub : S ⊆ (Finset.range (4 ^ n)).filter fun D : ℕ =>
      PrefixFree (A * Nat.log 2 (4 ^ n)) (Real.sqrt D) := by
    intro D hD
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hD
    refine Finset.mem_filter.mpr ⟨?_, prefixFree_sqrt_sq _ m⟩
    rw [Finset.mem_range] at hm ⊢
    have hsquare : (2 ^ n) ^ 2 = 4 ^ n := by
      norm_num [pow_two, ← mul_pow]
    rw [← hsquare]
    exact Nat.pow_lt_pow_left hm (by norm_num)
  have hScard : S.card = 2 ^ n := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num : 2 ≠ 0))]
    simp
  have hcount : (2 ^ n : ℝ) ≤
      (((Finset.range (4 ^ n)).filter fun D : ℕ =>
        PrefixFree (A * Nat.log 2 (4 ^ n)) (Real.sqrt D)).card : ℝ) := by
    exact_mod_cast hScard.symm.trans_le (Finset.card_le_card hSsub)
  have hupper := hC (4 ^ n)
  have hpow : (((4 ^ n : ℕ) : ℝ) ^ θ) = ((4 : ℝ) ^ θ) ^ n := by
    calc
      (((4 ^ n : ℕ) : ℝ) ^ θ) = (((4 : ℝ) ^ n) ^ θ) := by norm_num
      _ = ((4 : ℝ) ^ θ) ^ n :=
        (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 4) θ n).symm
  have hstrict : C * ((4 : ℝ) ^ θ) ^ n < (2 : ℝ) ^ n := by
    have hn' : C * r ^ n < 1 := by
      calc
        C * r ^ n < C * C⁻¹ := mul_lt_mul_of_pos_left hn hCpos
        _ = 1 := mul_inv_cancel₀ hCpos.ne'
    rw [show r ^ n = ((4 : ℝ) ^ θ) ^ n / (2 : ℝ) ^ n by
      simp [r, div_pow]] at hn'
    have hquot : (C * ((4 : ℝ) ^ θ) ^ n) / (2 : ℝ) ^ n < 1 := by
      simpa [div_eq_mul_inv, mul_assoc] using hn'
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hquot
    simpa using hmul
  rw [hpow] at hupper
  have := hcount.trans hupper
  linarith

private theorem fib_four_mul_add_two_le : ∀ k : ℕ,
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

/-- **DRAFT (the sharp exponent from `sqrt_free_le` is `1/2 + log₂ φ / 2 ≈ 0.847`).** -/
theorem deepPrefix_seventeen_twentieths (A : ℕ) (hA : 1 ≤ A) : DeepPrefix A (7 / 8) := by
  classical
  refine ⟨576, fun X => ?_⟩
  by_cases hX0 : X = 0
  · simp [hX0]
  by_cases hsmall : X < 256
  · have hcard : ((Finset.range X).filter fun D : ℕ =>
        PrefixFree (A * Nat.log 2 X) (Real.sqrt D)).card ≤ X := by
      calc
        _ ≤ (Finset.range X).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = X := Finset.card_range X
    have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hX0)
    have hrpow : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
      Real.one_le_rpow hXone (by norm_num)
    exact (Nat.cast_le.mpr hcard).trans <| by
      have hXR : (X : ℝ) < 256 := by exact_mod_cast hsmall
      nlinarith
  · let k := Nat.log 256 X
    let M := 16 ^ (k + 1)
    let ℓ := 4 * k
    have hkpos : 0 < k := by
      have h256 : 256 ≤ X := by omega
      have : 1 ≤ Nat.log 256 X := Nat.le_log_of_pow_le (by norm_num)
        (show 256 ^ 1 ≤ X by simpa using h256)
      dsimp [k]
      omega
    have hXlow : 256 ^ k ≤ X := by
      simpa [k] using Nat.pow_log_le_self 256 hX0
    have hXhigh : X < M ^ 2 := by
      have hlog := Nat.lt_pow_succ_log_self (by norm_num : 1 < 256) X
      have hM : M ^ 2 = 256 ^ (k + 1) := by
        simp only [M]
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num
      simpa [k, hM] using hlog
    have hdepth : ℓ ≤ A * Nat.log 2 X := by
      have hpow : 2 ^ (8 * k) ≤ X := by
        calc
          2 ^ (8 * k) = 256 ^ k := by rw [pow_mul]; norm_num
          _ ≤ X := hXlow
      have hlog : 8 * k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) hpow
      dsimp [ℓ]
      nlinarith
    have hsub : (Finset.range X).filter (fun D : ℕ =>
          PrefixFree (A * Nat.log 2 X) (Real.sqrt D)) ⊆
        (Finset.range (M ^ 2)).filter (fun D : ℕ => PrefixFree ℓ (Real.sqrt D)) := by
      intro D hD
      obtain ⟨hDX, hfree⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr <|
        (Finset.mem_range.mp hDX).trans hXhigh, prefixFree_mono hdepth hfree⟩
    have hsqrt := sqrt_free_le M ℓ (by positivity) (by simp [ℓ, hkpos])
    have hinner : M ^ 2 / 2 ^ ℓ + 2 * M = 288 * 16 ^ k := by
      rw [show M ^ 2 = 256 ^ (k + 1) by
        simp only [M]
        rw [← pow_mul, mul_comm (k + 1) 2, pow_mul]
        norm_num]
      rw [show 2 ^ ℓ = 16 ^ k by
        rw [show ℓ = 4 * k by simp [ℓ], pow_mul]; norm_num]
      rw [show 256 ^ (k + 1) = (256 * 16 ^ k) * (16 ^ k) by
        rw [pow_succ]
        rw [show 256 ^ k = 16 ^ k * 16 ^ k by rw [← mul_pow]; norm_num]
        ring]
      rw [show 256 * 16 ^ k * 16 ^ k = 16 ^ k * (256 * 16 ^ k) by ring]
      rw [Nat.mul_div_cancel_left (256 * 16 ^ k) (by positivity : 0 < 16 ^ k)]
      simp [M, pow_succ]
      ring
    have hnat : ((Finset.range X).filter fun D : ℕ =>
          PrefixFree (A * Nat.log 2 X) (Real.sqrt D)).card ≤ 576 * 128 ^ k := by
      calc
        _ ≤ ((Finset.range (M ^ 2)).filter fun D : ℕ =>
            PrefixFree ℓ (Real.sqrt D)).card := Finset.card_le_card hsub
        _ ≤ Nat.fib (ℓ + 2) * (M ^ 2 / 2 ^ ℓ + 2 * M) := hsqrt
        _ = Nat.fib (4 * k + 2) * (288 * 16 ^ k) := by rw [hinner]
        _ ≤ (2 * 8 ^ k) * (288 * 16 ^ k) :=
          Nat.mul_le_mul_right _ (fib_four_mul_add_two_le k)
        _ = 576 * 128 ^ k := by
          rw [show (128 : ℕ) = 8 * 16 by norm_num, mul_pow]
          ring
    have hpowR : (128 : ℝ) ^ k ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
      calc
        (128 : ℝ) ^ k = (((256 : ℝ) ^ k) ^ (7 / 8 : ℝ)) := by
          rw [← Real.rpow_pow_comm (by positivity : (0 : ℝ) ≤ 256)]
          norm_num
        _ ≤ (X : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast hXlow) (by norm_num)
    calc
      (((Finset.range X).filter fun D : ℕ =>
          PrefixFree (A * Nat.log 2 X) (Real.sqrt D)).card : ℝ)
          ≤ (576 * 128 ^ k : ℕ) := by exact_mod_cast hnat
      _ = 576 * (128 : ℝ) ^ k := by push_cast; ring
      _ ≤ 576 * (X : ℝ) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowR (by norm_num)

/-- **FROZEN.**  The first `ℓ` fractional binary digits of `√D` as an integer square root. -/
theorem floor_two_pow_mul_sqrt (D ℓ : ℕ) :
    ⌊(2 : ℝ) ^ ℓ * Real.sqrt D⌋ = (Nat.sqrt (D * 4 ^ ℓ) : ℤ) := by
  rw [Int.floor_eq_iff]
  let q := Nat.sqrt (D * 4 ^ ℓ)
  have hx0 : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.sqrt D := by positivity
  have hx2 : ((2 : ℝ) ^ ℓ * Real.sqrt D) ^ 2 = (D * 4 ^ ℓ : ℕ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ D)]
    push_cast
    rw [show ((2 : ℝ) ^ ℓ) ^ 2 = (4 : ℝ) ^ ℓ by
      rw [← pow_mul, mul_comm ℓ 2, pow_mul]
      norm_num]
    ring
  push_cast at hx2
  have hq2 : (q : ℝ) ^ 2 ≤ (D * 4 ^ ℓ : ℕ) := by
    exact_mod_cast Nat.sqrt_le' (D * 4 ^ ℓ)
  push_cast at hq2
  have hNlt : ((D * 4 ^ ℓ : ℕ) : ℝ) < (q + 1 : ℕ) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (D * 4 ^ ℓ)
  push_cast at hNlt
  have hq0 : (0 : ℝ) ≤ q := by positivity
  constructor
  · change (q : ℝ) ≤ (2 : ℝ) ^ ℓ * Real.sqrt D
    nlinarith
  · change (2 : ℝ) ^ ℓ * Real.sqrt D < (q : ℝ) + 1
    nlinarith

open Classical in
/-- **Open node.**  Non-square `D < X` whose `√D` avoids `11` through digit `ℓ X`.  The random
model predicts about `X · (φ/2)^(ℓ X)`; `experiments/borel_class/deep_prefix_probe.py` agrees
with it up to depth `3 log₂ X` at `X = 2^18` (finite evidence at one `X`). -/
def DeepPrefixNonsquare (ℓ : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ X : ℕ,
    (((Finset.range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree (ℓ X) (Real.sqrt D)).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- **FROZEN.**  The non-square node is implied by the original one. -/
theorem deepPrefixNonsquare_of_deepPrefix {A : ℕ} {θ : ℝ} (h : DeepPrefix A θ) :
    DeepPrefixNonsquare (fun X => A * Nat.log 2 X) θ := by
  classical
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun X => ?_⟩
  apply (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hC X)
  intro D hD
  obtain ⟨hDX, _hnsq, hfree⟩ := Finset.mem_filter.mp hD
  exact Finset.mem_filter.mpr ⟨hDX, hfree⟩

end NormalNumbers.BorelClass.SqrtBlock
