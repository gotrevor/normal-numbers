/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RadicalOnes

/-!
# `11` in `x` or `3x` for every upper real quadratic root, `Ω(√N)`, no literature input 🔢

* **`ones_mul_le`** (finite digit-sum comparison, every real `y`, every `m`, every `N`):
  `onesCount (m y) N ≤ wt m · onesCount y N + m`.  With `f = fract y`, `A = ⌊2^N f⌋` and
  `e = ⌊m fract (2^N f)⌋ < m`, the `N`-bit code of `m y` is `(m A + e) mod 2^N`; reducing mod
  `2^N` only drops high bits (`wt_mod_le`), and `wt (m A + e) ≤ wt m · wt A + e` (`wt_mul_le`,
  `wt_add`, `wt_le_self`).  It transfers lower bounds on ones BACK from an integer multiple to
  the original stream, with the same exponent; integer offsets cost nothing (`onesCount_add_int`).
* **`upper_quadratic_pair`** (explicit, every `N`): for integers `a > 0`, `b`, `c` and an irrational
  real root `x` of `a x² + b x + c` with `2 a x + b > 0` (the larger root), `Δ = b² - 4ac`,
  `s = √Δ`, `m = 2a`:
  `N - 2 (⌊3 s⌋ + 1) ≤ (wt ⌊3 s⌋ + wt m · (2 B(N) + 2) + m)²`, where `B(N) = hits x N` counts
  the starts `n < N` of `11` in `x` or in `3x` (`PairSqrtCount.hits`).
  Proof: `2 a x + b = s` exactly, so `3 s = m (3x) + 3b` has the digits of `m (3x)`;
  `RadicalOnes.radical_ones` at `H = 3`, `d = 2` bounds the ones of `3s` below; `ones_mul_le`
  passes this to the ones of `3x`; `PairSqrtCount.ones_le_two_hits` passes it to `B(N)`.
* **`upper_quadratic_pair_sqrt`**: hence `c √N ≤ B(N)` for all large `N`, some `c > 0`.

Scope.  This is a proof for an ORIENTED quadratic root (the larger one, `2 a x + b > 0`), with the
fixed pair `{x, 3x}`, no growing menu, no shift, and no literature premise.  For the smaller root,
applying it to `-x` gives `00` instead of `11`; the `11` direction there is left open for this
method.  The underlying digit-sum bound (ones of a quadratic irrational `≳ √N`) is classical (the
quadratic case of Bailey-Borwein-Crandall-Pomerance) and is not claimed as new.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadraticPair

open NormalNumbers TriplePin ChangeTransfer OnesTransfer RadicalOnes
open NormalNumbers.SqrtTwoRoutes.PairSqrtCount (wt wt_bit wt_shift_add wt_mul_le wt_add wt_code hits
  ones3 ones_le_two_hits)
open NormalNumbers.SqrtTwoRoutes.MenuCount (code code_nonneg code_lt)

/-! ## Binary weight facts -/

theorem wt_le_self (n : ℕ) : wt n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [NormalNumbers.SqrtTwoRoutes.PairSqrtCount.wt_zero]
    · have e : n = 2 * (n / 2) + n % 2 := by omega
      rw [e, wt_bit _ _ (Nat.mod_lt _ (by norm_num))]
      have := ih (n / 2) (by omega)
      omega

theorem wt_mod_le (n N : ℕ) : wt (n % 2 ^ N) ≤ wt n := by
  have e : n = (n / 2 ^ N) * 2 ^ N + n % 2 ^ N := by
    rw [mul_comm]; exact (Nat.div_add_mod n _).symm
  have h := wt_shift_add (n / 2 ^ N) N (n % 2 ^ N) (Nat.mod_lt _ (by positivity))
  rw [← e] at h
  omega

/-! ## Counting ones through codes -/

theorem onesCount_eq_wt (z : ℝ) (N : ℕ) : onesCount z N = wt (code N z).toNat := by
  rw [wt_code]
  unfold onesCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have := dg_le z i
  unfold dg at this ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]

theorem onesCount_add_int (z : ℝ) (j : ℤ) (N : ℕ) : onesCount (z + j) N = onesCount z N := by
  unfold onesCount dg; simp only [Int.fract_add_intCast]

/-- **The finite digit-sum comparison.**  For every `m`, real `y` and `N`:
`onesCount (m y) N ≤ wt m · onesCount y N + m`. -/
theorem ones_mul_le (m : ℕ) (y : ℝ) (N : ℕ) :
    onesCount ((m : ℝ) * y) N ≤ wt m * onesCount y N + m := by
  rw [onesCount_eq_wt, onesCount_eq_wt]
  set f := Int.fract y
  set F := (2 : ℝ) ^ N * f
  have hf0 := Int.fract_nonneg y
  have hF0 : 0 ≤ F := by positivity
  set A := ⌊F⌋₊
  set θ := F - A
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith [Nat.floor_le hF0]
  have hθ1 : θ < 1 := by simp only [θ]; linarith [Nat.lt_floor_add_one F]
  set e := ⌊(m : ℝ) * θ⌋₊
  have he : e ≤ m := by
    have : (m : ℝ) * θ ≤ m := by
      have := mul_le_mul_of_nonneg_left hθ1.le (Nat.cast_nonneg m (α := ℝ)); linarith
    have := Nat.floor_le_floor this
    rwa [Nat.floor_natCast] at this
  have hA : (code N y).toNat = A := by
    unfold MenuCount.code
    rw [← Int.natCast_floor_eq_floor hF0, Int.toNat_natCast]
  -- the code of `m y`
  set q := ⌊(m : ℝ) * f⌋
  have hq0 : 0 ≤ q := Int.floor_nonneg.2 (by positivity)
  have hcode : code N ((m : ℝ) * y) = ((m * A + e : ℕ) : ℤ) - 2 ^ N * q := by
    unfold MenuCount.code
    have hfr : Int.fract ((m : ℝ) * y) = (m : ℝ) * f - q := by
      have e1 : (m : ℝ) * y = (m : ℝ) * f + ((m * ⌊y⌋ : ℤ) : ℝ) := by
        simp only [f, Int.fract]; push_cast; ring
      rw [e1, Int.fract_add_intCast, Int.fract]
    rw [hfr]
    have e2 : (2 : ℝ) ^ N * ((m : ℝ) * f - q) =
        (m : ℝ) * θ + ((((m * A : ℕ) : ℤ) - 2 ^ N * q : ℤ) : ℝ) := by
      simp only [θ, F]; push_cast; ring
    rw [e2, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor (by positivity)]
    push_cast; ring
  have hc0 := code_nonneg N ((m : ℝ) * y)
  have hc1 := code_lt N ((m : ℝ) * y)
  have hmod : (code N ((m : ℝ) * y)).toNat = (m * A + e) % 2 ^ N := by
    set c := (code N ((m : ℝ) * y)).toNat
    have hcz : (c : ℤ) = code N ((m : ℝ) * y) := Int.toNat_of_nonneg hc0
    have hclt : c < 2 ^ N := by
      have : (c : ℤ) < 2 ^ N := by rw [hcz]; exact hc1
      exact_mod_cast this
    have hsum : m * A + e = c + 2 ^ N * q.toNat := by
      have : ((m * A + e : ℕ) : ℤ) = (c : ℤ) + 2 ^ N * (q.toNat : ℤ) := by
        rw [hcz, hcode, Int.toNat_of_nonneg hq0]; ring
      exact_mod_cast this
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hclt]
  rw [hmod, hA]
  calc wt ((m * A + e) % 2 ^ N) ≤ wt (m * A + e) := wt_mod_le _ _
    _ ≤ wt (m * A) + wt e := wt_add _ _
    _ ≤ wt m * wt A + e := Nat.add_le_add (wt_mul_le _ _) (wt_le_self e)
    _ ≤ wt m * wt A + m := by omega

/-! ## The upper quadratic root -/

lemma ones3_eq (x : ℝ) (N : ℕ) : ones3 x 0 N = onesCount (3 * x) N := by
  unfold ones3 onesCount
  rw [Finset.card_filter, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro i _
  have := dg_le (3 * x) i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]

/-- **`11` in `x` or `3x` for the larger root of an integer quadratic, explicit, every `N`.**
For integers `a > 0`, `b`, `c` and an irrational real `x` with `a x² + b x + c = 0` and
`2 a x + b > 0`, with `s = √(b² - 4ac)` and `m = 2a`:
`N - 2 (⌊3 s⌋ + 1) ≤ (wt ⌊3 s⌋ + wt m · (2 B(N) + 2) + m)²`. -/
theorem upper_quadratic_pair (a b c : ℤ) (ha : 0 < a) {x : ℝ} (hx : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0) (hup : 0 < 2 * (a : ℝ) * x + b) (N : ℕ) :
    N - 2 * (⌊3 * Real.sqrt ((b ^ 2 - 4 * a * c : ℤ) : ℝ)⌋₊ + 1) ≤
      (wt ⌊3 * Real.sqrt ((b ^ 2 - 4 * a * c : ℤ) : ℝ)⌋₊ +
        wt (2 * a.toNat) * (2 * hits x N + 2) + 2 * a.toNat) ^ 2 := by
  set Δ : ℤ := b ^ 2 - 4 * a * c
  set s := 2 * (a : ℝ) * x + b with hs
  have hsq : s ^ 2 = (Δ : ℝ) := by
    simp only [s, Δ]; push_cast; linear_combination (4 * (a : ℝ)) * hroot
  have hΔ0 : 0 ≤ Δ := by
    have : (0 : ℝ) ≤ Δ := by rw [← hsq]; positivity
    exact_mod_cast this
  have hsqrt : Real.sqrt (Δ : ℝ) = s := by
    rw [← hsq, Real.sqrt_sq hup.le]
  set D := Δ.toNat
  have hD : ((D : ℕ) : ℝ) = (Δ : ℝ) := by
    simp only [D]; exact_mod_cast Int.toNat_of_nonneg hΔ0
  have hs_irr : Irrational s := by
    have h2a : (2 * a : ℤ) ≠ 0 := by omega
    have := (hx.intCast_mul h2a).add_intCast b
    convert this using 1; simp only [s]; push_cast; ring
  -- ones of `3 s`
  have hR := radical_ones hs_irr hup (d := 2) (M := D) (by norm_num) (by rw [hsq, hD])
    (H := 3) (by norm_num) N
  simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one] at hR
  -- `3 s = m (3x) + 3b`
  set m := 2 * a.toNat
  have hm : (m : ℝ) = 2 * (a : ℝ) := by
    have h1 : ((a.toNat : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha.le
    simp only [m]; push_cast; rw [h1]
  have h3s : 3 * s = (m : ℝ) * (3 * x) + ((3 * b : ℤ) : ℝ) := by
    rw [hm]; simp only [s]; push_cast; ring
  have hones : onesCount (3 * s) N ≤ wt m * onesCount (3 * x) N + m := by
    rw [h3s, onesCount_add_int]; exact ones_mul_le m (3 * x) N
  have hhits : onesCount (3 * x) N ≤ 2 * hits x N + 2 := by
    rw [← ones3_eq]; exact ones_le_two_hits x N
  rw [hsqrt]
  calc N - 2 * (⌊3 * s⌋₊ + 1) ≤ (wt ⌊3 * s⌋₊ + onesCount (3 * s) N) ^ 2 := hR
    _ ≤ (wt ⌊3 * s⌋₊ + wt m * (2 * hits x N + 2) + m) ^ 2 := by
        apply Nat.pow_le_pow_left
        have := Nat.mul_le_mul_left (wt m) hhits
        omega

/-- **`Ω(√N)`**: under the same hypotheses, `c √N ≤ B(N)` for all large `N`, some `c > 0`. -/
theorem upper_quadratic_pair_sqrt (a b c : ℤ) (ha : 0 < a) {x : ℝ} (hx : Irrational x)
    (hroot : (a : ℝ) * x ^ 2 + b * x + c = 0) (hup : 0 < 2 * (a : ℝ) * x + b) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, κ * Real.sqrt N ≤ hits x N := by
  set B := 2 * (⌊3 * Real.sqrt ((b ^ 2 - 4 * a * c : ℤ) : ℝ)⌋₊ + 1)
  set w := wt ⌊3 * Real.sqrt ((b ^ 2 - 4 * a * c : ℤ) : ℝ)⌋₊
  set W := wt (2 * a.toNat)
  set m := 2 * a.toNat
  set R : ℝ := w + 2 * W + m
  have hW : 0 < W := by
    have h1 : 2 * a.toNat ≠ 0 := by omega
    by_contra h0
    push Not at h0
    have : W = 0 := by omega
    -- `wt n = 0` forces `n = 0`
    have hpos : 0 < 2 * a.toNat := by omega
    have key : ∀ n, 0 < n → 0 < wt n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have e : n = 2 * (n / 2) + n % 2 := by omega
        rw [e, wt_bit _ _ (Nat.mod_lt _ (by norm_num))]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · rw [h]; have := ih (n / 2) (by omega) (by omega); omega
        · omega
    have := key _ hpos
    omega
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hR0 : 0 ≤ R := by positivity
  refine ⟨1 / (8 * W), by positivity, 2 * B + ⌈(4 * R) ^ 2⌉₊, fun N hN => ?_⟩
  have h := upper_quadratic_pair a b c ha hx hroot hup N
  set h' := hits x N
  have hNB : B ≤ N - B := by omega
  have hNR : (4 * R) ^ 2 ≤ (N : ℝ) := by
    have := Nat.le_ceil ((4 * R) ^ 2)
    have : (⌈(4 * R) ^ 2⌉₊ : ℝ) ≤ N := by exact_mod_cast (by omega : ⌈(4 * R) ^ 2⌉₊ ≤ N)
    linarith
  -- `√(N - B) ≤ R + 2 W h'`
  have hreal : ((N - B : ℕ) : ℝ) ≤ (R + 2 * W * h') ^ 2 := by
    have : ((N - B : ℕ) : ℝ) ≤ (((w + W * (2 * h' + 2) + m) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    simp only [R]; push_cast at this ⊢; nlinarith
  have hroot' : Real.sqrt ((N - B : ℕ) : ℝ) ≤ R + 2 * W * h' :=
    Real.sqrt_le_iff.2 ⟨by positivity, hreal⟩
  -- `√N / 2 ≤ √(N - B)`
  have hhalf : Real.sqrt N / 2 ≤ Real.sqrt ((N - B : ℕ) : ℝ) := by
    have h2 : (N : ℝ) / 4 ≤ ((N - B : ℕ) : ℝ) := by
      have : N ≤ 2 * (N - B) := by omega
      have : (N : ℝ) ≤ 2 * ((N - B : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  -- `4R ≤ √N`
  have hRN : 4 * R ≤ Real.sqrt N := by
    rw [show 4 * R = Real.sqrt ((4 * R) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hNR
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

end NormalNumbers.SqrtTwoRoutes.QuadraticPair
