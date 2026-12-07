/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OnesTransfer
import NormalNumbers.SqrtTwoRoutes.PairSqrtCount

/-!
# Runs of ones in odd multiples of a pure radical, with no literature input 🌱

For a positive irrational `x` with `x^d = M` (`d ≥ 1`, `M` a
natural number) and any `H ≥ 1`, put `z = H x`, `Z = ⌊z⌋ + 1`, `b = d Z^(d-1)`,
`w₀ = wt ⌊z⌋` (binary weight, `PairSqrtCount.wt`).

* **`radical_ones`**: for EVERY `N`, `N - b ≤ (w₀ + onesCount z N)^d` (natural subtraction).
  Proof (the classical digit-sum argument, not new): with `T = 2^N`, `A = ⌊T z⌋`, `J = H^d M`,
  `A^d < J T^d` (irrationality) and `r = J T^d - A^d < d (T z)^(d-1) ≤ 2^b T^(d-1)` by
  `u^d - A^d = (u - A) Σ u^i A^(d-1-i)` (`geom_sum₂_mul`).  So the bits of `A^d` in positions
  `[(d-1)N + b, dN)` are all ones (`band`), `N - b ≤ wt (A^d) ≤ wt (A)^d` (`wt_pow_le`, from
  `wt_mul_le`), and `wt A = w₀ + onesCount z N` (`wt_floor`, from `wt_code`).
* **`radical_runs`** (unconditional, explicit, every `N`): with `H = cH k`, `C = cC k`,
  `N - b ≤ (w₀ + (C + 1) · Σ_{o ∈ menu k} occCount (o x) (ones k) (N + C))^d`.
  This is `radical_ones` composed with `OnesTransfer.ones_le_occ`.  No `BBCPOnes`.
* **`radical_runs_fixed`**: one fixed odd `o < 3 · 2^k` with
  `(N - b)^(1/d) - w₀ ≤ (C + 1) |menu| · occCount (o x) (ones k) (N + C)` for arbitrarily
  large `N` (an unbounded set, not all `N`; the winner is not identified).
* **`rootTwo_runs`**: the instance `x = 2^(1/d)`, `d ≥ 2` (`M = 2`; irrational by
  `irrational_nrt_of_notint_nrt`, since `1 < x < 2`).

Weight.  The digit-sum lower bound `#ones ≳ N^(1/d)` for such radicals is classical (it is the
pure-radical case of Bailey-Borwein-Crandall-Pomerance, whose general theorem is the cited
`OnesTransfer.BBCPOnes`); it is not claimed as new.  The point here is a kernel-checked chain from
the integer identity to runs of `k` ones across the fixed odd menu, for an infinite family in
every degree, with no literature premise.  Nothing is said about `o = 1` or about unscaled
adjacent bits.
-/

namespace NormalNumbers.SqrtTwoRoutes.RadicalOnes

open NormalNumbers TriplePin ChangeTransfer OnesTransfer
open NormalNumbers.SqrtTwoRoutes.PairSqrtCount (wt wt_one wt_shift_add wt_two_pow_sub_one wt_mul_le
  wt_code)
open NormalNumbers.SqrtTwoRoutes.MenuCount (code code_nonneg code_lt)

/-! ## Binary weight -/

theorem wt_pow_le (a : ℕ) : ∀ d, wt (a ^ d) ≤ wt a ^ d
  | 0 => by simp [wt_one]
  | d + 1 => by
    rw [pow_succ, pow_succ]
    exact (wt_mul_le _ _).trans (Nat.mul_le_mul_right _ (wt_pow_le a d))

/-- **The band of ones.**  For `1 ≤ J` and `1 ≤ r ≤ 2^m`, `J 2^(L+m) - r` has at least `L` ones
(bits `m, …, m + L - 1`). -/
theorem band (J r m L : ℕ) (hJ : 1 ≤ J) (hr1 : 1 ≤ r) (hr : r ≤ 2 ^ m) :
    L ≤ wt (J * 2 ^ (L + m) - r) := by
  set P := 2 ^ m
  set Q := 2 ^ L
  have hQ : 1 ≤ Q := Nat.one_le_two_pow
  have hpow : 2 ^ (L + m) = Q * P := by rw [pow_add]
  set U := (J - 1) * (Q * P)
  set V := (Q - 1) * P
  have e1 : J * (Q * P) = U + Q * P := by
    simp only [U]; obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have e2 : Q * P = V + P := by
    have hq : Q = (Q - 1) + 1 := by omega
    simp only [V]; nth_rewrite 1 [hq]; ring
  have hsplit : J * 2 ^ (L + m) - r = (J - 1) * 2 ^ (L + m) + ((Q - 1) * P + (P - r)) := by
    rw [hpow]; change _ = U + (V + (P - r)); omega
  have hin : (Q - 1) * P + (P - r) < 2 ^ (L + m) := by
    rw [hpow]; change V + (P - r) < Q * P; omega
  rw [hsplit, wt_shift_add _ _ _ hin, wt_shift_add _ _ _ (by omega : P - r < 2 ^ m),
    wt_two_pow_sub_one]
  omega

/-- `wt ⌊2^N z⌋ = wt ⌊z⌋ + onesCount z N` for `z ≥ 0`. -/
theorem wt_floor (z : ℝ) (hz : 0 ≤ z) (N : ℕ) :
    wt ⌊(2 : ℝ) ^ N * z⌋₊ = wt ⌊z⌋₊ + onesCount z N := by
  have hcode : (⌊(2 : ℝ) ^ N * z⌋₊ : ℤ) = ⌊z⌋₊ * 2 ^ N + code N z := by
    rw [Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor hz]
    unfold MenuCount.code
    have e : (2 : ℝ) ^ N * z = 2 ^ N * Int.fract z + ((⌊z⌋ * 2 ^ N : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [e, Int.floor_add_intCast]; ring
  have hc0 := code_nonneg N z
  have hc1 := code_lt N z
  have hnat : ⌊(2 : ℝ) ^ N * z⌋₊ = ⌊z⌋₊ * 2 ^ N + (code N z).toNat := by
    have : ((⌊z⌋₊ * 2 ^ N + (code N z).toNat : ℕ) : ℤ) = ⌊z⌋₊ * 2 ^ N + code N z := by
      push_cast; rw [Int.toNat_of_nonneg hc0]
    exact_mod_cast hcode.trans this.symm
  have hlt : (code N z).toNat < 2 ^ N := by
    have h := hc1
    rw [← Int.toNat_of_nonneg hc0] at h
    exact_mod_cast h
  rw [hnat, wt_shift_add _ _ _ hlt, wt_code]
  congr 1
  unfold onesCount
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have := dg_le z i
  unfold dg at this ⊢
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]

/-! ## The radical identity -/

/-- **One bits of a pure radical, every prefix.**  For irrational `x > 0` with `x^d = M`,
`d ≥ 1`, and `H ≥ 1`: `N - d (⌊H x⌋ + 1)^(d-1) ≤ (wt ⌊H x⌋ + onesCount (H x) N)^d`. -/
theorem radical_ones {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) {d M : ℕ} (hd : 1 ≤ d)
    (hxM : x ^ d = M) {H : ℕ} (hH : 0 < H) (N : ℕ) :
    N - d * (⌊(H : ℝ) * x⌋₊ + 1) ^ (d - 1) ≤
      (wt ⌊(H : ℝ) * x⌋₊ + onesCount ((H : ℝ) * x) N) ^ d := by
  set z := (H : ℝ) * x with hzdef
  set Z := ⌊z⌋₊ + 1
  set b := d * Z ^ (d - 1)
  have hz0 : 0 < z := by positivity
  rcases lt_or_ge N b with hNb | hNb
  · rw [Nat.sub_eq_zero_of_le hNb.le]; exact Nat.zero_le _
  set u := (2 : ℝ) ^ N * z with hudef
  have hu0 : 0 < u := by positivity
  set A := ⌊u⌋₊
  have hAu : (A : ℝ) ≤ u := Nat.floor_le hu0.le
  have hAu1 : u < A + 1 := Nat.lt_floor_add_one u
  have hirr : Irrational u := by
    have hm : 0 < 2 ^ N * H := by positivity
    have := hx.natCast_mul (m := 2 ^ N * H) (by omega)
    convert this using 1; simp only [hudef, hzdef]; push_cast; ring
  have hAlt : (A : ℝ) < u := lt_of_le_of_ne hAu (fun h => hirr ⟨A, by rw [← h]; simp⟩)
  set J := H ^ d * M
  have hud : u ^ d = ((J * 2 ^ (d * N) : ℕ) : ℝ) := by
    simp only [hudef, hzdef, J]; push_cast
    rw [mul_pow, mul_pow, hxM, ← pow_mul, mul_comm N d]; ring
  -- `A^d < J T^d`
  have hlt : A ^ d < J * 2 ^ (d * N) := by
    have : (A : ℝ) ^ d < u ^ d := pow_lt_pow_left₀ hAlt (Nat.cast_nonneg _) (by omega)
    rw [hud] at this; exact_mod_cast this
  have hJ : 1 ≤ J := by
    have hM : 0 < M := by
      have : (0 : ℝ) < M := by rw [← hxM]; positivity
      exact_mod_cast this
    simp only [J]; have := pow_pos hH d; nlinarith
  set r := J * 2 ^ (d * N) - A ^ d
  have hr1 : 1 ≤ r := by simp only [r]; omega
  -- `r < d u^(d-1) ≤ 2^b T^(d-1)`
  have hgeom : u ^ d - (A : ℝ) ^ d ≤ (u - A) * (d * u ^ (d - 1)) := by
    rw [← geom_sum₂_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ∑ i ∈ Finset.range d, u ^ i * (A : ℝ) ^ (d - 1 - i)
        ≤ ∑ _i ∈ Finset.range d, u ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_range] at hi
          calc u ^ i * (A : ℝ) ^ (d - 1 - i) ≤ u ^ i * u ^ (d - 1 - i) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hAu _)
                  (by positivity)
            _ = u ^ (d - 1) := by rw [← pow_add]; congr 1; omega
      _ = d * u ^ (d - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hzZ : z < Z := by simp only [Z]; push_cast; exact Nat.lt_floor_add_one z
  have hud1 : u ^ (d - 1) ≤ (2 : ℝ) ^ ((d - 1) * N) * (Z : ℝ) ^ (d - 1) := by
    rw [hudef, mul_pow, ← pow_mul, mul_comm N (d - 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0.le hzZ.le _) (by positivity)
  have hrR : (r : ℝ) < d * ((2 : ℝ) ^ ((d - 1) * N) * (Z : ℝ) ^ (d - 1)) := by
    have hcast : (r : ℝ) = u ^ d - (A : ℝ) ^ d := by
      simp only [r]; rw [Nat.cast_sub hlt.le, ← hud]; push_cast; ring
    have hpos : (0 : ℝ) < d * u ^ (d - 1) := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have h1 : (u - A) * (d * u ^ (d - 1)) < 1 * (d * u ^ (d - 1)) :=
      mul_lt_mul_of_pos_right (by linarith) hpos
    have h2 : (d : ℝ) * u ^ (d - 1) ≤ d * ((2 : ℝ) ^ ((d - 1) * N) * (Z : ℝ) ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hud1 (Nat.cast_nonneg _)
    rw [hcast]; linarith
  have hbr : r ≤ 2 ^ ((d - 1) * N + b) := by
    have h1 : r < d * (2 ^ ((d - 1) * N) * Z ^ (d - 1)) := by exact_mod_cast hrR
    have h2 : b < 2 ^ b := Nat.lt_two_pow_self
    have h3 : d * (2 ^ ((d - 1) * N) * Z ^ (d - 1)) = 2 ^ ((d - 1) * N) * b := by
      simp only [b]; ring
    rw [pow_add]
    have : 2 ^ ((d - 1) * N) * b ≤ 2 ^ ((d - 1) * N) * 2 ^ b :=
      Nat.mul_le_mul_left _ h2.le
    omega
  -- the band
  have hAd : A ^ d = J * 2 ^ ((N - b) + ((d - 1) * N + b)) - r := by
    have e : (N - b) + ((d - 1) * N + b) = d * N := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [Nat.add_mul, one_mul]; omega
    rw [e]; simp only [r]; omega
  have hband := band J r ((d - 1) * N + b) (N - b) hJ hr1 hbr
  rw [← hAd] at hband
  calc N - b ≤ wt (A ^ d) := hband
    _ ≤ wt A ^ d := wt_pow_le A d
    _ = (wt ⌊z⌋₊ + onesCount z N) ^ d := by rw [wt_floor z hz0.le N]

/-! ## Runs of ones across the fixed menu -/

/-- **The explicit unconditional run count** (every `N`): with `H = cH k`, `C = cC k`,
`N - d (⌊H x⌋ + 1)^(d-1) ≤ (wt ⌊H x⌋ + (C + 1) · Σ_{o ∈ menu k} occCount (o x) (ones k) (N + C))^d`. -/
theorem radical_runs (k : ℕ) {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) {d M : ℕ} (hd : 1 ≤ d)
    (hxM : x ^ d = M) (N : ℕ) :
    N - d * (⌊(cH k : ℝ) * x⌋₊ + 1) ^ (d - 1) ≤
      (wt ⌊(cH k : ℝ) * x⌋₊ +
        (cC k + 1) * ∑ o ∈ menu k, ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (N + cC k)) ^ d :=
  (radical_ones hx hx0 hd hxM (cH_pos k) N).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (ones_le_occ k hx N) _) d)

/-- **One fixed odd multiplier** (unconditional): one odd `o < 3 · 2^k` has
`(N - b)^(1/d) - w₀ ≤ (C + 1) |menu| · occCount (o x) (ones k) (N + C)` for arbitrarily large `N`. -/
theorem radical_runs_fixed (k : ℕ) {x : ℝ} (hx : Irrational x) (hx0 : 0 < x) {d M : ℕ}
    (hd : 1 ≤ d) (hxM : x ^ d = M) :
    ∃ o ∈ menu k, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      ((N - d * (⌊(cH k : ℝ) * x⌋₊ + 1) ^ (d - 1) : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) -
          wt ⌊(cH k : ℝ) * x⌋₊ ≤
        ((cC k + 1) * (menu k).card : ℕ) *
          (ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (N + cC k) : ℝ) := by
  have hF : ∀ T, onesCount ((cH k : ℝ) * x) T ≤ (cC (ones k).length + 1) *
      ∑ o ∈ menu (ones k).length,
        ChangeTransfer.occCount ((o : ℝ) * x) (ones k) (T + cC (ones k).length) := by
    intro T; rw [ones_length]; exact ones_le_occ k hx T
  have hg : ∃ n₀, ∀ N ≥ n₀,
      ((N - d * (⌊(cH k : ℝ) * x⌋₊ + 1) ^ (d - 1) : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) -
        wt ⌊(cH k : ℝ) * x⌋₊ ≤ onesCount ((cH k : ℝ) * x) N := by
    refine ⟨0, fun N _ => ?_⟩
    have h := radical_ones hx hx0 hd hxM (cH_pos k) N
    set a := wt ⌊(cH k : ℝ) * x⌋₊ + onesCount ((cH k : ℝ) * x) N
    have hR : ((N - d * (⌊(cH k : ℝ) * x⌋₊ + 1) ^ (d - 1) : ℕ) : ℝ) ≤ (a : ℝ) ^ d := by
      exact_mod_cast h
    have hroot := Real.rpow_le_rpow (Nat.cast_nonneg _) hR (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)] at hroot
    simp only [a] at hroot; push_cast at hroot
    linarith
  obtain ⟨o, ho, hfreq⟩ := fixed_of_transfer (ones k) x _ hF hg
  rw [ones_length] at ho hfreq
  exact ⟨o, ho, hfreq⟩

/-! ## Every root of two -/

lemma rootTwo_facts {d : ℕ} (hd : 2 ≤ d) :
    0 < (2 : ℝ) ^ ((d : ℝ)⁻¹) ∧ ((2 : ℝ) ^ ((d : ℝ)⁻¹)) ^ d = ((2 : ℕ) : ℝ) ∧
      Irrational ((2 : ℝ) ^ ((d : ℝ)⁻¹)) := by
  set x := (2 : ℝ) ^ ((d : ℝ)⁻¹)
  have hx0 : 0 < x := by positivity
  have hxd : x ^ d = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  refine ⟨hx0, by rw [hxd]; norm_num, ?_⟩
  apply irrational_nrt_of_notint_nrt d 2 (by rw [hxd]; norm_num) _ (by omega)
  rintro ⟨y, hy⟩
  have h1 : 1 < x := Real.one_lt_rpow (by norm_num) (by positivity)
  have h2 : x < 2 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ^ d ≤ x ^ d := pow_le_pow_left₀ (by norm_num) hc d
    rw [hxd] at this
    have : (2 : ℝ) ^ 2 ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    norm_num at *; linarith
  rw [hy] at h1 h2
  have : (1 : ℤ) < y := by exact_mod_cast h1
  have : y < (2 : ℤ) := by exact_mod_cast h2
  omega

/-- **Every root of two.**  For `d ≥ 2` and `x = 2^(1/d)`, every `k` and every `N`:
`N - d (⌊H x⌋ + 1)^(d-1) ≤ (wt ⌊H x⌋ + (C + 1) · Σ_{o ∈ menu k} occCount (o x) (ones k) (N + C))^d`. -/
theorem rootTwo_runs {d : ℕ} (hd : 2 ≤ d) (k N : ℕ) :
    N - d * (⌊(cH k : ℝ) * (2 : ℝ) ^ ((d : ℝ)⁻¹)⌋₊ + 1) ^ (d - 1) ≤
      (wt ⌊(cH k : ℝ) * (2 : ℝ) ^ ((d : ℝ)⁻¹)⌋₊ +
        (cC k + 1) * ∑ o ∈ menu k,
          ChangeTransfer.occCount ((o : ℝ) * (2 : ℝ) ^ ((d : ℝ)⁻¹)) (ones k) (N + cC k)) ^ d := by
  obtain ⟨h0, hp, hirr⟩ := rootTwo_facts hd
  exact radical_runs k hirr h0 (by omega) hp N

end NormalNumbers.SqrtTwoRoutes.RadicalOnes
