/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LacunaryQuadratic
import Mathlib.Algebra.Polynomial.Expand
import Architect

/-!
# The lacunary quadratics have no exception, at every depth the series displays

Lane E; see `../../../MAZE.md` (row "Borel class: the
two faces of the real carry").

`LacunaryQuadratic.lacunary_quadratic_hit` puts `11` into the small root of `a x² - 2^L x + c`
whenever a displayed block `C_k a^k c^(k+1)` has two adjacent ones; the Maze row recorded
"whether every `a, c` has such a block by `k = 4`" as open (computation to `3000`).

**The block hypothesis always holds, by the odd part modulo 4.**  For even `k` the odd part of
`C_k a^k c^(k+1)` is `odd(C_k) · odd(c)` modulo `4` (odd squares are `1`), and a number whose odd
part is `3 (mod 4)` has adjacent ones at its lowest set bit.

* `exists_block_pair`: block `0` (`= c`) or block `4` (`= 14 a⁴ c⁵`, `odd(14) = 7`) has a pair.
* `lacunary_hit`: so for **every** `a, c ≥ 1` and `(ac)^6 4^7 < 2^L` the root `x < 1` of
  `a x² - 2^L x + c` has `11` starting before digit `9L - 2`.  No exception in the two-parameter
  class; `QuadCatalan.catalan_first` (`a = c = 1`, first `11` at exactly `9L - 4`) is extremal.
* `catalan_two_pow_mod`, `catalan_two_pow_sub_two`: `C_(2^i) ≡ 6 (mod 8)` and
  `C_(2^i - 2) = 2^(i-1) m` with `m ≡ 1 (mod 4)` for `i ≥ 2`, from
  `(1 + X)^(2^(j+2)) = (1 + X^(2^j))^4` over `ZMod 8`.
* `lacunary_deep_hit`: so with `K = 2^(i+2)` and `(ac)^(K+2) 4^(K+3) < 2^L` there is an `11`
  starting in `[2(K-2)L, (2K+1)L - 2]`: the hits do not stop at a bounded multiple of `L`.
* `Family`: the dyadic-affine images `(W + fract (2^N x)) / 2^m` of the tails of these roots,
  `N ≤ 2(K-2)L`.  `family_no_exception`: no member is an `Amplify.IsException` at any height.
  `family_amplify`: closed under `y ↦ (W + y) / 2^m` (`W ∈ ℤ`), which contains the amplification
  map of `Amplify.prefix_exception`.  `family_tail`: closed under the shift up to depth
  `2(K-2)L`.  `family_first_hit_unbounded`: no uniform first-hit bound (so the family is not a
  union of finitely many cylinders).  `family_irrational`: members are quadratic irrationals.

* `affine_closure_hit`, `shift_closed_hit_iff_recurrent`: closure under amplification is free for
  any zero-exception family, and closure under the shift is recurrence.  So the content of the
  family is the depth of its shift closure and its unbounded first hit, not `family_amplify`.

**Weight.**  The mechanism is the displayed coefficient block of `LacunaryQuadratic`; what is new
is that its hypothesis is discharged for all `a, c` and at unbounded depth.  The family is closed
under prefixing and under the shift only to depth `≈ L²/(2 + log₂ ac)`; past that the Catalan
blocks overlap and nothing here applies.  No member is shown to have `11` infinitely often, and
nothing here touches `√2` or bounds `Amplify.exceptions`.
-/

namespace NormalNumbers.BorelClass.LacunaryZero

open NormalNumbers Polynomial
open NormalNumbers.BorelClass.LacunaryQuadratic
open NormalNumbers.BorelClass.Amplify (IsException)
open NormalNumbers.SqrtTwoRoutes

/-! ## Adjacent ones from the odd part -/

/-- Two adjacent ones at bits `i, i + 1`. -/
theorem hasPair_of_div {n i : ℕ} (h : n / 2 ^ i % 4 = 3) : HasPair n := by
  unfold HasPair
  intro h0
  have hb : (n &&& (n >>> 1)).testBit i = true := by
    rw [Nat.testBit_land, Nat.testBit_shiftRight, Bool.and_eq_true,
      Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
      decide_eq_true_eq]
    have : n / 2 ^ (1 + i) = n / 2 ^ i / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, add_comm]
    omega
  rw [h0] at hb
  simp at hb

/-- A number whose odd part is `3 (mod 4)` has adjacent ones. -/
theorem hasPair_two_pow_mul {e m : ℕ} (h : m % 4 = 3) : HasPair (2 ^ e * m) :=
  hasPair_of_div (i := e) (by rw [Nat.mul_div_cancel_left _ (by positivity)]; exact h)

theorem odd_pow_even_mod_four {m : ℕ} (h : m % 2 = 1) (t : ℕ) : m ^ (2 * t) % 4 = 1 := by
  have h2 : m ^ 2 % 4 = 1 := by
    have : m % 4 = 1 ∨ m % 4 = 3 := by omega
    rcases this with h | h <;> rw [Nat.pow_mod, h]
  rw [pow_mul, Nat.pow_mod, h2, one_pow]
  rfl

/-- **Even blocks.**  For even `k = 2t` the odd part of `C_k a^k c^(k+1)` is
`odd(C_k) · odd(c) (mod 4)`. -/
theorem hasPair_block_even {a c t e m α γ a' c' : ℕ} (hC : catalan (2 * t) = 2 ^ e * m)
    (ha : a = 2 ^ α * a') (hc : c = 2 ^ γ * c') (ha' : a' % 2 = 1) (hc' : c' % 2 = 1)
    (h : m * c' % 4 = 3) :
    HasPair (catalan (2 * t) * a ^ (2 * t) * c ^ (2 * t + 1)) := by
  subst ha hc
  have e1 : catalan (2 * t) * (2 ^ α * a') ^ (2 * t) * (2 ^ γ * c') ^ (2 * t + 1)
      = 2 ^ (e + α * (2 * t) + γ * (2 * t + 1)) * (a' ^ (2 * t) * c' ^ (2 * t) * (m * c')) := by
    rw [hC]; ring
  rw [e1]
  apply hasPair_two_pow_mul
  have h1 := odd_pow_even_mod_four ha' t
  have h2 := odd_pow_even_mod_four hc' t
  rw [Nat.mul_mod, Nat.mul_mod (a' ^ (2 * t)), h1, h2, h]

/-- Block `0` or block `4` has adjacent ones, for every `a, c ≥ 1`.  (The Maze row recorded this
as open, checked to `3000`.) -/
theorem exists_block_pair (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    HasPair (catalan 0 * a ^ 0 * c ^ (0 + 1)) ∨ HasPair (catalan 4 * a ^ 4 * c ^ (4 + 1)) := by
  obtain ⟨α, a', ha', rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  obtain ⟨γ, c', hc', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  rw [Nat.odd_iff] at ha' hc'
  have hcase : c' % 4 = 3 ∨ c' % 4 = 1 := by omega
  rcases hcase with h | h
  · left
    simp only [catalan_zero, pow_zero, mul_one, one_mul, zero_add, pow_one]
    exact hasPair_two_pow_mul h
  · right
    have hC : catalan (2 * 2) = 2 ^ 1 * 7 := by
      rw [catalan_eq_centralBinom_div]; decide
    exact hasPair_block_even (t := 2) hC rfl rfl ha' hc' (by omega)

/-! ## Catalan numbers at `2^i` and `2^i - 2`, modulo `8` -/

theorem one_add_pow_eight {R : Type*} [CommRing R] (h8 : (8 : R) = 0) (y : R) :
    (1 + y) ^ 8 = (1 + y ^ 2) ^ 4 := by
  linear_combination
    (y + 3 * y ^ 2 + 7 * y ^ 3 + 8 * y ^ 4 + 7 * y ^ 5 + 3 * y ^ 6 + y ^ 7) * h8

theorem one_add_X_pow_two_pow (j : ℕ) :
    ((1 + X) ^ 2 ^ (j + 2) : (ZMod 8)[X]) = (1 + X ^ 2 ^ j) ^ 4 := by
  have h8 : (8 : (ZMod 8)[X]) = 0 := by
    have : ((8 : ℕ) : (ZMod 8)[X]) = 0 := by
      rw [← Polynomial.C_eq_natCast, ZMod.natCast_self, Polynomial.C_0]
    exact_mod_cast this
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2 ^ (j + 1 + 2) = 2 ^ (j + 2) * 2 by rw [pow_succ], pow_mul, ih, ← pow_mul,
      show 4 * 2 = 8 by norm_num, one_add_pow_eight h8, ← pow_mul, ← pow_succ]

/-- `binom(2^(i+2), 2^(i+1)) ≡ 6 (mod 8)`. -/
theorem centralBinom_two_pow_mod (i : ℕ) : Nat.centralBinom (2 ^ (i + 1)) % 8 = 6 := by
  have h := congrArg (fun p : (ZMod 8)[X] => p.coeff (2 ^ i * 2)) (one_add_X_pow_two_pow i)
  have hexp : ((1 + X ^ 2 ^ i) ^ 4 : (ZMod 8)[X]) = expand (ZMod 8) (2 ^ i) ((1 + X) ^ 4) := by
    simp
  simp only [hexp] at h
  rw [coeff_one_add_X_pow, coeff_expand_mul' (by positivity), coeff_one_add_X_pow,
    ZMod.natCast_eq_natCast_iff'] at h
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * 2 ^ (i + 1) = 2 ^ (i + 2) by ring,
    show 2 ^ (i + 1) = 2 ^ i * 2 by ring, h]
  decide

/-- `C_(2^i) ≡ 6 (mod 8)` for `i ≥ 2`. -/
theorem catalan_two_pow_mod (i : ℕ) (hi : 2 ≤ i) : catalan (2 ^ i) % 8 = 6 := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
  have h := succ_mul_catalan_eq_centralBinom (2 ^ (i + 2))
  have hcb := centralBinom_two_pow_mod (i + 1)
  rw [← h, Nat.mul_mod] at hcb
  have e : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have h4 : (2 ^ (i + 2) + 1) % 8 = 1 ∨ (2 ^ (i + 2) + 1) % 8 = 5 := by omega
  rcases h4 with h4 | h4 <;> rw [h4] at hcb <;> omega

theorem catalan_succ_rec (k : ℕ) :
    (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
  have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
  have h2 := Nat.succ_mul_centralBinom_succ k
  have h3 := succ_mul_catalan_eq_centralBinom k
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
  calc (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * Nat.centralBinom (k + 1) := by
        rw [← h1]
    _ = 2 * (2 * k + 1) * Nat.centralBinom k := h2
    _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by rw [← h3]; ring

/-- `C_(2^i - 1) ≡ 1 (mod 4)` for `i ≥ 2`. -/
theorem catalan_two_pow_pred_mod (i : ℕ) : catalan (2 ^ (i + 2) - 1) % 4 = 1 := by
  have hK : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hn : 2 ^ (i + 2) - 1 + 1 = 2 ^ (i + 2) := by omega
  have hC := catalan_two_pow_mod (i + 2) (by omega)
  have hrec := catalan_succ_rec (2 ^ (i + 2) - 1)
  rw [hn] at hrec
  generalize catalan (2 ^ (i + 2)) = CK at hC hrec
  generalize catalan (2 ^ (i + 2) - 1) = Cn at hrec ⊢
  have hn2 : 2 ^ (i + 2) - 1 + 2 = 4 * 2 ^ i + 1 := by omega
  have hn3 : 2 * (2 * (2 ^ (i + 2) - 1) + 1) = 16 * 2 ^ i - 2 := by omega
  rw [hn2, hn3] at hrec
  obtain ⟨q, rfl⟩ : ∃ q, CK = 8 * q + 6 := ⟨CK / 8, by omega⟩
  have e1 : (4 * 2 ^ i + 1) * (8 * q + 6) = 8 * (2 ^ i * (4 * q + 3) + q) + 6 := by ring
  have e2 : (16 * 2 ^ i - 2) * Cn + 2 * Cn = 16 * (2 ^ i * Cn) := by
    have : 16 * 2 ^ i - 2 + 2 = 16 * 2 ^ i := by omega
    calc (16 * 2 ^ i - 2) * Cn + 2 * Cn = (16 * 2 ^ i - 2 + 2) * Cn := by ring
      _ = 16 * (2 ^ i * Cn) := by rw [this]; ring
  rw [e1] at hrec
  omega

/-- `C_(2^i - 2) = 2^(i-1) m` with `m ≡ 1 (mod 4)`, for `i ≥ 2`. -/
theorem catalan_two_pow_sub_two (i : ℕ) :
    ∃ m, m % 4 = 1 ∧ catalan (2 ^ (i + 2) - 2) = 2 ^ (i + 1) * m := by
  have hK4 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have hK2 : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hn : 2 ^ (i + 2) - 2 + 1 = 2 ^ (i + 2) - 1 := by omega
  have hrec := catalan_succ_rec (2 ^ (i + 2) - 2)
  rw [hn] at hrec
  have h1 := catalan_two_pow_pred_mod i
  generalize catalan (2 ^ (i + 2) - 1) = Cn at h1 hrec
  generalize catalan (2 ^ (i + 2) - 2) = C2 at hrec ⊢
  have hd : 2 * (2 ^ (i + 2) - 2) + 1 = 2 * 2 ^ (i + 2) - 3 := by omega
  have hl : 2 ^ (i + 2) - 2 + 2 = 2 * 2 ^ (i + 1) := by omega
  rw [hd, hl] at hrec
  have hrec' : (2 * 2 ^ (i + 2) - 3) * C2 = 2 ^ (i + 1) * Cn := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [← mul_assoc, ← hrec]; ring
  have hodd : (2 * 2 ^ (i + 2) - 3) % 4 = 1 := by omega
  have hcop : Nat.Coprime (2 ^ (i + 1)) (2 * 2 ^ (i + 2) - 3) := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  obtain ⟨m, rfl⟩ : 2 ^ (i + 1) ∣ C2 := hcop.dvd_of_dvd_mul_left ⟨Cn, hrec'⟩
  refine ⟨m, ?_, rfl⟩
  have hCn : Cn = (2 * 2 ^ (i + 2) - 3) * m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (i + 1) by positivity)
    rw [← hrec']; ring
  rw [hCn, Nat.mul_mod, hodd] at h1
  omega

/-- Block `2^(i+2) - 2` or block `2^(i+2)` has adjacent ones, for every `a, c ≥ 1`. -/
theorem exists_deep_block_pair (a c i : ℕ) (ha : 0 < a) (hc : 0 < c) :
    HasPair (catalan (2 ^ (i + 2) - 2) * a ^ (2 ^ (i + 2) - 2) * c ^ (2 ^ (i + 2) - 2 + 1)) ∨
      HasPair (catalan (2 ^ (i + 2)) * a ^ 2 ^ (i + 2) * c ^ (2 ^ (i + 2) + 1)) := by
  obtain ⟨α, a', ha', rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  obtain ⟨γ, c', hc', rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  rw [Nat.odd_iff] at ha' hc'
  have hpos : 1 ≤ 2 ^ (i + 1) := Nat.one_le_two_pow
  have hcase : c' % 4 = 3 ∨ c' % 4 = 1 := by omega
  rcases hcase with h | h
  · left
    obtain ⟨m, hm, hC⟩ := catalan_two_pow_sub_two i
    have ht : 2 ^ (i + 2) - 2 = 2 * (2 ^ (i + 1) - 1) := by
      have : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
      omega
    rw [ht] at hC ⊢
    exact hasPair_block_even hC rfl rfl ha' hc' (by rw [Nat.mul_mod, hm, h])
  · right
    have h8 := catalan_two_pow_mod (i + 2) (by omega)
    have ht : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    rw [ht] at h8 ⊢
    have hC : catalan (2 * 2 ^ (i + 1)) = 2 ^ 1 * (catalan (2 * 2 ^ (i + 1)) / 2) := by omega
    have h3 : catalan (2 * 2 ^ (i + 1)) / 2 % 4 = 3 := by omega
    exact hasPair_block_even hC rfl rfl ha' hc' (by rw [Nat.mul_mod, h3, h])

/-! ## The hit, with its window -/

/-- `lacunary_quadratic_hit` with the window its proof gives: the `11` read from block `k`
starts in `[2kL, (2k+1)L - 2]`. -/
theorem lacunary_quadratic_hit_window (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L)
    (hk : HasPair (catalan k * a ^ k * c ^ (k + 1)))
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, 2 * k * L ≤ n ∧ n + 2 ≤ (2 * k + 1) * L ∧ OccursAt 2 x [1, 1] n := by
  have hfl := floor_blockY a c L k ha hc hL x hx1 hroot
  set B := catalan k * a ^ k * c ^ (k + 1) with hB
  have hA : 1 ≤ a * c := Nat.mul_pos ha hc
  have hBlt : B < 2 ^ L := by
    have hC := catalan_le_four_pow k
    have h1 : B ≤ 4 ^ k * (a * c) ^ (k + 1) := by
      calc B ≤ 4 ^ k * a ^ (k + 1) * c ^ (k + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.pow_le_pow_right ha (Nat.le_succ k))) le_rfl
        _ = _ := by rw [mul_pow]; ring
    have h2 : 4 ^ k * (a * c) ^ (k + 1) ≤ (a * c) ^ (k + 2) * 4 ^ (k + 3) := by
      rw [mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hA (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  obtain ⟨K, hK⟩ := blockY_mod a c L k
  rw [← hB] at hK
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hk
  rw [Nat.testBit_land, Nat.testBit_shiftRight, Bool.and_eq_true] at hi
  obtain ⟨hi0, hi1⟩ := hi
  have hiL : i + 2 ≤ L := by
    have h := Nat.ge_two_pow_of_testBit hi1
    have : 2 ^ (1 + i) < 2 ^ L := lt_of_le_of_lt h hBlt
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  have hmod : B / 2 ^ i % 4 = 3 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hi0 hi1
    have : B / 2 ^ (1 + i) = B / 2 ^ i / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, add_comm]
    omega
  have h4L : (4 : ℕ) ^ L = 2 ^ i * (4 * 2 ^ (2 * L - i - 2)) := by
    rw [show (4 : ℕ) ^ L = 2 ^ (2 * L) by rw [pow_mul]; norm_num, show (4 : ℕ) = 2 ^ 2 by norm_num,
      ← pow_add, ← pow_add]
    congr 1; omega
  have hYmod : blockY a c L k / 2 ^ i % 4 = 3 := by
    rw [hK, h4L, mul_assoc, Nat.mul_add_div (by positivity),
      show 4 * 2 ^ (2 * L - i - 2) * K = 4 * (2 ^ (2 * L - i - 2) * K) by ring]
    generalize 2 ^ (2 * L - i - 2) * K = W
    omega
  have hLL : (2 * k + 1) * L = 2 * k * L + L := by ring
  set n := (2 * k + 1) * L - (i + 2) with hn_def
  have hn : n + 2 + i = (2 * k + 1) * L := by omega
  refine ⟨n, by omega, by omega, ?_⟩
  rw [QuadHeight.occurs_iff_floor]
  have e1 : (2 : ℝ) ^ (n + 2) * x = (2 ^ ((2 * k + 1) * L) * x) / ((2 ^ i : ℕ) : ℝ) := by
    rw [← hn, pow_add (2 : ℝ) (n + 2) i]; push_cast; field_simp
  rw [e1, Int.floor_div_natCast, hfl, ← Int.natCast_div]
  omega

theorem regime_mono {A k K L : ℕ} (hA : 1 ≤ A) (hk : k ≤ K)
    (h : A ^ (K + 2) * 4 ^ (K + 3) < 2 ^ L) : A ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L :=
  lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right hA (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by omega))) h

/-- **No exception in the two-parameter lacunary class.**  For every `a, c ≥ 1` and
`(ac)^6 4^7 < 2^L`, the root `x < 1` of `a x² - 2^L x + c` has `11` starting before digit
`9L - 2`.  No block hypothesis. -/
@[blueprint (title := "Every lacunary quadratic a x^2 - 2^L x + c has 11 before digit 9L")]
theorem lacunary_hit (a c L : ℕ) (ha : 0 < a) (hc : 0 < c) (hL : (a * c) ^ 6 * 4 ^ 7 < 2 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, n + 2 ≤ 9 * L ∧ OccursAt 2 x [1, 1] n := by
  have hA : 1 ≤ a * c := Nat.mul_pos ha hc
  rcases exists_block_pair a c ha hc with h | h
  · obtain ⟨n, -, hn, ho⟩ := lacunary_quadratic_hit_window a c L 0 ha hc
      (regime_mono hA (by omega) hL) h x hx1 hroot
    exact ⟨n, by omega, ho⟩
  · obtain ⟨n, -, hn, ho⟩ := lacunary_quadratic_hit_window a c L 4 ha hc hL h x hx1 hroot
    exact ⟨n, by omega, ho⟩

/-- **Deep hit.**  With `K = 2^(i+2)` and `(ac)^(K+2) 4^(K+3) < 2^L`, the root has an `11`
starting in `[2(K-2)L, (2K+1)L - 2]`. -/
@[blueprint (title := "Lacunary quadratics: an 11 in the window of Catalan block 2^i or 2^i - 2")]
theorem lacunary_deep_hit (a c L i : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (2 ^ (i + 2) + 2) * 4 ^ (2 ^ (i + 2) + 3) < 2 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, 2 * (2 ^ (i + 2) - 2) * L ≤ n ∧ n + 2 ≤ (2 * 2 ^ (i + 2) + 1) * L ∧
      OccursAt 2 x [1, 1] n := by
  have hA : 1 ≤ a * c := Nat.mul_pos ha hc
  have hle : 2 * (2 ^ (i + 2) - 2) * L ≤ 2 * 2 ^ (i + 2) * L :=
    Nat.mul_le_mul_right L (by omega)
  have hle2 : (2 * (2 ^ (i + 2) - 2) + 1) * L ≤ (2 * 2 ^ (i + 2) + 1) * L :=
    Nat.mul_le_mul_right L (by omega)
  rcases exists_deep_block_pair a c i ha hc with h | h
  · obtain ⟨n, hn0, hn, ho⟩ := lacunary_quadratic_hit_window a c L (2 ^ (i + 2) - 2) ha hc
      (regime_mono hA (Nat.sub_le _ _) hL) h x hx1 hroot
    exact ⟨n, hn0, by omega, ho⟩
  · obtain ⟨n, hn0, hn, ho⟩ := lacunary_quadratic_hit_window a c L (2 ^ (i + 2)) ha hc hL h x
      hx1 hroot
    exact ⟨n, by omega, hn, ho⟩

/-! ## Transport of an `11` along dyadic-affine maps and tails -/

/-- An `11` at `n` in `x` is an `11` at `n + m` in `(W + x) / 2^m`, for every integer `W`. -/
theorem occurs_affine (x : ℝ) (W : ℤ) (m n : ℕ) (h : OccursAt 2 x [1, 1] n) :
    OccursAt 2 (((W : ℝ) + x) / 2 ^ m) [1, 1] (n + m) := by
  rw [QuadHeight.occurs_iff_floor] at h ⊢
  have e : (2 : ℝ) ^ (n + m + 2) * (((W : ℝ) + x) / 2 ^ m)
      = ((4 * (2 ^ n * W) : ℤ) : ℝ) + 2 ^ (n + 2) * x := by
    push_cast
    rw [show (2 : ℝ) ^ (n + m + 2) = 2 ^ n * 2 ^ m * 4 by rw [pow_add, pow_add]; norm_num,
      show (2 : ℝ) ^ (n + 2) = 2 ^ n * 4 by rw [pow_add]; norm_num]
    field_simp
  rw [e, Int.floor_intCast_add]
  omega

/-- An `11` at `n ≥ N` in `x` is an `11` at `n - N` in the tail `fract (2^N x)`. -/
theorem occurs_fract (x : ℝ) (N n : ℕ) (hN : N ≤ n) (h : OccursAt 2 x [1, 1] n) :
    OccursAt 2 (Int.fract (2 ^ N * x)) [1, 1] (n - N) := by
  rw [QuadHeight.occurs_iff_floor] at h ⊢
  have e : (2 : ℝ) ^ (n - N + 2) * Int.fract (2 ^ N * x)
      = 2 ^ (n + 2) * x - ((4 * (2 ^ (n - N) * ⌊(2 : ℝ) ^ N * x⌋) : ℤ) : ℝ) := by
    rw [Int.fract]
    push_cast
    rw [show (2 : ℝ) ^ (n + 2) = 2 ^ (n - N) * 2 ^ N * 4 by
        rw [← pow_add, show n - N + N = n by omega, pow_add]; norm_num,
      show (2 : ℝ) ^ (n - N + 2) = 2 ^ (n - N) * 4 by rw [pow_add]; norm_num]
    ring
  rw [e, Int.floor_sub_intCast]
  omega

/-! ## What the two closure conditions are worth

A natural target is a zero-exception family that is closed under the amplification map or
under the shift.  These two lemmas weigh the two conditions. -/

/-- **Closure under amplification is free.**  If every member of `F` has an `11`, so does every
dyadic-affine image `(W + y) / 2^m`.  Closing a zero-exception family under the amplification map
of `Amplify.prefix_exception` therefore adds no information. -/
theorem affine_closure_hit {F : Set ℝ} (hF : ∀ y ∈ F, ∃ n, OccursAt 2 y [1, 1] n)
    (y : ℝ) (hy : y ∈ F) (W : ℤ) (m : ℕ) :
    ∃ n, OccursAt 2 (((W : ℝ) + y) / 2 ^ m) [1, 1] n := by
  obtain ⟨n, hn⟩ := hF y hy
  exact ⟨n + m, occurs_affine y W m n hn⟩

theorem fract_two_mul_fract (z : ℝ) : Int.fract (2 * Int.fract z) = Int.fract (2 * z) := by
  have h := Int.fract_add_floor z
  have e : 2 * z = 2 * Int.fract z + ((2 * ⌊z⌋ : ℤ) : ℝ) := by push_cast; linarith
  rw [e, Int.fract_add_intCast]

/-- **Closure under the shift is recurrence.**  For a family closed under `y ↦ fract (2 y)`,
"every member has an `11`" is the same statement as "every member has `11` at arbitrarily late
positions".  A shift-closed zero-exception family of quadratic irrationals is the single-number
problem for each of its members. -/
theorem shift_closed_hit_iff_recurrent {F : Set ℝ} (hshift : ∀ y ∈ F, Int.fract (2 * y) ∈ F) :
    (∀ y ∈ F, ∃ n, OccursAt 2 y [1, 1] n) ↔
      ∀ y ∈ F, ∀ M, ∃ n, M ≤ n ∧ OccursAt 2 y [1, 1] n := by
  constructor
  · intro h y hy M
    have hmem : ∀ N, Int.fract (2 ^ (N + 1) * y) ∈ F := by
      intro N
      induction N with
      | zero => simpa using hshift y hy
      | succ N ih =>
        have h2 := hshift _ ih
        rw [fract_two_mul_fract] at h2
        rwa [pow_succ' (2 : ℝ) (N + 1), mul_assoc]
    rcases M with _ | M
    · obtain ⟨n, hn⟩ := h y hy
      exact ⟨n, Nat.zero_le _, hn⟩
    · obtain ⟨n, hn⟩ := h _ (hmem M)
      exact ⟨n + (M + 1), Nat.le_add_left _ _, QuadTail.occurs_tail y (M + 1) n hn⟩
  · intro h y hy
    obtain ⟨n, -, hn⟩ := h y hy 0
    exact ⟨n, hn⟩

/-! ## The family -/

/-- **The lane-E family.**  Dyadic-affine images `(W + fract (2^N x)) / 2^m` of the tails, to
depth `N ≤ 2(K-2)L`, of the roots `x ∈ (0, 1)` of `a x² - 2^L x + c` that are lacunary to block
`K = 2^(i+2)`. -/
def Family : Set ℝ :=
  {y | ∃ (a c L i N m : ℕ) (W : ℤ) (x : ℝ), 0 < a ∧ 0 < c ∧
    (a * c) ^ (2 ^ (i + 2) + 2) * 4 ^ (2 ^ (i + 2) + 3) < 2 ^ L ∧ 0 < x ∧ x < 1 ∧
    (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 ∧ N ≤ 2 * (2 ^ (i + 2) - 2) * L ∧
    y = ((W : ℝ) + Int.fract (2 ^ N * x)) / 2 ^ m}

/-- Every member has an `11`. -/
theorem family_hit {y : ℝ} (hy : y ∈ Family) : ∃ n, OccursAt 2 y [1, 1] n := by
  obtain ⟨a, c, L, i, N, m, W, x, ha, hc, hL, -, hx1, hroot, hN, rfl⟩ := hy
  obtain ⟨n, hn0, -, ho⟩ := lacunary_deep_hit a c L i ha hc hL x hx1 hroot
  exact ⟨n - N + m, occurs_affine _ W m _ (occurs_fract x N n (hN.trans hn0) ho)⟩

/-- **Zero exceptions.**  No member of the family is an exception of the ruler, at any height. -/
@[blueprint (title := "The lacunary tail family has no Amplify exception at any height")]
theorem family_no_exception {y : ℝ} (hy : y ∈ Family) (H : ℕ) : ¬ IsException H y := by
  rintro ⟨-, -, -, hfree, -⟩
  obtain ⟨n, hn⟩ := family_hit hy
  exact hfree n hn

/-- **Closed under amplification.**  `y ↦ (W + y) / 2^m` keeps the family, for every integer `W`;
`W = 2 · blockNatVal 2 w` and `m = |w| + 1` is the map of `Amplify.prefix_exception`. -/
theorem family_amplify {y : ℝ} (hy : y ∈ Family) (W : ℤ) (m : ℕ) :
    ((W : ℝ) + y) / 2 ^ m ∈ Family := by
  obtain ⟨a, c, L, i, N, m', W', x, ha, hc, hL, hx0, hx1, hroot, hN, rfl⟩ := hy
  refine ⟨a, c, L, i, N, m' + m, W * 2 ^ m' + W', x, ha, hc, hL, hx0, hx1, hroot, hN, ?_⟩
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- **Closed under the shift to depth `2(K-2)L`.**  Every tail to that depth is a member. -/
theorem family_tail (a c L i N : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (2 ^ (i + 2) + 2) * 4 ^ (2 ^ (i + 2) + 3) < 2 ^ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0)
    (hN : N ≤ 2 * (2 ^ (i + 2) - 2) * L) : Int.fract (2 ^ N * x) ∈ Family :=
  ⟨a, c, L, i, N, 0, 0, x, ha, hc, hL, hx0, hx1, hroot, hN, by simp⟩

/-! ## The members are quadratic irrationals, and the first hit is unbounded -/

/-- A real root of `a x² - 2^L x + c` with `4ac < 2^L` is irrational. -/
theorem lacunary_irrational (a c L : ℕ) (ha : 0 < a) (hc : 0 < c) (hL : 4 * (a * c) < 2 ^ L)
    (x : ℝ) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) : Irrational x := by
  have hac : 1 ≤ a * c := Nat.mul_pos ha hc
  have hle : 4 * (a * c) ≤ (2 ^ L) ^ 2 := by nlinarith
  have hD : (((2 ^ L) ^ 2 - 4 * (a * c) : ℕ) : ℝ) = ((2 : ℝ) ^ L) ^ 2 - 4 * a * c := by
    rw [Nat.cast_sub hle]; push_cast; ring
  have hsq : (2 * a * x - 2 ^ L) ^ 2 = (((2 ^ L) ^ 2 - 4 * (a * c) : ℕ) : ℝ) := by
    rw [hD]; linear_combination 4 * (a : ℝ) * hroot
  have hns : ¬ IsSquare ((2 ^ L) ^ 2 - 4 * (a * c)) := by
    rintro ⟨s, hs⟩
    generalize 2 ^ L = q at hL hle hs
    have hs' : s * s + 4 * (a * c) = q ^ 2 := by omega
    have hlt : s < q := by
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul hcon hcon
      nlinarith
    have h1 : (s + 1) * q ≤ q * q := Nat.mul_le_mul_right q hlt
    have h2 : s * (s + 1) ≤ s * q := Nat.mul_le_mul_left s hlt
    nlinarith
  have hirr : Irrational (Real.sqrt (((2 ^ L) ^ 2 - 4 * (a * c) : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr hns
  rw [← hsq, Real.sqrt_sq_eq_abs] at hirr
  rintro ⟨r, hr⟩
  apply hirr
  refine ⟨|2 * (a : ℚ) * r - 2 ^ L|, ?_⟩
  push_cast
  rw [hr]

/-- The root exists: `x = 2c / (2^L + √(4^L - 4ac)) ∈ (0, 1)`. -/
theorem lacunary_root_exists (a c L : ℕ) (ha : 0 < a) (hc : 0 < c) (hL : 4 * (a * c) < 2 ^ L) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hLR : 4 * ((a : ℝ) * c) < 2 ^ L := by exact_mod_cast hL
  generalize (2 : ℝ) ^ L = q at hLR ⊢
  have hac : (1 : ℝ) ≤ a * c := by nlinarith
  have hcac : (c : ℝ) ≤ a * c := by nlinarith
  have hq4 : 4 < q := by linarith
  have hD : 0 ≤ q ^ 2 - 4 * a * c := by nlinarith
  set s := Real.sqrt (q ^ 2 - 4 * a * c) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = q ^ 2 - 4 * a * c := Real.sq_sqrt hD
  have hqs : 0 < q + s := by linarith
  refine ⟨2 * c / (q + s), by positivity, ?_, ?_⟩
  · rw [div_lt_one hqs]; nlinarith
  · field_simp
    linear_combination (c : ℝ) * hs2

/-- The regime at any depth gives `4ac < 2^L`. -/
theorem four_mul_lt_of_regime {A K L : ℕ} (hA : 1 ≤ A) (h : A ^ (K + 2) * 4 ^ (K + 3) < 2 ^ L) :
    4 * A < 2 ^ L := by
  have h1 : 4 * A ≤ A ^ (K + 2) * 4 ^ (K + 3) := by
    calc 4 * A = A ^ 1 * 4 ^ 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hA (Nat.le_add_left 1 _))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left 1 _))
  omega

/-- Members are irrational (and quadratic: rational affine images of a quadratic root). -/
theorem family_irrational {y : ℝ} (hy : y ∈ Family) : Irrational y := by
  obtain ⟨a, c, L, i, N, m, W, x, ha, hc, hL, -, -, hroot, -, rfl⟩ := hy
  have hirr := lacunary_irrational a c L ha hc
    (four_mul_lt_of_regime (Nat.mul_pos ha hc) hL) x hroot
  have ht := (QuadTail.tail_irrational x hirr N).1
  have := (ht.intCast_add W).div_natCast (show 2 ^ m ≠ 0 by positivity)
  simpa using this

/-- The family is inhabited at every `a, c ≥ 1`, depth `i` and `L` in the regime. -/
theorem family_nonempty (a c L i : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (2 ^ (i + 2) + 2) * 4 ^ (2 ^ (i + 2) + 3) < 2 ^ L) :
    ∃ x : ℝ, x ∈ Family ∧ 0 < x ∧ x < 1 ∧ (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 := by
  obtain ⟨x, hx0, hx1, hroot⟩ := lacunary_root_exists a c L ha hc
    (four_mul_lt_of_regime (Nat.mul_pos ha hc) hL)
  refine ⟨x, ?_, hx0, hx1, hroot⟩
  have h := family_tail a c L i 0 ha hc hL x hx0 hx1 hroot (Nat.zero_le _)
  rwa [pow_zero, one_mul, Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩] at h

/-- **Not a cylinder family.**  For every `n₀` some member has no `11` starting before `n₀`
(the Catalan roots `QuadCatalan.x L`, first `11` at exactly `9L - 4`). -/
theorem family_first_hit_unbounded (n₀ : ℕ) :
    ∃ y ∈ Family, ∀ n < n₀, ¬ OccursAt 2 y [1, 1] n := by
  obtain ⟨-, hroot, hx0, hx1, hfree, -⟩ := QuadCatalan.catalan_first (n₀ + 15) (by omega)
  refine ⟨QuadCatalan.x (n₀ + 15), ?_, fun n hn => hfree n (by omega)⟩
  have hreg : (1 * 1) ^ (2 ^ (0 + 2) + 2) * 4 ^ (2 ^ (0 + 2) + 3) < 2 ^ (n₀ + 15) := by
    have h : 2 ^ 15 ≤ 2 ^ (n₀ + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (1 * 1) ^ (2 ^ (0 + 2) + 2) * 4 ^ (2 ^ (0 + 2) + 3) = 16384 := by norm_num
    rw [e]
    have : (2 : ℕ) ^ 15 = 32768 := by norm_num
    omega
  have hroot' : ((1 : ℕ) : ℝ) * QuadCatalan.x (n₀ + 15) ^ 2
      - 2 ^ (n₀ + 15) * QuadCatalan.x (n₀ + 15) + ((1 : ℕ) : ℝ) = 0 := by
    push_cast; linarith
  have h := family_tail 1 1 (n₀ + 15) 0 0 one_pos one_pos hreg _ hx0 hx1 hroot' (Nat.zero_le _)
  rwa [pow_zero, one_mul, Int.fract_eq_self.mpr ⟨hx0.le, hx1⟩] at h

end NormalNumbers.BorelClass.LacunaryZero
