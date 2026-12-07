/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.Amplify
import NormalNumbers.SqrtTwoRoutes.QuadCatalanWords

/-!
# The two faces of the real carry: lacunary quadratics contain `11`

Read `docs/borel-class/faceoff-lacunary-direction.md` for the route.

Over `𝔽₂` the quadratic relation keeps only the parity of each Catalan convolution; over `ℝ` the
carry `C_k - (C_k mod 2)` survives, and it does damage in two ways.

* **Borrow face** (`occurs_eleven_of_below_dyadic`): a real strictly below a dyadic rational, by
  less than a quarter of the last place, has `11`.  Characteristic 2 has no borrow.
* **Magnitude face** (`lacunary_quadratic_hit`): for the small root of `a x² - 2^L x + c` in the
  lacunary regime, a displayed Catalan block `C_k a^k c^(k+1)` with adjacent ones puts `11` into the
  expansion by digit `(2k+2)L`.  Generalizes `QuadCatalan.catalan_first` (`a = c = 1`, `k = 4`).

Statements: 2026-11-28.  Both proved 2026-11-29.

**Proofs.**  Borrow: `⌊2^(N+2) x⌋ = 4k - 1`, read by `QuadHeight.occurs_iff_floor` at `N`
(`hk`, `hkN` are not needed: the reader works for every real).  Block: with `q = 2^L`,
`z = ac/q²`, `x = (c/q) y` turns `a x² - q x + c` into `c (z y² - y + 1)`, so the Catalan
truncation signs `trunc_nonneg`, `G_le` of `QuadCatalanWords` apply verbatim.  The lower point is
`y_k / q^(2k+1)`; the upper point shifts by one unit `e = 1/(c q^(2k))` (not by `zᵏ`, which is
`aᵏ c^(k+1)` units), and `nat_bounds` turns `hL` into the needed `(ac)^(k+1) c M² + 2acM + ac < q²`
(`M = Σ_{h ≤ k} Cₕ ≤ 4ᵏ`, `M_le_four_pow`).  Hence `⌊2^((2k+1)L) x⌋ = blockY`
(`floor_blockY`), whose low `2L` bits are the block `< 2^L`; a pair at bits `i, i+1` is an `11` at
`n = (2k+1)L - i - 2 ∈ [2kL, (2k+1)L - 2]`.
-/

namespace NormalNumbers.BorelClass.LacunaryQuadratic

open NormalNumbers

/-- Two adjacent binary ones. -/
def HasPair (n : ℕ) : Prop := n &&& (n >>> 1) ≠ 0

/-- **Borrow lemma.** -/
theorem occurs_eleven_of_below_dyadic (x : ℝ) (N k : ℕ) (hk : 0 < k) (hkN : k < 2 ^ N)
    (h1 : (k : ℝ) / 2 ^ N - 1 / 2 ^ (N + 2) < x) (h2 : x < (k : ℝ) / 2 ^ N) :
    ∃ n, OccursAt 2 x [1, 1] n := by
  refine ⟨N, (SqrtTwoRoutes.QuadHeight.occurs_iff_floor x N).2 ?_⟩
  have hp : (0 : ℝ) < 2 ^ N := by positivity
  have h1' : (k : ℝ) - 1 / 4 < 2 ^ N * x := by
    have := mul_lt_mul_of_pos_left h1 hp
    have e2 : (2 : ℝ) ^ N * ((k : ℝ) / 2 ^ N - 1 / 2 ^ (N + 2)) = k - 1 / 4 := by
      rw [pow_add]; field_simp; ring
    linarith
  have h2' : 2 ^ N * x < (k : ℝ) := by
    have := mul_lt_mul_of_pos_left h2 hp
    rwa [mul_div_cancel₀ _ hp.ne'] at this
  have hfl : ⌊(2 : ℝ) ^ (N + 2) * x⌋ = 4 * (k : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    have e : (2 : ℝ) ^ (N + 2) = 4 * 2 ^ N := by rw [pow_add]; norm_num; ring
    rw [e]
    push_cast
    constructor <;> linarith
  rw [hfl]; omega

/-! ## The displayed block -/

open SqrtTwoRoutes.QuadCatalanWords Finset

theorem catalan_le_four_pow (j : ℕ) : catalan j ≤ 4 ^ j := by
  have h := succ_mul_catalan_eq_centralBinom j
  have h4 := Nat.centralBinom_le_four_pow j
  calc catalan j ≤ (j + 1) * catalan j := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := h
    _ ≤ _ := h4

theorem M_le_four_pow (j : ℕ) : M j ≤ 4 ^ j := by
  induction j with
  | zero => simp [M, catalan_zero]
  | succ i ih =>
    have hM : M (i + 1) = M i + catalan (i + 1) := by rw [M, sum_range_succ]; rfl
    have h := succ_mul_catalan_eq_centralBinom (i + 1)
    have h4 := Nat.centralBinom_le_four_pow (i + 1)
    have h0 := Nat.zero_le (i * catalan (i + 1))
    rw [hM, pow_succ]
    rw [pow_succ] at h4
    linarith

/-- `y_k = Σ_{h ≤ k} Cₕ aʰ c^(h+1) 4^(L(k-h))`, the floor of `2^((2k+1)L) x`. -/
def blockY (a c L k : ℕ) : ℕ :=
  ∑ h ∈ range (k + 1), catalan h * a ^ h * c ^ (h + 1) * 4 ^ (L * (k - h))

theorem blockY_real (a c L k : ℕ) :
    (blockY a c L k : ℝ) = c * ((2 : ℝ) ^ L) ^ (2 * k) * cs k (a * c / ((2 : ℝ) ^ L) ^ 2) := by
  rw [blockY, cs, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  have hq : (0 : ℝ) < 2 ^ L := by positivity
  have e1 : (4 : ℝ) ^ (L * (k - h)) = ((2 : ℝ) ^ L) ^ (2 * (k - h)) := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have e2 : ((2 : ℝ) ^ L) ^ (2 * k)
      = ((2 : ℝ) ^ L) ^ (2 * (k - h)) * (((2 : ℝ) ^ L) ^ 2) ^ h := by
    rw [← pow_mul ((2 : ℝ) ^ L) 2 h, ← pow_add]; congr 1; omega
  push_cast
  rw [e1, e2, div_pow, mul_pow]
  field_simp
  ring

theorem blockY_mod (a c L k : ℕ) :
    ∃ K, blockY a c L k = 4 ^ L * K + catalan k * a ^ k * c ^ (k + 1) := by
  rw [blockY, sum_range_succ, Nat.sub_self, mul_zero, pow_zero, mul_one]
  have : 4 ^ L ∣ ∑ h ∈ range k, catalan h * a ^ h * c ^ (h + 1) * 4 ^ (L * (k - h)) := by
    refine dvd_sum fun h hh => ?_
    rw [mem_range] at hh
    refine Dvd.dvd.mul_left (pow_dvd_pow 4 ?_) _
    nlinarith [Nat.sub_pos_of_lt hh]
  obtain ⟨K, hK⟩ := this
  exact ⟨K, by rw [hK]⟩

/-- Sign test below the smaller root of `a t² - q t + c`. -/
theorem le_small_root (a q c x t : ℝ) (hx : a * x ^ 2 - q * x + c = 0)
    (hsum : a * (t + x) < q) (ht : 0 ≤ a * t ^ 2 - q * t + c) : t ≤ x := by
  by_contra h
  push Not at h
  have e : a * t ^ 2 - q * t + c = (t - x) * (a * (t + x) - q) := by linear_combination hx
  have := mul_neg_of_pos_of_neg (sub_pos.2 h) (sub_neg.2 hsum)
  linarith

theorem small_root_lt (a q c x t : ℝ) (hx : a * x ^ 2 - q * x + c = 0) (ha : 0 ≤ a)
    (hsum : 2 * a * x < q) (ht : a * t ^ 2 - q * t + c < 0) : x < t := by
  by_contra h
  push Not at h
  have e : a * t ^ 2 - q * t + c = (t - x) * (a * (t + x) - q) := by linear_combination hx
  have h1 : t - x ≤ 0 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h ha
  have h2 : a * (t + x) - q ≤ 0 := by linarith
  have := mul_nonneg_of_nonpos_of_nonpos h1 h2
  linarith

theorem nat_bounds (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L) :
    a * c * M k < 2 ^ L ∧ 2 * a ≤ 2 ^ L ∧
      (a * c) ^ (k + 1) * c * M k ^ 2 + 2 * (a * c) * M k + a * c < 2 ^ L * 2 ^ L := by
  have hM := M_le_four_pow k
  have hP : (a * c) * (a * c) ^ (k + 1) * (64 * 4 ^ k) < 2 ^ L := by
    calc _ = (a * c) ^ (k + 2) * 4 ^ (k + 3) := by ring
      _ < _ := hL
  have hu : 1 ≤ (a * c) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.mul_pos ha hc)
  have hv : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have hA : 1 ≤ a * c := Nat.mul_pos ha hc
  have hca : c ≤ a * c := Nat.le_mul_of_pos_left c ha
  have haA : a ≤ a * c := Nat.le_mul_of_pos_right a hc
  generalize (a * c) ^ (k + 1) = u at *
  generalize 4 ^ k = v at *
  generalize M k = m at *
  generalize 2 ^ L = Q at *
  generalize a * c = A at *
  have hw : 1 * 1 ≤ u * v := Nat.mul_le_mul hu hv
  refine ⟨?_, ?_, ?_⟩
  · calc A * m ≤ A * v := Nat.mul_le_mul_left _ hM
      _ ≤ A * v * (64 * u) := Nat.le_mul_of_pos_right _ (by omega)
      _ = A * u * (64 * v) := by ring
      _ < Q := hP
  · calc 2 * a ≤ 2 * A := by omega
      _ ≤ 2 * A * (32 * (u * v)) := Nat.le_mul_of_pos_right _ (by omega)
      _ = A * u * (64 * v) := by ring
      _ ≤ Q := hP.le
  · have h1 : u * c * m ^ 2 ≤ u * A * v ^ 2 := by gcongr
    have hAu : A ≤ A * u := Nat.le_mul_of_pos_right _ (by omega)
    have hvv : v ≤ v ^ 2 := by nlinarith
    have h2 : A * m ≤ (A * u) * v ^ 2 :=
      Nat.mul_le_mul hAu (le_trans hM hvv)
    have h3 : A ≤ (A * u) * v ^ 2 := le_trans hAu (Nat.le_mul_of_pos_right _ (by positivity))
    have hw2 : A * u ≤ (A * u) * (A * u) := Nat.le_mul_self _
    have h4 : 4 * (A * u) * v ^ 2 ≤ 4096 * ((A * u) * (A * u)) * v ^ 2 := by gcongr; omega
    have h5 : (A * u * (64 * v)) * (A * u * (64 * v)) < Q * Q := Nat.mul_self_lt_mul_self hP
    have e : 4096 * ((A * u) * (A * u)) * v ^ 2 = (A * u * (64 * v)) * (A * u * (64 * v)) := by
      ring
    linarith

/-- **The floor is the block.**  Truncation signs (`trunc_nonneg`, `G_le`) at `z = ac/4^L`. -/
theorem floor_blockY (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ⌊(2 : ℝ) ^ ((2 * k + 1) * L) * x⌋ = blockY a c L k := by
  obtain ⟨hN1, hN2, hN3⟩ := nat_bounds a c L k ha hc hL
  have hY := blockY_real a c L k
  set q : ℝ := 2 ^ L with hq
  set z : ℝ := a * c / q ^ 2 with hz
  set s := cs k z with hs
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN1' : (a : ℝ) * c * (M k) < q := by rw [hq]; exact_mod_cast hN1
  have hN2' : 2 * (a : ℝ) ≤ q := by rw [hq]; exact_mod_cast hN2
  have hN3' : ((a : ℝ) * c) ^ (k + 1) * c * (M k) ^ 2 + 2 * (a * c) * (M k) + a * c < q * q := by
    rw [hq]; exact_mod_cast hN3
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz, div_le_one (by positivity)]
    have : 0 ≤ ((a : ℝ) * c) ^ (k + 1) * c * (M k) ^ 2 + 2 * (a * c) * (M k) := by positivity
    rw [sq]; linarith
  have hs0 : 0 ≤ s := cs_nonneg k z hz0
  have hsM : s ≤ M k := cs_le k z hz0 hz1
  have hD : (2 : ℝ) ^ ((2 * k + 1) * L) = q * q ^ (2 * k) := by
    rw [hq, ← pow_mul, ← pow_add]; congr 1; ring
  rw [Int.floor_eq_iff, hD]
  push_cast
  rw [hY]
  constructor
  · have hg := trunc_nonneg k z hz0
    rw [← hs] at hg
    have hp1 : 0 ≤ a * (c * s / q) ^ 2 - q * (c * s / q) + c := by
      have : (a : ℝ) * (c * s / q) ^ 2 - q * (c * s / q) + c = c * (z * s ^ 2 - s + 1) := by
        rw [hz]; field_simp
      rw [this]; exact mul_nonneg hc'.le hg
    have hsum : a * (c * s / q + x) < q := by
      have i1 : (a : ℝ) * (c * s / q) < 1 := by
        rw [show (a : ℝ) * (c * s / q) = (a * c * s) / q by ring, div_lt_one hq0]
        have := mul_le_mul_of_nonneg_left hsM (show (0 : ℝ) ≤ a * c by positivity)
        linarith
      have i2 : (a : ℝ) * x < a * 1 := mul_lt_mul_of_pos_left hx1 ha'
      have : (a : ℝ) * (c * s / q + x) = a * (c * s / q) + a * x := by ring
      linarith
    have := le_small_root _ _ _ _ _ hroot hsum hp1
    have hqq : 0 < q * q ^ (2 * k) := by positivity
    calc (c : ℝ) * q ^ (2 * k) * s = q * q ^ (2 * k) * (c * s / q) := by field_simp
      _ ≤ q * q ^ (2 * k) * x := mul_le_mul_of_nonneg_left this hqq.le
  · set e : ℝ := 1 / (c * q ^ (2 * k)) with he
    have hcq : 1 ≤ (c : ℝ) * q ^ (2 * k) := by
      have := one_le_pow₀ hq1 (n := 2 * k); nlinarith
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; exact hcq
    have hG := G_le k z hz0 hz1
    rw [← hs] at hG
    have key : z ^ (k + 1) * (M k) ^ 2 + 2 * z * (M k) * e + z * e < e := by
      have hW : 0 < (c : ℝ) * q ^ (2 * k) * q ^ 2 := by positivity
      have hzq : z * q ^ 2 = a * c := by rw [hz]; field_simp
      have hek : e * (c * q ^ (2 * k)) = 1 := by rw [he]; field_simp
      have eqL : (z ^ (k + 1) * (M k) ^ 2 + 2 * z * (M k) * e + z * e) * (c * q ^ (2 * k) * q ^ 2)
          = (z * q ^ 2) ^ (k + 1) * c * (M k) ^ 2
            + 2 * (z * q ^ 2) * (M k) * (e * (c * q ^ (2 * k)))
            + (z * q ^ 2) * (e * (c * q ^ (2 * k))) := by ring
      have eqR : e * (c * q ^ (2 * k) * q ^ 2) = q * q := by
        rw [show e * (c * q ^ (2 * k) * q ^ 2) = (e * (c * q ^ (2 * k))) * q ^ 2 by ring, hek]
        ring
      rw [hzq, hek] at eqL
      refine lt_of_mul_lt_mul_right ?_ hW.le
      rw [eqL, eqR]; linarith
    have i1 : z * s * e ≤ z * (M k) * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsM hz0) he0.le
    have i2 : z * e ^ 2 ≤ z * e := by
      have : e ^ 2 ≤ e := by nlinarith
      exact mul_le_mul_of_nonneg_left this hz0
    have hneg : z * (s + e) ^ 2 - (s + e) + 1 < 0 := by
      have e1 : z * (s + e) ^ 2 - (s + e) + 1 = (z * s ^ 2 - s + 1) + 2 * (z * s * e) - e
          + z * e ^ 2 := by ring
      rw [e1]; linarith
    have hp2 : a * (c * (s + e) / q) ^ 2 - q * (c * (s + e) / q) + c < 0 := by
      have : (a : ℝ) * (c * (s + e) / q) ^ 2 - q * (c * (s + e) / q) + c
          = c * (z * (s + e) ^ 2 - (s + e) + 1) := by
        rw [hz]; field_simp
      rw [this]; exact mul_neg_of_pos_of_neg hc' hneg
    have hsum2 : 2 * a * x < q := by
      have : (2 * a : ℝ) * x < 2 * a * 1 := mul_lt_mul_of_pos_left hx1 (by positivity)
      linarith
    have := small_root_lt _ _ _ _ _ hroot ha'.le hsum2 hp2
    have hqq : 0 < q * q ^ (2 * k) := by positivity
    calc q * q ^ (2 * k) * x < q * q ^ (2 * k) * (c * (s + e) / q) :=
          mul_lt_mul_of_pos_left this hqq
      _ = c * q ^ (2 * k) * s + 1 := by rw [he]; field_simp

/-- **Displayed-block theorem.** -/
theorem lacunary_quadratic_hit (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L)
    (hk : HasPair (catalan k * a ^ k * c ^ (k + 1)))
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, n ≤ (2 * k + 2) * L ∧ OccursAt 2 x [1, 1] n := by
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
  have hLL : L ≤ (2 * k + 1) * L := Nat.le_mul_of_pos_left L (by omega)
  have hLL2 : (2 * k + 2) * L = (2 * k + 1) * L + L := by ring
  set n := (2 * k + 1) * L - (i + 2) with hn_def
  have hn : n + 2 + i = (2 * k + 1) * L := by omega
  refine ⟨n, by omega, ?_⟩
  rw [SqrtTwoRoutes.QuadHeight.occurs_iff_floor]
  have e1 : (2 : ℝ) ^ (n + 2) * x = (2 ^ ((2 * k + 1) * L) * x) / ((2 ^ i : ℕ) : ℝ) := by
    rw [← hn, pow_add (2 : ℝ) (n + 2) i]; push_cast; field_simp
  rw [e1, Int.floor_div_natCast, hfl, ← Int.natCast_div]
  omega

end NormalNumbers.BorelClass.LacunaryQuadratic
