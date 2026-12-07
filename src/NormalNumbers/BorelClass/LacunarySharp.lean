/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.LacunaryZero

/-!
# The displayed Catalan block, to the edge of the first overlap

Lane E, lap 2.

`LacunaryQuadratic.floor_blockY` displays the blocks `B_h = C_h a^h c^(h+1)` of the small root of
`a x² - 2^L x + c` under `(ac)^(k+2) 4^(k+3) < 2^L`, which is about `B_(k+1) < 2^L`.  The blocks
sit at stride `2L`, so they stay disjoint until `B_(k+1) ≈ 4^L`: the hypothesis stops at half the
depth the mechanism has.  This file moves the hypothesis to the edge and proves the edge is one.

* `G_le_sharp`: the truncation defect `z s_k² - s_k + 1` is at most `2 C_(k+1) z^(k+1)` for
  `8z ≤ 1` (`QuadCatalanWords.G_le` has `z^(k+1) M_k²`, which is what cost the factor of two).
* `floor_blockY_sharp`: `⌊2^((2k+1)L) x⌋ = blockY a c L k` whenever
  `3 B_(k+1) + 5ac < 4^L` and `2a ≤ 2^L`.
* `blockY_lt_floor_of_overlap`: if `4^L ≤ B_(k+1)` the floor is strictly larger than `blockY`.
  So the display holds exactly up to the first overlap, within the factor `3`.
* `lacunary_hit_window_sharp`, `lacunary_deep_hit_sharp`: the hits of `LacunaryZero`, in the
  sharp regime; with `K = 2^(i+2)` an `11` starts in `[(2K-5)L, (2K+1)L - 2]`.
* `SharpFamily`, `sharpFamily_no_exception`, `sharpFamily_amplify`, `sharpFamily_tail`: the
  dyadic-affine images of the tails to depth `(2K-5)L`.  For `a = c = 1` the depth is about
  `2L²`, against `L²` in `LacunaryZero.Family`.
* `sharp_of_regime`: the old hypothesis implies the new one.

**Weight.**  A factor of two in the depth of the shift closure, and the statement that this
mechanism has no more: past `B_(k+1) ≥ 4^L` the low digits of the floor are the low bits of `B_k`
plus the high bits of `B_(k+1)`, and no member is shown to have `11` there.  Nothing here is
recurrence for a fixed member, and nothing touches `√2`.
-/

namespace NormalNumbers.BorelClass.LacunarySharp

open NormalNumbers Finset
open NormalNumbers.BorelClass.LacunaryQuadratic
open NormalNumbers.BorelClass.LacunaryZero
open NormalNumbers.BorelClass.Amplify (IsException)
open NormalNumbers.SqrtTwoRoutes
open NormalNumbers.SqrtTwoRoutes.QuadCatalanWords (cs term G_eq trunc_nonneg cs_nonneg)

/-! ## Catalan growth -/

theorem catalan_succ_le (j : ℕ) : catalan (j + 1) ≤ 4 * catalan j := by
  have h := catalan_succ_rec j
  by_contra hcon
  push Not at hcon
  have h2 : (j + 2) * (4 * catalan j + 1) ≤ (j + 2) * catalan (j + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hcon)
  nlinarith

theorem catalan_le_succ (j : ℕ) : catalan j ≤ catalan (j + 1) := by
  have h := catalan_succ_rec j
  by_contra hcon
  push Not at hcon
  have h2 : (j + 2) * (catalan (j + 1) + 1) ≤ (j + 2) * catalan j :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hcon)
  nlinarith

theorem catalan_add_le (j i : ℕ) : catalan (j + i) ≤ 4 ^ i * catalan j := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc catalan (j + (i + 1)) ≤ 4 * catalan (j + i) := catalan_succ_le (j + i)
      _ ≤ 4 * (4 ^ i * catalan j) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (i + 1) * catalan j := by ring

/-- The block `B_j = C_j a^j c^(j+1)`. -/
def block (a c j : ℕ) : ℕ := catalan j * a ^ j * c ^ (j + 1)

theorem block_le_succ (a c j : ℕ) (ha : 0 < a) (hc : 0 < c) :
    block a c j ≤ block a c (j + 1) :=
  Nat.mul_le_mul (Nat.mul_le_mul (catalan_le_succ j) (Nat.pow_le_pow_right ha (Nat.le_succ j)))
    (Nat.pow_le_pow_right hc (Nat.le_succ _))

theorem block_mono (a c : ℕ) (ha : 0 < a) (hc : 0 < c) : Monotone (block a c) :=
  monotone_nat_of_le_succ fun j => block_le_succ a c j ha hc

/-! ## The sharp truncation defect -/

theorem geom_half_le (n : ℕ) : ∑ i ∈ range n, ((1 : ℝ) / 2) ^ i ≤ 2 := by
  have h : ∀ n, ∑ i ∈ range n, ((1 : ℝ) / 2) ^ i = 2 - 2 * (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
  linarith

theorem cs_le_two (j : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz8 : 8 * z ≤ 1) : cs j z ≤ 2 := by
  rw [cs]
  refine le_trans (sum_le_sum fun h _ => ?_) (geom_half_le (j + 1))
  have h1 : (catalan h : ℝ) ≤ 4 ^ h := by
    exact_mod_cast LacunaryQuadratic.catalan_le_four_pow h
  have h2 : z ^ h ≤ (1 / 8) ^ h := pow_le_pow_left₀ hz0 (by linarith) h
  calc (catalan h : ℝ) * z ^ h ≤ 4 ^ h * (1 / 8) ^ h :=
        mul_le_mul h1 h2 (pow_nonneg hz0 h) (by positivity)
    _ = (1 / 2) ^ h := by rw [← mul_pow]; norm_num

theorem cs_succ (j : ℕ) (z : ℝ) : cs (j + 1) z = cs j z + catalan (j + 1) * z ^ (j + 1) := by
  rw [cs, cs, sum_range_succ]

/-- The defect is a sum over antidiagonals `k, …, 2k`, each at most `C_(m+1) z^(m+1)`. -/
theorem G_le_sum (k : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    z * cs k z ^ 2 - cs k z + 1 ≤
      ∑ i ∈ range (k + 1), (catalan (k + 1 + i) : ℝ) * z ^ (k + 1 + i) := by
  rw [G_eq]
  set F := (range (k + 1) ×ˢ range (k + 1)).filter (fun p : ℕ × ℕ => ¬ p.1 + p.2 < k) with hF
  have hmaps : ∀ p ∈ F, p.1 + p.2 ∈ Ico k (2 * k + 1) := by
    intro p hp
    simp only [hF, mem_filter, mem_product, mem_range] at hp
    rw [mem_Ico]; omega
  rw [← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) hmaps (term z),
    sum_Ico_eq_sum_range, show 2 * k + 1 - k = k + 1 by omega]
  refine sum_le_sum fun i _ => ?_
  calc ∑ p ∈ F.filter (fun p => p.1 + p.2 = k + i), term z p
      ≤ ∑ p ∈ antidiagonal (k + i), term z p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => by unfold term; positivity)
        intro p hp
        simp only [mem_filter] at hp
        exact HasAntidiagonal.mem_antidiagonal.2 hp.2
    _ = (catalan (k + 1 + i) : ℝ) * z ^ (k + 1 + i) := by
        rw [show k + 1 + i = k + i + 1 by omega, catalan_succ', Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        simp only [term, Nat.cast_mul, hp]

/-- **Sharp defect.**  `z s_k² - s_k + 1 ≤ 2 C_(k+1) z^(k+1)` for `8z ≤ 1`. -/
theorem G_le_sharp (k : ℕ) (z : ℝ) (hz0 : 0 ≤ z) (hz8 : 8 * z ≤ 1) :
    z * cs k z ^ 2 - cs k z + 1 ≤ 2 * (catalan (k + 1) * z ^ (k + 1)) := by
  refine (G_le_sum k z hz0).trans ?_
  have hterm : ∀ i ∈ range (k + 1), (catalan (k + 1 + i) : ℝ) * z ^ (k + 1 + i)
      ≤ (catalan (k + 1) * z ^ (k + 1)) * (1 / 2) ^ i := by
    intro i _
    have h1 : (catalan (k + 1 + i) : ℝ) ≤ 4 ^ i * catalan (k + 1) := by
      exact_mod_cast catalan_add_le (k + 1) i
    have h2 : z ^ i ≤ (1 / 8) ^ i := pow_le_pow_left₀ hz0 (by linarith) i
    have h3 : (0 : ℝ) ≤ z ^ (k + 1) := pow_nonneg hz0 _
    have h4 : (0 : ℝ) ≤ z ^ i := pow_nonneg hz0 _
    calc (catalan (k + 1 + i) : ℝ) * z ^ (k + 1 + i)
        = (catalan (k + 1 + i) : ℝ) * (z ^ (k + 1) * z ^ i) := by rw [pow_add]
      _ ≤ (4 ^ i * catalan (k + 1)) * (z ^ (k + 1) * z ^ i) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg h3 h4)
      _ ≤ (4 ^ i * catalan (k + 1)) * (z ^ (k + 1) * (1 / 8) ^ i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h3) (by positivity)
      _ = (catalan (k + 1) * z ^ (k + 1)) * (1 / 2) ^ i := by
          rw [show ((1 : ℝ) / 2) ^ i = 4 ^ i * (1 / 8) ^ i by rw [← mul_pow]; norm_num]
          ring
  have hnn : (0 : ℝ) ≤ catalan (k + 1) * z ^ (k + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz0 _)
  calc ∑ i ∈ range (k + 1), (catalan (k + 1 + i) : ℝ) * z ^ (k + 1 + i)
      ≤ ∑ i ∈ range (k + 1), (catalan (k + 1) * z ^ (k + 1)) * ((1 : ℝ) / 2) ^ i :=
        sum_le_sum hterm
    _ = (catalan (k + 1) * z ^ (k + 1)) * ∑ i ∈ range (k + 1), ((1 : ℝ) / 2) ^ i := by
        rw [mul_sum]
    _ ≤ (catalan (k + 1) * z ^ (k + 1)) * 2 :=
        mul_le_mul_of_nonneg_left (geom_half_le _) hnn
    _ = 2 * (catalan (k + 1) * z ^ (k + 1)) := by ring

/-! ## The floor, sharp -/

theorem four_pow_real (L : ℕ) : ((2 : ℝ) ^ L) ^ 2 = 4 ^ L := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Every truncation lies below the small root, for `8ac ≤ 4^L` and `2a ≤ 2^L`. -/
theorem root_ge_trunc (a c L j : ℕ) (ha : 0 < a) (hc : 0 < c) (h2a : 2 * a ≤ 2 ^ L)
    (h8 : 8 * (a * c) ≤ 4 ^ L) (x : ℝ) (hx1 : x < 1)
    (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    (c : ℝ) * cs j (a * c / ((2 : ℝ) ^ L) ^ 2) / 2 ^ L ≤ x := by
  have e4 := four_pow_real L
  set q : ℝ := 2 ^ L with hq
  set z : ℝ := a * c / q ^ 2 with hz
  set s := cs j z with hs
  have hq0 : 0 < q := by positivity
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h2a' : 2 * (a : ℝ) ≤ q := by rw [hq]; exact_mod_cast h2a
  have h8' : 8 * ((a : ℝ) * c) ≤ q ^ 2 := by rw [e4]; exact_mod_cast h8
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz8 : 8 * z ≤ 1 := by
    rw [hz, ← mul_div_assoc, div_le_one hq2]; exact h8'
  have hs0 : 0 ≤ s := cs_nonneg j z hz0
  have hs2 : s ≤ 2 := cs_le_two j z hz0 hz8
  have hg := trunc_nonneg j z hz0
  rw [← hs] at hg
  have hp1 : 0 ≤ a * (c * s / q) ^ 2 - q * (c * s / q) + c := by
    have : (a : ℝ) * (c * s / q) ^ 2 - q * (c * s / q) + c = c * (z * s ^ 2 - s + 1) := by
      rw [hz]; field_simp
    rw [this]; exact mul_nonneg hc'.le hg
  have hsum : a * (c * s / q + x) < q := by
    have i1 : (a : ℝ) * (c * s / q) ≤ q / 4 := by
      rw [show (a : ℝ) * (c * s / q) = (a * c * s) / q by ring, div_le_iff₀ hq0]
      have := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ a * c by positivity)
      nlinarith
    have i2 : (a : ℝ) * x < a * 1 := mul_lt_mul_of_pos_left hx1 ha'
    have : (a : ℝ) * (c * s / q + x) = a * (c * s / q) + a * x := by ring
    linarith
  exact le_small_root _ _ _ _ _ hroot hsum hp1

theorem one_le_catalan_succ (k : ℕ) : 1 ≤ catalan (k + 1) :=
  le_trans (by omega) (QuadCatalanWords.catalan_ge (k + 1) (by omega))

theorem mul_le_block_succ (a c k : ℕ) (ha : 0 < a) (hc : 0 < c) :
    a * c ≤ block a c (k + 1) := by
  have h1 : 1 * a ^ 1 * c ^ 1 ≤ catalan (k + 1) * a ^ (k + 1) * c ^ (k + 1 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (one_le_catalan_succ k) (Nat.pow_le_pow_right ha (by omega)))
      (Nat.pow_le_pow_right hc (by omega))
  rw [one_mul, pow_one, pow_one] at h1
  exact h1

/-- **The floor is the block, in the sharp regime** `3 B_(k+1) + 5ac < 4^L`. -/
theorem floor_blockY_sharp (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c) (h2a : 2 * a ≤ 2 ^ L)
    (hS : 3 * block a c (k + 1) + 5 * (a * c) < 4 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ⌊(2 : ℝ) ^ ((2 * k + 1) * L) * x⌋ = blockY a c L k := by
  have hB := mul_le_block_succ a c k ha hc
  have h8 : 8 * (a * c) ≤ 4 ^ L := by omega
  have hlow := root_ge_trunc a c L k ha hc h2a h8 x hx1 hroot
  have hY := blockY_real a c L k
  have e4 := four_pow_real L
  set q : ℝ := 2 ^ L with hq
  set z : ℝ := a * c / q ^ 2 with hz
  set s := cs k z with hs
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h2a' : 2 * (a : ℝ) ≤ q := by rw [hq]; exact_mod_cast h2a
  have h8' : 8 * ((a : ℝ) * c) ≤ q ^ 2 := by rw [e4]; exact_mod_cast h8
  have hSR : 3 * ((catalan (k + 1) : ℝ) * a ^ (k + 1) * c ^ (k + 1 + 1)) + 5 * (a * c)
      < q ^ 2 := by
    rw [e4]; unfold block at hS; exact_mod_cast hS
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hz8 : 8 * z ≤ 1 := by
    rw [hz, ← mul_div_assoc, div_le_one hq2]; exact h8'
  have hs0 : 0 ≤ s := cs_nonneg k z hz0
  have hs2 : s ≤ 2 := cs_le_two k z hz0 hz8
  have hD : (2 : ℝ) ^ ((2 * k + 1) * L) = q * q ^ (2 * k) := by
    rw [hq, ← pow_mul, ← pow_add]; congr 1; ring
  have hqq : 0 < q * q ^ (2 * k) := by positivity
  rw [Int.floor_eq_iff, hD]
  push_cast
  rw [hY]
  constructor
  · calc (c : ℝ) * q ^ (2 * k) * s = q * q ^ (2 * k) * (c * s / q) := by field_simp
      _ ≤ q * q ^ (2 * k) * x := mul_le_mul_of_nonneg_left hlow hqq.le
  · set e : ℝ := 1 / (c * q ^ (2 * k)) with he
    have hcq : 1 ≤ (c : ℝ) * q ^ (2 * k) := by
      have := one_le_pow₀ hq1 (n := 2 * k); nlinarith
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := by rw [he, div_le_one (by positivity)]; exact hcq
    have hG := G_le_sharp k z hz0 hz8
    rw [← hs] at hG
    have key : 2 * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) + 5 * z * e < e := by
      have hW : 0 < (c : ℝ) * q ^ (2 * k) * q ^ 2 := by positivity
      have hzq : z * q ^ 2 = a * c := by rw [hz]; field_simp
      have hek : e * (c * q ^ (2 * k)) = 1 := by rw [he]; field_simp
      have eqL : (2 * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) + 5 * z * e)
            * (c * q ^ (2 * k) * q ^ 2)
          = 2 * ((catalan (k + 1) : ℝ) * (z * q ^ 2) ^ (k + 1) * c)
            + 5 * (z * q ^ 2) * (e * (c * q ^ (2 * k))) := by ring
      have eqR : e * (c * q ^ (2 * k) * q ^ 2) = q ^ 2 := by
        rw [show e * (c * q ^ (2 * k) * q ^ 2) = (e * (c * q ^ (2 * k))) * q ^ 2 by ring, hek]
        ring
      rw [hzq, hek] at eqL
      refine lt_of_mul_lt_mul_right ?_ hW.le
      rw [eqL, eqR]
      have eB : (catalan (k + 1) : ℝ) * ((a : ℝ) * c) ^ (k + 1) * c
          = catalan (k + 1) * a ^ (k + 1) * c ^ (k + 1 + 1) := by ring
      have hB0 : (0 : ℝ) ≤ (catalan (k + 1) : ℝ) * a ^ (k + 1) * c ^ (k + 1 + 1) := by
        positivity
      rw [eB]; linarith
    have i1 : z * s * e ≤ z * 2 * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hz0) he0.le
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
    calc q * q ^ (2 * k) * x < q * q ^ (2 * k) * (c * (s + e) / q) :=
          mul_lt_mul_of_pos_left this hqq
      _ = c * q ^ (2 * k) * s + 1 := by rw [he]; field_simp

/-- **The edge.**  Once `B_(k+1) ≥ 4^L` the floor is no longer the displayed block: the first
overlap adds at least one unit to the low digits. -/
theorem blockY_lt_floor_of_overlap (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (h2a : 2 * a ≤ 2 ^ L) (h8 : 8 * (a * c) ≤ 4 ^ L) (hO : 4 ^ L ≤ block a c (k + 1))
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    (blockY a c L k : ℤ) < ⌊(2 : ℝ) ^ ((2 * k + 1) * L) * x⌋ := by
  have hlow := root_ge_trunc a c L (k + 1) ha hc h2a h8 x hx1 hroot
  have hY := blockY_real a c L k
  have e4 := four_pow_real L
  set q : ℝ := 2 ^ L with hq
  set z : ℝ := a * c / q ^ 2 with hz
  have hq0 : 0 < q := by positivity
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hOR : q ^ 2 ≤ (catalan (k + 1) : ℝ) * a ^ (k + 1) * c ^ (k + 1 + 1) := by
    rw [e4]; unfold block at hO; exact_mod_cast hO
  have hD : (2 : ℝ) ^ ((2 * k + 1) * L) = q * q ^ (2 * k) := by
    rw [hq, ← pow_mul, ← pow_add]; congr 1; ring
  have hqq : 0 < q * q ^ (2 * k) := by positivity
  rw [cs_succ] at hlow
  have hzq : z * q ^ 2 = a * c := by rw [hz]; field_simp
  have hunit : 1 ≤ (c : ℝ) * q ^ (2 * k) * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) := by
    have e : (c : ℝ) * q ^ (2 * k) * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) * q ^ 2
        = (catalan (k + 1) : ℝ) * (z * q ^ 2) ^ (k + 1) * c := by ring
    rw [hzq] at e
    have eB : (catalan (k + 1) : ℝ) * ((a : ℝ) * c) ^ (k + 1) * c
        = catalan (k + 1) * a ^ (k + 1) * c ^ (k + 1 + 1) := by ring
    rw [eB] at e
    have h1 : 1 * q ^ 2 ≤ (c : ℝ) * q ^ (2 * k) * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) * q ^ 2 := by
      rw [e, one_mul]; exact hOR
    exact le_of_mul_le_mul_right h1 hq2
  have hge : (blockY a c L k : ℝ) + 1 ≤ (2 : ℝ) ^ ((2 * k + 1) * L) * x := by
    rw [hD, hY]
    calc (c : ℝ) * q ^ (2 * k) * cs k z + 1
        ≤ (c : ℝ) * q ^ (2 * k) * cs k z
          + (c : ℝ) * q ^ (2 * k) * ((catalan (k + 1) : ℝ) * z ^ (k + 1)) := by linarith
      _ = q * q ^ (2 * k) * (c * (cs k z + catalan (k + 1) * z ^ (k + 1)) / q) := by
          field_simp
      _ ≤ q * q ^ (2 * k) * x := mul_le_mul_of_nonneg_left hlow hqq.le
  have : ((blockY a c L k : ℤ) + 1 : ℤ) ≤ ⌊(2 : ℝ) ^ ((2 * k + 1) * L) * x⌋ := by
    rw [Int.le_floor]; push_cast; exact hge
  omega

/-! ## Hits in the sharp regime -/

/-- The `11` read from block `k` in the sharp regime starts in `[(2k-1)L, (2k+1)L - 2]`. -/
theorem lacunary_hit_window_sharp (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (h2a : 2 * a ≤ 2 ^ L) (hS : 3 * block a c (k + 1) + 5 * (a * c) < 4 ^ L)
    (hk : HasPair (block a c k))
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, 2 * k * L ≤ n + L ∧ n + 2 ≤ (2 * k + 1) * L ∧ OccursAt 2 x [1, 1] n := by
  have hfl := floor_blockY_sharp a c L k ha hc h2a hS x hx1 hroot
  set B := block a c k with hB
  have hBle : B ≤ block a c (k + 1) := block_le_succ a c k ha hc
  have hBlt : B < 4 ^ L := by omega
  obtain ⟨K, hK⟩ := blockY_mod a c L k
  have hK' : blockY a c L k = 4 ^ L * K + B := hK
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hk
  rw [Nat.testBit_land, Nat.testBit_shiftRight, Bool.and_eq_true] at hi
  obtain ⟨hi0, hi1⟩ := hi
  have hge := Nat.ge_two_pow_of_testBit hi1
  have h4 : (4 : ℕ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  have hiL : i + 2 ≤ 2 * L := by
    have : 2 ^ (1 + i) < 2 ^ (2 * L) := by rw [← h4]; exact lt_of_le_of_lt hge hBlt
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  -- the floor is below `2^((2k+1)L)`, so the pair sits inside the first `(2k+1)L` digits
  have hYlt : blockY a c L k < 2 ^ ((2 * k + 1) * L) := by
    have hlt : (2 : ℝ) ^ ((2 * k + 1) * L) * x < (((2 : ℕ) ^ ((2 * k + 1) * L) : ℕ) : ℝ) := by
      push_cast
      have hp : (0 : ℝ) < 2 ^ ((2 * k + 1) * L) := by positivity
      nlinarith
    have h1 : ⌊(2 : ℝ) ^ ((2 * k + 1) * L) * x⌋ < (((2 : ℕ) ^ ((2 * k + 1) * L) : ℕ) : ℤ) := by
      rw [Int.floor_lt]; exact_mod_cast hlt
    rw [hfl] at h1
    exact_mod_cast h1
  have hiN : i + 2 ≤ (2 * k + 1) * L := by
    have h1 : 2 ^ (1 + i) ≤ blockY a c L k := by
      rw [hK']; exact le_trans hge (Nat.le_add_left _ _)
    have : 2 ^ (1 + i) < 2 ^ ((2 * k + 1) * L) := lt_of_le_of_lt h1 hYlt
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  have hmod : B / 2 ^ i % 4 = 3 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hi0 hi1
    have : B / 2 ^ (1 + i) = B / 2 ^ i / 2 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ, add_comm]
    omega
  have h4L : (4 : ℕ) ^ L = 2 ^ i * (4 * 2 ^ (2 * L - i - 2)) := by
    rw [h4, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    congr 1; omega
  have hYmod : blockY a c L k / 2 ^ i % 4 = 3 := by
    rw [hK', h4L, mul_assoc, Nat.mul_add_div (by positivity),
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

/-- **Deep hit, sharp.**  With `K = 2^(i+2)`, `2a ≤ 2^L` and `3 B_(K+1) + 5ac < 4^L`, an `11`
starts in `[(2K-5)L, (2K+1)L - 2]`. -/
@[blueprint (title := "Lacunary quadratics: an 11 in the window of block 2^i or 2^i - 2, up to the first overlap")]
theorem lacunary_deep_hit_sharp (a c L i : ℕ) (ha : 0 < a) (hc : 0 < c) (h2a : 2 * a ≤ 2 ^ L)
    (hS : 3 * block a c (2 ^ (i + 2) + 1) + 5 * (a * c) < 4 ^ L)
    (x : ℝ) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0) :
    ∃ n, 2 * (2 ^ (i + 2) - 2) * L ≤ n + L ∧ n + 2 ≤ (2 * 2 ^ (i + 2) + 1) * L ∧
      OccursAt 2 x [1, 1] n := by
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hK4 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have hle : 2 * (2 ^ (i + 2) - 2) * L ≤ 2 * 2 ^ (i + 2) * L :=
    Nat.mul_le_mul_right L (by omega)
  have hle2 : (2 * (2 ^ (i + 2) - 2) + 1) * L ≤ (2 * 2 ^ (i + 2) + 1) * L :=
    Nat.mul_le_mul_right L (by omega)
  rcases exists_deep_block_pair a c i ha hc with h | h
  · have hmono : block a c (2 ^ (i + 2) - 2 + 1) ≤ block a c (2 ^ (i + 2) + 1) :=
      block_mono a c ha hc (by omega)
    obtain ⟨n, hn0, hn, ho⟩ := lacunary_hit_window_sharp a c L (2 ^ (i + 2) - 2) ha hc h2a
      (by omega) h x hx1 hroot
    exact ⟨n, hn0, by omega, ho⟩
  · obtain ⟨n, hn0, hn, ho⟩ := lacunary_hit_window_sharp a c L (2 ^ (i + 2)) ha hc h2a hS h x
      hx1 hroot
    exact ⟨n, by omega, hn, ho⟩

/-! ## The old regime is inside the sharp one -/

theorem block_le (a c j : ℕ) (ha : 0 < a) :
    block a c j ≤ 4 ^ j * (a * c) ^ (j + 1) := by
  have hC := LacunaryQuadratic.catalan_le_four_pow j
  calc block a c j ≤ 4 ^ j * a ^ (j + 1) * c ^ (j + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.pow_le_pow_right ha (Nat.le_succ j))) le_rfl
    _ = 4 ^ j * (a * c) ^ (j + 1) := by rw [mul_pow]; ring

/-- The hypothesis of `LacunaryQuadratic.floor_blockY` implies the sharp one. -/
theorem sharp_of_regime (a c L k : ℕ) (ha : 0 < a) (hc : 0 < c)
    (hL : (a * c) ^ (k + 2) * 4 ^ (k + 3) < 2 ^ L) :
    2 * a ≤ 2 ^ L ∧ 3 * block a c (k + 1) + 5 * (a * c) < 4 ^ L := by
  obtain ⟨-, h2a, -⟩ := nat_bounds a c L k ha hc hL
  refine ⟨h2a, ?_⟩
  have hA : 1 ≤ a * c := Nat.mul_pos ha hc
  have hb := block_le a c (k + 1) ha
  have h1 : a * c ≤ 4 ^ (k + 1) * (a * c) ^ (k + 1 + 1) := by
    calc a * c = 1 * (a * c) ^ 1 := by ring
      _ ≤ 4 ^ (k + 1) * (a * c) ^ (k + 1 + 1) :=
          Nat.mul_le_mul (Nat.one_le_pow _ _ (by norm_num)) (Nat.pow_le_pow_right hA (by omega))
  have e : (a * c) ^ (k + 2) * 4 ^ (k + 3) = 16 * (4 ^ (k + 1) * (a * c) ^ (k + 1 + 1)) := by
    ring
  have h24 : 2 ^ L ≤ 4 ^ L := Nat.pow_le_pow_left (by norm_num) L
  omega

/-! ## The family, to depth `(2K-5)L` -/

/-- **The sharp lane-E family.**  As `LacunaryZero.Family`, in the sharp regime
`2a ≤ 2^L`, `3 B_(K+1) + 5ac < 4^L` (`K = 2^(i+2)`), with tails to depth `(2K-5)L`. -/
def SharpFamily : Set ℝ :=
  {y | ∃ (a c L i N m : ℕ) (W : ℤ) (x : ℝ), 0 < a ∧ 0 < c ∧ 2 * a ≤ 2 ^ L ∧
    3 * block a c (2 ^ (i + 2) + 1) + 5 * (a * c) < 4 ^ L ∧ 0 < x ∧ x < 1 ∧
    (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0 ∧ N + L ≤ 2 * (2 ^ (i + 2) - 2) * L ∧
    y = ((W : ℝ) + Int.fract (2 ^ N * x)) / 2 ^ m}

theorem sharpFamily_hit {y : ℝ} (hy : y ∈ SharpFamily) : ∃ n, OccursAt 2 y [1, 1] n := by
  obtain ⟨a, c, L, i, N, m, W, x, ha, hc, h2a, hS, hx0, hx1, hroot, hN, rfl⟩ := hy
  obtain ⟨n, hn0, -, ho⟩ := lacunary_deep_hit_sharp a c L i ha hc h2a hS x hx1 hroot
  exact ⟨n - N + m, occurs_affine _ W m _ (occurs_fract x N n (by omega) ho)⟩

/-- **Zero exceptions, to the first overlap.** -/
@[blueprint (title := "The sharp lacunary tail family has no Amplify exception at any height")]
theorem sharpFamily_no_exception {y : ℝ} (hy : y ∈ SharpFamily) (H : ℕ) : ¬ IsException H y := by
  rintro ⟨-, -, -, hfree, -⟩
  obtain ⟨n, hn⟩ := sharpFamily_hit hy
  exact hfree n hn

theorem sharpFamily_amplify {y : ℝ} (hy : y ∈ SharpFamily) (W : ℤ) (m : ℕ) :
    ((W : ℝ) + y) / 2 ^ m ∈ SharpFamily := by
  obtain ⟨a, c, L, i, N, m', W', x, ha, hc, h2a, hS, hx0, hx1, hroot, hN, rfl⟩ := hy
  refine ⟨a, c, L, i, N, m' + m, W * 2 ^ m' + W', x, ha, hc, h2a, hS, hx0, hx1, hroot, hN, ?_⟩
  push_cast
  rw [pow_add]
  field_simp
  ring

/-- Closed under the shift to depth `(2K-5)L`. -/
theorem sharpFamily_tail (a c L i N : ℕ) (ha : 0 < a) (hc : 0 < c) (h2a : 2 * a ≤ 2 ^ L)
    (hS : 3 * block a c (2 ^ (i + 2) + 1) + 5 * (a * c) < 4 ^ L)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hroot : (a : ℝ) * x ^ 2 - 2 ^ L * x + c = 0)
    (hN : N + L ≤ 2 * (2 ^ (i + 2) - 2) * L) : Int.fract (2 ^ N * x) ∈ SharpFamily :=
  ⟨a, c, L, i, N, 0, 0, x, ha, hc, h2a, hS, hx0, hx1, hroot, hN, by simp⟩

/-- **The Catalan roots, twice as deep.**  For `a = c = 1` the sharp regime is `K + 2 ≤ L`
(`K = 2^(i+2)`), against `2K + 6 < L` in `LacunaryZero`. -/
theorem sharp_catalan (L i : ℕ) (hL : 2 ^ (i + 2) + 2 ≤ L) :
    2 * 1 ≤ 2 ^ L ∧ 3 * block 1 1 (2 ^ (i + 2) + 1) + 5 * (1 * 1) < 4 ^ L := by
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have hK4 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
  have hL1 : 1 ≤ L := by omega
  refine ⟨?_, ?_⟩
  · calc 2 * 1 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  · have hb := block_le 1 1 (2 ^ (i + 2) + 1) one_pos
    simp only [mul_one, one_pow] at hb
    have h4 : 4 ^ (2 ^ (i + 2) + 2) ≤ 4 ^ L := Nat.pow_le_pow_right (by norm_num) hL
    have e : 4 ^ (2 ^ (i + 2) + 2) = 4 * 4 ^ (2 ^ (i + 2) + 1) := by ring
    have h5 : 16 ≤ 4 ^ (2 ^ (i + 2) + 1) := by
      calc 16 = 4 ^ 2 := by norm_num
        _ ≤ 4 ^ (2 ^ (i + 2) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

end NormalNumbers.BorelClass.LacunarySharp
