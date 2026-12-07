/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.GridOccupancy

/-!
# With free weights the gap threshold is necessary up to scale exponent 2/3, and no better

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`WeightedGap.wcover_of_lt` is one way: small weighted variance gives coverage.  With UNIFORM
weights no converse holds (`GridSupportGap.same_support_separation`).  With free nonnegative
weights a converse does hold, at a coarser scale.

* `cell_count`: points `y k = k/K + e k + z k` with `0 ≤ e k < 1/K` (one point per cell of the
  `K`-partition, any integer lift).  For `w = m/K`, `1 ≤ m`, `m + 1 ≤ K`, every sliding count of
  the `y k` lies in `[m - 1, m + 1]`: it is sandwiched between the grid counts
  `GridOccupancy.gcnt K ((m-1)/K) t = m - 1` and `gcnt K ((m+1)/K) (t - 1/K) = m + 1`.
* `cell_var_le`: hence `∫₀¹ (count - Kw)² ≤ 1`.
* **`weighted_converse`**: if a finite family `x` has a member in every cell of the
  `K`-partition, then the multiplicity weights of one chosen member per cell (mass `K`) satisfy
  `∫₀¹ (wcnt - K w)² ≤ 1`, and since `w (K w)² = m³/K` this is below the threshold once
  `K < m³`: the weighted certificate holds at `w = m/K`.
* Matching obstruction: `translate_avg`, `var_ge_uniform`: for ANY
  weights on the `D`-grid, averaging the `D` cyclic translates gives uniform weights, and by
  convexity of the square and translation invariance `V(a) ≥ (A/D)² fract(Dw)(1 - fract(Dw))`.
  **`no_weights_pass`**: at `K = 8m³`, `D = K + 4m²`, `w = m/K`, `m ≥ 2`, the grid meets every
  cell of the `K`-partition (`grid_hits_cells`) yet NO nonnegative weights on it satisfy the
  strict certificate: `Dw = m + 1/2` gives minimum `(A/D)²/4`, above `w (A w)²`.

**POSITIVE (kernel), calibration, sharp on both sides.**  Coverage at cell size `1/K` yields a
weighted certificate at every `w = m/K` with `m³ > K`, down to scale about `K^(-2/3)`: resolution
exponent multiplier `3/2`.  At the prescribed widths `w = m/K = (1/2) K^(-2/3)`, `m = 2^j`, the
obstruction shows `2/3` is best possible for a universal converse.  It does not rule out more
convenient widths on the same support, or say anything about `1/√2`.  For the RATE question
(linear `n(m)`) the weighted variance method loses only a constant factor; at `1/√2` the whole
difficulty is to exhibit the weights, which is as hard as coverage.
-/

namespace NormalNumbers.SqrtTwoRoutes.WeightedConverse
open MeasureTheory Filter Finset MetricFibCover WeightedGap GridOccupancy

theorem fract_add_small {a e : ℝ} (he : 0 ≤ e) (h : Int.fract a + e < 1) :
    Int.fract (a + e) = Int.fract a + e := by
  rw [Int.fract_eq_iff]
  refine ⟨by linarith [Int.fract_nonneg a], h, ⌊a⌋, ?_⟩
  have : Int.fract a = a - ⌊a⌋ := rfl
  linarith

/-- Lower sandwich: a grid point in the shortened window carries its cell point into the window. -/
theorem win_lower {K : ℕ} {w e t : ℝ} (k : ℕ) (z : ℤ) (he0 : 0 ≤ e)
    (he1 : e < 1 / K) (hw : w ≤ 1) :
    win (w - 1 / K) ((k : ℝ) / K - t) ≤ win w ((k : ℝ) / K + e + z - t) := by
  unfold win
  split_ifs with h1 h2 <;> norm_num
  apply h2
  rw [show (k : ℝ) / K + e + z - t = ((k : ℝ) / K - t + e) + z by ring, Int.fract_add_intCast,
    fract_add_small he0 (by linarith)]
  linarith

/-- Upper sandwich: a cell point in the window puts its grid point in the widened, shifted
window. -/
theorem win_upper {K : ℕ} {w e t : ℝ} (k : ℕ) (z : ℤ) (he0 : 0 ≤ e)
    (he1 : e < 1 / K) (hw : w + 1 / K ≤ 1) :
    win w ((k : ℝ) / K + e + z - t) ≤ win (w + 1 / K) ((k : ℝ) / K - (t - 1 / K)) := by
  unfold win
  split_ifs with h1 h2 <;> norm_num
  apply h2
  rw [show (k : ℝ) / K + e + z - t = ((k : ℝ) / K + e - t) + z by ring, Int.fract_add_intCast]
    at h1
  have hd : 0 ≤ 1 / (K : ℝ) - e := by linarith
  rw [show (k : ℝ) / K - (t - 1 / K) = ((k : ℝ) / K + e - t) + (1 / K - e) by ring,
    fract_add_small hd (by linarith)]
  linarith

/-- **Cell counts** lie in `[m - 1, m + 1]`. -/
theorem cell_count {K m : ℕ} (hK : 0 < K) (hm : 1 ≤ m) (hmK : m + 1 ≤ K) (e : ℕ → ℝ)
    (z : ℕ → ℤ) (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k < 1 / K) (t : ℝ) :
    (m : ℝ) - 1 ≤ ∑ k ∈ range K, win ((m : ℝ) / K) ((k : ℝ) / K + e k + z k - t) ∧
      ∑ k ∈ range K, win ((m : ℝ) / K) ((k : ℝ) / K + e k + z k - t) ≤ (m : ℝ) + 1 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hmK' : ((m : ℝ) + 1) / K ≤ 1 := by
    rw [div_le_one hKR]; exact_mod_cast hmK
  have hw1 : (m : ℝ) / K ≤ 1 := by
    have : (m : ℝ) / K ≤ ((m : ℝ) + 1) / K := div_le_div_of_nonneg_right (by linarith) hKR.le
    linarith
  have hlo := gcnt_eq K hK (w := ((m : ℝ) - 1) / K) (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact div_nonneg (by linarith) hKR.le) (by
    have : ((m : ℝ) - 1) / K ≤ ((m : ℝ) + 1) / K := div_le_div_of_nonneg_right (by linarith) hKR.le
    linarith) t
  have hhi := gcnt_eq K hK (w := ((m : ℝ) + 1) / K) (by positivity) hmK' (t - 1 / K)
  have e1 : (K : ℝ) * (t + ((m : ℝ) - 1) / K) = K * t + ((m - 1 : ℤ) : ℝ) := by
    push_cast; field_simp
  have e2 : (K : ℝ) * (t - 1 / K + ((m : ℝ) + 1) / K) = K * (t - 1 / K) + ((m + 1 : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e1, Int.ceil_add_intCast] at hlo
  rw [e2, Int.ceil_add_intCast] at hhi
  simp only [add_sub_cancel_left] at hlo hhi
  push_cast at hlo hhi
  unfold gcnt wcnt at hlo hhi
  simp only [one_mul] at hlo hhi
  constructor
  · rw [← hlo]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have := win_lower (K := K) (w := (m : ℝ) / K) (t := t) k (z k) (he0 k) (he1 k) hw1
    rwa [show (m : ℝ) / K - 1 / K = ((m : ℝ) - 1) / K by ring] at this
  · rw [← hhi]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have := win_upper (K := K) (w := (m : ℝ) / K) (t := t) k (z k) (he0 k) (he1 k)
      (by rw [show (m : ℝ) / K + 1 / K = ((m : ℝ) + 1) / K by ring]; exact hmK')
    rwa [show (m : ℝ) / K + 1 / K = ((m : ℝ) + 1) / K by ring] at this

/-- One point per cell: variance at most one. -/
theorem cell_var_le {K m : ℕ} (hK : 0 < K) (hm : 1 ≤ m) (hmK : m + 1 ≤ K) (e : ℕ → ℝ)
    (z : ℕ → ℤ) (he0 : ∀ k, 0 ≤ e k) (he1 : ∀ k, e k < 1 / K) :
    (∫ t in (0:ℝ)..1, (wcnt (range K) (fun _ => 1) (fun k : ℕ => (k : ℝ) / K + e k + z k)
      ((m : ℝ) / K) t - (K : ℝ) * ((m : ℝ) / K))^2) ≤ 1 := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hpt : ∀ t, (wcnt (range K) (fun _ => 1) (fun k : ℕ => (k : ℝ) / K + e k + z k)
      ((m : ℝ) / K) t - (K : ℝ) * ((m : ℝ) / K))^2 ≤ 1 := by
    intro t
    obtain ⟨h1, h2⟩ := cell_count hK hm hmK e z he0 he1 t
    unfold wcnt
    simp only [one_mul]
    rw [show (K : ℝ) * ((m : ℝ) / K) = m by field_simp]
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  calc (∫ t in (0:ℝ)..1, (wcnt (range K) (fun _ => 1) (fun k : ℕ => (k : ℝ) / K + e k + z k)
        ((m : ℝ) / K) t - (K : ℝ) * ((m : ℝ) / K))^2)
      ≤ ∫ t in (0:ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on zero_le_one (wdev_ii _ _ _ _ _ 0 1)
          intervalIntegrable_const (fun t _ => hpt t)
    _ = 1 := by simp

/-- **Weighted converse**: a family with a member in every cell of the `K`-partition admits
nonnegative weights of mass `K` whose weighted variance at `w = m/K` is at most `1`, below the
certificate level `w (K w)² = m³/K` as soon as `K < m³`. -/
theorem weighted_converse {ι : Type*} [DecidableEq ι] (F : Finset ι) (x : ι → ℝ) {K m : ℕ}
    (hK : 0 < K) (hm : 1 ≤ m) (hmK : m + 1 ≤ K)
    (hcell : ∀ k < K, ∃ i ∈ F, ∃ z : ℤ, ∃ e : ℝ, 0 ≤ e ∧ e < 1 / K ∧ x i = (k : ℝ) / K + e + z) :
    ∃ a : ι → ℝ, (∀ i ∈ F, 0 ≤ a i) ∧ (∑ i ∈ F, a i) = K ∧
      (∫ t in (0:ℝ)..1, (wcnt F a x ((m : ℝ) / K) t - (∑ i ∈ F, a i) * ((m : ℝ) / K))^2) ≤ 1 ∧
      ((K : ℝ) < (m : ℝ)^3 →
        (∫ t in (0:ℝ)..1, (wcnt F a x ((m : ℝ) / K) t - (∑ i ∈ F, a i) * ((m : ℝ) / K))^2) <
          ((m : ℝ) / K) * ((∑ i ∈ F, a i) * ((m : ℝ) / K))^2) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  classical
  have : Nonempty ι := ⟨(hcell 0 hK).choose⟩
  choose! c hcF z e he0 he1 hx using hcell
  set a : ι → ℝ := fun i => (((range K).filter (fun k => c k = i)).card : ℝ)
  have ha0 : ∀ i ∈ F, 0 ≤ a i := fun i _ => Nat.cast_nonneg _
  have hsum : ∀ f : ι → ℝ, (∑ i ∈ F, a i * f i) = ∑ k ∈ range K, f (c k) := by
    intro f
    simp only [a, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq F (c k) f, if_pos (hcF k (Finset.mem_range.1 hk))]
  have hmass : (∑ i ∈ F, a i) = K := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; simp
  -- extend e, z to all k (values for k ≥ K are irrelevant)
  set e' : ℕ → ℝ := fun k => if k < K then e k else 0
  set z' : ℕ → ℤ := fun k => if k < K then z k else 0
  have he0' : ∀ k, 0 ≤ e' k := fun k => by
    simp only [e']; split_ifs with h; exacts [he0 k h, le_rfl]
  have he1' : ∀ k, e' k < 1 / K := fun k => by
    simp only [e']; split_ifs with h; exacts [he1 k h, by positivity]
  have hcnt : ∀ t, wcnt F a x ((m : ℝ) / K) t =
      wcnt (range K) (fun _ => 1) (fun k : ℕ => (k : ℝ) / K + e' k + z' k) ((m : ℝ) / K) t := by
    intro t
    unfold wcnt
    rw [hsum (fun i => win ((m : ℝ) / K) (x i - t))]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' := Finset.mem_range.1 hk
    simp only [one_mul, e', z', if_pos hk']
    rw [hx k hk']
  have hV : (∫ t in (0:ℝ)..1, (wcnt F a x ((m : ℝ) / K) t - (∑ i ∈ F, a i) * ((m : ℝ) / K))^2)
      ≤ 1 := by
    simp_rw [hcnt, hmass]
    exact cell_var_le hK hm hmK e' z' he0' he1'
  refine ⟨a, ha0, hmass, hV, fun hcube => lt_of_le_of_lt hV ?_⟩
  rw [hmass, show (K : ℝ) * ((m : ℝ) / K) = m by field_simp, div_mul_eq_mul_div,
    lt_div_iff₀ hKR]
  nlinarith

/-! ### Matching obstruction -/

theorem wcnt_shift {ι : Type*} (F : Finset ι) (a x : ι → ℝ) (w t d : ℝ) :
    wcnt F a x w (t - d) = wcnt F a (fun i => x i + d) w t := by
  unfold wcnt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show x i - (t - d) = x i + d - t by ring]

theorem int_shift {ι : Type*} (F : Finset ι) (a x : ι → ℝ) (w c d : ℝ) :
    (∫ t in (0:ℝ)..1, (wcnt F a x w (t - d) - c)^2) =
      ∫ t in (0:ℝ)..1, (wcnt F a x w t - c)^2 := by
  have hper : Function.Periodic (fun t => (wcnt F a x w t - c)^2) 1 := fun t => by
    simp only [wcnt_per F a x w t]
  have h1 := intervalIntegral.integral_comp_sub_right (a := 0) (b := 1)
    (fun t => (wcnt F a x w t - c)^2) d
  have h2 := hper.intervalIntegral_add_eq (-d) 0
  simp only [zero_add] at h2 h1
  rw [h1, show (0:ℝ) - d = -d by ring, show (1:ℝ) - d = -d + 1 by ring, h2]

theorem gcnt_shift (D : ℕ) (hD : 0 < D) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (t : ℝ) (B : ℕ) :
    gcnt D w (t - (B : ℝ) / D) = gcnt D w t := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  rw [gcnt_eq D hD h0 h1, gcnt_eq D hD h0 h1]
  have e1 : (D : ℝ) * (t - (B : ℝ) / D + w) = D * (t + w) - ((B : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  have e2 : (D : ℝ) * (t - (B : ℝ) / D) = D * t - ((B : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [e1, e2, Int.ceil_sub_intCast, Int.ceil_sub_intCast]
  congr 1; ring

/-- Averaging the `D` cyclic translates of any weights gives the uniform count. -/
theorem translate_avg (D : ℕ) (hD : 0 < D) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (a : ℕ → ℝ)
    (t : ℝ) :
    (∑ j ∈ range D, wcnt (range D) a (fun B : ℕ => (B : ℝ) / D) w (t - (j : ℝ) / D)) =
      (∑ B ∈ range D, a B) * gcnt D w t := by
  unfold wcnt
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [← Finset.mul_sum, ← gcnt_shift D hD h0 h1 t B]
  congr 1
  unfold gcnt wcnt
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [one_mul, show (B : ℝ) / D - (t - (j : ℝ) / D) = (j : ℝ) / D - (t - (B : ℝ) / D) by ring]

/-- **Uniform weights minimize the grid variance**: `V(a) ≥ (A/D)² fract(Dw)(1 - fract(Dw))`
for ANY real weights `a` of mass `A` on the `D`-grid. -/
theorem var_ge_uniform (D : ℕ) (hD : 0 < D) {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) (a : ℕ → ℝ) :
    ((∑ B ∈ range D, a B) / D)^2 * (Int.fract ((D : ℝ) * w) * (1 - Int.fract ((D : ℝ) * w))) ≤
      ∫ t in (0:ℝ)..1,
        (wcnt (range D) a (fun B : ℕ => (B : ℝ) / D) w t - (∑ B ∈ range D, a B) * w)^2 := by
  have h1 : w ≤ 1 := by linarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  set A := ∑ B ∈ range D, a B
  set x : ℕ → ℝ := fun B => (B : ℝ) / D
  set V := ∫ t in (0:ℝ)..1, (wcnt (range D) a x w t - A * w)^2
  have hpt : ∀ t, A^2 * (gcnt D w t - D * w)^2 ≤
      D * ∑ j ∈ range D, (wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)^2 := by
    intro t
    have hs : (∑ j ∈ range D, (wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)) =
        A * (gcnt D w t - D * w) := by
      rw [Finset.sum_sub_distrib, translate_avg D hD h0 h1 a t, Finset.sum_const, card_range,
        nsmul_eq_mul]
      ring
    have := sq_sum_le_card_mul_sum_sq (s := range D)
      (f := fun j => wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)
    rw [hs, card_range] at this
    rw [← mul_pow]; exact this
  have hii : ∀ j : ℕ, IntervalIntegrable
      (fun t => (wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)^2) volume 0 1 := by
    intro j
    simp_rw [wcnt_shift]
    exact wdev_ii _ _ _ _ _ 0 1
  have hint := intervalIntegral.integral_mono_on zero_le_one
    ((wdev_ii (range D) (fun _ => 1) x w (D * w) 0 1).const_mul (A^2))
    ((IntervalIntegrable.sum (range D) (fun j _ => hii j)).const_mul (D : ℝ))
    (fun t _ => by rw [Finset.sum_apply]; exact hpt t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  have hg : (∫ t in (0:ℝ)..1, (wcnt (range D) (fun _ => 1) x w t - D * w)^2) =
      Int.fract ((D : ℝ) * w) * (1 - Int.fract ((D : ℝ) * w)) := grid_var D hD h0 hh
  have hsum : (∫ t in (0:ℝ)..1, ∑ j ∈ range D,
      (wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)^2) = D * V := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => hii j)]
    simp_rw [int_shift]
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have hsum' : (∫ t in (0:ℝ)..1, (∑ j ∈ range D,
      fun t => (wcnt (range D) a x w (t - (j : ℝ) / D) - A * w)^2) t) = D * V := by
    rw [← hsum]; congr 1; funext t; simp
  rw [hg, hsum'] at hint
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The `D`-grid meets every cell of the `K`-partition when `K ≤ D`. -/
theorem grid_hits_cells {K D : ℕ} (hK : 0 < K) (hKD : K ≤ D) (k : ℕ) (hk : k < K) :
    ∃ A < D, ∃ e : ℝ, 0 ≤ e ∧ e < 1 / K ∧ (A : ℝ) / D = (k : ℝ) / K + e := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hDR : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le hK hKD)
  have hKD' : (K : ℝ) ≤ D := by exact_mod_cast hKD
  have hk' : (k : ℝ) + 1 ≤ K := by exact_mod_cast hk
  set y : ℝ := (D : ℝ) * k / K
  have hy0 : 0 ≤ y := by positivity
  have hc1 := Nat.le_ceil y
  have hc2 := Nat.ceil_lt_add_one hy0
  have hyD : y + 1 ≤ D := by
    have : (D : ℝ) * k / K ≤ D - D / K := by
      rw [div_le_iff₀ hKR, sub_mul, div_mul_cancel₀ _ hKR.ne']; nlinarith
    have : (1 : ℝ) ≤ D / K := by rw [le_div_iff₀ hKR]; linarith
    linarith
  refine ⟨⌈y⌉₊, by exact_mod_cast (show (⌈y⌉₊ : ℝ) < D by linarith), (⌈y⌉₊ : ℝ) / D - k / K,
    ?_, ?_, by ring⟩
  · rw [sub_nonneg, div_le_div_iff₀ hKR hDR]
    have : (D : ℝ) * k / K * K = D * k := div_mul_cancel₀ _ hKR.ne'
    nlinarith
  · have : (⌈y⌉₊ : ℝ) / D < (y + 1) / D := div_lt_div_of_pos_right hc2 hDR
    have e : (y + 1) / D = k / K + 1 / D := by simp only [y]; field_simp
    have : 1 / (D : ℝ) ≤ 1 / K := one_div_le_one_div_of_le hKR hKD'
    linarith

/-- **No weights pass** (the matching example): at `K = 8m³`, `D = K + 4m²`,
`w = m/K = 1/(8m²)`, `m ≥ 2`, the `D`-grid meets every `K`-cell, yet for EVERY choice of real
weights the strict weighted certificate fails. -/
theorem no_weights_pass (m : ℕ) (hm : 2 ≤ m) :
    (∀ k < 8 * m ^ 3, ∃ A < 8 * m ^ 3 + 4 * m ^ 2, ∃ e : ℝ, 0 ≤ e ∧ e < 1 / ((8 * m ^ 3 : ℕ) : ℝ) ∧
      (A : ℝ) / ((8 * m ^ 3 + 4 * m ^ 2 : ℕ) : ℝ) = (k : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ) + e) ∧
    ∀ a : ℕ → ℝ, ¬ ((∫ t in (0:ℝ)..1, (wcnt (range (8 * m ^ 3 + 4 * m ^ 2)) a
        (fun B : ℕ => (B : ℝ) / ((8 * m ^ 3 + 4 * m ^ 2 : ℕ) : ℝ))
        ((m : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ)) t -
        (∑ B ∈ range (8 * m ^ 3 + 4 * m ^ 2), a B) * ((m : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ)))^2) <
      ((m : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ)) * ((∑ B ∈ range (8 * m ^ 3 + 4 * m ^ 2), a B) *
        ((m : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ)))^2) := by
  have hm0 : 0 < m := by omega
  have hK : 0 < 8 * m ^ 3 := by positivity
  refine ⟨fun k hk => grid_hits_cells hK (by omega) k hk, fun a hlt => ?_⟩
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set D := 8 * m ^ 3 + 4 * m ^ 2
  have hD : 0 < D := by positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  set w : ℝ := (m : ℝ) / ((8 * m ^ 3 : ℕ) : ℝ)
  have hwe : w = 1 / (8 * (m : ℝ)^2) := by
    simp only [w]; push_cast; field_simp
  have hw0 : 0 ≤ w := by rw [hwe]; positivity
  have hwh : w ≤ 1/2 := by
    rw [hwe, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hDw : (D : ℝ) * w = m + 1/2 := by
    rw [hwe]; simp only [D]; push_cast; field_simp; ring
  have hf : Int.fract ((D : ℝ) * w) = 1/2 := by
    rw [hDw, Int.fract_eq_iff]
    exact ⟨by norm_num, by norm_num, m, by push_cast; ring⟩
  have hge := var_ge_uniform D hD hw0 hwh a
  rw [hf] at hge
  set A := ∑ B ∈ range D, a B
  have hthr : w * (A * w)^2 = (A / D)^2 * (w * (D * w)^2) := by
    field_simp
  have hsmall : w * ((D : ℝ) * w)^2 ≤ 1/2 * (1 - 1/2) := by
    rw [hDw, hwe, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have : w * (A * w)^2 ≤ (A / D)^2 * (1/2 * (1 - 1/2)) := by
    rw [hthr]; exact mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)
  linarith

end NormalNumbers.SqrtTwoRoutes.WeightedConverse
