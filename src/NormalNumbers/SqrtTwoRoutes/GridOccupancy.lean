/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.WeightedGap

/-!
# Exact occupancy of an equally spaced grid

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

The grid `A/D` (`A < D`), unit weights, in the sliding window `[t, t + w)` of
`MetricFibCover.win`.  The target: lift to the integers.

* `gcnt_eq`: for `0 ≤ w ≤ 1` and every real `t`, the count is exactly `⌈D(t+w)⌉ - ⌈Dt⌉`.  The
  integers of `[Dt, D(t+w))` have distinct residues mod `D` (the interval has length at most `D`),
  and the residue-`A` integer exists iff `A/D` lies in the window mod `1`.
* `ceil_diff_bounds`: `⌈a+b⌉ - ⌈a⌉` is `⌊b⌋` or `⌊b⌋ + 1`.
* **`grid_var`**: for `0 ≤ w ≤ 1/2`, `∫₀¹ (count - Dw)² = f (1 - f)` with `f = fract (Dw)`,
  exactly, via `WeightedGap.two_value`.
* **`dyadic_var`**: at `D = 4^s - 1`, `w = 2^-s` (`s ≥ 1`), the variance is exactly `w (1 - w)`;
  `dyadic_mass`: `D w² = 1 - 4^-s`; `dyadic_var_six`: at `s = 6` it is `63/4096`.
* `dyadic_cert`, `dyadic_cover`: the weighted certificate `V < w (D w)²` of
  `WeightedGap.wcover_of_lt` holds, so every closed arc of length `2w` contains a grid point.

**POSITIVE (kernel), exact.**  Scope: the grid itself.  The identification of this grid with the
column subfamily of the fibbinary family at `θ_s = 1/(4^s - 1)` (same support as the full family
there) is an exact example and is not formalized here; the mean step uses
`MetricFibCover.win_int`, hence `w ≤ 1/2` in `grid_var` (the count formula needs only `w ≤ 1`).
-/

namespace NormalNumbers.SqrtTwoRoutes.GridOccupancy
open MeasureTheory Filter Finset MetricFibCover WeightedGap

/-- Unit-weight sliding count of the grid `A/D`, `A < D`. -/
noncomputable def gcnt (D : ℕ) (w t : ℝ) : ℝ :=
  wcnt (range D) (fun _ => 1) (fun A : ℕ => (A : ℝ) / D) w t

theorem fract_lt_iff {w : ℝ} (h1 : w ≤ 1) (z : ℝ) :
    Int.fract z < w ↔ ∃ k : ℤ, 0 ≤ z + k ∧ z + k < w := by
  have hdef : Int.fract z = z - ⌊z⌋ := rfl
  constructor
  · intro h
    refine ⟨-⌊z⌋, ?_, ?_⟩
    · have := Int.fract_nonneg z; push_cast; linarith
    · push_cast; linarith
  · rintro ⟨k, hk0, hkw⟩
    rw [← Int.fract_add_intCast z k, Int.fract_eq_self.2 ⟨hk0, by linarith⟩]
    exact hkw

/-- Two integers of one residue in a half-open window of length `D` coincide. -/
theorem eq_of_window {D q k a c : ℤ} (hD : 0 < D) (hq : c ≤ a + D * q) (hq' : a + D * q < c + D)
    (hk : c ≤ a + D * k) (hk' : a + D * k < c + D) : q = k := by
  rcases lt_trichotomy q k with h | h | h
  · have : D * (q + 1) ≤ D * k := mul_le_mul_of_nonneg_left (by omega) hD.le
    nlinarith
  · exact h
  · have : D * (k + 1) ≤ D * q := mul_le_mul_of_nonneg_left (by omega) hD.le
    nlinarith

/-- The residue-`A` fiber of `[⌈Dt⌉, ⌈D(t+w)⌉)` has the window value of `A/D` as its size. -/
theorem fiber_card (D : ℕ) (hD : 0 < D) {w : ℝ} (h1 : w ≤ 1) (t : ℝ) (A : ℕ)
    (hA : A < D) :
    ((((Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉).filter
      (fun n : ℤ => (n % D).toNat = A)).card : ℕ) : ℝ) = win w ((A : ℝ) / D - t) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
  have hc : ⌈(D : ℝ) * (t + w)⌉ ≤ ⌈(D : ℝ) * t⌉ + D := by
    rw [Int.ceil_le]; push_cast
    have := Int.le_ceil ((D : ℝ) * t)
    have := mul_le_of_le_one_right hDR.le h1
    rw [mul_add]; linarith
  have hmod : ∀ k : ℤ, (((A : ℤ) + D * k) % D).toNat = A := by
    intro k
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hA)]
    simp
  have hmem : ∀ k : ℤ, ((A : ℤ) + D * k ∈ (Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉).filter
      (fun n : ℤ => (n % D).toNat = A)) ↔
      (0 ≤ (A : ℝ) / D - t + k ∧ (A : ℝ) / D - t + k < w) := by
    intro k
    rw [Finset.mem_filter, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    simp only [hmod, and_true]
    push_cast
    have e : (A : ℝ) / D - t + k = ((A : ℝ) + D * k - D * t) / D := by field_simp; ring
    rw [e, le_div_iff₀ hDR, div_lt_iff₀ hDR, mul_add]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hdec : ∀ n : ℤ, (n % D).toNat = A → n = A + D * (n / D) := by
    intro n hn
    have h1 := Int.mul_ediv_add_emod n D
    have h2 := Int.emod_nonneg n hDZ.ne'
    omega
  by_cases hw : Int.fract ((A : ℝ) / D - t) < w
  · obtain ⟨k, hk0, hkw⟩ := (fract_lt_iff h1 _).1 hw
    have hin := (hmem k).2 ⟨hk0, hkw⟩
    have hcard : ((Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉).filter
        (fun n : ℤ => (n % D).toNat = A)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨A + D * k, Finset.eq_singleton_iff_unique_mem.2 ⟨hin, fun n hn => ?_⟩⟩
      have hn' := Finset.mem_filter.1 hn
      have hnd := hdec n hn'.2
      have hin' := (Finset.mem_Ico.1 (Finset.mem_filter.1 hin).1)
      have hnI := Finset.mem_Ico.1 hn'.1
      rw [hnd] at hnI ⊢
      rw [eq_of_window hDZ hnI.1 (by omega) hin'.1 (by omega)]
    rw [hcard]; unfold win; rw [if_pos hw]; norm_num
  · have hemp : (Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉).filter
        (fun n : ℤ => (n % D).toNat = A) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have hnd := hdec n (Finset.mem_filter.1 hn).2
      rw [hnd] at hn
      exact hw ((fract_lt_iff h1 _).2 ⟨n / D, (hmem (n / D)).1 hn⟩)
    rw [hemp]; unfold win; rw [if_neg hw]; simp

/-- **Exact grid count**: `⌈D(t+w)⌉ - ⌈Dt⌉` points of the grid lie in the window. -/
theorem gcnt_eq (D : ℕ) (hD : 0 < D) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) (t : ℝ) :
    gcnt D w t = ((⌈(D : ℝ) * (t + w)⌉ - ⌈(D : ℝ) * t⌉ : ℤ) : ℝ) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDZ : (0 : ℤ) < D := by exact_mod_cast hD
  have hle : ⌈(D : ℝ) * t⌉ ≤ ⌈(D : ℝ) * (t + w)⌉ :=
    Int.ceil_mono (by nlinarith)
  have hcard : (((Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉).card : ℕ) : ℤ) =
      ⌈(D : ℝ) * (t + w)⌉ - ⌈(D : ℝ) * t⌉ := by
    rw [Int.card_Ico]; omega
  have hfib := Finset.card_eq_sum_card_fiberwise (s := Ico ⌈(D : ℝ) * t⌉ ⌈(D : ℝ) * (t + w)⌉)
    (t := range D) (f := fun n : ℤ => (n % D).toNat) (fun n _ => by
      have := Int.emod_lt_of_pos n hDZ
      have := Int.emod_nonneg n hDZ.ne'
      simp only [Finset.coe_range, Set.mem_Iio]; omega)
  unfold gcnt wcnt
  simp only [one_mul]
  rw [Finset.sum_congr rfl (fun A hA => (fiber_card D hD h1 t A (Finset.mem_range.1 hA)).symm),
    ← Nat.cast_sum, ← hfib, ← hcard]
  norm_cast

/-- `⌈a+b⌉ - ⌈a⌉` takes one of the two values `⌊b⌋`, `⌊b⌋ + 1`. -/
theorem ceil_diff_bounds (a b : ℝ) : ⌊b⌋ ≤ ⌈a + b⌉ - ⌈a⌉ ∧ ⌈a + b⌉ - ⌈a⌉ ≤ ⌊b⌋ + 1 := by
  have h1 := Int.le_ceil (a + b); have h2 := Int.ceil_lt_add_one (a + b)
  have h3 := Int.le_ceil a; have h4 := Int.ceil_lt_add_one a
  have h5 := Int.floor_le b; have h6 := Int.lt_floor_add_one b
  constructor
  · have : ((⌊b⌋ - 1 : ℤ) : ℝ) < ((⌈a + b⌉ - ⌈a⌉ : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  · have : ((⌈a + b⌉ - ⌈a⌉ : ℤ) : ℝ) < ((⌊b⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega

theorem gcnt_ii (D : ℕ) (w : ℝ) : IntervalIntegrable (gcnt D w) volume 0 1 := by
  refine ii_of_bdd (wcnt_meas _ _ _ w) (C := ∑ i ∈ range D, |(fun _ : ℕ => (1 : ℝ)) i|)
    (fun t => wcnt_abs _ _ _ w t) 0 1

theorem gcnt_mean (D : ℕ) {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) :
    (∫ t in (0:ℝ)..1, gcnt D w t) = D * w := by
  have hint : ∀ A : ℕ, IntervalIntegrable (fun t => win w ((A : ℝ) / D - t)) volume 0 1 :=
    fun A => ii_of_bdd ((win_meas w).comp (measurable_const.sub measurable_id)) (C := 1)
      (fun t => by
        show |win w ((A : ℝ) / D - t)| ≤ 1
        rw [abs_of_nonneg (win_nonneg _ _)]; exact win_le_one _ _) 0 1
  unfold gcnt wcnt
  simp only [one_mul]
  rw [intervalIntegral.integral_finsetSum (fun A _ => hint A)]
  simp only [win_int h0 hh, Finset.sum_const, card_range, nsmul_eq_mul]

/-- **Exact grid variance** `fract (Dw) (1 - fract (Dw))`. -/
theorem grid_var (D : ℕ) (hD : 0 < D) {w : ℝ} (h0 : 0 ≤ w) (hh : w ≤ 1/2) :
    (∫ t in (0:ℝ)..1, (gcnt D w t - D * w)^2) =
      Int.fract ((D : ℝ) * w) * (1 - Int.fract ((D : ℝ) * w)) := by
  have h1 : w ≤ 1 := by linarith
  have hY : IntervalIntegrable (fun t => gcnt D w t - D * w) volume 0 1 :=
    (gcnt_ii D w).sub intervalIntegrable_const
  have hmean : (∫ t in (0:ℝ)..1, gcnt D w t - D * w) = 0 := by
    rw [intervalIntegral.integral_sub (gcnt_ii D w) intervalIntegrable_const, gcnt_mean D h0 hh,
      intervalIntegral.integral_const]
    simp
  have hf : Int.fract ((D : ℝ) * w) = (D : ℝ) * w - ⌊(D : ℝ) * w⌋ := rfl
  rw [two_value hY hmean (α := -Int.fract ((D : ℝ) * w)) (β := 1 - Int.fract ((D : ℝ) * w))
    (fun t => ?_)]
  · ring
  rw [gcnt_eq D hD h0 h1 t]
  obtain ⟨hl, hu⟩ := ceil_diff_bounds ((D : ℝ) * t) ((D : ℝ) * w)
  rw [← mul_add] at hl hu
  obtain ⟨d, hd⟩ : ∃ d, ⌈(D : ℝ) * (t + w)⌉ - ⌈(D : ℝ) * t⌉ = d := ⟨_, rfl⟩
  rw [hd] at hl hu ⊢
  rw [hf]
  rcases (show d = ⌊(D : ℝ) * w⌋ ∨ d = ⌊(D : ℝ) * w⌋ + 1 by omega) with h | h
  · rw [h]; ring
  · rw [h]; push_cast; ring

theorem two_pow_ge (s : ℕ) (hs : 1 ≤ s) : (2 : ℝ) ≤ 2 ^ s :=
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs

theorem dyadic_cast (s : ℕ) : ((4 ^ s - 1 : ℕ) : ℝ) = (2 ^ s)^2 - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem dyadic_fract (s : ℕ) (hs : 1 ≤ s) :
    Int.fract (((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s)) = 1 - 1 / 2 ^ s := by
  have h2 := two_pow_ge s hs
  rw [Int.fract_eq_iff]
  refine ⟨?_, ?_, (2 : ℤ) ^ s - 1, ?_⟩
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have : 0 < 1 / (2 : ℝ) ^ s := by positivity
    linarith
  · rw [dyadic_cast]; push_cast; field_simp; ring

/-- **Dyadic grid variance**: at `D = 4^s - 1`, `w = 2^-s`, exactly `w (1 - w)`. -/
theorem dyadic_var (s : ℕ) (hs : 1 ≤ s) :
    (∫ t in (0:ℝ)..1, (gcnt (4 ^ s - 1) (1 / 2 ^ s) t - ((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2) =
      (1 / 2 ^ s) * (1 - 1 / 2 ^ s) := by
  have h2 := two_pow_ge s hs
  have hD : 0 < 4 ^ s - 1 := by
    have : 4 ≤ 4 ^ s := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have hh : 1 / (2 : ℝ) ^ s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  rw [grid_var _ hD (by positivity) hh, dyadic_fract s hs]
  ring

/-- `D w² = 1 - 4^-s`, just under one. -/
theorem dyadic_mass (s : ℕ) :
    ((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s)^2 = 1 - 1 / 4 ^ s := by
  rw [dyadic_cast]
  have : (4 : ℝ) ^ s = (2 ^ s)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]; field_simp

/-- Regression: at `s = 6`, `V = 63/4096`. -/
theorem dyadic_var_six :
    (∫ t in (0:ℝ)..1, (gcnt (4 ^ 6 - 1) (1 / 2 ^ 6) t - ((4 ^ 6 - 1 : ℕ) : ℝ) * (1 / 2 ^ 6))^2) =
      63 / 4096 := by
  rw [dyadic_var 6 (by norm_num)]; norm_num

/-- The weighted certificate `V < w (D w)²` holds on the dyadic grid. -/
theorem dyadic_cert (s : ℕ) (hs : 1 ≤ s) :
    (∫ t in (0:ℝ)..1, (gcnt (4 ^ s - 1) (1 / 2 ^ s) t - ((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2) <
      (1 / 2 ^ s) * (((4 ^ s - 1 : ℕ) : ℝ) * (1 / 2 ^ s))^2 := by
  have h2 := two_pow_ge s hs
  rw [dyadic_var s hs, dyadic_cast]
  have hw : 0 < 1 / (2 : ℝ) ^ s := by positivity
  have hDw' : (((2 : ℝ) ^ s)^2 - 1) * (1 / 2 ^ s) = 2 ^ s - 1 / 2 ^ s := by
    field_simp
  rw [hDw']
  have hle : 1 / (2 : ℝ) ^ s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  apply mul_lt_mul_of_pos_left _ hw
  nlinarith

/-- **Dyadic grid cover**: every closed arc of length `2^(1-s)` contains a grid point,
through the weighted certificate. -/
theorem dyadic_cover (s : ℕ) (hs : 1 ≤ s) (z : ℝ) :
    ∃ A ∈ range (4 ^ s - 1), ∃ k : ℤ,
      z ≤ (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + k ∧
        (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ) + k ≤ z + 2 * (1 / 2 ^ s) := by
  have h2 := two_pow_ge s hs
  have hV := dyadic_cert s hs
  have hsum : (∑ i ∈ range (4 ^ s - 1), (fun _ : ℕ => (1 : ℝ)) i) = ((4 ^ s - 1 : ℕ) : ℝ) := by
    simp
  have key := wcover_of_lt (range (4 ^ s - 1)) (fun _ => (1 : ℝ))
    (fun A : ℕ => (A : ℝ) / ((4 ^ s - 1 : ℕ) : ℝ)) (w := 1 / 2 ^ s) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) (fun _ _ => zero_le_one)
  rw [hsum] at key
  obtain ⟨A, hA, -, k, hk⟩ := key hV z
  exact ⟨A, hA, k, hk⟩

end NormalNumbers.SqrtTwoRoutes.GridOccupancy
