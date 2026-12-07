/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolFiberLevy

/-!
# The finite layer of `FiberCollisionDecay`, for an abstract digit coding

Statements about the finitely many cell masses `cm μ n w` of a measure-preserving system with a
base-3 digit coding (`FiberLevy.DigitCoding`).  The circle forms are the frozen leaves of
`ConjecturePoolFiberEntropy`.

* Bookkeeping: `cm_refine` (refinement by the last digit), `cm_top`, `cm_top_iter` (stationarity),
  `sum_cm`, `cm_le_tail`, `coll_eq_sum`.
* Collisions: `coll_le_coll_succ` (a longer tail raises the collision; Titu's lemma with zeros
  `sq_sum_div_le_of_le`), `coll_succ_le`, `sum_sqrt_le_sqrt_coll` (fiber collision versus collision).
* Entropy: `negMulLog_block_le` (subadditivity of an unnormalized array, Gibbs' inequality term by
  term), `ent_submod` (`H_{n+2} + H_n ≤ 2 H_{n+1}` under stationarity), `ent_ge` (decay bounds
  `H_n` below), `ent_succ_sub_ge` (every increment is `≥ log(1/ρ)`, the constant drops out),
  `ent_succ_sub_le` (the one-digit cap `H_{L+1} - H_L ≤ √(12 (1 - coll μ 1 L))`, from
  `p log(s/p) ≤ 2 √(p (s - p))`), and the finite theorem `coll_one_le_one_sub`.
-/

open MeasureTheory Finset Filter Topology

namespace NormalNumbers.ConjecturePoolDigits.FiberLevy

/-- Splitting a range of length `3^(n+1)` by the last ternary digit. -/
theorem sum_pow_succ_bottom (n : ℕ) (F : ℕ → ℝ) :
    ∑ c ∈ range (3 ^ (n + 1)), F c = ∑ w ∈ range (3 ^ n), ∑ e ∈ range 3, F (3 * w + e) := by
  rw [pow_succ, sum_range_mul_regroup_real, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun e _ => ?_
  rw [mul_comm]

/-- Splitting a range of length `3^(n+1)` by the first ternary digit. -/
theorem sum_pow_succ_top (n : ℕ) (F : ℕ → ℝ) :
    ∑ c ∈ range (3 ^ (n + 1)), F c = ∑ v ∈ range (3 ^ n), ∑ x ∈ range 3, F (x * 3 ^ n + v) := by
  rw [pow_succ', sum_range_mul_regroup_real]


/-! ## Elementary entropy inequalities -/

/-- **Subadditivity of entropy for a nonnegative array** (unnormalized form):
`Σ h(P) + h(Σ P) ≤ Σ_x h(row x) + Σ_y h(col y)`, `h = negMulLog`. -/
theorem negMulLog_block_le (X Y : Finset ℕ) (P : ℕ → ℕ → ℝ) (hP : ∀ x y, 0 ≤ P x y) :
    ∑ x ∈ X, ∑ y ∈ Y, Real.negMulLog (P x y) + Real.negMulLog (∑ x ∈ X, ∑ y ∈ Y, P x y) ≤
      ∑ x ∈ X, Real.negMulLog (∑ y ∈ Y, P x y) +
        ∑ y ∈ Y, Real.negMulLog (∑ x ∈ X, P x y) := by
  set R : ℕ → ℝ := fun x => ∑ y ∈ Y, P x y with hR
  set C : ℕ → ℝ := fun y => ∑ x ∈ X, P x y with hC
  set S : ℝ := ∑ x ∈ X, ∑ y ∈ Y, P x y with hS
  have hR0 : ∀ x, 0 ≤ R x := fun x => Finset.sum_nonneg fun y _ => hP x y
  have hC0 : ∀ y, 0 ≤ C y := fun y => Finset.sum_nonneg fun x _ => hP x y
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => hR0 x
  have hSC : S = ∑ y ∈ Y, C y := Finset.sum_comm
  have key : ∀ x ∈ X, ∀ y ∈ Y,
      P x y * Real.log (R x) + P x y * Real.log (C y) - P x y * Real.log S -
        P x y * Real.log (P x y) ≤ R x * C y / S - P x y := by
    intro x hx y hy
    rcases (hP x y).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, sub_zero, add_zero]
      exact div_nonneg (mul_nonneg (hR0 x) (hC0 y)) hS0
    · have hRx : P x y ≤ R x := Finset.single_le_sum (fun y _ => hP x y) hy
      have hCy : P x y ≤ C y := Finset.single_le_sum (f := fun x => P x y)
        (fun x _ => hP x y) hx
      have hSx : R x ≤ S := Finset.single_le_sum (fun x _ => hR0 x) hx
      have hRp : 0 < R x := hpos.trans_le hRx
      have hCp : 0 < C y := hpos.trans_le hCy
      have hSp : 0 < S := hRp.trans_le hSx
      have hz : 0 < R x * C y / (S * P x y) := by positivity
      have hlog : Real.log (R x * C y / (S * P x y)) =
          Real.log (R x) + Real.log (C y) - Real.log S - Real.log (P x y) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hRp.ne' hCp.ne',
          Real.log_mul hSp.ne' hpos.ne']
        ring
      have h1 := Real.log_le_sub_one_of_pos hz
      rw [hlog] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      have h3 : P x y * (R x * C y / (S * P x y) - 1) = R x * C y / S - P x y := by
        field_simp
      linarith
  have hsum := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => key x hx y hy
  have e1 : ∑ x ∈ X, ∑ y ∈ Y, P x y * Real.log (R x) = ∑ x ∈ X, R x * Real.log (R x) :=
    Finset.sum_congr rfl fun x _ => by rw [hR, Finset.sum_mul]
  have e2 : ∑ x ∈ X, ∑ y ∈ Y, P x y * Real.log (C y) = ∑ y ∈ Y, C y * Real.log (C y) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => by rw [hC, Finset.sum_mul]
  have e3 : ∑ x ∈ X, ∑ y ∈ Y, P x y * Real.log S = S * Real.log S := by
    rw [hS, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
  have e4 : ∑ x ∈ X, ∑ y ∈ Y, R x * C y / S - S = 0 := by
    have : ∑ x ∈ X, ∑ y ∈ Y, R x * C y / S = (∑ x ∈ X, R x) * (∑ y ∈ Y, C y) / S := by
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
    rw [this, ← hSC]
    rcases hS0.eq_or_lt with h | h
    · rw [← h]; simp
    · field_simp; ring
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [e1, e2, e3, ← hS, e4] at hsum
  simp only [Real.negMulLog]
  have e5 : ∑ x ∈ X, ∑ y ∈ Y, -P x y * Real.log (P x y) =
      -∑ x ∈ X, ∑ y ∈ Y, P x y * Real.log (P x y) := by
    simp [Finset.sum_neg_distrib, neg_mul]
  have e6 : ∑ x ∈ X, -R x * Real.log (R x) = -∑ x ∈ X, R x * Real.log (R x) := by
    simp [Finset.sum_neg_distrib, neg_mul]
  have e7 : ∑ y ∈ Y, -C y * Real.log (C y) = -∑ y ∈ Y, C y * Real.log (C y) := by
    simp [Finset.sum_neg_distrib, neg_mul]
  rw [e5, e6, e7]
  linarith

/-- `(log z)² ≤ 4 (z - 1)` for `z ≥ 1`. -/
theorem log_sq_le (z : ℝ) (hz : 1 ≤ z) : Real.log z ^ 2 ≤ 4 * (z - 1) := by
  set r := Real.sqrt z with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hz
  have hzr : z = r ^ 2 := by rw [hr, Real.sq_sqrt (by linarith)]
  have hlog : Real.log z = 2 * Real.log r := by
    rw [hzr, Real.log_pow]; push_cast; rfl
  have h0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have h1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [hlog, hzr]
  nlinarith

/-- Per-atom cap: `p (log s - log p) ≤ 2 √(p (s - p))` for `0 ≤ p ≤ s`. -/
theorem mul_log_sub_le (p s : ℝ) (hp : 0 ≤ p) (hps : p ≤ s) :
    p * (Real.log s - Real.log p) ≤ 2 * Real.sqrt (p * (s - p)) := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hspos : 0 < s := hpos.trans_le hps
    have hz : 1 ≤ s / p := by rw [le_div_iff₀ hpos]; linarith
    have hl := log_sq_le (s / p) hz
    rw [Real.log_div hspos.ne' hpos.ne'] at hl
    have hsq : (p * (Real.log s - Real.log p)) ^ 2 ≤ 4 * (p * (s - p)) := by
      have : 4 * (p * (s - p)) = p ^ 2 * (4 * (s / p - 1)) := by field_simp
      rw [this, mul_pow]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg p)
    have := Real.abs_le_sqrt hsq
    rw [Real.sqrt_mul' _ (mul_nonneg hpos.le (by linarith)),
      show Real.sqrt 4 = 2 by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
    exact (le_abs_self _).trans this

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

namespace DigitCoding

variable {T : Ω → Ω} (D : DigitCoding T) {μ : Measure Ω}

theorem cm_nonneg (n w : ℕ) : 0 ≤ D.cm μ n w := measureReal_nonneg

/-- **Refinement by the last digit.** -/
theorem cm_refine [IsFiniteMeasure μ] (n w : ℕ) :
    D.cm μ n w = ∑ e ∈ range 3, D.cm μ (n + 1) (3 * w + e) := by
  unfold cm
  have hset : D.c n ⁻¹' {w} = ⋃ e ∈ range 3, D.c (n + 1) ⁻¹' {3 * w + e} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    rw [D.div_three n y]
    constructor
    · intro h; exact ⟨D.c (n + 1) y % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    · rintro ⟨e, he, h⟩; omega
  rw [hset, measureReal_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun y hya hyb => hab (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hya hyb; omega)
  · intro e _; exact D.measurableSet_cell _ _

/-- **Stationarity**: a rank-`n` cell has the mass of its `T`-preimage, split by the first digit. -/
theorem cm_top [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (n v : ℕ) (hv : v < 3 ^ n) :
    D.cm μ n v = ∑ x ∈ range 3, D.cm μ (n + 1) (x * 3 ^ n + v) := by
  unfold cm
  rw [← hT.measureReal_preimage (D.measurableSet_cell n v).nullMeasurableSet]
  have hset : T ⁻¹' (D.c n ⁻¹' {v}) = ⋃ x ∈ range 3, D.c (n + 1) ⁻¹' {x * 3 ^ n + v} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    rw [D.succ n y]
    constructor
    · intro h; exact ⟨D.c 1 y, by simpa using D.lt 1 y, by rw [h]⟩
    · rintro ⟨x, -, h⟩; exact ((eq_iff_of_lt (D.lt n (T y)) hv).1 h).2
  rw [hset, measureReal_biUnion_finset]
  · intro a _ b _ hab
    exact Set.disjoint_left.2 fun y hya hyb => hab (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hya hyb
      rw [hya] at hyb
      exact ((eq_iff_of_lt hv hv).1 hyb).1)
  · intro e _; exact D.measurableSet_cell _ _

theorem sum_cm [IsProbabilityMeasure μ] (n : ℕ) : ∑ w ∈ range (3 ^ n), D.cm μ n w = 1 := by
  induction n with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton]
    unfold cm
    have : D.c 0 ⁻¹' {0} = Set.univ := by ext y; simp [D.c_zero]
    rw [this, probReal_univ]
  | succ n ih =>
    rw [sum_pow_succ_bottom, ← ih]
    exact Finset.sum_congr rfl fun w _ => (D.cm_refine n w).symm

/-- A head-tail cell weighs at most its tail cell. -/
theorem cm_le_tail [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (K L j a : ℕ)
    (ha : a < 3 ^ L) : D.cm μ (K + L) (j * 3 ^ L + a) ≤ D.cm μ L a := by
  unfold cm
  rw [← (hT.iterate K).measureReal_preimage (D.measurableSet_cell L a).nullMeasurableSet]
  refine measureReal_mono fun y hy => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢
  rw [c_iterate, hy, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

end DigitCoding

/-- **Titu with zeros**: `(Σ x)² / Σ y ≤ Σ x² / y` when `0 ≤ x ≤ y`. -/
theorem sq_sum_div_le_of_le (s : Finset ℕ) (x y : ℕ → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hxy : ∀ i ∈ s, x i ≤ y i) :
    (∑ i ∈ s, x i) ^ 2 / ∑ i ∈ s, y i ≤ ∑ i ∈ s, x i ^ 2 / y i := by
  have hy : ∀ i ∈ s, 0 ≤ y i := fun i hi => (hx i hi).trans (hxy i hi)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := x) (f := fun i => x i ^ 2 / y i)
    (g := y) (fun i hi => div_nonneg (sq_nonneg _) (hy i hi)) hy (fun i hi => by
      rcases (hy i hi).eq_or_lt with h0 | hpos
      · have : x i = 0 := le_antisymm (h0 ▸ hxy i hi) (hx i hi)
        rw [this, ← h0]; simp
      · rw [div_mul_cancel₀ _ hpos.ne'])
  rcases (Finset.sum_nonneg hy).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact Finset.sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (hy i hi)
  · rw [div_le_iff₀ hpos]; exact hcs

namespace DigitCoding

variable {T : Ω → Ω} (D : DigitCoding T) (μ : Measure Ω)

/-- Shannon entropy of the rank-`n` cells. -/
noncomputable def ent (n : ℕ) : ℝ := ∑ w ∈ range (3 ^ n), Real.negMulLog (D.cm μ n w)

variable {D μ}

/-- **Submodularity under stationarity.** -/
theorem ent_submod [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (n : ℕ) :
    D.ent μ (n + 2) + D.ent μ n ≤ 2 * D.ent μ (n + 1) := by
  set P : ℕ → ℕ → ℕ → ℝ := fun b x y => D.cm μ (n + 2) (x * 3 ^ (n + 1) + (3 * b + y))
  have hrow : ∀ b x, ∑ y ∈ range 3, P b x y = D.cm μ (n + 1) (x * 3 ^ n + b) := by
    intro b x
    rw [D.cm_refine (n + 1)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [P]; congr 1; ring
  have hcol : ∀ b ∈ range (3 ^ n), ∀ y ∈ range 3,
      ∑ x ∈ range 3, P b x y = D.cm μ (n + 1) (3 * b + y) := by
    intro b hb y hy
    have hb' := Finset.mem_range.1 hb
    have hy' := Finset.mem_range.1 hy
    rw [D.cm_top hT (n + 1) (3 * b + y) (by rw [pow_succ]; omega)]
  have htot : ∀ b ∈ range (3 ^ n), ∑ x ∈ range 3, ∑ y ∈ range 3, P b x y = D.cm μ n b := by
    intro b hb
    simp_rw [hrow]
    rw [D.cm_top hT n b (Finset.mem_range.1 hb)]
  have hblock : ∀ b ∈ range (3 ^ n),
      ∑ x ∈ range 3, ∑ y ∈ range 3, Real.negMulLog (P b x y) + Real.negMulLog (D.cm μ n b) ≤
        ∑ x ∈ range 3, Real.negMulLog (D.cm μ (n + 1) (x * 3 ^ n + b)) +
          ∑ y ∈ range 3, Real.negMulLog (D.cm μ (n + 1) (3 * b + y)) := by
    intro b hb
    have := negMulLog_block_le (range 3) (range 3) (P b) (fun x y => D.cm_nonneg _ _)
    have h1 : ∑ x ∈ range 3, Real.negMulLog (∑ y ∈ range 3, P b x y) =
        ∑ x ∈ range 3, Real.negMulLog (D.cm μ (n + 1) (x * 3 ^ n + b)) :=
      Finset.sum_congr rfl fun x _ => by rw [hrow]
    have h2 : ∑ y ∈ range 3, Real.negMulLog (∑ x ∈ range 3, P b x y) =
        ∑ y ∈ range 3, Real.negMulLog (D.cm μ (n + 1) (3 * b + y)) :=
      Finset.sum_congr rfl fun y hy => by rw [hcol b hb y hy]
    have h3 : Real.negMulLog (∑ x ∈ range 3, ∑ y ∈ range 3, P b x y) =
        Real.negMulLog (D.cm μ n b) := by rw [htot b hb]
    linarith
  have hsum := Finset.sum_le_sum hblock
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have e2 : D.ent μ (n + 2) = ∑ b ∈ range (3 ^ n), ∑ x ∈ range 3, ∑ y ∈ range 3,
      Real.negMulLog (P b x y) := by
    unfold ent
    rw [sum_pow_succ_top, sum_pow_succ_bottom]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have e1a : D.ent μ (n + 1) = ∑ b ∈ range (3 ^ n), ∑ x ∈ range 3,
      Real.negMulLog (D.cm μ (n + 1) (x * 3 ^ n + b)) := by
    unfold ent; rw [sum_pow_succ_top]
  have e1b : D.ent μ (n + 1) = ∑ b ∈ range (3 ^ n), ∑ y ∈ range 3,
      Real.negMulLog (D.cm μ (n + 1) (3 * b + y)) := by
    unfold ent; rw [sum_pow_succ_bottom]
  have e0 : D.ent μ n = ∑ b ∈ range (3 ^ n), Real.negMulLog (D.cm μ n b) := rfl
  linarith

/-- Decay bounds the entropy from below. -/
theorem ent_ge [IsProbabilityMeasure μ] {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hdec : ∀ k m : ℕ, m < 3 ^ k → D.cm μ k m ≤ C * ρ ^ k) (n : ℕ) :
    n * Real.log (1 / ρ) - Real.log C ≤ D.ent μ n := by
  have hB : 0 < C * ρ ^ n := by positivity
  have hval : -Real.log (C * ρ ^ n) = n * Real.log (1 / ρ) - Real.log C := by
    rw [Real.log_mul hC.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]; ring
  have hterm : ∀ w ∈ range (3 ^ n),
      D.cm μ n w * (-Real.log (C * ρ ^ n)) ≤ Real.negMulLog (D.cm μ n w) := by
    intro w hw
    rcases (D.cm_nonneg (μ := μ) n w).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.negMulLog, neg_mul, mul_neg]
      refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ hpos.le)
      exact Real.log_le_log hpos (hdec n w (Finset.mem_range.1 hw))
  have := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, D.sum_cm, one_mul, hval] at this
  exact this

/-- **Every entropy increment is at least `log(1/ρ)`.** -/
theorem ent_succ_sub_ge [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {ρ C : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hdec : ∀ k m : ℕ, m < 3 ^ k → D.cm μ k m ≤ C * ρ ^ k) (n : ℕ) :
    Real.log (1 / ρ) ≤ D.ent μ (n + 1) - D.ent μ n := by
  set Δ : ℕ → ℝ := fun m => D.ent μ (m + 1) - D.ent μ m with hΔ
  have hanti : Antitone Δ := antitone_nat_of_succ_le fun m => by
    have := ent_submod (D := D) hT m
    simp only [hΔ]; linarith
  have hgrow : ∀ k, D.ent μ (n + k) ≤ D.ent μ n + k * Δ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Δ (n + k) ≤ Δ n := hanti (Nat.le_add_right n k)
      have h2 : D.ent μ (n + (k + 1)) = D.ent μ (n + k) + Δ (n + k) := by
        simp only [hΔ, ← add_assoc]; ring
      rw [h2]; push_cast; linarith
  by_contra hlt
  push_neg at hlt
  set lam := Real.log (1 / ρ)
  have hgap : 0 < lam - Δ n := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((D.ent μ n + Real.log C - n * lam) / (lam - Δ n))
  have hlow := ent_ge (D := D) hρ hC hdec (n + k)
  have hup := hgrow k
  rw [div_lt_iff₀ hgap] at hk
  push_cast at hlow
  nlinarith

/-- **The one-digit cap**: the conditional entropy of the first digit given the next `L` is at most
`√(12 (1 - coll μ 1 L))`. -/
theorem ent_succ_sub_le [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (L : ℕ) :
    D.ent μ (L + 1) - D.ent μ L ≤ Real.sqrt (12 * (1 - D.coll μ 1 L)) := by
  set p : ℕ → ℕ → ℝ := fun a j => D.cm μ (L + 1) (j * 3 ^ L + a)
  set s : ℕ → ℝ := fun a => D.cm μ L a
  have hs : ∀ a ∈ range (3 ^ L), s a = ∑ j ∈ range 3, p a j := fun a ha =>
    D.cm_top hT L a (Finset.mem_range.1 ha)
  have hp0 : ∀ a j, 0 ≤ p a j := fun a j => D.cm_nonneg _ _
  have hps : ∀ a ∈ range (3 ^ L), ∀ j ∈ range 3, p a j ≤ s a := fun a ha j hj => by
    rw [hs a ha]; exact Finset.single_le_sum (fun j _ => hp0 a j) hj
  -- the increment, per tail cell
  have hΔ : D.ent μ (L + 1) - D.ent μ L =
      ∑ a ∈ range (3 ^ L), ∑ j ∈ range 3, p a j * (Real.log (s a) - Real.log (p a j)) := by
    have e1 : D.ent μ (L + 1) = ∑ a ∈ range (3 ^ L), ∑ j ∈ range 3, Real.negMulLog (p a j) := by
      unfold ent; rw [sum_pow_succ_top]
    have e0 : D.ent μ L = ∑ a ∈ range (3 ^ L), Real.negMulLog (s a) := rfl
    rw [e1, e0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsum : -s a * Real.log (s a) = ∑ j ∈ range 3, -p a j * Real.log (s a) := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hs a ha]
    simp only [Real.negMulLog]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcap : ∀ a ∈ range (3 ^ L), ∀ j ∈ range 3,
      p a j * (Real.log (s a) - Real.log (p a j)) ≤ 2 * Real.sqrt (p a j * (s a - p a j)) :=
    fun a ha j hj => mul_log_sub_le _ _ (hp0 a j) (hps a ha j hj)
  -- Cauchy–Schwarz over (a, j)
  set I := range (3 ^ L) ×ˢ range 3
  have hflat : ∀ F : ℕ → ℕ → ℝ, ∑ a ∈ range (3 ^ L), ∑ j ∈ range 3, F a j =
      ∑ q ∈ I, F q.1 q.2 := fun F => by rw [Finset.sum_product]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (r := fun q => 2 * Real.sqrt (p q.1 q.2 * (s q.1 - p q.1 q.2)))
    (f := fun q => 4 * s q.1) (g := fun q => p q.1 q.2 * (s q.1 - p q.1 q.2) / s q.1)
    (fun q hq => by
      have := D.cm_nonneg (μ := μ) L q.1; simp only [s]; positivity)
    (fun q hq => by
      obtain ⟨ha, hj⟩ := Finset.mem_product.1 hq
      exact div_nonneg (mul_nonneg (hp0 _ _) (by linarith [hps _ ha _ hj]))
        (D.cm_nonneg _ _))
    (fun q hq => by
      obtain ⟨ha, hj⟩ := Finset.mem_product.1 hq
      have hnn : 0 ≤ p q.1 q.2 * (s q.1 - p q.1 q.2) :=
        mul_nonneg (hp0 _ _) (by linarith [hps _ ha _ hj])
      rw [mul_pow, Real.sq_sqrt hnn]
      rcases (D.cm_nonneg (μ := μ) L q.1).eq_or_lt with h0 | hpos
      · have hsz : s q.1 = 0 := h0.symm
        have : p q.1 q.2 = 0 := le_antisymm (hsz ▸ hps _ ha _ hj) (hp0 _ _)
        rw [this]; simp
      · have hpos' : 0 < s q.1 := hpos
        have e : 4 * s q.1 * (p q.1 q.2 * (s q.1 - p q.1 q.2) / s q.1) =
            4 * (p q.1 q.2 * (s q.1 - p q.1 q.2)) := by field_simp
        rw [e]; norm_num)
  have hf : ∑ q ∈ I, 4 * s q.1 = 12 := by
    rw [← hflat (fun a _ => 4 * s a)]
    have := D.sum_cm (μ := μ) L
    calc ∑ a ∈ range (3 ^ L), ∑ _j ∈ range 3, 4 * s a
        = ∑ a ∈ range (3 ^ L), 12 * s a := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ = 12 * ∑ a ∈ range (3 ^ L), s a := (Finset.mul_sum _ _ _).symm
      _ = 12 := by simp only [s]; rw [this]; ring
  have hg : ∑ q ∈ I, p q.1 q.2 * (s q.1 - p q.1 q.2) / s q.1 = 1 - D.coll μ 1 L := by
    rw [← hflat (fun a j => p a j * (s a - p a j) / s a)]
    unfold coll
    rw [← D.sum_cm (μ := μ) L, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hidx : ∀ j, D.cm μ (1 + L) (j * 3 ^ L + a) = p a j := fun j => by
      simp only [p]; rw [add_comm]
    simp_rw [hidx]
    rcases (D.cm_nonneg (μ := μ) L a).eq_or_lt with h0 | hpos
    · have hsz : s a = 0 := h0.symm
      have hz : ∀ j ∈ range 3, p a j = 0 := fun j hj =>
        le_antisymm (hsz ▸ hps a ha j hj) (hp0 _ _)
      rw [Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp,
        Finset.sum_eq_zero fun j hj => by rw [hz j hj]; simp]
      simp [s, ← h0]
    · have hspos : 0 < s a := hpos
      have : ∀ j, p a j * (s a - p a j) / s a = p a j - p a j ^ 2 / D.cm μ L a := fun j => by
        simp only [s] at hspos ⊢; field_simp
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← hs a ha]
      rfl
  rw [hf, hg] at hcs
  have hsum_nn : 0 ≤ ∑ q ∈ I, 2 * Real.sqrt (p q.1 q.2 * (s q.1 - p q.1 q.2)) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hle := Real.le_sqrt_of_sq_le hcs  -- placeholder name
  rw [hΔ]
  calc _ ≤ ∑ a ∈ range (3 ^ L), ∑ j ∈ range 3, 2 * Real.sqrt (p a j * (s a - p a j)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun j hj => hcap a ha j hj
    _ = ∑ q ∈ I, 2 * Real.sqrt (p q.1 q.2 * (s q.1 - p q.1 q.2)) := hflat _
    _ ≤ _ := hle

end DigitCoding

namespace DigitCoding

variable {T : Ω → Ω} {D : DigitCoding T} {μ : Measure Ω}

/-- **Iterated stationarity**: a tail cell has the mass of its `T^K`-preimage. -/
theorem cm_top_iter [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (K L a : ℕ)
    (ha : a < 3 ^ L) : D.cm μ L a = ∑ j ∈ range (3 ^ K), D.cm μ (K + L) (j * 3 ^ L + a) := by
  unfold cm
  rw [← (hT.iterate K).measureReal_preimage (D.measurableSet_cell L a).nullMeasurableSet]
  have hset : T^[K] ⁻¹' (D.c L ⁻¹' {a}) =
      ⋃ j ∈ range (3 ^ K), D.c (K + L) ⁻¹' {j * 3 ^ L + a} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_range,
      exists_prop]
    rw [D.add K L y]
    constructor
    · intro h; exact ⟨D.c K y, D.lt K y, by rw [h]⟩
    · rintro ⟨j, -, h⟩; exact ((eq_iff_of_lt (D.lt L _) ha).1 h).2
  rw [hset, measureReal_biUnion_finset]
  · intro i _ j _ hij
    exact Set.disjoint_left.2 fun y hyi hyj => hij (by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hyi hyj
      rw [hyi] at hyj
      exact ((eq_iff_of_lt ha ha).1 hyj).1)
  · intro e _; exact D.measurableSet_cell _ _

theorem cm_le_mod [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (K L c : ℕ) :
    D.cm μ (K + L) c ≤ D.cm μ L (c % 3 ^ L) := by
  have h := D.cm_le_tail hT K L (c / 3 ^ L) (c % 3 ^ L) (Nat.mod_lt _ (by positivity))
  rwa [Nat.div_add_mod'] at h

theorem coll_eq_sum (K L : ℕ) :
    D.coll μ K L = ∑ c ∈ range (3 ^ (K + L)), D.cm μ (K + L) c ^ 2 / D.cm μ L (c % 3 ^ L) := by
  rw [pow_add, sum_range_mul_regroup_real]
  unfold coll
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun j _ => ?_
  rw [show (j * 3 ^ L + a) % 3 ^ L = a by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.1 ha)]]

theorem three_mul_add_mod (c e L : ℕ) (he : e < 3) :
    (3 * c + e) % 3 ^ (L + 1) = 3 * (c % 3 ^ L) + e := by
  have hc := Nat.div_add_mod c (3 ^ L)
  have hlt : 3 * (c % 3 ^ L) + e < 3 ^ (L + 1) := by
    have := Nat.mod_lt c (show 0 < 3 ^ L by positivity)
    rw [pow_succ]; omega
  have : 3 * c + e = 3 * (c % 3 ^ L) + e + (c / 3 ^ L) * 3 ^ (L + 1) := by
    conv_lhs => rw [← hc]
    rw [pow_succ]; ring
  rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- **A longer tail raises the collision.** -/
theorem coll_le_coll_succ [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (K L : ℕ) :
    D.coll μ K L ≤ D.coll μ K (L + 1) := by
  rw [coll_eq_sum, coll_eq_sum, show K + (L + 1) = K + L + 1 by ring, sum_pow_succ_bottom]
  refine Finset.sum_le_sum fun c _ => ?_
  have hx : D.cm μ (K + L) c = ∑ e ∈ range 3, D.cm μ (K + L + 1) (3 * c + e) := D.cm_refine _ _
  have hy : D.cm μ L (c % 3 ^ L) = ∑ e ∈ range 3, D.cm μ (L + 1) (3 * (c % 3 ^ L) + e) :=
    D.cm_refine _ _
  have hmod : ∀ e ∈ range 3, (3 * c + e) % 3 ^ (L + 1) = 3 * (c % 3 ^ L) + e :=
    fun e he => three_mul_add_mod c e L (Finset.mem_range.1 he)
  have hG : ∑ e ∈ range 3, D.cm μ (K + L + 1) (3 * c + e) ^ 2 /
        D.cm μ (L + 1) ((3 * c + e) % 3 ^ (L + 1)) =
      ∑ e ∈ range 3, D.cm μ (K + L + 1) (3 * c + e) ^ 2 /
        D.cm μ (L + 1) (3 * (c % 3 ^ L) + e) :=
    Finset.sum_congr rfl fun e he => by rw [hmod e he]
  rw [hx, hy, hG]
  refine sq_sum_div_le_of_le _ _ _ (fun e _ => D.cm_nonneg _ _) fun e he => ?_
  have := cm_le_mod (D := D) hT K (L + 1) (3 * c + e)
  rwa [hmod e he, show K + (L + 1) = K + L + 1 by ring] at this

/-- **Moving a digit from the tail into the head lowers the collision.** -/
theorem coll_succ_le [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (K L : ℕ) :
    D.coll μ (K + 1) L ≤ D.coll μ K (L + 1) := by
  rw [coll_eq_sum, coll_eq_sum, show K + 1 + L = K + (L + 1) by ring]
  refine Finset.sum_le_sum fun c _ => ?_
  set x := D.cm μ (K + (L + 1)) c
  set d₀ := D.cm μ (L + 1) (c % 3 ^ (L + 1))
  set d₁ := D.cm μ L (c % 3 ^ L)
  have hd : d₀ ≤ d₁ := by
    have := cm_le_mod (D := D) hT 1 L (c % 3 ^ (L + 1))
    rwa [show 1 + L = L + 1 by ring,
      Nat.mod_mod_of_dvd c (pow_dvd_pow 3 (Nat.le_succ L))] at this
  have hx : x ≤ d₀ := cm_le_mod (D := D) hT K (L + 1) c
  rcases (D.cm_nonneg (μ := μ) (L + 1) (c % 3 ^ (L + 1))).eq_or_lt with h0 | hpos
  · have : x = 0 := le_antisymm (h0 ▸ hx) (D.cm_nonneg _ _)
    rw [this]; simp
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hpos hd

/-- **Fiber collision versus collision** (Cauchy–Schwarz over the tail cells). -/
theorem sum_sqrt_le_sqrt_coll [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (K L : ℕ) :
    ∑ a ∈ range (3 ^ L), Real.sqrt (∑ j ∈ range (3 ^ K), D.cm μ (K + L) (j * 3 ^ L + a) ^ 2) ≤
      Real.sqrt (D.coll μ K L) := by
  set Q : ℕ → ℝ := fun a => ∑ j ∈ range (3 ^ K), D.cm μ (K + L) (j * 3 ^ L + a) ^ 2
  have hQ0 : ∀ a, 0 ≤ Q a := fun a => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (3 ^ L))
    (r := fun a => Real.sqrt (Q a)) (f := fun a => D.cm μ L a)
    (g := fun a => Q a / D.cm μ L a) (fun a _ => D.cm_nonneg _ _)
    (fun a _ => div_nonneg (hQ0 a) (D.cm_nonneg _ _)) (fun a ha => by
      rw [Real.sq_sqrt (hQ0 a)]
      rcases (D.cm_nonneg (μ := μ) L a).eq_or_lt with h0 | hpos
      · have hz : Q a = 0 := Finset.sum_eq_zero fun j _ => by
          have := D.cm_le_tail hT K L j a (Finset.mem_range.1 ha)
          rw [← h0] at this
          rw [le_antisymm this (D.cm_nonneg _ _)]; simp
        rw [hz]; simp
      · rw [mul_div_cancel₀ _ hpos.ne'])
  rw [D.sum_cm (μ := μ) L, one_mul] at hcs
  have hg : ∑ a ∈ range (3 ^ L), Q a / D.cm μ L a = D.coll μ K L := by
    unfold coll; exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_div]
  rw [hg] at hcs
  exact Real.le_sqrt_of_sq_le hcs

end DigitCoding

namespace DigitCoding

variable {T : Ω → Ω} {D : DigitCoding T} {μ : Measure Ω}

/-- **The finite theorem** (head rank `1`): every invariant probability with cell decay at rate
`ρ` has `coll μ 1 L ≤ 1 - (log(1/ρ))²/12` for every tail rank `L`. -/
theorem coll_one_le_one_sub [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {ρ C : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 < C)
    (hdec : ∀ k m : ℕ, m < 3 ^ k → D.cm μ k m ≤ C * ρ ^ k) (L : ℕ) :
    D.coll μ 1 L ≤ 1 - Real.log (1 / ρ) ^ 2 / 12 := by
  have hlam : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hρ, hρ1⟩)
  have h1 := ent_succ_sub_ge (D := D) hT hρ hC hdec L
  have h2 := ent_succ_sub_le (D := D) hT L
  have h3 : Real.log (1 / ρ) ≤ Real.sqrt (12 * (1 - D.coll μ 1 L)) := h1.trans h2
  have h4 : Real.log (1 / ρ) ^ 2 ≤ 12 * (1 - D.coll μ 1 L) := by
    have hpos : 0 < Real.sqrt (12 * (1 - D.coll μ 1 L)) := hlam.trans_le h3
    have hnn : 0 ≤ 12 * (1 - D.coll μ 1 L) := by
      by_contra h
      have h0 := Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 h))
      linarith
    exact (Real.le_sqrt hlam.le hnn).1 h3
  linarith

end DigitCoding

/-! ## The general Fano-type cap -/

theorem log_le_half_mul (r : ℝ) (hr : 0 < r) : Real.log r ≤ r / 2 := by
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h := Real.log_le_sub_one_of_pos (show 0 < r / Real.exp 1 by positivity)
  rw [Real.log_div hr.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  have : r / Real.exp 1 ≤ r / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) he.le
  linarith

/-- `(log z)² ≤ z` for `z ≥ 1`. -/
theorem log_sq_le_self (z : ℝ) (hz : 1 ≤ z) : Real.log z ^ 2 ≤ z := by
  set r := Real.sqrt z with hr
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hz
  have hzr : z = r ^ 2 := by rw [hr, Real.sq_sqrt (by linarith)]
  have hlog : Real.log z = 2 * Real.log r := by
    rw [hzr, Real.log_pow]; push_cast; rfl
  have h0 : 0 ≤ Real.log r := Real.log_nonneg hr1
  have h1 := log_le_half_mul r (by linarith)
  rw [hlog, hzr]
  nlinarith

/-- `δ (log s - log δ) ≤ √(s δ)` for `0 ≤ δ ≤ s`. -/
theorem mul_log_sub_le_sqrt (δ s : ℝ) (hδ : 0 ≤ δ) (hδs : δ ≤ s) :
    δ * (Real.log s - Real.log δ) ≤ Real.sqrt (s * δ) := by
  rcases hδ.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hspos : 0 < s := hpos.trans_le hδs
    have hz : 1 ≤ s / δ := by rw [le_div_iff₀ hpos]; linarith
    have hl := log_sq_le_self (s / δ) hz
    rw [Real.log_div hspos.ne' hpos.ne'] at hl
    have hsq : (δ * (Real.log s - Real.log δ)) ^ 2 ≤ s * δ := by
      have : s * δ = δ ^ 2 * (s / δ) := by field_simp
      rw [this, mul_pow]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg δ)
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)

/-- **Gibbs on `n` atoms**: `Σ p (log δ - log p) ≤ δ log n` when `Σ p = δ`, `n = #atoms ≥ 1`. -/
theorem sum_mul_log_sub_le (O : Finset ℕ) (hO : O.Nonempty) (p : ℕ → ℝ)
    (hp : ∀ j ∈ O, 0 ≤ p j) :
    ∑ j ∈ O, p j * (Real.log (∑ i ∈ O, p i) - Real.log (p j)) ≤
      (∑ i ∈ O, p i) * Real.log O.card := by
  set δ := ∑ i ∈ O, p i with hδ
  have hn : (0 : ℝ) < O.card := by exact_mod_cast hO.card_pos
  have hterm : ∀ j ∈ O, p j * (Real.log δ - Real.log (p j)) ≤
      p j * Real.log O.card + (δ / O.card - p j) := by
    intro j hj
    rcases (hp j hj).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [zero_mul, zero_add, sub_zero]
      exact div_nonneg (Finset.sum_nonneg hp) hn.le
    · have hδpos : 0 < δ := hpos.trans_le (Finset.single_le_sum hp hj)
      have hz : 0 < δ / (O.card * p j) := by positivity
      have h := Real.log_le_sub_one_of_pos hz
      rw [Real.log_div hδpos.ne' (by positivity), Real.log_mul hn.ne' hpos.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hpos.le
      have h3 : p j * (δ / (O.card * p j) - 1) = δ / O.card - p j := by field_simp
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul, mul_div_cancel₀ _ hn.ne', ← hδ, sub_self, add_zero] at hsum
  exact hsum

/-- **Per-tail Fano cap.**  For `p ≥ 0` on `N ≥ 1` atoms with total `s` and
`g = s - Σ p² / s`: `Σ p (log s - log p) ≤ (1 + log N) g + √(s g)`. -/
theorem fano_tail (N : ℕ) (hN : 1 ≤ N) (p : ℕ → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ∑ j ∈ range N, p j * (Real.log (∑ i ∈ range N, p i) - Real.log (p j)) ≤
      (1 + Real.log N) * ((∑ i ∈ range N, p i) - (∑ i ∈ range N, p i ^ 2) /
        ∑ i ∈ range N, p i) +
      Real.sqrt ((∑ i ∈ range N, p i) * ((∑ i ∈ range N, p i) -
        (∑ i ∈ range N, p i ^ 2) / ∑ i ∈ range N, p i)) := by
  set s := ∑ i ∈ range N, p i with hs
  set g := s - (∑ i ∈ range N, p i ^ 2) / s with hg
  have hne : (range N).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  obtain ⟨jm, hjm, hmax⟩ := Finset.exists_max_image (range N) p hne
  set m := p jm with hm
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hle_s : ∀ j ∈ range N, p j ≤ s := fun j hj => Finset.single_le_sum (fun i _ => hp i) hj
  rcases (Finset.sum_nonneg fun i (_ : i ∈ range N) => hp i).eq_or_lt with hs0 | hspos
  · -- all atoms vanish
    have hs0' : s = 0 := by rw [hs]; exact hs0.symm
    have hz : ∀ j ∈ range N, p j = 0 := fun j hj =>
      le_antisymm (hs0' ▸ hle_s j hj) (hp j)
    rw [Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]]
    have hg0 : g = 0 := by rw [hg, hs0']; simp
    rw [hg0]; simp
  rw [← hs] at hspos
  have hmpos : 0 < m := by
    by_contra h
    push_neg at h
    have : s ≤ 0 := Finset.sum_nonpos fun j hj => (hmax j hj).trans h
    linarith
  set δ := s - m with hδdef
  have hδ0 : 0 ≤ δ := by linarith [hle_s jm hjm]
  have hδg : δ ≤ g := by
    have hsq : ∑ i ∈ range N, p i ^ 2 ≤ m * s := by
      rw [hs, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hmax i hi) (hp i)
    have : (∑ i ∈ range N, p i ^ 2) / s ≤ m := by rw [div_le_iff₀ hspos]; linarith
    linarith
  -- split off the largest atom
  set O := (range N).erase jm with hO
  have hsplit : ∀ F : ℕ → ℝ, ∑ j ∈ range N, F j = F jm + ∑ j ∈ O, F j := fun F =>
    (Finset.add_sum_erase _ _ hjm).symm
  have hδO : ∑ j ∈ O, p j = δ := by
    have := hsplit p; rw [← hs] at this; linarith
  have htop : m * (Real.log s - Real.log m) ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / m by positivity)
    rw [Real.log_div hspos.ne' hmpos.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hmpos.le
    have h3 : m * (s / m - 1) = s - m := by field_simp
    linarith
  have hrest : ∑ j ∈ O, p j * (Real.log s - Real.log (p j)) ≤
      Real.sqrt (s * δ) + δ * Real.log N := by
    rcases hδ0.eq_or_lt with hδz | hδpos
    · have hz : ∀ j ∈ O, p j = 0 := fun j hj => by
        have := Finset.single_le_sum (fun i (hi : i ∈ O) => hp i) hj
        rw [hδO, ← hδz] at this
        exact le_antisymm this (hp j)
      rw [Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]]
      positivity
    · have hOne : O.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty] at hδO
        linarith
      have hG := sum_mul_log_sub_le O hOne p (fun j _ => hp j)
      rw [hδO] at hG
      have hcard : (O.card : ℝ) ≤ N := by
        have := Finset.card_erase_le (s := range N) (a := jm)
        rw [Finset.card_range] at this; exact_mod_cast this
      have hcard0 : (0 : ℝ) < O.card := by exact_mod_cast hOne.card_pos
      have hlogc : Real.log O.card ≤ Real.log N := Real.log_le_log hcard0 hcard
      have hsplit2 : ∑ j ∈ O, p j * (Real.log s - Real.log (p j)) =
          δ * (Real.log s - Real.log δ) + ∑ j ∈ O, p j * (Real.log δ - Real.log (p j)) := by
        rw [← hδO, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hA := mul_log_sub_le_sqrt δ s hδ0 (by linarith)
      rw [hsplit2]
      nlinarith [mul_le_mul_of_nonneg_left hlogc hδ0]
  rw [hsplit (fun j => p j * (Real.log s - Real.log (p j)))]
  have hmono : Real.sqrt (s * δ) ≤ Real.sqrt (s * g) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδg hspos.le)
  nlinarith [mul_le_mul_of_nonneg_left hδg hlogN]

namespace DigitCoding

variable {T : Ω → Ω} {D : DigitCoding T} {μ : Measure Ω}

/-- **The general Fano-type cap**: `H_{K+L} - H_L ≤ (1 + K log 3)(1 - q) + √(1 - q)`,
`q = coll μ K L`. -/
theorem ent_add_sub_le [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (K L : ℕ) :
    D.ent μ (K + L) - D.ent μ L ≤
      (1 + K * Real.log 3) * (1 - D.coll μ K L) + Real.sqrt (1 - D.coll μ K L) := by
  set p : ℕ → ℕ → ℝ := fun a j => D.cm μ (K + L) (j * 3 ^ L + a) with hpdef
  set s : ℕ → ℝ := fun a => D.cm μ L a with hsdef
  have hs : ∀ a ∈ range (3 ^ L), s a = ∑ j ∈ range (3 ^ K), p a j := fun a ha =>
    cm_top_iter hT K L a (Finset.mem_range.1 ha)
  have hp0 : ∀ a j, 0 ≤ p a j := fun a j => D.cm_nonneg _ _
  set g : ℕ → ℝ := fun a => s a - (∑ j ∈ range (3 ^ K), p a j ^ 2) / s a with hgdef
  have hΔ : D.ent μ (K + L) - D.ent μ L =
      ∑ a ∈ range (3 ^ L), ∑ j ∈ range (3 ^ K), p a j * (Real.log (s a) - Real.log (p a j)) := by
    have e1 : D.ent μ (K + L) =
        ∑ a ∈ range (3 ^ L), ∑ j ∈ range (3 ^ K), Real.negMulLog (p a j) := by
      unfold ent; rw [pow_add, sum_range_mul_regroup_real]
    have e0 : D.ent μ L = ∑ a ∈ range (3 ^ L), Real.negMulLog (s a) := rfl
    rw [e1, e0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hsum : -s a * Real.log (s a) = ∑ j ∈ range (3 ^ K), -p a j * Real.log (s a) := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hs a ha]
    simp only [Real.negMulLog]
    rw [hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlog : Real.log ((3 ^ K : ℕ) : ℝ) = K * Real.log 3 := by
    push_cast; rw [Real.log_pow]
  have hper : ∀ a ∈ range (3 ^ L),
      ∑ j ∈ range (3 ^ K), p a j * (Real.log (s a) - Real.log (p a j)) ≤
        (1 + K * Real.log 3) * g a + Real.sqrt (s a * g a) := by
    intro a ha
    have h := fano_tail (3 ^ K) (Nat.one_le_pow _ _ (by norm_num)) (p a) (hp0 a)
    rw [← hs a ha, hlog] at h
    exact h
  have hg0 : ∀ a ∈ range (3 ^ L), 0 ≤ g a := by
    intro a ha
    simp only [hgdef]
    rcases (D.cm_nonneg (μ := μ) L a).eq_or_lt with h0 | hpos
    · have : s a = 0 := h0.symm
      rw [this]; simp
    · have hspos : 0 < s a := hpos
      rw [sub_nonneg, div_le_iff₀ hspos]
      have : ∑ j ∈ range (3 ^ K), p a j ^ 2 ≤ ∑ j ∈ range (3 ^ K), s a * p a j :=
        Finset.sum_le_sum fun j hj => by
          rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (hp0 a j)
          rw [hs a ha]; exact Finset.single_le_sum (fun i _ => hp0 a i) hj
      rw [← Finset.mul_sum, ← hs a ha] at this
      linarith
  have hgsum : ∑ a ∈ range (3 ^ L), g a = 1 - D.coll μ K L := by
    simp only [hgdef]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ range (3 ^ L), s a = 1 := D.sum_cm L
    rw [h1]
    congr 1
    unfold coll
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_div]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (range (3 ^ L))
    (r := fun a => Real.sqrt (s a * g a)) (f := s) (g := g) (fun a _ => D.cm_nonneg _ _) hg0
    (fun a ha => by rw [Real.sq_sqrt (mul_nonneg (D.cm_nonneg _ _) (hg0 a ha))])
  have h1 : ∑ a ∈ range (3 ^ L), s a = 1 := D.sum_cm L
  rw [h1, one_mul, hgsum] at hcs
  have hsq := Real.le_sqrt_of_sq_le hcs
  rw [hΔ]
  calc _ ≤ ∑ a ∈ range (3 ^ L), ((1 + K * Real.log 3) * g a + Real.sqrt (s a * g a)) :=
        Finset.sum_le_sum hper
    _ = (1 + K * Real.log 3) * (1 - D.coll μ K L) +
          ∑ a ∈ range (3 ^ L), Real.sqrt (s a * g a) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hgsum]
    _ ≤ _ := by linarith

end DigitCoding

end NormalNumbers.ConjecturePoolDigits.FiberLevy
