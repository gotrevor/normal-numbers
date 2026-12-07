/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.FareyLower

/-!
# Below the cells: depth beyond `log₂ X`

Lane D, lap 4.

`FareyCell` and `FareyLower` settle the count of `D < X` whose `√D` has `11`-free first `ℓ`
digits up to depth `ℓ ≈ log₂ X`: it is the random-model count `X (φ/2)^ℓ` up to `X^o(1)`
(`FareyLower.deepPrefix_two_sided_ninety_nine`).  Past `log₂ X` each dyadic cell of width `2^(-ℓ)`
holds fewer than one `√D` on average, and the random model predicts `X^(1 - A (1 - log₂ φ))`
at depth `A log₂ X`, which beats `X^(log₂ φ)` for every `A > 1` (and squares, `√X` of them,
take over at `A ≈ 1.64`).  This file records that regime: the node, and why the method of
`FareyCell` cannot enter it.

**The floor (`gridErr_floor`).**  `FareyCell.gridCount_le` bounds the count by a main term
`≈ F M²/Q` (`Q = 2^ℓ`, `F = fib (ℓ+2)`, `M² ≈ X`) plus a weighted sum, over steps `h`, of
`∑_{k ∈ F} |G_M(2hk/Q)|`.  The absolute value inside the `k`-sum throws away the phase
`e(h A_k / Q)` with `A_k ≈ -k²/Q`, i.e. the quadratic phase `e(-h k²/Q²)`.  Without that phase
the weighted sum is at least `F P (Q/(4P) - M)/Q ≈ F/4` (for `Q ≫ P M`): for every `k`, the
steps `h < H` already give `∑_h |G_M(2hk/Q)| ≥ (H - M)/2` (the `m = 0` term of
`∑_m |∑_{j<H} e(j m α)|² = ∑_{j,j'} G(j - j')`).  At depth `ℓ > log₂ X` that floor `F/4`
exceeds the main term `F M²/Q`, and it grows with `ℓ` while the true count falls.  So any
improvement past depth `log₂ X` must make the quadratic phase `e(h k²/Q²)` cancel over the
`11`-free words `k`: a Weyl sum of a quadratic polynomial over a digitally restricted set
(Mauduit–Rivat type).  That sum is the open crux, recorded as `SubCellPrefix`.
-/

namespace NormalNumbers.BorelClass.SubCell

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom
  NormalNumbers.BorelClass.FareyCell NormalNumbers.BorelClass.FareyLower

/-! ### Geometric sums along the steps: a lower bound -/

/-- `‖∑_{m<M} e(x m)‖`. -/
noncomputable def gnorm (M : ℕ) (x : ℝ) : ℝ := ‖∑ m ∈ range M, ee (x * m)‖

lemma gnorm_nonneg (M : ℕ) (x : ℝ) : 0 ≤ gnorm M x := norm_nonneg _

lemma gnorm_neg (M : ℕ) (x : ℝ) : gnorm M (-x) = gnorm M x := by
  unfold gnorm
  have : ∑ m ∈ range M, ee (-x * m) = (starRingEnd ℂ) (∑ m ∈ range M, ee (x * m)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← ee_neg]; ring_nf
  rw [this, Complex.norm_conj]

lemma gnorm_zero (M : ℕ) : gnorm M 0 = M := by
  unfold gnorm
  simp [ee_zero]

/-- The `m = 0` term: `H² ≤ ∑_{j,j' < H} ‖G((j - j') α)‖`. -/
lemma sq_le_sum_gnorm (M H : ℕ) (hM : 1 ≤ M) (α : ℝ) :
    (H : ℝ) ^ 2 ≤ ∑ j ∈ range H, ∑ j' ∈ range H, gnorm M (((j : ℝ) - j') * α) := by
  set z : ℕ → ℂ := fun m => ∑ j ∈ range H, ee ((j : ℝ) * m * α) with hz
  have hz0 : z 0 = H := by simp [hz, ee_zero]
  have h1 : (H : ℝ) ^ 2 ≤ ∑ m ∈ range M, ‖z m‖ ^ 2 := by
    have := Finset.single_le_sum (f := fun m => ‖z m‖ ^ 2) (fun m _ => by positivity)
      (Finset.mem_range.mpr (show 0 < M by omega))
    rw [hz0] at this
    simpa using this
  have h2 : ((∑ m ∈ range M, ‖z m‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range H, ∑ j' ∈ range H, ∑ m ∈ range M, ee (((j : ℝ) - j') * α * m) := by
    push_cast
    have hm : ∀ m, ((‖z m‖ : ℂ)) ^ 2 =
        ∑ j ∈ range H, ∑ j' ∈ range H, ee (((j : ℝ) - j') * α * m) := by
      intro m
      rw [← Complex.mul_conj', hz]
      simp only
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [← ee_neg, ← ee_add]; ring_nf
    rw [Finset.sum_congr rfl fun m _ => hm m, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  have h3 : ∑ m ∈ range M, ‖z m‖ ^ 2 ≤
      ∑ j ∈ range H, ∑ j' ∈ range H, gnorm M (((j : ℝ) - j') * α) := by
    have e : ∑ m ∈ range M, ‖z m‖ ^ 2 = ‖((∑ m ∈ range M, ‖z m‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e, h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j' _ => le_of_eq ?_))
    unfold gnorm
    congr 2
  linarith

/-- Each distance `t ≥ 1` is hit by at most two `j'`. -/
lemma sum_dist_le (M H j : ℕ) (hj : j < H) (α : ℝ) :
    ∑ j' ∈ range H, gnorm M (((j : ℝ) - j') * α) ≤
      M + 2 * ∑ t ∈ Ico 1 H, gnorm M ((t : ℝ) * α) := by
  classical
  set d : ℕ → ℕ := fun j' => Int.natAbs ((j : ℤ) - j') with hd
  have hterm : ∀ j' : ℕ, gnorm M (((j : ℝ) - j') * α) = gnorm M ((d j' : ℝ) * α) := by
    intro j'
    simp only [hd]
    rcases le_total j' j with h | h
    · congr 1
      have : (Int.natAbs ((j : ℤ) - j') : ℝ) = (j : ℝ) - j' := by
        rw [show ((j : ℤ) - j') = ((j - j' : ℕ) : ℤ) by omega, Int.natAbs_natCast]
        push_cast [h]; ring
      rw [this]
    · rw [← gnorm_neg]
      congr 1
      have : (Int.natAbs ((j : ℤ) - j') : ℝ) = (j' : ℝ) - j := by
        rw [show ((j : ℤ) - j') = -((j' - j : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
        push_cast [h]; ring
      rw [this]; ring
  rw [Finset.sum_congr rfl fun j' _ => hterm j']
  -- group by the distance
  have hfib : ∀ t, ((range H).filter fun j' => d j' = t).card ≤ 2 := by
    intro t
    calc ((range H).filter fun j' => d j' = t).card ≤ ({j - t, j + t} : Finset ℕ).card := by
          refine Finset.card_le_card fun j' hj' => ?_
          obtain ⟨-, hj'⟩ := Finset.mem_filter.mp hj'
          simp only [hd] at hj'
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      _ ≤ 2 := Finset.card_le_two
  have hfib0 : ((range H).filter fun j' => d j' = 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨-, ha⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, hb⟩ := Finset.mem_filter.mp hb
    simp only [hd] at ha hb
    omega
  have hmaps : ∀ j' ∈ range H, d j' ∈ range H := by
    intro j' hj'
    have := Finset.mem_range.mp hj'
    simp only [hd, Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfw : ∀ t ∈ range H,
      ∑ j' ∈ (range H).filter (fun j' => d j' = t), gnorm M ((d j' : ℝ) * α) =
        ((range H).filter fun j' => d j' = t).card * gnorm M ((t : ℝ) * α) := by
    intro t _
    rw [Finset.sum_congr rfl fun j' hj' => by rw [(Finset.mem_filter.mp hj').2],
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfw]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun t => (((range H).filter fun j' => d j' = t).card : ℝ) :=
    ⟨_, rfl⟩
  have hc' : ∀ t, (((range H).filter fun j' => d j' = t).card : ℝ) = c t := fun t => by rw [hc]
  simp only [hc']
  have hc0 : c 0 ≤ 1 := by rw [← hc']; exact_mod_cast hfib0
  have hc2 : ∀ t, c t ≤ 2 := fun t => by rw [← hc']; exact_mod_cast hfib t
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < H by omega)]
  have h0 : c 0 * gnorm M ((0 : ℕ) * α) ≤ M := by
    rw [Nat.cast_zero, zero_mul, gnorm_zero]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    have : (0 : ℝ) ≤ c 0 := by rw [← hc']; positivity
    nlinarith
  have h1 : ∑ t ∈ Ico (0 + 1) H, c t * gnorm M ((t : ℝ) * α) ≤
      2 * ∑ t ∈ Ico 1 H, gnorm M ((t : ℝ) * α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hc2 t) (gnorm_nonneg _ _)
  linarith

/-- **Per word: the steps below `H` carry at least `(H - M)/2`.** -/
lemma sum_gnorm_ge (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (α : ℝ) :
    ((H : ℝ) - M) / 2 ≤ ∑ t ∈ Ico 1 H, gnorm M ((t : ℝ) * α) := by
  have h1 := sq_le_sum_gnorm M H hM α
  have h2 : ∑ j ∈ range H, ∑ j' ∈ range H, gnorm M (((j : ℝ) - j') * α) ≤
      ∑ j ∈ range H, ((M : ℝ) + 2 * ∑ t ∈ Ico 1 H, gnorm M ((t : ℝ) * α)) :=
    Finset.sum_le_sum fun j hj => sum_dist_le M H j (Finset.mem_range.mp hj) α
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hsq : (H : ℝ) ^ 2 = H * H := sq _
  have h3 : (H : ℝ) * H ≤ H * (M + 2 * ∑ t ∈ Ico 1 H, gnorm M ((t : ℝ) * α)) := by linarith
  have := (mul_le_mul_iff_of_pos_left hH0).mp h3
  linarith

set_option maxHeartbeats 800000 in
/-- **The floor of the absolute-value route.**  The weighted sum that `FareyCell.gridCount_le`
adds to its main term is at least `F P (Q/(4P) - M) / Q`, `P = 2^p`, `Q = 2^ℓ`: about `F/4` once
`Q ≫ P M`.  At depth `ℓ > log₂ X` (`Q > M²`) this exceeds the main term `≈ F M²/Q`, so the
route certifies nothing there; the phases `e(h A_k/Q)` dropped by the absolute value must
cancel instead. -/
theorem gridErr_floor (ℓ M p : ℕ) (hpℓ : p + 2 ≤ ℓ) (hM : 1 ≤ M) :
    (Nat.fib (ℓ + 2) : ℝ) * 2 ^ p * ((2 : ℝ) ^ (ℓ - p - 2) - M) / 2 ^ ℓ ≤
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h *
        ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ (ℓ - p - 2) := ⟨_, rfl⟩
  rw [show (2 : ℝ) ^ (ℓ - p - 2) = (H : ℝ) by rw [hH]; push_cast; ring]
  have hH1 : 1 ≤ H := by rw [hH]; exact Nat.one_le_two_pow
  have hQH : 2 ^ ℓ = 4 * 2 ^ p * H := by
    rw [hH, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have hHQ : H ≤ 2 ^ ℓ := by
    rw [hQH]; have : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    nlinarith
  have hQR : (2 : ℝ) ^ ℓ = 4 * 2 ^ p * H := by exact_mod_cast hQH
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  -- the flat weight below `H`
  have hwt : ∀ h ∈ Ico 1 H, wt ℓ p h = 2 * 2 ^ p / (2 : ℝ) ^ ℓ := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hh
    unfold wt
    apply min_eq_left
    have hd1 : 1 ≤ min h (2 ^ ℓ - h) := le_min h1 (by omega)
    have hdh : min h (2 ^ ℓ - h) ≤ h := min_le_left _ _
    have hdR : (1 : ℝ) ≤ ((min h (2 ^ ℓ - h) : ℕ) : ℝ) := by exact_mod_cast hd1
    have hdH : ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ≤ H := by exact_mod_cast (by omega : min h (2 ^ ℓ - h) ≤ H)
    set d : ℝ := ((min h (2 ^ ℓ - h) : ℕ) : ℝ)
    rw [div_le_div_iff₀ (by positivity) (by positivity), hQR]
    have hd2 : d ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 2 ^ p * 2 ^ p)]
  have hsub : Ico 1 H ⊆ (range (2 ^ ℓ)).erase 0 := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hh
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hnn : ∀ h ∈ (range (2 ^ ℓ)).erase 0, h ∉ Ico 1 H → 0 ≤ wt ℓ p h *
      ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ :=
    fun h _ _ => mul_nonneg (wt_nonneg _ _ _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  -- per word
  have hk : ∀ k ∈ freeWords ℓ, ((H : ℝ) - M) / 2 ≤ ∑ h ∈ Ico 1 H,
      ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
    intro k _
    refine (sum_gnorm_ge M H hM hH1 (-(2 * k : ℝ) / 2 ^ ℓ)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun h _ => ?_
    have e : ∀ m : ℕ, ee ((h : ℝ) * (-(2 * k : ℝ) / 2 ^ ℓ) * m) =
        ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) := fun m => by
      congr 1; push_cast; ring
    unfold gnorm
    rw [Finset.sum_congr rfl fun m _ => e m]
  have hF : (Nat.fib (ℓ + 2) : ℝ) * (((H : ℝ) - M) / 2) =
      ∑ k ∈ freeWords ℓ, ((H : ℝ) - M) / 2 := by
    rw [Finset.sum_const, card_freeWords, nsmul_eq_mul]
  calc (Nat.fib (ℓ + 2) : ℝ) * 2 ^ p * ((H : ℝ) - M) / 2 ^ ℓ
      = (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ((Nat.fib (ℓ + 2) : ℝ) * (((H : ℝ) - M) / 2)) := by ring
    _ ≤ (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ∑ k ∈ freeWords ℓ, ∑ h ∈ Ico 1 H,
          ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
        rw [hF]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) (by positivity)
    _ = ∑ h ∈ Ico 1 H, wt ℓ p h *
          ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h hh => by rw [hwt h hh]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn

/-! ### The node -/

open Classical in
/-- **Open node (conjectural): a saving below the cells.**  At depth `⌊(6/5) log₂ X⌋`, at most
`O(X^(2/3))` of the non-square `D < X` have `11`-free first digits of `√D`.  The random model
gives `X^(1 - (6/5)(1 - log₂ φ)) = X^0.633`; what is proved at this depth is only the bound
`X^(0.70)` inherited from depth `log₂ X` (`FareyCell.deepPrefixNonsquare_log_seven_tenths`;
fewer digits, more survivors), and any exponent below `log₂ φ ≈ 0.694` here is new.
Evidence: `experiments/borel_class/deep_prefix_probe_run.txt` (`X = 2^18`, exact counts of
non-squares) tracks the random model to depth `24 ≈ 1.33 log₂ X` within `6%`, to depth `36` within
`11%`; one `X` only.
Why it is hard: `gridErr_floor` shows that the cell majorant of `FareyCell`, which bounds the
quadratic phases `e(h A_k / Q)` by absolute values, has an error floor `≈ F/4` that exceeds the
main term at every depth `> log₂ X`.  A proof must exhibit cancellation in
`∑_{k ∈ F} e(h k²/Q²) e(2 h k m / Q)` over the `11`-free words `k`: a quadratic Weyl sum over a
digitally restricted set. -/
def SubCellPrefix : Prop :=
  DeepPrefixNonsquare (fun X => Nat.log 2 X * 6 / 5) (2 / 3)

end NormalNumbers.BorelClass.SubCell
