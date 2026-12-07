/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SubCellWeyl

/-!
# The sub-cell crux: its pure form and its weakest useful form

Lane D, lap 6.

* **Pure form** (`gridT_eq_midSqSum`).  The grid sum of `SubCellWeyl` is exactly
  `∑ e(-h ⌈n²/Q⌉ / Q)` over the integers `n < M Q` whose last `ℓ` binary digits avoid `11`
  (`Q = 2^ℓ`): the `h`-th Fourier coefficient of the **middle binary digits of `n²`**
  (`⌈n²/Q⌉ mod Q`, the digits of `n²` at positions `ℓ … 2ℓ-1`, rounded up) over a digitally
  restricted set of `n`.  No `√D` and no offsets `A_k` remain.

* **Weakest useful form** (`SubCellWeylPow η κ`).  `SubCellWeyl` asks for square-root cancellation
  `√(F M)` in the dyadic step sums of `gridT`; the trivial size there is `F` (up to logs, on
  average over the steps, by `FareyCell.nearPairs_le`).  `SubCellWeylPow η κ` asks only for
  `F^(1-η)`: a power saving.  `SubCellBound B κ` is the node with an arbitrary bound `B ℓ M`;
  `weighted_le_of_bound` / `prefixFree_card_le_bound` are `SubCellWeyl`'s transfer with `√(F M)`
  replaced by `B`.
* `subCellWeylPow_of_subCellWeyl : SubCellWeyl κ → SubCellWeylPow (1/8) κ` (on `M² ≤ 2^ℓ`,
  `√(F M) ≤ F^(7/8)` because `φ³ ≥ 4`), and `subCellWeylPow_anti` (smaller savings follow).
* **Edge** `deepPrefixNonsquare_of_pow : SubCellWeylPow (1/20) κ →
  DeepPrefixNonsquare (⌊1.04 log₂ X⌋) (69/100)`.  A saving of `F^(1/20)` already gives, past
  depth `log₂ X`, an exponent below `log₂ φ ≈ 0.6942` (the random model at depth `log₂ X`,
  proved two-sided up to `X^o(1)` at depth `0.99 log₂ X` by `FareyLower`).  Random model at depth
  `1.04 log₂ X`: `0.6820`; error term `F^(19/20) = X^0.6859`.
-/

namespace NormalNumbers.BorelClass.SubCellPow

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom
  NormalNumbers.BorelClass.FareyCell NormalNumbers.BorelClass.FareyLower
  NormalNumbers.BorelClass.SubCell NormalNumbers.BorelClass.SubCellWeyl

/-! ### The pure form: middle digits of squares -/

/-- The integers `n < M 2^ℓ` whose last `ℓ` binary digits contain no `11`. -/
noncomputable def lowFree (ℓ M : ℕ) : Finset ℕ :=
  (range (M * 2 ^ ℓ)).filter fun n => n % 2 ^ ℓ ∈ freeWords ℓ

/-- The `h`-th Fourier coefficient of the middle binary digits of the squares over `lowFree`:
`∑_{n ∈ lowFree ℓ M} e(h ⌊-n²/Q⌋ / Q) = ∑ e(-h ⌈n²/Q⌉ / Q)`, `Q = 2^ℓ`. -/
noncomputable def midSqSum (ℓ M h : ℕ) : ℂ :=
  ∑ n ∈ lowFree ℓ M, ee ((h : ℝ) * ((-((n : ℤ) ^ 2) / (2 ^ ℓ : ℤ) : ℤ) : ℝ) / (2 ^ ℓ : ℕ))

/-- The integer identity behind `gridT_eq_midSqSum`:
`A_k - 2km = ⌊-(k + mQ)²/Q⌋ + Q (m² - ⌊-k²/Q²⌋)`. -/
lemma gridA_sub_eq (Q k m : ℕ) (hQ : 0 < Q) :
    gridA Q k - 2 * (k : ℤ) * m =
      (-(((k + m * Q : ℕ) : ℤ) ^ 2)) / (Q : ℤ) +
        (Q : ℤ) * ((m : ℤ) ^ 2 - (-((k : ℤ) ^ 2)) / ((Q : ℤ) ^ 2)) := by
  have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ.ne'
  unfold gridA
  rw [Int.emod_def]
  have e1 : -((k : ℤ) ^ 2) - (Q : ℤ) ^ 2 * (-((k : ℤ) ^ 2) / (Q : ℤ) ^ 2) =
      -((k : ℤ) ^ 2) + (Q : ℤ) * (-((Q : ℤ) * (-((k : ℤ) ^ 2) / (Q : ℤ) ^ 2))) := by ring
  have e2 : -(((k + m * Q : ℕ) : ℤ) ^ 2) =
      -((k : ℤ) ^ 2) + (Q : ℤ) * (-(2 * (k : ℤ) * m + (m : ℤ) ^ 2 * Q)) := by
    push_cast; ring
  rw [e1, e2, Int.add_mul_ediv_left _ _ hQ0, Int.add_mul_ediv_left _ _ hQ0]
  ring

/-- **The pure form of the grid sums.**  `gridT ℓ M h = ∑_{n < MQ, n mod Q 11-free} e(-h⌈n²/Q⌉/Q)`. -/
theorem gridT_eq_midSqSum (ℓ M h : ℕ) : gridT ℓ M h = midSqSum ℓ M h := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ ℓ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hQR : ((2 ^ ℓ : ℕ) : ℝ) = (Q : ℝ) := by rw [hQ]
  have hQZ : ((2 : ℤ) ^ ℓ) = (Q : ℤ) := by rw [hQ]; push_cast; ring
  have hQRne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ0.ne'
  -- the pointwise phase identity
  have hpt : ∀ k m : ℕ, ee ((h : ℝ) * gridA Q k / (Q : ℝ)) *
      ee (-((2 * h * k : ℕ) : ℝ) * m / (Q : ℝ)) =
      ee ((h : ℝ) * ((-(((k + m * Q : ℕ) : ℤ) ^ 2) / ((2 : ℤ) ^ ℓ) : ℤ) : ℝ) / (Q : ℝ)) := by
    intro k m
    rw [← ee_add, hQZ]
    have key := gridA_sub_eq Q k m hQ0
    set X : ℤ := (-(((k + m * Q : ℕ) : ℤ) ^ 2)) / (Q : ℤ)
    set t : ℤ := (m : ℤ) ^ 2 - (-((k : ℤ) ^ 2)) / ((Q : ℤ) ^ 2)
    have hA : (gridA Q k : ℝ) = (X : ℝ) + Q * t + 2 * k * m := by
      have : gridA Q k = X + Q * t + 2 * k * m := by rw [← key]; ring
      rw [this]; push_cast; ring
    have e : (h : ℝ) * gridA Q k / Q + -((2 * h * k : ℕ) : ℝ) * m / Q =
        (h : ℝ) * (X : ℝ) / Q + ((h * t : ℤ) : ℝ) := by
      rw [hA]; push_cast; field_simp; ring
    rw [e, ee_add, ee_intCast, mul_one]
  -- reindex
  unfold gridT midSqSum lowFree
  rw [← hQ]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => p.1 + p.2 * Q) (fun n => (n % Q, n / Q)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hp
    have hkQ : p.1 < Q := by
      have := (Finset.mem_filter.mp hk).1
      rw [hQ]; exact Finset.mem_range.mp this
    have hmM := Finset.mem_range.mp hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : (p.2 + 1) * Q ≤ M * Q := Nat.mul_le_mul_right Q hmM
      nlinarith
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkQ]; exact hk
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine Finset.mem_product.mpr ⟨hn.2, Finset.mem_range.mpr ?_⟩
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hn.1)
  · intro p hp
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hp
    have hkQ : p.1 < Q := by
      have := (Finset.mem_filter.mp hk).1
      rw [hQ]; exact Finset.mem_range.mp this
    ext
    · simp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkQ]
    · simp only; rw [Nat.add_mul_div_right _ _ hQ0, Nat.div_eq_of_lt hkQ, zero_add]
  · intro n _
    simp only; exact Nat.mod_add_div' n Q
  · intro p _
    exact hpt p.1 p.2

/-! ### The node with an arbitrary bound, and its transfer -/

/-- `SubCellWeyl` with an arbitrary bound `B ℓ M` in place of `√(F M)`: for `M² ≤ 2^ℓ` and every
dyadic step range `[2^c, 2^(c+1))` with `2M ≤ 2^c < 2^ℓ`,
`∑_{h ∈ [2^c, 2^(c+1))} ‖gridT ℓ M h‖ ≤ C (ℓ+1)^κ B ℓ M (2^c + 2^ℓ/M)`. -/
def SubCellBound (B : ℕ → ℕ → ℝ) (κ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M c : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → 2 * M ≤ 2 ^ c → c < ℓ →
    ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ ≤
      C * ((ℓ : ℝ) + 1) ^ κ * B ℓ M * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M)

lemma subCellWeyl_iff (κ : ℕ) :
    SubCellWeyl κ ↔ SubCellBound (fun ℓ M => Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * M)) κ := Iff.rfl

/-- A bound that is smaller (up to a constant) gives a weaker node. -/
lemma subCellBound_mono {B B' : ℕ → ℕ → ℝ} {κ : ℕ} (K : ℝ) (hK : 0 ≤ K)
    (hBB : ∀ ℓ M : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → B ℓ M ≤ K * B' ℓ M) :
    SubCellBound B κ → SubCellBound B' κ := by
  rintro ⟨C, hC0, hC⟩
  refine ⟨C * K, mul_nonneg hC0 hK, fun ℓ M c hM hMℓ h2c hcℓ => (hC ℓ M c hM hMℓ h2c hcℓ).trans ?_⟩
  have hW : 0 ≤ (2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M := by positivity
  have hL : 0 ≤ C * ((ℓ : ℝ) + 1) ^ κ := by positivity
  calc C * ((ℓ : ℝ) + 1) ^ κ * B ℓ M * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M)
      ≤ C * ((ℓ : ℝ) + 1) ^ κ * (K * B' ℓ M) * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M) := by
        gcongr; exact hBB ℓ M hM hMℓ
    _ = C * K * ((ℓ : ℝ) + 1) ^ κ * B' ℓ M * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M) := by ring

/-- **Open node (conjectural): a power saving in the grid sums, on average over dyadic step
ranges.**  `SubCellBound` with `B ℓ M = F^(1-η)`, `F = fib (ℓ+2)`:
`∑_{h ∈ [2^c, 2^(c+1))} ‖gridT ℓ M h‖ ≤ C (ℓ+1)^κ F^(1-η) (2^c + Q/M)` for `M² ≤ Q = 2^ℓ`,
`2M ≤ 2^c < Q`.

Scale: the trivial size of the left side is `≈ F (2^c + Q/M)` up to logs (through
`FareyCell.nearPairs_le`), so this is a saving `F^η`.  Implied by `SubCellWeyl` for `η ≤ 1/8`
(`subCellWeylPow_of_subCellWeyl`); the numerics recorded there (mean `|gridT| ≈ √(F M)` on every
range `2^c ≥ Q/M`) correspond to `η = (1 - log_F M)/2`, about `0.15` at depth `1.04 log₂ X`.
The decisive range is `2^c ≈ Q/M` (paper, unverified): by `FareyCell.nearPairs_le` the dyadic sum
is trivially `≲ F (2^c log M + φ^c M^(1-log₂ φ))`, which is within the node for
`2^c ≤ Q/(M F^η)` (at depth `A log₂ X` with `η ≤ (A-1)/(A log₂ φ)`), and the weights `wt` make the
ranges `2^c ≥ (Q/M) F^η` harmless in the edge.  So the content is a saving `F^η` on a window of
multiplicative width `F^(2η)` around `h ≈ Q/M`; the node is stated on all ranges for simplicity.  There
`gridT h ≈ M ∑_{k ∈ F, ‖2hk/Q‖ < 1/M} e(-h k²/Q²)`, a quadratic phase over the `11`-free words
in a Bohr set (equivalently, by `gridT_eq_midSqSum`, middle digits of `n²`).
Mechanism for a proof: none known.  Routes checked and recorded as losing (lap 6, maze-row text):
one van der Corput step (shifts in `Qℤ`: loses `Q`; general shifts with absolute values: loses
`√Q` even with square-root cancellation of the correlation sums), bilinear splitting
`n = 2^t u + v` (the bilinear barrier `√(|U| |V| max(U, V))`), and the Fourier expansion of `1_F`
with absolute values in the dual variable (needs `∑_b |1̂_F(b)|`, of size `F B^0.6`). -/
def SubCellWeylPow (η : ℝ) (κ : ℕ) : Prop :=
  SubCellBound (fun ℓ _ => (Nat.fib (ℓ + 2) : ℝ) ^ (1 - η)) κ

/-- **The weighted sum, from any dyadic bound `B`.**  `SubCellWeyl.weighted_le_of_subCellWeyl` with
`√(F M)` replaced by an arbitrary nonnegative `B ℓ M`; same proof. -/
theorem weighted_le_of_bound {B : ℕ → ℕ → ℝ} (hB0 : ∀ ℓ M, 0 ≤ B ℓ M) {κ : ℕ}
    (hW : SubCellBound B κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M p : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → 2 * M ≤ 2 ^ p → 2 ^ p ≤ 4 * M →
      2 * p ≤ ℓ →
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h * ‖gridT ℓ M h‖ ≤
        C * ((ℓ : ℝ) + 1) ^ (κ + 2) * ((Nat.fib (ℓ + 2) : ℝ) * ((4 : ℝ) ^ p / 2 ^ ℓ) +
          B ℓ M) := by
  classical
  obtain ⟨Cw, hCw0, hCw⟩ := hW
  obtain ⟨Cs, hCs0, hCs⟩ := dyadic_term_small
  refine ⟨2 * Cs + 18 * Cw, by positivity, fun ℓ M p hM hMℓ hpM hpM' hpℓ => ?_⟩
  set Q := 2 ^ ℓ with hQ
  have hQ0 : 0 < Q := by positivity
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  set V : ℝ := (4 : ℝ) ^ p / 2 ^ ℓ with hV
  have hV0 : 0 ≤ V := by positivity
  set R : ℝ := B ℓ M with hR
  have hR0 : 0 ≤ R := hB0 ℓ M
  have hp1 : 1 ≤ p := by
    by_contra h0; push Not at h0
    have : p = 0 := by omega
    subst this; simp at hpM; omega
  set f : ℕ → ℝ := fun h => wt ℓ p h * ‖gridT ℓ M h‖ with hf
  have hf0 : ∀ h, 0 ≤ f h := fun h => mul_nonneg (wt_nonneg _ _ _) (norm_nonneg _)
  -- reflection `h ↦ Q - h`
  set S := ((range Q).erase 0).filter fun h => h ≤ Q / 2 with hS
  have hstep2 : ∑ h ∈ (range Q).erase 0, f h ≤ 2 * ∑ h ∈ S, f h := by
    rw [← Finset.sum_filter_add_sum_filter_not ((range Q).erase 0) (fun h => h ≤ Q / 2)]
    have hinj : Set.InjOn (fun h => Q - h) (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
      simp only at hab; omega
    have himg : (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2).image (fun h => Q - h) ⊆ S := by
      intro x hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      omega
    have hrefl : ∑ h ∈ ((range Q).erase 0).filter (fun h => ¬ h ≤ Q / 2), f h =
        ∑ x ∈ (((range Q).erase 0).filter fun h => ¬ h ≤ Q / 2).image (fun h => Q - h), f x := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun h hh => ?_
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
      simp only [hf]
      rw [wt_reflect ℓ p h (by omega), norm_gridT_reflect ℓ M h (by omega)]
    rw [hrefl, two_mul]
    linarith [Finset.sum_le_sum_of_subset_of_nonneg himg fun x _ _ => hf0 x]
  have hS1 : ∀ h ∈ S, 1 ≤ h := by
    intro h hh
    simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
    omega
  have hmaps : ∀ h ∈ S, Nat.log 2 h ∈ range ℓ := by
    intro h hh
    simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hh
    refine Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow (by norm_num) hh.1.1).mpr ?_)
    have : Q / 2 < 2 ^ ℓ := Nat.div_lt_self hQ0 (by norm_num)
    omega
  -- each dyadic range
  have hterm : ∀ c ∈ range ℓ, ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h ≤
      (p + 1) * (Cs * F * V) + 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R) := by
    intro c hc
    have hcℓ := Finset.mem_range.mp hc
    have hw : ∀ h ∈ S.filter (fun h => Nat.log 2 h = c), wt ℓ p h ≤ wtMax ℓ p c := by
      intro h hh
      obtain ⟨hhS, hlog⟩ := Finset.mem_filter.mp hh
      simp only [hS, Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hhS
      exact wt_le_wtMax ℓ p c h (by omega) hhS.2 hlog
    have hwm0 : 0 ≤ wtMax ℓ p c := by unfold wtMax; exact le_min (by positivity) (by positivity)
    have hfw : ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h ≤
        wtMax ℓ p c * ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), ‖gridT ℓ M h‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (hw h hh) (norm_nonneg _)
    have hA0 : 0 ≤ (p + 1 : ℝ) * (Cs * F * V) := by positivity
    have hB0 : 0 ≤ 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R) := by positivity
    rcases Nat.lt_or_ge c p with hcp | hcp
    · -- small steps: absolute values
      have hlay : ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), ‖gridT ℓ M h‖ ≤
          ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), layer ℓ p h :=
        Finset.sum_le_sum fun h _ =>
          (norm_gridT_le ℓ M h).trans (sum_norm_le_layer ℓ M p h (by omega))
      have hnear := fiber_layer_le ℓ p c S hS1
      have hJ : wtMax ℓ p c * ∑ J ∈ range (p + 1),
          (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) ≤
          (p + 1) * (Cs * F * V) := by
        rw [Finset.mul_sum]
        calc ∑ J ∈ range (p + 1), wtMax ℓ p c *
              ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)))
            ≤ ∑ J ∈ range (p + 1), Cs * F * V :=
              Finset.sum_le_sum fun J hJ => hCs ℓ p c J hpℓ hcp
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ))
          _ = (p + 1) * (Cs * F * V) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h
          ≤ wtMax ℓ p c * ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), ‖gridT ℓ M h‖ := hfw
        _ ≤ wtMax ℓ p c * ∑ J ∈ range (p + 1),
              (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) :=
            mul_le_mul_of_nonneg_left (hlay.trans hnear) hwm0
        _ ≤ (p + 1) * (Cs * F * V) := hJ
        _ ≤ _ := le_add_of_nonneg_right hB0
    · -- large steps: the node
      have h2c : 2 * M ≤ 2 ^ c := hpM.trans (Nat.pow_le_pow_right (by norm_num) hcp)
      have hsub : S.filter (fun h => Nat.log 2 h = c) ⊆ Ico (2 ^ c) (2 ^ (c + 1)) := by
        intro h hh
        obtain ⟨hhS, hlog⟩ := Finset.mem_filter.mp hh
        have h1 := hS1 h hhS
        exact Finset.mem_Ico.mpr ⟨by rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega),
          by rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩
      have hnode := hCw ℓ M c hM hMℓ h2c hcℓ
      have hsum_le : ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), ‖gridT ℓ M h‖ ≤
          ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      have h9 := wtMax_mul_le ℓ p c M hM hpM'
      have hK0 : 0 ≤ Cw * ((ℓ : ℝ) + 1) ^ κ * R := by positivity
      calc ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h
          ≤ wtMax ℓ p c * (Cw * ((ℓ : ℝ) + 1) ^ κ * R * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M)) :=
            hfw.trans (mul_le_mul_of_nonneg_left (hsum_le.trans hnode) hwm0)
        _ = (Cw * ((ℓ : ℝ) + 1) ^ κ * R) *
              (wtMax ℓ p c * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M)) := by ring
        _ ≤ (Cw * ((ℓ : ℝ) + 1) ^ κ * R) * 9 := mul_le_mul_of_nonneg_left h9 hK0
        _ = 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R) := by ring
        _ ≤ _ := le_add_of_nonneg_left hA0
  have hstep3 : ∑ h ∈ S, f h ≤
      ℓ * ((p + 1) * (Cs * F * V) + 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ c ∈ range ℓ, ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), f h
        ≤ ∑ c ∈ range ℓ, ((p + 1) * (Cs * F * V) + 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R)) :=
          Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- collect
  have hL1 : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by have : (0 : ℝ) ≤ ℓ := by positivity
                                         linarith
  have hpL : (p : ℝ) + 1 ≤ (ℓ : ℝ) + 1 := by
    have : (p : ℝ) ≤ ℓ := by exact_mod_cast (show p ≤ ℓ by omega)
    linarith
  have hℓL : (ℓ : ℝ) ≤ (ℓ : ℝ) + 1 := by linarith
  have hpow : ((ℓ : ℝ) + 1) ^ (κ + 2) = ((ℓ : ℝ) + 1) ^ κ * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) := by
    rw [pow_add, pow_two]; ring
  have hk1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ κ := one_le_pow₀ hL1
  have hLL : (ℓ : ℝ) * ((p : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) ^ (κ + 2) := by
    rw [hpow]
    calc (ℓ : ℝ) * ((p : ℝ) + 1) ≤ ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) :=
          mul_le_mul hℓL hpL (by positivity) (by positivity)
      _ = 1 * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) := by ring
      _ ≤ ((ℓ : ℝ) + 1) ^ κ * ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) := by gcongr
  have hLk : (ℓ : ℝ) * ((ℓ : ℝ) + 1) ^ κ ≤ ((ℓ : ℝ) + 1) ^ (κ + 2) := by
    rw [hpow]
    calc (ℓ : ℝ) * ((ℓ : ℝ) + 1) ^ κ ≤ ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ^ κ * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hℓL (by positivity)
      _ ≤ ((ℓ : ℝ) + 1) * ((ℓ : ℝ) + 1) ^ κ * ((ℓ : ℝ) + 1) := by gcongr
      _ = _ := by ring
  have hFV : 0 ≤ F * V := by positivity
  calc ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h * ‖gridT ℓ M h‖
      = ∑ h ∈ (range Q).erase 0, f h := rfl
    _ ≤ 2 * ∑ h ∈ S, f h := hstep2
    _ ≤ 2 * (ℓ * ((p + 1) * (Cs * F * V) + 9 * (Cw * ((ℓ : ℝ) + 1) ^ κ * R))) := by gcongr
    _ = 2 * Cs * (F * V) * ((ℓ : ℝ) * ((p : ℝ) + 1)) +
          18 * Cw * R * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) ^ κ) := by ring
    _ ≤ 2 * Cs * (F * V) * ((ℓ : ℝ) + 1) ^ (κ + 2) + 18 * Cw * R * ((ℓ : ℝ) + 1) ^ (κ + 2) := by
        gcongr
    _ ≤ (2 * Cs + 18 * Cw) * ((ℓ : ℝ) + 1) ^ (κ + 2) * (F * V + R) := by
        have a1 : 0 ≤ 18 * Cw * F * V * ((ℓ : ℝ) + 1) ^ (κ + 2) := by positivity
        have a2 : 0 ≤ 2 * Cs * R * ((ℓ : ℝ) + 1) ^ (κ + 2) := by positivity
        nlinarith

open Classical in
/-- **The count below the cells, from any dyadic bound `B`.**  For `16 M² ≤ 2^ℓ`:
`#{D < M² : PrefixFree ℓ √D} ≤ C (ℓ+1)^(κ+2) (F M²/2^ℓ + B ℓ M)`. -/
theorem prefixFree_card_le_bound {B : ℕ → ℕ → ℝ} (hB0 : ∀ ℓ M, 0 ≤ B ℓ M) {κ : ℕ}
    (hW : SubCellBound B κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M : ℕ, 1 ≤ M → 16 * M ^ 2 ≤ 2 ^ ℓ →
      (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
        C * ((ℓ : ℝ) + 1) ^ (κ + 2) * ((Nat.fib (ℓ + 2) : ℝ) * M ^ 2 / 2 ^ ℓ +
          B ℓ M) := by
  obtain ⟨Cg, hCg0, hCg⟩ := weighted_le_of_bound hB0 hW
  refine ⟨8 + 16 * Cg, by positivity, fun ℓ M hM h16 => ?_⟩
  set p := Nat.log 2 M + 2 with hp
  have hl1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hl2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hpM : 2 * M ≤ 2 ^ p := by rw [hp, pow_succ]; omega
  have hpM' : 2 ^ p ≤ 4 * M := by rw [hp, pow_succ, pow_succ]; omega
  have h4p : 4 ^ p ≤ 16 * M ^ 2 := by
    rw [show 4 ^ p = (2 ^ p) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    nlinarith
  have hpℓ2 : 2 * p ≤ ℓ := by
    have : 2 ^ (2 * p) ≤ 2 ^ ℓ := by
      rw [pow_mul]; norm_num; omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hpℓ : p + 1 ≤ ℓ := by omega
  have hMℓ : M ^ 2 ≤ 2 ^ ℓ := by omega
  have hred := card_prefixFree_le_gridCount ℓ M (by
    have : 2 * M ≤ 2 ^ p := hpM
    have : 2 ^ p ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have hgrid := gridCount_le_phase ℓ M p hpM hpℓ
  have hw := hCg ℓ M p hM hMℓ hpM hpM' hpℓ2
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  have hpR : (2 : ℝ) ^ p ≤ 4 * M := by exact_mod_cast hpM'
  have h4pR : (4 : ℝ) ^ p ≤ 16 * (M : ℝ) ^ 2 := by exact_mod_cast h4p
  have hQ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hL1 : (1 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ (κ + 2) :=
    one_le_pow₀ (by have : (0 : ℝ) ≤ ℓ := by positivity
                    linarith)
  set Y : ℝ := F * (M : ℝ) ^ 2 / 2 ^ ℓ with hY
  have hY0 : 0 ≤ Y := by positivity
  set R : ℝ := B ℓ M with hR
  have hR0 : 0 ≤ R := hB0 ℓ M
  have hmain : 2 * 2 ^ p * (M : ℝ) * F / 2 ^ ℓ ≤ 8 * Y := by
    rw [hY, div_le_iff₀ hQ]
    rw [show 8 * (F * (M : ℝ) ^ 2 / 2 ^ ℓ) * 2 ^ ℓ = 8 * F * (M : ℝ) ^ 2 by field_simp]
    nlinarith [show (0 : ℝ) ≤ (M : ℝ) * F by positivity]
  have hFV : F * ((4 : ℝ) ^ p / 2 ^ ℓ) ≤ 16 * Y := by
    rw [hY, mul_div_assoc', div_le_iff₀ hQ]
    rw [show 16 * (F * (M : ℝ) ^ 2 / 2 ^ ℓ) * 2 ^ ℓ = F * (16 * (M : ℝ) ^ 2) by field_simp]
    exact mul_le_mul_of_nonneg_left h4pR hF0
  have hK := mul_nonneg hCg0 (le_trans zero_le_one hL1)
  calc (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ)
      ≤ gridCount ℓ M (2 * M) := by exact_mod_cast hred
    _ ≤ 2 * 2 ^ p * M * F / 2 ^ ℓ + Cg * ((ℓ : ℝ) + 1) ^ (κ + 2) *
          (F * ((4 : ℝ) ^ p / 2 ^ ℓ) + R) := hgrid.trans (add_le_add le_rfl hw)
    _ ≤ 8 * Y + Cg * ((ℓ : ℝ) + 1) ^ (κ + 2) * (16 * Y + R) := by gcongr
    _ ≤ (8 + 16 * Cg) * ((ℓ : ℝ) + 1) ^ (κ + 2) * (Y + R) := by
        have a1 : 0 ≤ Y * (((ℓ : ℝ) + 1) ^ (κ + 2) - 1) := mul_nonneg hY0 (by linarith)
        have a2 : 0 ≤ Cg * ((ℓ : ℝ) + 1) ^ (κ + 2) * R := by positivity
        have a3 : 0 ≤ R * ((ℓ : ℝ) + 1) ^ (κ + 2) := by positivity
        nlinarith


/-! ### Comparisons -/

open Real in
/-- `φ³ ≥ 4`. -/
lemma four_le_goldenRatio_cube : (4 : ℝ) ≤ goldenRatio ^ 3 := by
  have h := goldenRatio_ge_16
  nlinarith [h, mul_le_mul h h (by norm_num) (by linarith)]

open Real in
/-- On `M² ≤ 2^ℓ`: `√(F M) ≤ F^(7/8)`. -/
lemma sqrt_FM_le (ℓ M : ℕ) (hMℓ : M ^ 2 ≤ 2 ^ ℓ) :
    Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * M) ≤ (Nat.fib (ℓ + 2) : ℝ) ^ (1 - 1 / 8 : ℝ) := by
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hφF : goldenRatio ^ ℓ ≤ F := goldenRatio_pow_le_fib ℓ
  have hF1 : 1 ≤ F := le_trans (one_le_pow₀ one_lt_goldenRatio.le) hφF
  have hF0 : 0 ≤ F := by linarith
  have hM4 : (M : ℝ) ^ 4 ≤ F ^ 3 := by
    have h1 : ((M ^ 2 : ℕ) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hMℓ
    push_cast at h1
    have h2 : (M : ℝ) ^ 4 ≤ ((2 : ℝ) ^ ℓ) ^ 2 := by
      rw [show (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((2 : ℝ) ^ ℓ) ^ 2 ≤ (goldenRatio ^ 3) ^ ℓ := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num; exact four_le_goldenRatio_cube) ℓ
    have h4 : (goldenRatio ^ 3) ^ ℓ ≤ F ^ 3 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hφF 3
    linarith
  have hlhs : 0 ≤ Real.sqrt (F * M) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ F ^ (1 - 1 / 8 : ℝ) := Real.rpow_nonneg hF0 _
  have e1 : (Real.sqrt (F * M)) ^ 8 = (F * M) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  have e2 : (F ^ (1 - 1 / 8 : ℝ)) ^ 8 = F ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
    norm_num
  have h8 : (Real.sqrt (F * M)) ^ 8 ≤ (F ^ (1 - 1 / 8 : ℝ)) ^ 8 := by
    rw [e1, e2, mul_pow]
    calc F ^ 4 * (M : ℝ) ^ 4 ≤ F ^ 4 * F ^ 3 := by gcongr
      _ = F ^ 7 := by ring
  exact (pow_le_pow_iff_left₀ hlhs hrhs (by norm_num)).mp h8

/-- **Square-root cancellation gives a power saving `1/8`.** -/
theorem subCellWeylPow_of_subCellWeyl {κ : ℕ} (hW : SubCellWeyl κ) :
    SubCellWeylPow (1 / 8) κ :=
  subCellBound_mono 1 zero_le_one (fun ℓ M _ hMℓ => by rw [one_mul]; exact sqrt_FM_le ℓ M hMℓ)
    ((subCellWeyl_iff κ).mp hW)

/-- A larger saving implies a smaller one. -/
theorem subCellWeylPow_anti {η η' : ℝ} (hη : η' ≤ η) {κ : ℕ} (hW : SubCellWeylPow η κ) :
    SubCellWeylPow η' κ :=
  subCellBound_mono 1 zero_le_one (fun ℓ _ _ _ => by
    rw [one_mul]
    have hF1 : (1 : ℝ) ≤ (Nat.fib (ℓ + 2) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.fib_pos.mpr (by omega))
    exact Real.rpow_le_rpow_of_exponent_le hF1 (by linarith)) hW

/-- `SubCellWeyl` gives the power-saving node at `η = 1/20`. -/
theorem subCellWeylPow_twentieth_of_subCellWeyl {κ : ℕ} (hW : SubCellWeyl κ) :
    SubCellWeylPow (1 / 20) κ :=
  subCellWeylPow_anti (by norm_num) (subCellWeylPow_of_subCellWeyl hW)


end NormalNumbers.BorelClass.SubCellPow
