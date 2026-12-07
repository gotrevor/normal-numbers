/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SubCell

/-!
# Below the cells, phases kept: the node `SubCellWeyl` and what it buys

Lane D, lap 5.

`SubCell.gridErr_floor` shows that `FareyCell.gridCount_le`, which bounds each grid exponential
sum by the absolute values of its `k`-terms, cannot pass depth `log₂ X`.  Here the phases are kept.
The grid sum of step `h` is
`gridT ℓ M h = ∑_{k ∈ F} e(h A_k / Q) ∑_{m < M} e(-2hkm/Q)`, `A_k = ((-k²) mod Q²)/Q`,
i.e. `∑_{(k,m)} e(h y_{k,m}/Q)` over the grid residues `y = (A_k - 2km) mod Q`
(`gridCount_le_phase`).

* Steps `h < 2M` (relative to `Q`) are harmless: the absolute-value route bounds them by
  `C F 4^p/2^ℓ`, the size of the main term (`dyadic_term_small`).
* Steps `h ≥ 2M` need cancellation.  The node `SubCellWeyl κ` asks, on each dyadic range
  `[2^c, 2^(c+1))` with `2^c ≥ 2M`, for square-root cancellation `√(F M)` per step, with a
  slack `Q/M` on the low ranges.
* Edge (`deepPrefixNonsquare_of_subCellWeyl`): `SubCellWeyl κ` (any `κ`) gives
  `DeepPrefixNonsquare (⌊1.1 log₂ X⌋) (67/100)`, below both the proved `7/10` at depth `log₂ X`
  (`FareyCell.deepPrefixNonsquare_log_seven_tenths`) and `log₂ φ ≈ 0.694`.
-/

namespace NormalNumbers.BorelClass.SubCellWeyl

open Finset NormalNumbers NormalNumbers.BorelClass.SqrtBlock NormalNumbers.BorelClass.CellSieve
  NormalNumbers.BorelClass.BlockDiscrepancy NormalNumbers.BorelClass.FibbinaryGeom
  NormalNumbers.BorelClass.FareyCell NormalNumbers.BorelClass.FareyLower
  NormalNumbers.BorelClass.SubCell

/-- The grid exponential sum of step `h`, phases kept:
`∑_{k ∈ F} e(h A_k/Q) ∑_{m<M} e(-2hkm/Q)`, `Q = 2^ℓ`. -/
noncomputable def gridT (ℓ M h : ℕ) : ℂ :=
  ∑ k ∈ freeWords ℓ, ee ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ)) *
    ∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))

/-- **Open node (conjectural): square-root cancellation of the grid sums, on average over
dyadic step ranges.**  For `M² ≤ Q = 2^ℓ` and every dyadic range `[2^c, 2^(c+1))` with
`2M ≤ 2^c < Q`:
`∑_{h ∈ [2^c, 2^(c+1))} ‖gridT ℓ M h‖ ≤ C (ℓ+1)^κ √(F M) (2^c + Q/M)`, `F = fib (ℓ+2)`.

Read it as: the mean of `|gridT|` over the range is `≲ √(F M)` (random walk of the `F M` grid
points), except on ranges below `Q/M`, where the whole range may carry `≲ (Q/M) √(F M)`.

Evidence (`experiments/borel_class/subcell_dyadic_probe.js`, `_run.txt`, exact integer phases,
lap 5, 2026-12-05).  `R_c = mean_{h ~ 2^c} |gridT|/√(F M)`, 27 pairs `(ℓ, M)` with
`ℓ = 12 … 22`, `Q/M² = 1 … 262144`, every `c` with `2M ≤ 2^c < Q`:
* `R_c = 0.85 … 1.12` whenever `2^c ≥ Q/M`, and on all ranges when `Q/M² ≤ 4`.  A complex
  random walk would give `√π/2 ≈ 0.886`.
* On the low ranges `R_c ≈ √2 (Q/(2^c M))^(0.35)` (largest: `45` at `ℓ = 22`, `M = 4`, `c = 3`),
  i.e. `2^c R_c ≤ 2 Q/M` there.  This is cluster mass, explained by a heuristic: for `h ~ 2^c`
  the `k` with `‖2hk/Q‖ < 1/M` sit in `2h` clusters of width `Q/(hM)` around `jQ/(2h)`.  Inside a
  cluster the phase `e(-h k²/Q²)` is constant (`≈ e(-j²/(4h))`).  A cluster's mass is the
  fibbinary measure of a ball, whose correlation dimension is `log₂ φ`.  Random signs between
  clusters give `|gridT| ≈ √(2F) M^(1/2) (Q/(hM))^(log₂ φ / 2) / …`, i.e.
  `R_c ≈ √2 (Q/(2^c M))^0.347`.
* The naive form without the slack `Q/M` (`R_c ≤ C (ℓ+1)^κ`) is refuted numerically by these
  low ranges: at fixed `M` the bottom `R_c` grows like `Q^0.35`.
* Control (fails as it must): dropping the phase `e(h A_k/Q)` gives `R0_c ≈ √(F/M)`, from `4`
  to `122`; that is `SubCell.gridErr_floor`'s regime.
Mechanism for a proof: none known.  The `L²` (large sieve) route needs the pair correlation of the
grid residues `y_{k,m}` at scale `Q/H` to an error `F M` (an asymptotic, not an upper bound,
since the `h = 0` mass `(F M)²` must cancel); an upper bound alone proves the node only for
`Q ≥ M^6.5`.  The `k`-sum is a quadratic Weyl sum over a digitally restricted set
(Mauduit–Rivat type). -/
def SubCellWeyl (κ : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M c : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → 2 * M ≤ 2 ^ c → c < ℓ →
    ∑ h ∈ Ico (2 ^ c) (2 ^ (c + 1)), ‖gridT ℓ M h‖ ≤
      C * ((ℓ : ℝ) + 1) ^ κ * Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * M) *
        ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M)

/-! ### Elementary facts about `gridT` -/

lemma norm_gridT_le (ℓ M h : ℕ) :
    ‖gridT ℓ M h‖ ≤
      ∑ k ∈ freeWords ℓ, ‖∑ m ∈ range M, ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))‖ := by
  unfold gridT
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  rw [norm_mul, norm_ee, one_mul]

/-- `gridT` at `Q - h` is the conjugate of `gridT` at `h` (the offsets `A_k` are integers). -/
lemma gridT_reflect (ℓ M h : ℕ) (hh : h ≤ 2 ^ ℓ) :
    gridT ℓ M (2 ^ ℓ - h) = (starRingEnd ℂ) (gridT ℓ M h) := by
  unfold gridT
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_sum]
  have hQ : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hcast : (((2 ^ ℓ - h : ℕ)) : ℝ) = (2 : ℝ) ^ ℓ - h := by
    rw [Nat.cast_sub hh]; push_cast; ring
  have hQc : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by push_cast; ring
  have e1 : ee (((2 ^ ℓ - h : ℕ) : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ)) =
      (starRingEnd ℂ) (ee ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ))) := by
    rw [← ee_neg]
    have e : ((2 ^ ℓ - h : ℕ) : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ) =
        -((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ)) + ((gridA (2 ^ ℓ) k : ℤ) : ℝ) := by
      rw [hcast, hQc]; field_simp; ring
    rw [e, ee_add, ee_intCast, mul_one]
  have e2 : ∀ m : ℕ, ee (-((2 * (2 ^ ℓ - h) * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) =
      (starRingEnd ℂ) (ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ))) := by
    intro m
    rw [← ee_neg]
    have e : -((2 * (2 ^ ℓ - h) * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ) + ((2 * k * m : ℕ) : ℝ) =
        -(-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) := by
      rw [Nat.cast_mul, Nat.cast_mul, hcast, hQc]; push_cast; field_simp; ring
    rw [← e, ee_add, ee_natCast, mul_one]
  rw [e1, Finset.sum_congr rfl fun m _ => e2 m]

lemma norm_gridT_reflect (ℓ M h : ℕ) (hh : h ≤ 2 ^ ℓ) :
    ‖gridT ℓ M (2 ^ ℓ - h)‖ = ‖gridT ℓ M h‖ := by
  rw [gridT_reflect ℓ M h hh, Complex.norm_conj]

/-! ### The trapezoid majorant with the phases kept -/

/-- **`FareyCell.gridCount_le` with the phases kept.**  Same majorant, but the grid sum of step
`h` enters through its modulus `‖gridT ℓ M h‖`, not through `∑_k |G_M(2hk/Q)|`. -/
theorem gridCount_le_phase (ℓ M p : ℕ) (hp : 2 * M ≤ 2 ^ p) (hpℓ : p + 1 ≤ ℓ) :
    (gridCount ℓ M (2 * M) : ℝ) ≤ 2 * 2 ^ p * M * Nat.fib (ℓ + 2) / 2 ^ ℓ +
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h * ‖gridT ℓ M h‖ := by
  classical
  have hpℓ' : p ≤ ℓ := by omega
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨Qc, hQc⟩ : ∃ Qc, Qc = 2 ^ (ℓ - p) := ⟨_, rfl⟩
  have hRQ : Qc * P = 2 ^ ℓ := by rw [hQc, hP, ← pow_add]; congr 1; omega
  have hP0 : 0 < P := by rw [hP]; positivity
  have hQc0 : 0 < Qc := by rw [hQc]; positivity
  have hR0 : 0 < Qc * P := Nat.mul_pos hQc0 hP0
  have hQZ : (0 : ℤ) < 2 ^ ℓ := by positivity
  obtain ⟨y, hy⟩ : ∃ y : ℕ × ℕ → ℕ,
      y = fun a => ((gridA (2 ^ ℓ) a.1 - 2 * a.1 * a.2) % (2 ^ ℓ : ℤ)).toNat := ⟨_, rfl⟩
  have h1 : gridCount ℓ M (2 * M) ≤
      ((freeWords ℓ ×ˢ range M).filter fun a => y a / P = 0).card := by
    unfold gridCount
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨haA, hay⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haA, Nat.div_eq_of_lt ?_⟩
    have h0 := Int.emod_nonneg (gridA (2 ^ ℓ) a.1 - 2 * a.1 * a.2) hQZ.ne'
    rw [hy]
    dsimp only
    have : (2 * M : ℕ) ≤ P := by rw [hP]; exact hp
    omega
  have h2 := card_cell_le_smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P 0 hP0 hP0
  have h3 := smooth_fourier (freeWords ℓ ×ˢ range M) y Qc P P (P + P) hQc0 hP0 (P : ℤ) 0
  have h3' : ((smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) : ℂ) =
      ∑ h ∈ range (Qc * P), coef (Qc * P) P (P + P) (P : ℤ) h *
        TT (freeWords ℓ ×ˢ range M) y (Qc * P) h := by
    rw [h3]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [coef, Nat.cast_zero, mul_zero, zero_div, neg_zero, ee_zero, mul_one]
  have hT0 : TT (freeWords ℓ ×ˢ range M) y (Qc * P) 0 = ((freeWords ℓ ×ˢ range M).card : ℂ) := by
    simp [TT, ee_zero]
  have hc0 : coef (Qc * P) P (P + P) (P : ℤ) 0 = ((P + P : ℕ) : ℂ) / (Qc * P : ℕ) :=
    coef_zero (Qc * P) P (P + P) hR0 hP0 _
  have hsplit := Finset.add_sum_erase (range (Qc * P))
    (fun h => coef (Qc * P) P (P + P) (P : ℤ) h * TT (freeWords ℓ ×ˢ range M) y (Qc * P) h)
    (Finset.mem_range.mpr hR0)
  have hre : (smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) ≤
      ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) +
        ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ *
          ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ := by
    have e1 : (smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 : ℝ) =
        (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ) +
          ∑ h ∈ (range (Qc * P)).erase 0, coef (Qc * P) P (P + P) (P : ℤ) h *
            TT (freeWords ℓ ×ˢ range M) y (Qc * P) h).re := by
      rw [← hc0, ← hT0]
      rw [hsplit, ← h3', Complex.ofReal_re]
    rw [e1, Complex.add_re]
    have e2 : (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ)).re =
        ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) := by
      rw [show (((P + P : ℕ) : ℂ) / (Qc * P : ℕ) * ((freeWords ℓ ×ˢ range M).card : ℂ)) =
        ((((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) : ℝ) : ℂ) by
          push_cast; ring]
      exact Complex.ofReal_re _
    rw [e2]
    refine add_le_add le_rfl ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun h _ => le_of_eq (norm_mul _ _))))
  have hAcard : ((freeWords ℓ ×ˢ range M).card : ℝ) = Nat.fib (ℓ + 2) * M := by
    rw [Finset.card_product, card_freeWords, card_range]; push_cast; ring
  have hRR : ((Qc * P : ℕ) : ℝ) = 2 ^ ℓ := by rw [hRQ]; push_cast; ring
  have hcw : ∀ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ ≤ wt ℓ p h := by
    intro h hh
    obtain ⟨hh0, hhR⟩ := Finset.mem_erase.mp hh
    have hb := norm_coef_le Qc P P (P + P) hQc0 hP0 hP0 (by omega) (P : ℤ) h
      (Nat.pos_of_ne_zero hh0) (Finset.mem_range.mp hhR)
    unfold wt
    have e1 : (2 : ℝ) / (Qc : ℝ) = 2 * 2 ^ p / (2 : ℝ) ^ ℓ := by
      rw [hQc, show (2 : ℝ) ^ ℓ = 2 ^ (ℓ - p) * 2 ^ p by rw [← pow_add]; congr 1; omega]
      push_cast
      field_simp
    have hmin : min h (Qc * P - h) = min h (2 ^ ℓ - h) := by rw [hRQ]
    have e2 : ((Qc * P : ℕ) : ℝ) / (4 * (P : ℝ) * ((min h (Qc * P - h) : ℕ) : ℝ) ^ 2) =
        (2 : ℝ) ^ ℓ / (4 * 2 ^ p * ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2) := by
      rw [hmin, hRR, hP]; push_cast; ring
    exact le_min ((hb.1.trans (min_le_left _ _)).trans_eq e1) (hb.2.trans_eq e2)
  -- the exponential sums of the grid, phases kept
  have hTe : ∀ h, ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ = ‖gridT ℓ M h‖ := by
    intro h
    unfold TT gridT
    rw [Finset.sum_product]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : ∀ m ∈ range M, ee ((h : ℝ) * y (k, m) / (Qc * P : ℕ)) =
        ee ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ)) *
          ee (-((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) := by
      intro m _
      rw [← ee_add]
      obtain ⟨z, hz⟩ : ∃ z : ℤ, z = gridA (2 ^ ℓ) k - 2 * k * m := ⟨_, rfl⟩
      have hzmod := Int.emod_add_mul_ediv z (2 ^ ℓ)
      have hy' : ((y (k, m) : ℕ) : ℤ) = z % 2 ^ ℓ := by
        rw [hy, hz]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ.ne')
      have hyR : ((y (k, m) : ℕ) : ℝ) = (z : ℝ) - 2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ) := by
        have : ((y (k, m) : ℕ) : ℤ) = z - 2 ^ ℓ * (z / 2 ^ ℓ) := by rw [hy']; linarith
        exact_mod_cast this
      have hzR : (z : ℝ) = (gridA (2 ^ ℓ) k : ℝ) - 2 * k * m := by rw [hz]; push_cast; ring
      rw [hyR, hRR, hzR]
      have e : (h : ℝ) * (((gridA (2 ^ ℓ) k : ℝ) - 2 * k * m) - 2 ^ ℓ * ((z / 2 ^ ℓ : ℤ) : ℝ)) / 2 ^ ℓ =
          ((h : ℝ) * gridA (2 ^ ℓ) k / (2 ^ ℓ : ℕ) + -((2 * h * k : ℕ) : ℝ) * m / (2 ^ ℓ : ℕ)) +
            ((-((h : ℤ) * (z / 2 ^ ℓ))) : ℤ) := by
        push_cast; field_simp; ring
      rw [e, ee_add, ee_intCast, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hfinal : ((P + P : ℕ) : ℝ) * (freeWords ℓ ×ˢ range M).card / (Qc * P : ℕ) =
      2 * 2 ^ p * M * Nat.fib (ℓ + 2) / 2 ^ ℓ := by
    rw [hAcard, hRR, hP]; push_cast; ring
  have hsum : ∑ h ∈ (range (Qc * P)).erase 0, ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ *
        ‖TT (freeWords ℓ ×ˢ range M) y (Qc * P) h‖ ≤
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h * ‖gridT ℓ M h‖ := by
    have hrange : (range (Qc * P)).erase 0 = (range (2 ^ ℓ)).erase 0 := by rw [hRQ]
    rw [hrange]
    have hcw' : ∀ h ∈ (range (2 ^ ℓ)).erase 0,
        ‖coef (Qc * P) P (P + P) (P : ℤ) h‖ ≤ wt ℓ p h := fun h hh => hcw h (hrange ▸ hh)
    exact Finset.sum_le_sum fun h hh => by
      rw [hTe h]
      exact mul_le_mul_of_nonneg_right (hcw' h hh) (norm_nonneg _)
  calc (gridCount ℓ M (2 * M) : ℝ)
      ≤ ((freeWords ℓ ×ˢ range M).filter fun a => y a / P = 0).card := by exact_mod_cast h1
    _ ≤ smooth (freeWords ℓ ×ˢ range M) y (Qc * P) P P (P + P) P 0 := h2
    _ ≤ _ := hre
    _ ≤ _ := by rw [hfinal]; exact add_le_add le_rfl hsum

/-! ### Small steps: the absolute-value route costs only the main term -/

open Real in
/-- **Small steps.**  For `2^(c+1) ≤ 2^p` (steps below `P ≈ 2M`) and `2p ≤ ℓ`, each dyadic term
of `FareyCell.gridErr_le_nearPairs` costs at most `C F 4^p / 2^ℓ`, the size of the main term:
the floor `F` of `FareyCell.dyadic_term_le` comes only from steps `≥ M`. -/
theorem dyadic_term_small : ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ p c J : ℕ, 2 * p ≤ ℓ → c + 1 ≤ p → J ≤ p →
    wtMax ℓ p c * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1))) ≤
      C * Nat.fib (ℓ + 2) * ((4 : ℝ) ^ p / 2 ^ ℓ) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := nearPairs_le
  refine ⟨4 * C₀, by positivity, fun ℓ p c J hpℓ hcp hJp => ?_⟩
  have hJ' : min J (ℓ - c - 1) = J := min_eq_left (by omega)
  rw [hJ']
  have hN := hC₀ ℓ (c + 1) J (by omega)
  set F : ℝ := (Nat.fib (ℓ + 2) : ℝ) with hF
  have hF0 : 0 ≤ F := by positivity
  have hW : wtMax ℓ p c ≤ 2 * 2 ^ p / (2 : ℝ) ^ ℓ := min_le_left _ _
  have hW0 : 0 ≤ wtMax ℓ p c := by unfold wtMax; exact le_min (by positivity) (by positivity)
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have h1 : (2 : ℝ) ^ J * (goldenRatio ^ (c + 1) / goldenRatio ^ J) ≤ 2 ^ p := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have := phi_two_le (a := c + 1) (b := J) (c := J) (d := p) hJp (by omega)
    linarith
  have h2 : (2 : ℝ) ^ J * (2 ^ (c + 1) / 2 ^ J) ≤ 2 ^ p := by
    rw [mul_div_cancel₀ _ (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hcp
  have e4 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  calc wtMax ℓ p c * ((2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) J)
      ≤ (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ J * (C₀ * F * (goldenRatio ^ (c + 1) /
          goldenRatio ^ J + 2 ^ (c + 1) / 2 ^ J))) := by
        gcongr
    _ = (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * (C₀ * F) * ((2 : ℝ) ^ J * (goldenRatio ^ (c + 1) /
          goldenRatio ^ J) + (2 : ℝ) ^ J * (2 ^ (c + 1) / 2 ^ J)) := by ring
    _ ≤ (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * (C₀ * F) * (2 ^ p + 2 ^ p) := by gcongr
    _ = 4 * C₀ * F * ((4 : ℝ) ^ p / 2 ^ ℓ) := by rw [e4]; ring

/-! ### The weighted sum, split at `2M` -/

/-- The layer sums of the steps of one dyadic range, through the near pairs (the inner step of
`FareyCell.gridErr_le_nearPairs`). -/
lemma fiber_layer_le (ℓ p c : ℕ) (S : Finset ℕ) (hS : ∀ h ∈ S, 1 ≤ h) :
    ∑ h ∈ S.filter (fun h => Nat.log 2 h = c), layer ℓ p h ≤
      ∑ J ∈ range (p + 1), (2 : ℝ) ^ J * nearPairs ℓ (2 ^ (c + 1)) (min J (ℓ - c - 1)) := by
  classical
  unfold layer
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hinj : (∑ h ∈ S.filter (fun h => Nat.log 2 h = c),
      (((freeWords ℓ).filter fun k => dist0 (2 ^ ℓ) (2 * h * k) * 2 ^ J ≤ 2 ^ ℓ).card : ℝ))
      ≤ nearPairs ℓ (2 ^ (c + 1)) J := by
    rw [← Nat.cast_sum]
    norm_cast
    rw [← Finset.card_sigma]
    unfold nearPairs
    refine Finset.card_le_card_of_injOn (fun x => (2 * x.1, x.2)) ?_ ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hxS, hlog⟩ := Finset.mem_filter.mp hx1
      obtain ⟨hxF, hxd⟩ := Finset.mem_filter.mp hx2
      have hx0 : x.1 ≠ 0 := by have := hS x.1 hxS; omega
      have h2c : 2 ^ c ≤ x.1 := by rw [← hlog]; exact Nat.pow_log_le_self 2 hx0
      have h2c' : x.1 < 2 ^ (c + 1) := by
        rw [← hlog]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have p1 : 2 ^ (c + 1) = 2 ^ c * 2 := pow_succ 2 c
      have p2 : 2 ^ (c + 1 + 1) = 2 ^ (c + 1) * 2 := pow_succ 2 (c + 1)
      show (2 * x.1, x.2) ∈ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
        ⟨by omega, by omega⟩, hxF⟩, ?_⟩
      exact hxd
    · intro x _ x' _ h
      simp only [Prod.mk.injEq] at h
      exact Sigma.ext (by omega) (heq_of_eq h.2)
  refine hinj.trans ?_
  exact_mod_cast nearPairs_mono ℓ (2 ^ (c + 1)) (min_le_left J (ℓ - c - 1))

/-- The weight of a step of the dyadic range `c` (with `h ≤ Q/2`) is at most `wtMax ℓ p c`. -/
lemma wt_le_wtMax (ℓ p c h : ℕ) (hh1 : 1 ≤ h) (hhQ : h ≤ 2 ^ ℓ / 2) (hlog : Nat.log 2 h = c) :
    wt ℓ p h ≤ wtMax ℓ p c := by
  have h2c : 2 ^ c ≤ h := by rw [← hlog]; exact Nat.pow_log_le_self 2 (by omega)
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0; simp at hhQ; omega
    · exact h0
  have hQ2 : 2 ^ ℓ / 2 * 2 = 2 ^ ℓ := Nat.div_mul_cancel (dvd_pow_self 2 (by omega))
  have hd : 2 ^ c ≤ min h (2 ^ ℓ - h) := le_min h2c (by omega)
  unfold wt wtMax
  refine min_le_min le_rfl ?_
  have hd' : (4 : ℝ) ^ c ≤ ((min h (2 ^ ℓ - h) : ℕ) : ℝ) ^ 2 := by
    have e4 : (4 : ℝ) ^ c = ((2 ^ c : ℕ) : ℝ) ^ 2 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e4]
    have hdR : ((2 ^ c : ℕ) : ℝ) ≤ ((min h (2 ^ ℓ - h) : ℕ) : ℝ) := by exact_mod_cast hd
    gcongr
  gcongr

/-- `wtMax · (2^c + Q/M) ≤ 9` when `2^p ≤ 4M`. -/
lemma wtMax_mul_le (ℓ p c M : ℕ) (hM : 1 ≤ M) (hpM : 2 ^ p ≤ 4 * M) :
    wtMax ℓ p c * ((2 : ℝ) ^ c + (2 : ℝ) ^ ℓ / M) ≤ 9 := by
  have hW1 : wtMax ℓ p c ≤ 2 * 2 ^ p / (2 : ℝ) ^ ℓ := min_le_left _ _
  have hW2 : wtMax ℓ p c ≤ (2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c) := min_le_right _ _
  have hW0 : 0 ≤ wtMax ℓ p c := by unfold wtMax; exact le_min (by positivity) (by positivity)
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpR : (2 : ℝ) ^ p ≤ 4 * M := by exact_mod_cast hpM
  have hQ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hC : (0 : ℝ) < 2 ^ c := by positivity
  -- `wtMax · 2^c ≤ 1`: the geometric mean of the two bounds
  have hA : wtMax ℓ p c * 2 ^ c ≤ 1 := by
    have e4 : (4 : ℝ) ^ c = 2 ^ c * 2 ^ c := by rw [← mul_pow]; norm_num
    have hsq : (wtMax ℓ p c * 2 ^ c) ^ 2 ≤ 1 := by
      have hprod : wtMax ℓ p c * wtMax ℓ p c ≤
          (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c)) :=
        mul_le_mul hW1 hW2 hW0 (by positivity)
      have e : (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ / (4 * 2 ^ p * 4 ^ c)) =
          1 / (2 * (2 ^ c * 2 ^ c)) := by rw [e4]; field_simp; ring
      rw [e] at hprod
      have : (wtMax ℓ p c * 2 ^ c) ^ 2 = wtMax ℓ p c * wtMax ℓ p c * (2 ^ c * 2 ^ c) := by ring
      rw [this]
      calc wtMax ℓ p c * wtMax ℓ p c * (2 ^ c * 2 ^ c)
          ≤ 1 / (2 * (2 ^ c * 2 ^ c)) * (2 ^ c * 2 ^ c) := by gcongr
        _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; nlinarith
    nlinarith [sq_nonneg (wtMax ℓ p c * 2 ^ c - 1), mul_nonneg hW0 hC.le]
  have hB : wtMax ℓ p c * ((2 : ℝ) ^ ℓ / M) ≤ 8 := by
    calc wtMax ℓ p c * ((2 : ℝ) ^ ℓ / M) ≤ (2 * 2 ^ p / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ / M) := by
          gcongr
      _ = 2 * 2 ^ p / M := by field_simp
      _ ≤ 8 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [mul_add]; linarith

/-- **The weighted sum, from the node.**  Steps below `2^p ≈ 2M` by the absolute-value route
(`dyadic_term_small`), steps above by `SubCellWeyl`. -/
theorem weighted_le_of_subCellWeyl {κ : ℕ} (hW : SubCellWeyl κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M p : ℕ, 1 ≤ M → M ^ 2 ≤ 2 ^ ℓ → 2 * M ≤ 2 ^ p → 2 ^ p ≤ 4 * M →
      2 * p ≤ ℓ →
      ∑ h ∈ (range (2 ^ ℓ)).erase 0, wt ℓ p h * ‖gridT ℓ M h‖ ≤
        C * ((ℓ : ℝ) + 1) ^ (κ + 2) * ((Nat.fib (ℓ + 2) : ℝ) * ((4 : ℝ) ^ p / 2 ^ ℓ) +
          Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * M)) := by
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
  set R : ℝ := Real.sqrt (F * M) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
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

/-! ### The count and the edge -/

open Classical in
/-- **The count below the cells, from the node.**  For `16 M² ≤ 2^ℓ`:
`#{D < M² : PrefixFree ℓ √D} ≤ C (ℓ+1)^(κ+2) (F M²/2^ℓ + √(F M))`. -/
theorem prefixFree_card_le_weyl {κ : ℕ} (hW : SubCellWeyl κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ M : ℕ, 1 ≤ M → 16 * M ^ 2 ≤ 2 ^ ℓ →
      (((range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D)).card : ℝ) ≤
        C * ((ℓ : ℝ) + 1) ^ (κ + 2) * ((Nat.fib (ℓ + 2) : ℝ) * M ^ 2 / 2 ^ ℓ +
          Real.sqrt ((Nat.fib (ℓ + 2) : ℝ) * M)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := weighted_le_of_subCellWeyl hW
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
  set R : ℝ := Real.sqrt (F * M) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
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

/-- `(n+1)^j ≤ K rⁿ` for any `r > 1`. -/
lemma pow_le_const_mul_pow (j : ℕ) (r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ j ≤ K * r ^ n := by
  obtain ⟨B, hB⟩ :=
    (tendsto_pow_const_div_const_pow_of_one_lt j hr).isBoundedUnder_le.bddAbove_range
  have hB0 : 0 ≤ B := by
    have := hB ⟨1, rfl⟩; simp at this
    exact le_trans (by positivity) this
  refine ⟨2 ^ j * B + 1, by positivity, fun n => ?_⟩
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hr.le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : (0 : ℝ) ≤ 2 ^ j * B := by positivity
    simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
    linarith
  · have hb : (n : ℝ) ^ j / r ^ n ≤ B := hB ⟨n, rfl⟩
    rw [div_le_iff₀ (by positivity)] at hb
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ((n : ℝ) + 1) ^ j ≤ (2 * n) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
    rw [mul_pow] at h2
    nlinarith [show (0 : ℝ) ≤ 2 ^ j by positivity]

/-- Exponent bookkeeping for the edge. -/
lemma aux_pow_eq (a r : ℝ) (n : ℕ) :
    (2 : ℝ) ^ 100 * 2 ^ (100 * n) * (a ^ (110 * n) / 2 ^ (110 * n)) * r ^ n =
      2 ^ 100 * (a ^ 110 * r / 2 ^ 10) ^ n := by
  have h1 : (a ^ 110 * r / 2 ^ 10) ^ n = a ^ (110 * n) * r ^ n / 2 ^ (10 * n) := by
    rw [div_pow, mul_pow, pow_mul, pow_mul]
  have h2 : (2 : ℝ) ^ (110 * n) = 2 ^ (100 * n) * 2 ^ (10 * n) := by
    rw [← pow_add]; congr 1; ring
  rw [h1, h2]
  field_simp

set_option maxHeartbeats 2000000 in
open Real in
/-- **The edge.**  `SubCellWeyl κ` (any `κ`) gives: all but `O(X^(67/100))` of the non-square
`D < X` have `11` in the first `⌊1.1 log₂ X⌋` binary digits of `√D`.  Random model at that depth:
`X^(1 - 1.1 (1 - log₂ φ)) = X^0.664`; the error term `√(F M)` is `X^0.632`.  Proved without the
node at this depth: only `7/10` (fewer digits, `FareyCell.deepPrefixNonsquare_log_seven_tenths`).
Certificates: `φ^110 · 1.01 ≤ 2^77` (main term, `2^100n · (φ/2)^110n`) and
`φ^110 · 2^50 · 1.01 ≤ 2^134` (the square of the error term). -/
theorem deepPrefixNonsquare_of_subCellWeyl {κ : ℕ} (hW : SubCellWeyl κ) :
    DeepPrefixNonsquare (fun X => Nat.log 2 X * 11 / 10) (67 / 100) := by
  classical
  obtain ⟨Cc, hCc0, hCc⟩ := prefixFree_card_le_weyl hW
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 101 / 100 := ⟨_, rfl⟩
  obtain ⟨K, hK0, hK⟩ := pow_le_const_mul_pow (κ + 2) r (by rw [hr]; norm_num)
  have hφ0 : 0 < goldenRatio := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hr0 : 0 ≤ r := by rw [hr]; norm_num
  have h162 : goldenRatio ^ 110 ≤ (1.62 : ℝ) ^ 110 :=
    pow_le_pow_left₀ hφ0.le goldenRatio_le_162 110
  have hcert1 : goldenRatio ^ 110 * r ≤ 2 ^ 77 := by
    have h2 : (1.62 : ℝ) ^ 110 * (101 / 100) ≤ 2 ^ 77 := by norm_num
    rw [hr]; nlinarith
  have hcert2 : goldenRatio ^ 110 * 2 ^ 50 * r ^ 2 ≤ 2 ^ 134 := by
    have h2 : (1.62 : ℝ) ^ 110 * 2 ^ 50 * (101 / 100) ^ 2 ≤ 2 ^ 134 := by norm_num
    rw [hr]; nlinarith
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = 6 * goldenRatio * 2 ^ 100 := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = Real.sqrt (goldenRatio ^ 111 * 2 ^ 50) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; exact Real.sqrt_nonneg _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Cc * (111 ^ (κ + 2) * K) * (A₁ + A₂) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 2 ^ 1200 := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by rw [hB₀]; positivity
  refine ⟨C₁ + B₀, fun X => ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num), mul_zero]
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX0
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  show (((range X).filter fun D : ℕ =>
      ¬ IsSquare D ∧ PrefixFree (Nat.log 2 X * 11 / 10) (Real.sqrt D)).card : ℝ) ≤
    (C₁ + B₀) * (X : ℝ) ^ (67 / 100 : ℝ)
  rw [← hL]
  obtain ⟨n, hn⟩ : ∃ n, n = L / 100 := ⟨_, rfl⟩
  have hpl : 2 ^ L ≤ X := by rw [hL]; exact Nat.pow_log_le_self 2 hX0
  have hpu : X < 2 ^ (L + 1) := by rw [hL]; exact Nat.lt_pow_succ_log_self (by norm_num) X
  have hXlow : 2 ^ (100 * n) ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 100 * n ≤ L)).trans hpl
  have hXhigh : X < 2 ^ (100 * n + 100) :=
    hpu.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : L + 1 ≤ 100 * n + 100))
  have hscale : (2 : ℝ) ^ (67 * n) ≤ (X : ℝ) ^ (67 / 100 : ℝ) := by
    have h1 : (2 : ℝ) ^ (67 * n) = ((2 : ℝ) ^ (100 * n)) ^ (67 / 100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [h1]
    have : ((2 ^ (100 * n) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXlow
    push_cast at this
    exact Real.rpow_le_rpow (by positivity) this (by norm_num)
  have hX67 : (1 : ℝ) ≤ (X : ℝ) ^ (67 / 100 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hX1) (by norm_num)
  have hXhR : (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := by
    have : ((X : ℕ) : ℝ) ≤ ((2 ^ (100 * n + 100) : ℕ) : ℝ) := by exact_mod_cast hXhigh.le
    push_cast at this
    calc (X : ℝ) ≤ 2 ^ (100 * n + 100) := this
      _ = 2 ^ 100 * 2 ^ (100 * n) := by rw [pow_add]; ring
  by_cases hn11 : n < 11
  · -- small `X`: the trivial bound
    have hcard : (((range X).filter fun D : ℕ =>
        ¬ IsSquare D ∧ PrefixFree (L * 11 / 10) (Real.sqrt D)).card : ℝ) ≤ X := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range X).le
    have hXs : (X : ℝ) ≤ B₀ := by
      rw [hB₀]
      calc (X : ℝ) ≤ 2 ^ 100 * 2 ^ (100 * n) := hXhR
        _ = 2 ^ (100 + 100 * n) := by rw [pow_add]
        _ ≤ 2 ^ 1200 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hm := mul_le_mul_of_nonneg_left hX67 (show (0 : ℝ) ≤ C₁ + B₀ by positivity)
    calc _ ≤ (X : ℝ) := hcard
      _ ≤ B₀ := hXs
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (67 / 100 : ℝ) := by linarith
  · push Not at hn11
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L * 11 / 10 := ⟨_, rfl⟩
    rw [← hℓ]
    obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt X + 1 := ⟨_, rfl⟩
    have hℓ1 : 110 * n ≤ ℓ := by omega
    have hℓ2 : ℓ ≤ 110 * n + 110 := by omega
    obtain ⟨hXM, hMM⟩ := sqrt_succ_facts X hX1
    rw [← hM] at hXM hMM
    have hM1 : 1 ≤ M := by omega
    have hs : Nat.sqrt X < 2 ^ (50 * n + 50) := by
      rw [Nat.sqrt_lt']
      have e : (2 ^ (50 * n + 50)) ^ 2 = 2 ^ (100 * n + 100) := by
        rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      rw [e]; exact hXhigh
    have hMle : M ≤ 2 ^ (50 * n + 50) := by omega
    have h16 : 16 * M ^ 2 ≤ 2 ^ ℓ := by
      have h1 : M ^ 2 ≤ 2 ^ (100 * n + 100) := by
        calc M ^ 2 ≤ (2 ^ (50 * n + 50)) ^ 2 := Nat.pow_le_pow_left hMle 2
          _ = 2 ^ (100 * n + 100) := by
            rw [← pow_mul, show (50 * n + 50) * 2 = 100 * n + 100 by ring]
      have h2 : 16 * 2 ^ (100 * n + 100) = 2 ^ (100 * n + 104) := by
        rw [show 100 * n + 104 = 100 * n + 100 + 4 by ring, pow_add]; ring
      have h3 : 2 ^ (100 * n + 104) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hsub : ((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)) ⊆
        (range (M ^ 2)).filter fun D : ℕ => PrefixFree ℓ (Real.sqrt D) := by
      intro D hD
      obtain ⟨hDX, -, hP⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((Finset.mem_range.mp hDX).trans_le hXM), hP⟩
    have hcount := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (hCc ℓ M hM1 h16)
    obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (Nat.fib (ℓ + 2) : ℝ) := ⟨_, rfl⟩
    rw [← hF] at hcount
    have hFφ : F ≤ goldenRatio ^ (ℓ + 1) := by rw [hF]; exact fib_succ_le_goldenRatio_pow (ℓ + 1)
    have hF0 : 0 ≤ F := by rw [hF]; positivity
    have hM2 : (M : ℝ) ^ 2 ≤ 6 * X := by
      have hsq : M ^ 2 ≤ M * (M + 1) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
      have : M ^ 2 ≤ 6 * X := hsq.trans hMM
      exact_mod_cast this
    have hMR : (M : ℝ) ≤ 2 ^ 50 * 2 ^ (50 * n) := by
      have : ((M : ℕ) : ℝ) ≤ ((2 ^ (50 * n + 50) : ℕ) : ℝ) := by exact_mod_cast hMle
      push_cast at this
      calc (M : ℝ) ≤ 2 ^ (50 * n + 50) := this
        _ = 2 ^ 50 * 2 ^ (50 * n) := by rw [pow_add]; ring
    have hpoly : ((ℓ : ℝ) + 1) ^ (κ + 2) ≤ 111 ^ (κ + 2) * K * r ^ n := by
      have h1 : (ℓ : ℝ) + 1 ≤ 111 * ((n : ℝ) + 1) := by
        have : ℓ + 1 ≤ 111 * (n + 1) := by omega
        exact_mod_cast this
      calc ((ℓ : ℝ) + 1) ^ (κ + 2) ≤ (111 * ((n : ℝ) + 1)) ^ (κ + 2) := by gcongr
        _ = 111 ^ (κ + 2) * ((n : ℝ) + 1) ^ (κ + 2) := by rw [mul_pow]
        _ ≤ 111 ^ (κ + 2) * (K * r ^ n) := by gcongr; exact hK n
        _ = 111 ^ (κ + 2) * K * r ^ n := by ring
    have hq : goldenRatio ^ ℓ / 2 ^ ℓ ≤ goldenRatio ^ (110 * n) / 2 ^ (110 * n) := by
      rw [← div_pow, ← div_pow]
      exact pow_le_pow_of_le_one (by positivity)
        ((div_le_one (by norm_num)).mpr goldenRatio_lt_two.le) hℓ1
    -- the main term
    have hY : F * (M : ℝ) ^ 2 / 2 ^ ℓ * r ^ n ≤ A₁ * (2 : ℝ) ^ (67 * n) := by
      have e2 := aux_pow_eq goldenRatio r n
      have hbase : goldenRatio ^ 110 * r / 2 ^ 10 ≤ 2 ^ 67 := by
        rw [div_le_iff₀ (by norm_num)]
        calc goldenRatio ^ 110 * r ≤ 2 ^ 77 := hcert1
          _ = 2 ^ 67 * 2 ^ 10 := by norm_num
      have hb0 : 0 ≤ goldenRatio ^ 110 * r / 2 ^ 10 := by positivity
      calc F * (M : ℝ) ^ 2 / 2 ^ ℓ * r ^ n
          ≤ goldenRatio ^ (ℓ + 1) * (6 * X) / 2 ^ ℓ * r ^ n := by gcongr
        _ = 6 * goldenRatio * X * (goldenRatio ^ ℓ / 2 ^ ℓ) * r ^ n := by rw [pow_succ]; ring
        _ ≤ 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n)) *
              (goldenRatio ^ (110 * n) / 2 ^ (110 * n)) * r ^ n := by gcongr
        _ = 6 * goldenRatio * (2 ^ 100 * 2 ^ (100 * n) *
              (goldenRatio ^ (110 * n) / 2 ^ (110 * n)) * r ^ n) := by ring
        _ = 6 * goldenRatio * (2 ^ 100 * (goldenRatio ^ 110 * r / 2 ^ 10) ^ n) := by rw [e2]
        _ ≤ 6 * goldenRatio * (2 ^ 100 * ((2 : ℝ) ^ 67) ^ n) := by
            gcongr
        _ = A₁ * (2 : ℝ) ^ (67 * n) := by rw [hA₁, pow_mul]; ring
    -- the error term
    have hR : Real.sqrt (F * M) * r ^ n ≤ A₂ * (2 : ℝ) ^ (67 * n) := by
      have hFM : F * M * (r ^ n) ^ 2 ≤ goldenRatio ^ 111 * 2 ^ 50 * ((2 : ℝ) ^ (67 * n)) ^ 2 := by
        have hF' : F ≤ goldenRatio ^ 111 * (goldenRatio ^ 110) ^ n := by
          refine hFφ.trans ?_
          rw [← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hφ1.le (by omega)
        have hb : (goldenRatio ^ 110 * 2 ^ 50 * r ^ 2) ^ n ≤ ((2 : ℝ) ^ 134) ^ n :=
          pow_le_pow_left₀ (by positivity) hcert2 n
        have e1 : ((2 : ℝ) ^ (67 * n)) ^ 2 = ((2 : ℝ) ^ 134) ^ n := by
          rw [← pow_mul, ← pow_mul]; ring_nf
        have e2 : (goldenRatio ^ 111 * (goldenRatio ^ 110) ^ n) * (2 ^ 50 * 2 ^ (50 * n)) *
            (r ^ n) ^ 2 = goldenRatio ^ 111 * 2 ^ 50 * (goldenRatio ^ 110 * 2 ^ 50 * r ^ 2) ^ n := by
          rw [mul_pow, mul_pow, pow_mul, ← pow_mul r, ← pow_mul r, mul_comm 2 n]
          ring
        calc F * M * (r ^ n) ^ 2
            ≤ (goldenRatio ^ 111 * (goldenRatio ^ 110) ^ n) * (2 ^ 50 * 2 ^ (50 * n)) *
                (r ^ n) ^ 2 := by gcongr
          _ = goldenRatio ^ 111 * 2 ^ 50 * (goldenRatio ^ 110 * 2 ^ 50 * r ^ 2) ^ n := e2
          _ ≤ goldenRatio ^ 111 * 2 ^ 50 * ((2 : ℝ) ^ 134) ^ n := by gcongr
          _ = goldenRatio ^ 111 * 2 ^ 50 * ((2 : ℝ) ^ (67 * n)) ^ 2 := by rw [e1]
      have e3 : Real.sqrt (F * M) * r ^ n = Real.sqrt (F * M * (r ^ n) ^ 2) := by
        rw [Real.sqrt_mul' (F * M) (by positivity : (0 : ℝ) ≤ (r ^ n) ^ 2),
          Real.sqrt_sq (by positivity)]
      have e4 : Real.sqrt (goldenRatio ^ 111 * 2 ^ 50 * ((2 : ℝ) ^ (67 * n)) ^ 2) =
          A₂ * (2 : ℝ) ^ (67 * n) := by
        rw [Real.sqrt_mul' (goldenRatio ^ 111 * 2 ^ 50)
          (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (67 * n)) ^ 2), Real.sqrt_sq (by positivity), hA₂]
      rw [e3, ← e4]
      exact Real.sqrt_le_sqrt hFM
    have hY0 : 0 ≤ F * (M : ℝ) ^ 2 / 2 ^ ℓ := by positivity
    have hRt0 : 0 ≤ Real.sqrt (F * M) := Real.sqrt_nonneg _
    calc (((range X).filter fun D : ℕ => ¬ IsSquare D ∧ PrefixFree ℓ (Real.sqrt D)).card : ℝ)
        ≤ Cc * ((ℓ : ℝ) + 1) ^ (κ + 2) * (F * M ^ 2 / 2 ^ ℓ + Real.sqrt (F * M)) := hcount
      _ ≤ Cc * (111 ^ (κ + 2) * K * r ^ n) * (F * M ^ 2 / 2 ^ ℓ + Real.sqrt (F * M)) := by
          gcongr
      _ = Cc * (111 ^ (κ + 2) * K) * (F * M ^ 2 / 2 ^ ℓ * r ^ n + Real.sqrt (F * M) * r ^ n) := by
          ring
      _ ≤ Cc * (111 ^ (κ + 2) * K) * (A₁ * (2 : ℝ) ^ (67 * n) + A₂ * (2 : ℝ) ^ (67 * n)) := by
          gcongr
      _ = C₁ * (2 : ℝ) ^ (67 * n) := by rw [hC₁]; ring
      _ ≤ C₁ * (X : ℝ) ^ (67 / 100 : ℝ) := mul_le_mul_of_nonneg_left hscale hC₁0
      _ ≤ (C₁ + B₀) * (X : ℝ) ^ (67 / 100 : ℝ) := by
          have : (0 : ℝ) ≤ B₀ * (X : ℝ) ^ (67 / 100 : ℝ) :=
            mul_nonneg hB₀0 (Real.rpow_nonneg (Nat.cast_nonneg X) _)
          rw [add_mul]
          exact le_add_of_nonneg_right this

end NormalNumbers.BorelClass.SubCellWeyl
