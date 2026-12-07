/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseRatioPos

/-!
# The pair chain: the positive recursion behind the ratio density

Lane G, lap 27.  For integers `α, β, t` let

    D_n(α, β, t) = Σ_{w, w'} 2^{-|w|-|w'|} · 3^{n+1} · [α K_w − β K_{w'} ≡ t (mod 3^{n+1})]

(`pairD`): `3^{n+1}` times the probability that two independent dual Syracuse residues satisfy
`α K − β K' ≡ t`, i.e. the Haar density of `α K − β K'` at `t`.  The ratio density of
`DualSyracuseRatio` is `C_n(u) = D_n(1, u, 0)` (`fullCorr_eq_pairD`).  Since
`K_{wa} = 3·2^{a+1} K_w + 1`, `D` obeys the **positive pair-chain recursion** (`pairD_succ`)

    D_{n+1}(α, β, α − β + 3t) = 3 Σ_{a, b ≥ 0} 2^{-(a+1)-(b+1)} D_n(α 2^{a+1}, β 2^{b+1}, t),

and `D_{n+1}(α, β, t) = 0` unless `3 ∣ α − β − t` (`pairD_succ_eq_zero`).  `D` is invariant
under multiplying `(α, β, t)` by a power of `2` (`pairD_two_pow_mul`), so a state is really the
pair `(u, t) = (β/α, t/α)` of lap 27.  The neutral states `α = β, t = 0` map
to neutral states under every diagonal step `a = b` (total weight `3 · Σ_a 4^{-(a+1)} = 1`): this
is the logarithmic growth `Q_n ~ U_∞ n`.  `RatioDensityLogBound` is a Green's-function bound for
this chain away from the neutral states.
-/

namespace NormalNumbers.CollatzMirror.Ratio

open Finset
open NormalNumbers.CollatzMirror NormalNumbers.CollatzMirror.L2Gain
open NormalNumbers.ConjecturePoolCollatzFourier

/-- The collision indicator at level `n`: `3^{n+1}·[3^{n+1} ∣ z]`. -/
noncomputable def ind (n : ℕ) (z : ℤ) : ℝ := if (3 : ℤ) ^ (n + 1) ∣ z then (3 : ℝ) ^ (n + 1) else 0

theorem ind_nonneg (n : ℕ) (z : ℤ) : 0 ≤ ind n z := by unfold ind; split_ifs <;> positivity

theorem ind_le (n : ℕ) (z : ℤ) : ind n z ≤ 3 ^ (n + 1) := by
  unfold ind; split_ifs
  · exact le_rfl
  · positivity

theorem ind_succ_three_mul (n : ℕ) (z : ℤ) : ind (n + 1) (3 * z) = 3 * ind n z := by
  unfold ind
  have h : (3 : ℤ) ^ (n + 1 + 1) ∣ 3 * z ↔ (3 : ℤ) ^ (n + 1) ∣ z := by
    rw [pow_succ', mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)]
  by_cases hz : (3 : ℤ) ^ (n + 1) ∣ z
  · rw [if_pos (h.mpr hz), if_pos hz, pow_succ']
  · rw [if_neg (fun h' => hz (h.mp h')), if_neg hz, mul_zero]

theorem ind_two_pow_mul (n k : ℕ) (z : ℤ) : ind n (2 ^ k * z) = ind n z := by
  unfold ind
  have hcop : IsCoprime ((3 : ℤ) ^ (n + 1)) (2 ^ k) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]; rfl
  have h : (3 : ℤ) ^ (n + 1) ∣ 2 ^ k * z ↔ (3 : ℤ) ^ (n + 1) ∣ z :=
    ⟨fun h => hcop.dvd_of_dvd_mul_left h, fun h => h.mul_left _⟩
  simp only [h]

/-- `K_w = dualOrbit (wordSeq w) n`. -/
noncomputable def Kw {n : ℕ} (w : Fin n → ℕ) : ℕ := dualOrbit (wordSeq w) n

theorem Kw_snoc {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    Kw (Fin.snoc w a : Fin (n + 1) → ℕ) = 3 * 2 ^ (a + 1) * Kw w + 1 := by
  unfold Kw
  rw [dualOrbit, wordSeq_snoc_last]
  congr 2
  exact dualOrbit_congr n (fun i hi => wordSeq_snoc_lt w a i hi)

theorem wt_snoc {n : ℕ} (w : Fin n → ℕ) (a : ℕ) :
    wt (Fin.snoc w a : Fin (n + 1) → ℕ) = (1 / 2 : ℝ) ^ (a + 1) * wt w := by
  unfold wt
  rw [sum_snoc_succ, pow_add]

/-- **The pair density** `D_n(α, β, t)`. -/
noncomputable def pairD (n : ℕ) (α β t : ℤ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 * ind n (α * Kw p.1 - β * Kw p.2 - t)

theorem summable_pairD_terms (n : ℕ) (α β t : ℤ) :
    Summable fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      wt p.1 * wt p.2 * ind n (α * Kw p.1 - β * Kw p.2 - t) := by
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _))
    (ind_nonneg _ _)) (fun p => ?_) ((summable_wt_prod n).mul_right ((3 : ℝ) ^ (n + 1)))
  exact mul_le_mul_of_nonneg_left (ind_le _ _) (mul_nonneg (wt_nonneg _) (wt_nonneg _))

theorem pairD_nonneg (n : ℕ) (α β t : ℤ) : 0 ≤ pairD n α β t :=
  tsum_nonneg fun _ => mul_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _)) (ind_nonneg _ _)

/-- `C_n(u) = D_n(1, u, 0)`. -/
theorem fullCorr_eq_pairD (n u : ℕ) : fullCorr n u = (pairD n 1 u 0 : ℂ) := by
  rw [fullCorr_eq_tsum]
  congr 1
  refine tsum_congr fun p => ?_
  unfold pairTerm ind Kw
  push_cast
  simp only [one_mul, sub_zero]

/-- **Invariance under the diagonal action of `2`.** -/
theorem pairD_two_pow_mul (n k : ℕ) (α β t : ℤ) :
    pairD n (2 ^ k * α) (2 ^ k * β) (2 ^ k * t) = pairD n α β t := by
  unfold pairD
  refine tsum_congr fun p => ?_
  rw [show 2 ^ k * α * (Kw p.1 : ℤ) - 2 ^ k * β * Kw p.2 - 2 ^ k * t
      = 2 ^ k * (α * Kw p.1 - β * Kw p.2 - t) by ring, ind_two_pow_mul]

/-- **The constraint**: `D_{n+1}(α, β, t) = 0` unless `3 ∣ α − β − t`. -/
theorem pairD_succ_eq_zero (n : ℕ) (α β t : ℤ) (h : ¬ (3 : ℤ) ∣ α - β - t) :
    pairD (n + 1) α β t = 0 := by
  unfold pairD
  rw [show (0 : ℝ) = ∑' _p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ), (0 : ℝ) from tsum_zero.symm]
  refine tsum_congr fun p => ?_
  have hK : ∀ v : Fin (n + 1) → ℕ, ∃ m : ℤ, (Kw v : ℤ) = 3 * m + 1 := by
    intro v
    refine ⟨2 ^ wordSeq v n * dualOrbit (wordSeq v) n, ?_⟩
    unfold Kw
    rw [dualOrbit]
    push_cast; ring
  obtain ⟨m1, h1⟩ := hK p.1
  obtain ⟨m2, h2⟩ := hK p.2
  have hnd : ¬ (3 : ℤ) ^ (n + 1 + 1) ∣ α * Kw p.1 - β * Kw p.2 - t := by
    intro hd
    apply h
    have h3 : (3 : ℤ) ∣ α * Kw p.1 - β * Kw p.2 - t :=
      (dvd_pow_self 3 (by omega)).trans hd
    rw [h1, h2] at h3
    have : α - β - t = (α * (3 * m1 + 1) - β * (3 * m2 + 1) - t) - 3 * (α * m1 - β * m2) := by ring
    rw [this]
    exact dvd_sub h3 (dvd_mul_right _ _)
  unfold ind
  rw [if_neg hnd, mul_zero]

theorem snocEquiv_eq {n : ℕ} (a : ℕ) (w : Fin n → ℕ) :
    Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ) (a, w) = Fin.snoc w a := rfl

/-- Reindexing pairs of words of length `n + 1` by their last letters. -/
def pairEquiv (n : ℕ) :
    (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) :=
  (Equiv.prodProdProdComm ℕ ℕ (Fin n → ℕ) (Fin n → ℕ)).trans
    ((Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)).prodCongr (Fin.snocEquiv (fun _ : Fin (n + 1) => ℕ)))

theorem pairEquiv_apply (n a b : ℕ) (w w' : Fin n → ℕ) :
    pairEquiv n ((a, b), (w, w')) = (Fin.snoc w a, Fin.snoc w' b) := rfl

/-- The reindexed summand. -/
noncomputable def chainTerm (n : ℕ) (α β t : ℤ) (q : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ))) : ℝ :=
  (1 / 2 : ℝ) ^ (q.1.1 + 1) * (1 / 2 : ℝ) ^ (q.1.2 + 1) * (3 * (wt q.2.1 * wt q.2.2
    * ind n (α * 2 ^ (q.1.1 + 1) * Kw q.2.1 - β * 2 ^ (q.1.2 + 1) * Kw q.2.2 - t)))

theorem chainTerm_eq (n : ℕ) (α β t : ℤ) (q : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ))) :
    wt (pairEquiv n q).1 * wt (pairEquiv n q).2
      * ind (n + 1) (α * Kw (pairEquiv n q).1 - β * Kw (pairEquiv n q).2 - (α - β + 3 * t))
      = chainTerm n α β t q := by
  obtain ⟨⟨a, b⟩, ⟨w, w'⟩⟩ := q
  rw [pairEquiv_apply]
  dsimp only
  rw [wt_snoc, wt_snoc, Kw_snoc, Kw_snoc]
  have : α * ((3 * 2 ^ (a + 1) * Kw w + 1 : ℕ) : ℤ) - β * ((3 * 2 ^ (b + 1) * Kw w' + 1 : ℕ) : ℤ)
      - (α - β + 3 * t) = 3 * (α * 2 ^ (a + 1) * Kw w - β * 2 ^ (b + 1) * Kw w' - t) := by
    push_cast; ring
  rw [this, ind_succ_three_mul]
  unfold chainTerm
  ring

theorem chainTerm_nonneg (n : ℕ) (α β t : ℤ) (q) : 0 ≤ chainTerm n α β t q := by
  unfold chainTerm
  have := ind_nonneg n (α * 2 ^ (q.1.1 + 1) * Kw q.2.1 - β * 2 ^ (q.1.2 + 1) * Kw q.2.2 - t)
  have := wt_nonneg q.2.1
  have := wt_nonneg q.2.2
  positivity

theorem summable_chainTerm (n : ℕ) (α β t : ℤ) : Summable (chainTerm n α β t) := by
  have hab : Summable fun q : ℕ × ℕ => (1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1) :=
    Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
      (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half_pow_succ summable_half_pow_succ
      (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
      (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
  have hall : Summable fun q : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) =>
      ((1 / 2 : ℝ) ^ (q.1.1 + 1) * (1 / 2 : ℝ) ^ (q.1.2 + 1)) * (wt q.2.1 * wt q.2.2) :=
    Summable.mul_of_nonneg
      (f := fun q : ℕ × ℕ => (1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1))
      (g := fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2) hab (summable_wt_prod n)
      (fun q => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1); positivity)
      (fun p => by show (0 : ℝ) ≤ wt p.1 * wt p.2; exact mul_nonneg (wt_nonneg _) (wt_nonneg _))
  have hg : Summable fun q : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) =>
      ((1 / 2 : ℝ) ^ (q.1.1 + 1) * (1 / 2 : ℝ) ^ (q.1.2 + 1)) * (wt q.2.1 * wt q.2.2)
        * (3 * 3 ^ (n + 1)) := hall.mul_right _
  refine Summable.of_nonneg_of_le (chainTerm_nonneg n α β t) (fun q => ?_) hg
  show chainTerm n α β t q ≤ ((1 / 2 : ℝ) ^ (q.1.1 + 1) * (1 / 2 : ℝ) ^ (q.1.2 + 1))
    * (wt q.2.1 * wt q.2.2) * (3 * 3 ^ (n + 1))
  have h1 := ind_le n (α * 2 ^ (q.1.1 + 1) * Kw q.2.1 - β * 2 ^ (q.1.2 + 1) * Kw q.2.2 - t)
  have h3 : 0 ≤ wt q.2.1 * wt q.2.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (q.1.1 + 1) * (1 / 2 : ℝ) ^ (q.1.2 + 1) := by positivity
  unfold chainTerm
  have h4 := mul_le_mul_of_nonneg_left h1 h3
  have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 3)) h2
  calc _ ≤ _ := h5
    _ = _ := by ring

/-- **The positive pair-chain recursion.**
`D_{n+1}(α, β, α − β + 3t) = 3 Σ_{a,b} 2^{-(a+1)-(b+1)} D_n(α 2^{a+1}, β 2^{b+1}, t)`. -/
@[blueprint (title := "Pair chain: positive recursion D_(n+1)(a,b,a-b+3t) = 3 sum 2^(-a-b) D_n(a 2^a, b 2^b, t)")]
theorem pairD_succ (n : ℕ) (α β t : ℤ) :
    pairD (n + 1) α β (α - β + 3 * t)
      = 3 * ∑' q : ℕ × ℕ, (1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1)
          * pairD n (α * 2 ^ (q.1 + 1)) (β * 2 ^ (q.2 + 1)) t := by
  have hGs := summable_chainTerm n α β t
  unfold pairD
  rw [← (pairEquiv n).tsum_eq, tsum_congr (chainTerm_eq n α β t),
    hGs.tsum_prod' (fun q => hGs.prod_factor q), ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have hc : ∀ c : (Fin n → ℕ) × (Fin n → ℕ), chainTerm n α β t (q, c)
      = (3 * ((1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1)))
        * (wt c.1 * wt c.2 * ind n (α * 2 ^ (q.1 + 1) * Kw c.1 - β * 2 ^ (q.2 + 1) * Kw c.2 - t)) :=
    fun c => by unfold chainTerm; ring
  rw [tsum_congr hc, tsum_mul_left]
  ring

end NormalNumbers.CollatzMirror.Ratio
