/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseRatio

/-!
# The ratio density is a density: `C_n(u) ≥ 0`

Lane G, lap 27.  `C_n(u) = Σ_{c < 3^{n+1}} φ_n(c) conj φ_n(c u)` (`Ratio.fullCorr`) is, by the word
expansion `φ_n(c) = Σ_w 2^{-|w|} e(c K_w / 3^{n+1})` (`hasSum_dualTerm`), equal to

    C_n(u) = Σ_{w, w'} 2^{-|w|-|w'|} · 3^{n+1} · [K_w ≡ u K_{w'} (mod 3^{n+1})]

(`fullCorr_eq_tsum`): `3^{n+1}` times the probability that two independent dual Syracuse
residues satisfy `K ≡ u K'`.  So `C_n(u)` is a nonnegative real (`fullCorr_re_nonneg`,
`fullCorr_im`), the identity `U_{n+1} = 2 Σ_e 4^{-e} C_n(4^e)` is a sum of **nonnegative**
terms, and `DualCharL2Bounded` forces every single ratio density `C_n(4^e)` to be bounded
(`fullCorr_le_of_L2Bounded`: `C_n(4^e) ≤ 4^e C`).  Together with `dualCharL2Bounded_of_lin`
this pins `DualCharL2Bounded` between two pointwise statements about the ratio density at the
points `4^e`: bounded by `C 4^e` (necessary) and by `C e` (sufficient).
-/

namespace NormalNumbers.CollatzMirror.Ratio

open Finset ComplexConjugate
open NormalNumbers.CollatzMirror NormalNumbers.CollatzMirror.L2Gain
open NormalNumbers.ConjecturePoolCollatzFourier

theorem ex_intCast' (j : ℤ) : ex (j : ℝ) = 1 := by
  unfold ex
  rw [Complex.exp_eq_one_iff]
  exact ⟨j, by push_cast; ring⟩

theorem ex_nat_mul (c : ℕ) (t : ℝ) : ex ((c : ℝ) * t) = ex t ^ c := by
  induction c with
  | zero => simp [ex_zero']
  | succ c ih =>
    rw [show ((c + 1 : ℕ) : ℝ) * t = (c : ℝ) * t + t by push_cast; ring, ex_add', ih, pow_succ]

/-- **Orthogonality of additive characters.**  `Σ_{c < M} e(c j / M) = M·[M ∣ j]`. -/
theorem sum_range_ex_mul (M : ℕ) (hM : 0 < M) (j : ℤ) :
    ∑ c ∈ range M, ex ((c : ℝ) * j / M) = if (M : ℤ) ∣ j then (M : ℂ) else 0 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  by_cases h : (M : ℤ) ∣ j
  · rw [if_pos h]
    obtain ⟨k, rfl⟩ := h
    have : ∀ c ∈ range M, ex ((c : ℝ) * ((M * k : ℤ) : ℝ) / M) = 1 := by
      intro c _
      have e : (c : ℝ) * ((M * k : ℤ) : ℝ) / M = ((c * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [e, ex_intCast']
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg h]
    set q := ex ((j : ℝ) / M) with hq
    have hq1 : q ≠ 1 := by
      refine ex_ne_one fun n hn => h ?_
      refine ⟨n, ?_⟩
      have : (j : ℝ) = (M : ℝ) * n := by field_simp at hn; linarith
      exact_mod_cast this
    have hterm : ∀ c ∈ range M, ex ((c : ℝ) * j / M) = q ^ c := by
      intro c _
      rw [show (c : ℝ) * j / M = (c : ℝ) * ((j : ℝ) / M) by ring, ex_nat_mul]
    have hqM : q ^ M = 1 := by
      rw [hq, ← ex_nat_mul, show (M : ℝ) * ((j : ℝ) / M) = (j : ℝ) by field_simp, ex_intCast']
    rw [sum_congr rfl hterm, geom_sum_eq hq1, hqM, sub_self, zero_div]

/-- The word weight `2^{-|w|}`. -/
noncomputable def wt {n : ℕ} (w : Fin n → ℕ) : ℝ := (1 / 2 : ℝ) ^ (∑ i, (w i + 1))

theorem wt_nonneg {n : ℕ} (w : Fin n → ℕ) : 0 ≤ wt w := by unfold wt; positivity

theorem summable_wt (n : ℕ) : Summable (fun w : Fin n → ℕ => wt w) := (hasSum_wordWeight n).summable

theorem dualTerm_eq (n c : ℕ) (w : Fin n → ℕ) :
    dualTerm n c w = (wt w : ℂ) * ex ((c : ℝ) * dualOrbit (wordSeq w) n / 3 ^ (n + 1)) := by
  unfold dualTerm wt
  push_cast
  rfl

/-- The collision indicator weight of a pair of words. -/
noncomputable def pairTerm (n u : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : ℝ :=
  wt p.1 * wt p.2 * (if ((3 ^ (n + 1) : ℕ) : ℤ) ∣
      ((dualOrbit (wordSeq p.1) n : ℤ) - (u : ℤ) * dualOrbit (wordSeq p.2) n)
    then ((3 ^ (n + 1) : ℕ) : ℝ) else 0)

theorem pairTerm_nonneg (n u : ℕ) (p) : 0 ≤ pairTerm n u p := by
  unfold pairTerm
  have := wt_nonneg p.1
  have := wt_nonneg p.2
  split_ifs <;> positivity

theorem summable_wt_prod (n : ℕ) :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2) :=
  Summable.mul_of_nonneg (summable_wt n) (summable_wt n) (fun w => wt_nonneg w)
    (fun w => wt_nonneg w)

/-- **The collision expansion** `C_n(u) = Σ_{w,w'} 2^{-|w|-|w'|} 3^{n+1} [K_w ≡ u K_{w'}]`. -/
theorem fullCorr_eq_tsum (n u : ℕ) :
    fullCorr n u = ((∑' p, pairTerm n u p : ℝ) : ℂ) := by
  set M := 3 ^ (n + 1) with hM
  have hM0 : 0 < M := by positivity
  set K : (Fin n → ℕ) → ℕ := fun w => dualOrbit (wordSeq w) n with hK
  -- the product expansion of one term
  have hprod : ∀ c : ℕ, dualChar n c * conj (dualChar n (c * u))
      = ∑' p : (Fin n → ℕ) × (Fin n → ℕ), ((wt p.1 * wt p.2 : ℝ) : ℂ)
          * ex ((c : ℝ) * (((K p.1 : ℤ) - (u : ℤ) * K p.2 : ℤ) : ℝ) / M) := by
    intro c
    rw [← (hasSum_dualTerm n c).tsum_eq, ← (hasSum_dualTerm n (c * u)).tsum_eq, Complex.conj_tsum]
    have h1 : Summable fun w => ‖dualTerm n c w‖ :=
      (summable_wt n).congr (fun w => by rw [norm_dualTerm]; rfl)
    have h2 : Summable fun w => ‖conj (dualTerm n (c * u) w)‖ :=
      (summable_wt n).congr (fun w => by rw [Complex.norm_conj, norm_dualTerm]; rfl)
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p => ?_
    rw [dualTerm_eq, dualTerm_eq, map_mul, Complex.conj_ofReal, ← ex_neg']
    have e : (c : ℝ) * (((K p.1 : ℤ) - (u : ℤ) * K p.2 : ℤ) : ℝ) / M
        = (c : ℝ) * (dualOrbit (wordSeq p.1) n : ℝ) / 3 ^ (n + 1)
          + -(((c * u : ℕ) : ℝ) * (dualOrbit (wordSeq p.2) n : ℝ) / 3 ^ (n + 1)) := by
      simp only [hK, hM]; push_cast; ring
    rw [e, ex_add']
    push_cast
    ring
  have hsumm : ∀ c ∈ range M, Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      ((wt p.1 * wt p.2 : ℝ) : ℂ) * ex ((c : ℝ) * (((K p.1 : ℤ) - (u : ℤ) * K p.2 : ℤ) : ℝ) / M)) := by
    intro c _
    refine Summable.of_norm_bounded (summable_wt_prod n) (fun p => ?_)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _))]
  unfold fullCorr
  rw [sum_congr rfl (fun c _ => hprod c), ← Summable.tsum_finsetSum hsumm]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [← mul_sum, sum_range_ex_mul M hM0]
  unfold pairTerm
  simp only [hK, hM]
  split_ifs <;> push_cast <;> ring

/-- **`C_n(u)` is a nonnegative real.** -/
@[blueprint (title := "Dual Syracuse ratio density C_n(u) is a nonnegative real (3^(n+1) times a collision probability)")]
theorem fullCorr_re_nonneg (n u : ℕ) : 0 ≤ (fullCorr n u).re := by
  rw [fullCorr_eq_tsum, Complex.ofReal_re]
  exact tsum_nonneg (pairTerm_nonneg n u)

theorem fullCorr_im (n u : ℕ) : (fullCorr n u).im = 0 := by
  rw [fullCorr_eq_tsum, Complex.ofReal_im]

theorem norm_fullCorr_eq_re (n u : ℕ) : ‖fullCorr n u‖ = (fullCorr n u).re := by
  rw [fullCorr_eq_tsum, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (pairTerm_nonneg n u))]

/-- **Necessity: `DualCharL2Bounded` bounds every ratio density `C_n(4^e)` by `C 4^e`.** -/
@[blueprint (title := "DualCharL2Bounded forces the ratio density at 4^e to be at most C 4^e")]
theorem fullCorr_le_of_L2Bounded (h : DualCharL2Bounded) :
    ∃ C : ℝ, ∀ m e : ℕ, ‖fullCorr (m + 1) (4 ^ (e + 1))‖ ≤ C * 4 ^ (e + 1) := by
  obtain ⟨C, hC⟩ := dualCharL2Bounded_iff.mp h
  refine ⟨C, fun m e => ?_⟩
  have hs := summable_corr_re m
  have hle : (1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re
      ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (fullCorr (m + 1) (4 ^ (k + 1))).re :=
    hs.le_tsum e (fun k _ => mul_nonneg (by positivity) (fullCorr_re_nonneg _ _))
  have h4 : (4 : ℝ) ^ (e + 1) * (1 / 4 : ℝ) ^ (e + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [norm_fullCorr_eq_re]
  have hpos : (0 : ℝ) < 4 ^ (e + 1) := by positivity
  calc (fullCorr (m + 1) (4 ^ (e + 1))).re
      = 4 ^ (e + 1) * ((1 / 4 : ℝ) ^ (e + 1) * (fullCorr (m + 1) (4 ^ (e + 1))).re) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ 4 ^ (e + 1) * C := by gcongr; exact hle.trans (hC m)
    _ = C * 4 ^ (e + 1) := by ring

end NormalNumbers.CollatzMirror.Ratio
