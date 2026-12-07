/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.ZoomQuadShape

/-!
# The quadratic-type per-pair count for an abstract polynomial (lane G, lap 40)

The lap-33 per-pair bounds (`deepQuad_term_le`, `quadA_term_le`) read the coefficients of the disk
polynomial `pairPolyS e w w'` only through a few divisibilities.  Here they are stated for an
**abstract** polynomial `P` with the quadratic-type shape at height `α`
(`QuadShapeA α P`: `3^α ∣ P_1, P_3`, `v_3 P_2 = α`, `3^{α+1} ∣ P_k` for `k ≥ 4`), with an
arbitrary range `3^R` and modulus `3^{R+d}` (`d ≤ α`):

`3^d · #{z < 3^R : 3^{R+d} ∣ P(z)} ≤ 3^{α+2} + Σ_{K ≤ R+d} 2·3^{⌊(K+α)/2⌋+1}·[CritEvP α K P]`

(`quadShapeA_card_le`), where `CritEvP α K P` says that `P` has an approximate critical point
`s₀` (`3^{K+α} ∣ P'(s₀)`) with `3^K ∣ P(s₀)`.

Two uses, both on the path of objective B:
* the **critical level of `Cubic7`**: in the class `s = t + c·3^m + 3^{m+1} z` around a critical
  point at level `m` of the inflection form, the disk polynomial is of this shape in `z` with
  `α = 9 + 3m` and `d = m + 2` (lap-34 analysis);
* the **shifted `DeepQuad` / `QuadA` strata**: a polynomial with the zoom shape at shift `M` is
  `3^M` times one with the shape at `0` (`shapeAt_scale`), and the shift-`0` strata are of this
  shape.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-- The quadratic-type shape at height `α`. -/
def QuadShapeA (α : ℕ) (P : ℤ[X]) : Prop :=
  (3 : ℤ) ^ α ∣ P.coeff 1 ∧ (3 : ℤ) ^ α ∣ P.coeff 2 ∧ ¬ (3 : ℤ) ^ (α + 1) ∣ P.coeff 2 ∧
    (3 : ℤ) ^ α ∣ P.coeff 3 ∧ ∀ k, 4 ≤ k → (3 : ℤ) ^ (α + 1) ∣ P.coeff k

section Shape

variable {α : ℕ} {P : ℤ[X]}

theorem quadShapeA_hasse_two_sub (hP : QuadShapeA α P) (s : ℤ) :
    (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv 2 P).eval s - P.coeff 2 := by
  have : C ((3 : ℤ) ^ (α + 1)) ∣ hasseDeriv 2 P - C (P.coeff 2) := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun n => ?_
    rw [coeff_sub, hasseDeriv_coeff, coeff_C]
    rcases n with _ | n
    · simp
    · rw [if_neg (by omega), sub_zero]
      rcases n with _ | n
      · have h1 : (3 : ℤ) ∣ (((0 + 1 + 2).choose 2 : ℕ) : ℤ) := ⟨1, by decide⟩
        have h2 : (3 : ℤ) ^ α ∣ P.coeff (0 + 1 + 2) := hP.2.2.2.1
        have := mul_dvd_mul h1 h2
        rwa [← pow_succ'] at this
      · exact dvd_mul_of_dvd_right (hP.2.2.2.2 _ (by omega)) _
  have h := C_dvd_eval this s
  simpa using h

theorem quadShapeA_hasse_three_dvd (hP : QuadShapeA α P) (s : ℤ) :
    (3 : ℤ) ^ α ∣ (hasseDeriv 3 P).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  rcases n with _ | n
  · exact dvd_mul_of_dvd_right (by simpa using hP.2.2.2.1) _
  · exact dvd_mul_of_dvd_right
      (dvd_trans (pow_dvd_pow 3 (by omega)) (hP.2.2.2.2 _ (by omega))) _

theorem quadShapeA_hasse_dvd (hP : QuadShapeA α P) {k : ℕ} (hk : 4 ≤ k) (s : ℤ) :
    (3 : ℤ) ^ (α + 1) ∣ (hasseDeriv k P).eval s := by
  refine C_dvd_eval ((C_dvd_iff_dvd_coeff _ _).2 fun n => ?_) s
  rw [hasseDeriv_coeff]
  exact dvd_mul_of_dvd_right (hP.2.2.2.2 _ (by omega)) _

theorem quadShapeA_unit (hP : QuadShapeA α P) :
    ∃ v : ℤ, ¬ (3 : ℤ) ∣ v ∧ P.coeff 2 = 3 ^ α * v := by
  obtain ⟨-, ⟨v, hv⟩, h7, -⟩ := hP
  exact ⟨v, fun ⟨t, ht⟩ => h7 ⟨t, by rw [hv, ht]; ring⟩, hv⟩

/-- The derivative in Taylor form with slope valuation `α`. -/
theorem quadShapeA_derivTaylor (hP : QuadShapeA α P) :
    ∃ v : ℤ, ∃ G' : ℤ[X], ¬ (3 : ℤ) ∣ 2 * v ∧ P.derivative =
      C (P.derivative.coeff 0) + C (2 * v) * 3 ^ α * X + 3 ^ (α + 1) * (X ^ 2 * G') := by
  obtain ⟨v, hv3, hv⟩ := quadShapeA_unit hP
  have hd1 : P.derivative.coeff 1 = (2 * v) * 3 ^ α := by
    rw [coeff_derivative, show (1 + 1 : ℕ) = 2 from rfl, hv]; push_cast; ring
  have hdk : ∀ k, 2 ≤ k → (3 : ℤ) ^ (α + 1) ∣ P.derivative.coeff k := by
    intro k hk
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k 3 with h | h
    · obtain rfl : k = 2 := by omega
      have h6 : (3 : ℤ) ^ α ∣ P.coeff (2 + 1) := hP.2.2.2.1
      rw [show (((2 : ℕ) : ℤ) + 1) = 3 by norm_num, pow_succ]
      exact mul_dvd_mul h6 (dvd_refl 3)
    · exact dvd_mul_of_dvd_left (hP.2.2.2.2 _ (by omega)) _
  obtain ⟨G', hG'⟩ := taylorForm_of_coeff hd1 hdk
  have h2v : ¬ (3 : ℤ) ∣ 2 * v := by
    intro h; rcases (Int.prime_three.dvd_mul).1 h with h | h
    · norm_num at h
    · exact hv3 h
  exact ⟨v, G', h2v, hG'⟩

/-- The local cubic form (height `α`) at every point. -/
theorem quadShapeA_localCub_at (hP : QuadShapeA α P) (s₀ : ℤ) :
    ∃ u w₃ : ℤ, ∃ H : ℤ[X], ¬ (3 : ℤ) ∣ u ∧
      LocalCub P (P.eval s₀) (P.derivative.eval s₀) u w₃ s₀ α H := by
  obtain ⟨v, hv3, hv⟩ := quadShapeA_unit hP
  obtain ⟨m, hm⟩ := quadShapeA_hasse_two_sub hP s₀
  have h2 : (hasseDeriv 2 P).eval s₀ = 3 ^ α * (v + 3 * m) := by
    rw [pow_succ] at hm
    linear_combination hm + hv
  obtain ⟨w₃, hw₃⟩ := quadShapeA_hasse_three_dvd hP s₀
  obtain ⟨H, hH⟩ := localCub_of_taylor P s₀ h2 hw₃ fun k hk => quadShapeA_hasse_dvd hP hk s₀
  exact ⟨v + 3 * m, w₃, H, three_not_dvd_unit_add hv3, hH⟩

end Shape

/-! ### The per-polynomial count -/

/-- The critical event at height `α` and depth `K` of an abstract polynomial. -/
def CritEvP (α K : ℕ) (P : ℤ[X]) : Prop :=
  ∃ s₀ : ℤ, (3 : ℤ) ^ (K + α) ∣ P.derivative.eval s₀ ∧ (3 : ℤ) ^ K ∣ P.eval s₀

open Classical in
/-- **The quadratic-type count for an abstract polynomial.**  Range `3^R`, modulus `3^{R+d}`,
`d ≤ α`. -/
@[blueprint (title := "Quadratic-type root count for an abstract polynomial of height alpha: 3^d #roots <= 3^(alpha+2) + sum over critical events")]
theorem quadShapeA_card_le {α : ℕ} {P : ℤ[X]} (hP : QuadShapeA α P) {d : ℕ} (hd : d ≤ α)
    (R : ℕ) :
    (3 : ℝ) ^ d * (((range (3 ^ R)).filter
        (fun z : ℕ => (3 : ℤ) ^ (R + d) ∣ P.eval (z : ℤ))).card : ℝ) ≤
      3 ^ (α + 2) + ∑ K ∈ range (R + d + 1), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
        (if CritEvP α K P then 1 else 0) := by
  have hsum0 : (0 : ℝ) ≤ ∑ K ∈ range (R + d + 1), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
      (if CritEvP α K P then 1 else 0) :=
    sum_nonneg fun K _ => by split_ifs <;> positivity
  have hterm : ∀ K ∈ range (R + d + 1), CritEvP α K P →
      2 * (3 : ℝ) ^ ((K + α) / 2 + 1) ≤ ∑ K ∈ range (R + d + 1), 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
        (if CritEvP α K P then 1 else 0) := by
    intro K hK hev
    have := single_le_sum (f := fun K => 2 * (3 : ℝ) ^ ((K + α) / 2 + 1) *
      (if CritEvP α K P then 1 else 0)) (fun K _ => by split_ifs <;> positivity) hK
    simpa [hev] using this
  have hα1 : (3 : ℝ) ^ (α + 1) ≤ 3 ^ (α + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- small range: trivial bound
  rcases Nat.lt_or_ge (R + d) (α + 2) with hsmall | hbig
  · have hc : (((range (3 ^ R)).filter
        (fun z : ℕ => (3 : ℤ) ^ (R + d) ∣ P.eval (z : ℤ))).card : ℝ) ≤ 3 ^ R := by
      exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    have h1 : (3 : ℝ) ^ d * 3 ^ R ≤ 3 ^ (α + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 3 ^ d)
    linarith
  obtain ⟨M, rfl⟩ : ∃ M, R = M + 1 := ⟨R - 1, by omega⟩
  obtain ⟨v, G', h2v, hG'⟩ := quadShapeA_derivTaylor hP
  have hc0 : (3 : ℤ) ^ α ∣ P.derivative.coeff 0 := by
    rw [coeff_derivative]; simpa using hP.1
  obtain ⟨s₀, hs₀⟩ := exists_root_of_taylor hG' h2v hc0 (M + 1 + d)
  obtain ⟨u, w₃, H, hu, hF⟩ := quadShapeA_localCub_at hP s₀
  have hl1 : (3 : ℤ) ^ (M + 1 + d) ∣ P.derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hs₀
  obtain ⟨c, -, hLQ, hcard⟩ := card_roots_le_localCub hF hu (L := M + 1 + d) (by omega) hl1 M
  rw [show M + 1 - (M + 1 + d - α) = α - d by omega] at hcard
  have hl3 : (3 : ℤ) ^ (M + 1 + d) ∣ 3 * P.derivative.eval s₀ := dvd_mul_of_dvd_right hl1 3
  set Pn := P.comp (C (c : ℤ) + C 3 * X) with hPn
  set near := ((range (3 ^ M)).filter (fun y : ℕ =>
    (3 : ℤ) ^ (M + 1 + d) ∣ Pn.eval (y : ℤ))).card with hnear
  have hcardR : (((range (3 ^ (M + 1))).filter (fun z : ℕ => (3 : ℤ) ^ (M + 1 + d) ∣
      P.eval (z : ℤ))).card : ℝ) ≤ 2 * 3 ^ (α - d) + near := by
    exact_mod_cast hcard
  have hfar : (3 : ℝ) ^ d * (2 * 3 ^ (α - d)) = 2 * 3 ^ α := by
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hd]
  have hnear0 : (near : ℝ) ≤ 3 ^ M := by
    rw [hnear]; exact_mod_cast (card_filter_le _ _).trans (card_range _).le
  have h3α : (2 : ℝ) * 3 ^ α + 3 ^ (α + 1) ≤ 3 ^ (α + 2) := by
    rw [pow_succ, pow_succ, pow_succ]; have : (0 : ℝ) < 3 ^ α := by positivity
    nlinarith
  have hd0 : (0 : ℝ) < 3 ^ d := by positivity
  suffices hN : (3 : ℝ) ^ d * near ≤ 3 ^ (α + 1) + ∑ K ∈ range (M + 1 + d + 1),
      2 * (3 : ℝ) ^ ((K + α) / 2 + 1) * (if CritEvP α K P then 1 else 0) by
    have := mul_le_mul_of_nonneg_left hcardR hd0.le
    nlinarith
  have hev_of : ∀ K, K ≤ M + 1 + d → (3 : ℤ) ^ K ∣ P.eval s₀ → CritEvP α K P := fun K hK hV =>
    ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hs₀, hV⟩
  by_cases hV : (3 : ℤ) ^ (M + 1 + d) ∣ P.eval s₀
  · -- invisible critical value
    rcases Nat.lt_or_ge (M + 1 + d) (α + 3) with h3 | h3
    · have hdM : (3 : ℝ) ^ d * 3 ^ M ≤ 3 ^ (α + 1) := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have := mul_le_mul_of_nonneg_left hnear0 hd0.le
      linarith
    have hc := card_roots_le_of_critical_deep hLQ hu (L := M + 1 + d)
      (j := (M + 1 + d - α - 1) / 2) (by omega) (by omega) hV hl3 M
    have hT := hterm (M + 1 + d) (mem_range.2 (by omega)) (hev_of _ le_rfl hV)
    have h1 : (near : ℝ) ≤ (3 : ℝ) ^ (M - (M + 1 + d - α - 1) / 2) := by exact_mod_cast hc
    have h2 : (3 : ℝ) ^ d * 3 ^ (M - (M + 1 + d - α - 1) / 2) ≤
        2 * (3 : ℝ) ^ ((M + 1 + d + α) / 2 + 1) := by
      rw [← pow_add]
      have : (3 : ℝ) ^ (d + (M - (M + 1 + d - α - 1) / 2)) ≤ (3 : ℝ) ^ ((M + 1 + d + α) / 2 + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 3) ((M + 1 + d + α) / 2 + 1)]
    have := mul_le_mul_of_nonneg_left h1 hd0.le
    have : (0 : ℝ) ≤ 3 ^ (α + 1) := by positivity
    linarith
  · obtain ⟨K', hK'n, hK'1, hK'2⟩ := exists_exact_val _ (M + d) (by
      rwa [show M + d + 1 = M + 1 + d by ring])
    have hpos : (0 : ℝ) ≤ 3 ^ (α + 1) := by positivity
    rcases Nat.lt_or_ge K' (α + 2) with h8 | h8
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + d) (by omega) hK'1 hK'2 hl3
        (Or.inl h8) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0, mul_zero]; linarith
    obtain ⟨m, hm | hm⟩ : ∃ m, K' = α + 2 + 2 * m ∨ K' = α + 2 + 2 * m + 1 :=
      ⟨(K' - (α + 2)) / 2, by omega⟩
    · subst hm
      have hc := card_roots_le_of_critical hLQ hu (L := M + 1 + d) (m := m) (by omega) hK'1 hK'2
        hl3 M
      have hT := hterm (α + 2 + 2 * m) (mem_range.2 (by omega)) (hev_of _ (by omega) hK'1)
      rw [show M - (M + 1 + d - (α + 2) - m) = α + 1 + m - d by omega] at hc
      have h1 : (near : ℝ) ≤ 2 * (3 : ℝ) ^ (α + 1 + m - d) := by exact_mod_cast hc
      have h2 : (3 : ℝ) ^ d * (2 * 3 ^ (α + 1 + m - d)) ≤
          2 * (3 : ℝ) ^ ((α + 2 + 2 * m + α) / 2 + 1) := by
        rw [mul_left_comm, ← pow_add, show d + (α + 1 + m - d) = α + 1 + m by omega]
        have : (3 : ℝ) ^ (α + 1 + m) ≤ (3 : ℝ) ^ ((α + 2 + 2 * m + α) / 2 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have := mul_le_mul_of_nonneg_left h1 hd0.le
      linarith
    · have := card_roots_eq_zero_of_critical hLQ hu (L := M + 1 + d) (by omega) hK'1 hK'2 hl3
        (Or.inr ⟨m, by omega⟩) M
      have h0 : (near : ℝ) = 0 := by rw [hnear]; exact_mod_cast this
      rw [h0, mul_zero]; linarith

end NormalNumbers.CollatzMirror.Sibling
