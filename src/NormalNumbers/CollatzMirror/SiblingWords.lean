/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.DualSyracuseSibling
import NormalNumbers.CollatzMirror.DualSyracuseRatioPos

/-!
# Word sums for the sibling family (lane G, lap 29)

Toward the sibling first-disagreement identity `sibUnitMass_succ_eq` (`DiskMean.lean`):
* `hasSum_sibTerm`: `φ^{(r)}_n(c) = Σ_w 2^{-|w|} e(c K_w / 3^{n+1})`, `K_w = wordVal r w`
  (first list letter outermost; `Fin.cons` convention).
* `sum_norm_sq_sibChar`: Parseval, `Σ_{c<M} |φ(qc)|² = Σ_{w,w'} 2^{-|w|-|w'|} M [M ∣ K_w − K_{w'}]`
  whenever `qM = 3^{n+1}`.
* `sibUnitMass_eq_tsum`: `U_n = S_n(3^{n+1}) − S_n(3^n)`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset ComplexConjugate
open NormalNumbers.CollatzMirror NormalNumbers.ConjecturePoolCollatzFourier
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg summable_wt summable_wt_prod sum_range_ex_mul
  summable_quarter_pow_succ tsum_quarter_pow_succ)

/-- The sibling dual variable of a word (letters `a ↦` valuation `a + 1`, first letter outermost). -/
def sibK (r : ℕ) {n : ℕ} (w : Fin n → ℕ) : ℕ := wordVal r (List.ofFn w)

theorem sibK_cons (r a : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    sibK r (Fin.cons a w : Fin (n + 1) → ℕ) = 1 + 3 * r ^ (a + 1) * sibK r w := by
  simp [sibK, List.ofFn_succ, wordVal]

theorem wt_cons (a : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    wt (Fin.cons a w : Fin (n + 1) → ℕ) = (1 / 2 : ℝ) ^ (a + 1) * wt w := by
  unfold wt
  rw [Fin.sum_univ_succ, pow_add]
  simp

/-- The word term of the sibling characteristic function. -/
noncomputable def sibTerm (r n c : ℕ) (w : Fin n → ℕ) : ℂ :=
  (wt w : ℂ) * ex ((c : ℝ) * sibK r w / 3 ^ (n + 1))

theorem norm_sibTerm (r n c : ℕ) (w : Fin n → ℕ) : ‖sibTerm r n c w‖ = wt w := by
  rw [sibTerm, norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wt_nonneg w)]

theorem sibTerm_cons (r n c a : ℕ) (w : Fin n → ℕ) :
    sibTerm r (n + 1) c (Fin.cons a w) = ex ((c : ℝ) / 3 ^ (n + 2)) *
      ((1 / 2 : ℂ) ^ (a + 1) * sibTerm r n (c * r ^ (a + 1)) w) := by
  unfold sibTerm
  rw [sibK_cons, wt_cons]
  have e : (c : ℝ) * ((1 + 3 * r ^ (a + 1) * sibK r w : ℕ) : ℝ) / 3 ^ (n + 1 + 1)
      = (c : ℝ) / 3 ^ (n + 2) + ((c * r ^ (a + 1) : ℕ) : ℝ) * (sibK r w : ℝ) / 3 ^ (n + 1) := by
    push_cast
    field_simp
    ring
  rw [e, ex_add']
  push_cast
  ring

theorem hasSum_sibTerm (r n : ℕ) : ∀ c : ℕ, HasSum (sibTerm r n c) (sibChar r n c) := by
  induction n with
  | zero =>
    intro c
    have := hasSum_fintype (sibTerm r 0 c)
    convert this using 1
    simp [sibTerm, sibChar, sibK, wordVal, wt]
  | succ n ih =>
    intro c
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff]
    set F : ℕ × (Fin n → ℕ) → ℂ := fun p => ex ((c : ℝ) / 3 ^ (n + 2)) *
      ((1 / 2 : ℂ) ^ (p.1 + 1) * sibTerm r n (c * r ^ (p.1 + 1)) p.2) with hF
    have hcomp : sibTerm r (n + 1) c ∘ (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)) = F := by
      funext p
      simp only [Function.comp_apply, hF]
      exact sibTerm_cons r n c p.1 p.2
    rw [hcomp]
    have hW := hasSum_wordWeight n
    have hnorm : Summable (fun p : ℕ × (Fin n → ℕ) =>
        (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (∑ i, (p.2 i + 1))) :=
      Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
        (g := fun w : Fin n → ℕ => (1 / 2 : ℝ) ^ (∑ i, (w i + 1))) summable_half_pow_succ
        hW.summable
        (fun a => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a + 1); positivity)
        (fun w => by show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (∑ i, (w i + 1)); positivity)
    have hFs : Summable F := by
      refine Summable.of_norm_bounded hnorm (fun p => ?_)
      simp only [hF, norm_mul, norm_ex, one_mul, norm_pow, norm_half_complex, norm_sibTerm]
      exact le_refl _
    convert hFs.hasSum using 1
    rw [hFs.tsum_prod' (fun a => hFs.prod_factor a)]
    rw [sibChar, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF]
    rw [tsum_mul_left, tsum_mul_left, (ih _).tsum_eq]

/-- The weighted pair-collision sum `S_n(M) = Σ_{w,w'} 2^{-|w|-|w'|} M [M ∣ K_w − K_{w'}]`. -/
noncomputable def pairSum (r n M : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if (M : ℤ) ∣ ((sibK r p.1 : ℤ) - sibK r p.2) then (M : ℝ) else 0)

/-- **Parseval for the sibling.**  If `q M = 3^{n+1}`, `Σ_{c<M} |φ(qc)|² = S_n(M)`. -/
theorem sum_norm_sq_sibChar (r n q M : ℕ) (hqM : q * M = 3 ^ (n + 1)) :
    ∑ c ∈ range M, ‖sibChar r n (q * c)‖ ^ 2 = pairSum r n M := by
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hqM; exact absurd hqM.symm (by positivity)
    · exact h
  set K : (Fin n → ℕ) → ℕ := fun w => sibK r w with hK
  have hprod : ∀ c : ℕ, sibChar r n (q * c) * conj (sibChar r n (q * c))
      = ∑' p : (Fin n → ℕ) × (Fin n → ℕ), ((wt p.1 * wt p.2 : ℝ) : ℂ)
          * ex ((c : ℝ) * (((K p.1 : ℤ) - K p.2 : ℤ) : ℝ) / M) := by
    intro c
    rw [← (hasSum_sibTerm r n (q * c)).tsum_eq, Complex.conj_tsum]
    have h1 : Summable fun w => ‖sibTerm r n (q * c) w‖ :=
      (summable_wt n).congr (fun w => by rw [norm_sibTerm])
    have h2 : Summable fun w => ‖conj (sibTerm r n (q * c) w)‖ :=
      (summable_wt n).congr (fun w => by rw [Complex.norm_conj, norm_sibTerm])
    rw [tsum_mul_tsum_of_summable_norm h1 h2]
    refine tsum_congr fun p => ?_
    unfold sibTerm
    rw [map_mul, Complex.conj_ofReal, ← ex_neg']
    have hq : ((q : ℝ) * M) = 3 ^ (n + 1) := by exact_mod_cast hqM
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hq0 : (q : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      exact absurd hq.symm (by positivity)
    have e : (c : ℝ) * (((K p.1 : ℤ) - K p.2 : ℤ) : ℝ) / M
        = ((q * c : ℕ) : ℝ) * (sibK r p.1 : ℝ) / 3 ^ (n + 1)
          + -(((q * c : ℕ) : ℝ) * (sibK r p.2 : ℝ) / 3 ^ (n + 1)) := by
      simp only [hK]
      rw [← hq]
      push_cast
      field_simp
      ring
    rw [e, ex_add']
    push_cast
    ring
  have hsumm : ∀ c ∈ range M, Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) =>
      ((wt p.1 * wt p.2 : ℝ) : ℂ) * ex ((c : ℝ) * (((K p.1 : ℤ) - K p.2 : ℤ) : ℝ) / M)) := by
    intro c _
    refine Summable.of_norm_bounded (summable_wt_prod n) (fun p => ?_)
    rw [norm_mul, norm_ex, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (wt_nonneg _) (wt_nonneg _))]
  have hsum : ((∑ c ∈ range M, ‖sibChar r n (q * c)‖ ^ 2 : ℝ) : ℂ)
      = ((pairSum r n M : ℝ) : ℂ) := by
    have h1 : ((∑ c ∈ range M, ‖sibChar r n (q * c)‖ ^ 2 : ℝ) : ℂ)
        = ∑ c ∈ range M, sibChar r n (q * c) * conj (sibChar r n (q * c)) := by
      push_cast
      refine sum_congr rfl fun c _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h1, sum_congr rfl (fun c _ => hprod c), ← Summable.tsum_finsetSum hsumm]
    unfold pairSum
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun p => ?_
    rw [← mul_sum, sum_range_ex_mul M hM0]
    simp only [hK]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast hsum

/-- **The unit second moment as a pair sum:** `U_n = S_n(3^{n+1}) − S_n(3^n)`. -/
theorem sibUnitMass_eq_pairSum (r n : ℕ) :
    sibUnitMass r n = pairSum r n (3 ^ (n + 1)) - pairSum r n (3 ^ n) := by
  rw [← sum_norm_sq_sibChar r n 1 (3 ^ (n + 1)) (by ring),
    ← sum_norm_sq_sibChar r n 3 (3 ^ n) (by ring)]
  simp only [one_mul]
  unfold sibUnitMass unitRes
  rw [eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not (range (3 ^ (n + 1)))
    (fun c => ¬ 3 ∣ c)]
  congr 1
  refine sum_nbij' (fun c => 3 * c) (fun c => c / 3) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_range, not_not] at hc ⊢
    rw [pow_succ]
    omega
  · intro c hc
    simp only [mem_filter, mem_range, not_not] at hc ⊢
    rw [pow_succ] at hc
    omega
  · intro c _
    omega
  · intro c hc
    simp only [mem_filter, not_not] at hc
    omega
  · intro c _
    rfl


/-! ### Pair bookkeeping -/

theorem hasSum_wt_prod (n : ℕ) :
    HasSum (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2) 1 := by
  have h1 : HasSum (fun w : Fin n → ℕ => wt w) 1 := hasSum_wordWeight n
  simpa using h1.mul h1 (summable_wt_prod n)

/-- Letter weights of a pair of first (or last) letters. -/
noncomputable def letG (q : ℕ × ℕ) : ℝ := (1 / 2 : ℝ) ^ (q.1 + 1) * (1 / 2 : ℝ) ^ (q.2 + 1)

theorem letG_nonneg (q : ℕ × ℕ) : 0 ≤ letG q := by unfold letG; positivity

theorem hasSum_half_succ : HasSum (fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) 1 := by
  have := summable_half_pow_succ.hasSum
  rwa [tsum_half_pow_succ] at this

theorem summable_letG : Summable letG :=
  Summable.mul_of_nonneg (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
    (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1)) summable_half_pow_succ summable_half_pow_succ
    (fun a => by positivity) (fun a => by positivity)

theorem tsum_letG : ∑' q, letG q = 1 := by
  have h := tsum_mul_tsum_of_summable_norm (f := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
    (g := fun a : ℕ => (1 / 2 : ℝ) ^ (a + 1))
    (summable_half_pow_succ.congr fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
    (summable_half_pow_succ.congr fun a => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)])
  rw [hasSum_half_succ.tsum_eq, one_mul] at h
  unfold letG
  exact h.symm

theorem summable_wt_ite {n : ℕ} (M : ℝ) (hM : 0 ≤ M)
    (P : (Fin n → ℕ) × (Fin n → ℕ) → Prop) [DecidablePred P] :
    Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2 * if P p then M else 0) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((summable_wt_prod n).mul_left M)
  · have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> positivity
  · have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]; positivity

theorem summable_letG_wt_ite {n : ℕ} (M : ℝ) (hM : 0 ≤ M)
    (P : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) → Prop) [DecidablePred P] :
    Summable (fun x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) =>
      letG x.1 * (wt x.2.1 * wt x.2.2 * if P x then M else 0)) := by
  have hb : Summable (fun x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) =>
      letG x.1 * (wt x.2.1 * wt x.2.2)) :=
    Summable.mul_of_nonneg (f := letG) (g := fun p : (Fin n → ℕ) × (Fin n → ℕ) => wt p.1 * wt p.2)
      summable_letG (summable_wt_prod n) letG_nonneg
      (fun p => mul_nonneg (wt_nonneg _) (wt_nonneg _))
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (hb.mul_left M)
  · have := letG_nonneg x.1; have := wt_nonneg x.2.1; have := wt_nonneg x.2.2
    split_ifs <;> positivity
  · have := letG_nonneg x.1; have := wt_nonneg x.2.1; have := wt_nonneg x.2.2
    split_ifs
    · apply le_of_eq; ring
    · rw [mul_zero, mul_zero]; positivity

/-- Splitting two `(n+1)`-letter words at their first letters. -/
def consPairEquiv (n : ℕ) :
    (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) :=
  (Equiv.prodProdProdComm ℕ ℕ (Fin n → ℕ) (Fin n → ℕ)).trans
    ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ).prodCongr (Fin.consEquiv fun _ : Fin (n + 1) => ℕ))

theorem consPairEquiv_apply (n : ℕ) (x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ))) :
    consPairEquiv n x = (Fin.cons x.1.1 x.2.1, Fin.cons x.1.2 x.2.2) := rfl

/-- Splitting two `(n+1)`-letter words at their last letters. -/
def snocPairEquiv (n : ℕ) :
    (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) :=
  (Equiv.prodProdProdComm ℕ ℕ (Fin n → ℕ) (Fin n → ℕ)).trans
    ((Fin.snocEquiv fun _ : Fin (n + 1) => ℕ).prodCongr (Fin.snocEquiv fun _ : Fin (n + 1) => ℕ))

theorem snocPairEquiv_apply (n : ℕ) (x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ))) :
    snocPairEquiv n x = (Fin.snoc x.2.1 x.1.1, Fin.snoc x.2.2 x.1.2) := rfl

theorem wt_snoc (a : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    wt (Fin.snoc w a : Fin (n + 1) → ℕ) = (1 / 2 : ℝ) ^ (a + 1) * wt w := by
  unfold wt
  rw [sum_snoc_succ, pow_add]

theorem wordVal_append_single (r a : ℕ) :
    ∀ l : List ℕ, ∃ m : ℕ, wordVal r (l ++ [a]) = wordVal r l + 3 ^ (l.length + 1) * m
  | [] => ⟨r ^ (a + 1), by simp [wordVal]⟩
  | b :: l => by
    obtain ⟨m, hm⟩ := wordVal_append_single r a l
    refine ⟨r ^ (b + 1) * m, ?_⟩
    simp only [List.cons_append, wordVal, hm, List.length_cons]
    ring

theorem sibK_snoc (r a : ℕ) {n : ℕ} (w : Fin n → ℕ) :
    ∃ m : ℕ, sibK r (Fin.snoc w a : Fin (n + 1) → ℕ) = sibK r w + 3 ^ (n + 1) * m := by
  obtain ⟨m, hm⟩ := wordVal_append_single r a (List.ofFn w)
  refine ⟨m, ?_⟩
  have hl : List.ofFn (Fin.snoc w a : Fin (n + 1) → ℕ) = List.ofFn w ++ [a] := by
    rw [List.ofFn_succ']
    simp
  simp only [sibK, hl, hm, List.length_ofFn]

/-- **The last letter is invisible mod `3^{n+1}`:** `S_{n+1}(3^{n+1}) = S_n(3^{n+1})`. -/
theorem pairSum_succ_low (r n : ℕ) : pairSum r (n + 1) (3 ^ (n + 1)) = pairSum r n (3 ^ (n + 1)) := by
  unfold pairSum
  rw [← (snocPairEquiv n).tsum_eq]
  set T : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun p => wt p.1 * wt p.2 *
    (if ((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((sibK r p.1 : ℤ) - sibK r p.2)
      then ((3 ^ (n + 1) : ℕ) : ℝ) else 0) with hT
  have hpt : ∀ x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)),
      (fun p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) => wt p.1 * wt p.2 *
        (if ((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((sibK r p.1 : ℤ) - sibK r p.2)
          then ((3 ^ (n + 1) : ℕ) : ℝ) else 0)) (snocPairEquiv n x)
      = letG x.1 * T x.2 := by
    intro x
    rw [snocPairEquiv_apply]
    simp only [wt_snoc, hT]
    obtain ⟨m1, h1⟩ := sibK_snoc r x.1.1 x.2.1
    obtain ⟨m2, h2⟩ := sibK_snoc r x.1.2 x.2.2
    have hiff : (((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((sibK r (Fin.snoc x.2.1 x.1.1 : Fin (n + 1) → ℕ) : ℤ)
        - sibK r (Fin.snoc x.2.2 x.1.2 : Fin (n + 1) → ℕ))) ↔
        (((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((sibK r x.2.1 : ℤ) - sibK r x.2.2)) := by
      rw [h1, h2]
      push_cast
      have e : ((sibK r x.2.1 : ℤ) + 3 ^ (n + 1) * m1) - (sibK r x.2.2 + 3 ^ (n + 1) * m2)
          = ((sibK r x.2.1 : ℤ) - sibK r x.2.2) + 3 ^ (n + 1) * ((m1 : ℤ) - m2) := by ring
      rw [e]
      exact (dvd_add_left (dvd_mul_right _ _))
    unfold letG
    by_cases hB : ((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((sibK r x.2.1 : ℤ) - sibK r x.2.2)
    · rw [if_pos (hiff.2 hB), if_pos hB]; ring
    · rw [if_neg (mt hiff.1 hB), if_neg hB]; ring
  rw [tsum_congr hpt]
  have hTn : ∀ p, 0 ≤ T p := fun p => by
    simp only [hT]
    have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> positivity
  rw [← tsum_mul_tsum_of_summable_norm (f := letG) (g := T)
    (summable_letG.congr fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (letG_nonneg q)])
    ((summable_wt_ite (((3 ^ (n + 1) : ℕ) : ℝ)) (by positivity) _).congr fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hTn p)])]
  rw [tsum_letG, one_mul]

/-- `T_n(a, a') = Σ_{w,w'} 2^{-|w|-|w'|} 3^{n+1} [r^{a+1} K_w ≡ r^{a'+1} K_{w'} mod 3^{n+1}]`. -/
noncomputable def twoCorr (r n a a' : ℕ) : ℝ :=
  ∑' p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
    (if ((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((r : ℤ) ^ (a + 1) * sibK r p.1 - (r : ℤ) ^ (a' + 1) * sibK r p.2)
      then ((3 ^ (n + 1) : ℕ) : ℝ) else 0)

/-- **Split at the first letters:** `S_{n+1}(3^{n+2}) = 3 Σ_{a,a'} 2^{-a-a'-2} T_n(a, a')`. -/
theorem pairSum_succ_high (r n : ℕ) :
    pairSum r (n + 1) (3 ^ (n + 2)) = 3 * ∑' q : ℕ × ℕ, letG q * twoCorr r n q.1 q.2 := by
  unfold pairSum
  rw [← (consPairEquiv n).tsum_eq]
  set P : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) → Prop := fun x =>
    ((3 ^ (n + 1) : ℕ) : ℤ) ∣ ((r : ℤ) ^ (x.1.1 + 1) * sibK r x.2.1 - (r : ℤ) ^ (x.1.2 + 1) * sibK r x.2.2)
    with hP
  have hpt : ∀ x : (ℕ × ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)),
      (fun p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ) => wt p.1 * wt p.2 *
        (if ((3 ^ (n + 2) : ℕ) : ℤ) ∣ ((sibK r p.1 : ℤ) - sibK r p.2)
          then ((3 ^ (n + 2) : ℕ) : ℝ) else 0)) (consPairEquiv n x)
      = 3 * (letG x.1 * (wt x.2.1 * wt x.2.2 *
        (if P x then ((3 ^ (n + 1) : ℕ) : ℝ) else 0))) := by
    intro x
    simp only [consPairEquiv_apply, wt_cons, sibK_cons]
    have hiff : (((3 ^ (n + 2) : ℕ) : ℤ) ∣ (((1 + 3 * r ^ (x.1.1 + 1) * sibK r x.2.1 : ℕ) : ℤ)
        - ((1 + 3 * r ^ (x.1.2 + 1) * sibK r x.2.2 : ℕ) : ℤ))) ↔ P x := by
      simp only [hP]
      have e : (((1 + 3 * r ^ (x.1.1 + 1) * sibK r x.2.1 : ℕ) : ℤ)
          - ((1 + 3 * r ^ (x.1.2 + 1) * sibK r x.2.2 : ℕ) : ℤ))
          = 3 * ((r : ℤ) ^ (x.1.1 + 1) * sibK r x.2.1 - (r : ℤ) ^ (x.1.2 + 1) * sibK r x.2.2) := by
        push_cast; ring
      have h3 : ((3 ^ (n + 2) : ℕ) : ℤ) = 3 * ((3 ^ (n + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [e, h3]
      exact mul_dvd_mul_iff_left (by norm_num)
    unfold letG
    by_cases hB : P x
    · rw [if_pos (hiff.2 hB), if_pos hB]; push_cast; ring
    · rw [if_neg (mt hiff.1 hB), if_neg hB]; ring
  rw [tsum_congr hpt, tsum_mul_left]
  congr 1
  have hs := summable_letG_wt_ite (n := n) (((3 ^ (n + 1) : ℕ) : ℝ)) (by positivity) P
  rw [hs.tsum_prod' (fun q => hs.prod_factor q)]
  refine tsum_congr fun q => ?_
  dsimp only
  rw [tsum_mul_left]
  rfl

theorem dvd_iff_of_coprime_three {r : ℕ} (hr : r % 3 = 2) (k a : ℕ) (x : ℤ) :
    ((3 ^ k : ℕ) : ℤ) ∣ (r : ℤ) ^ a * x ↔ ((3 ^ k : ℕ) : ℤ) ∣ x := by
  constructor
  · intro h
    have hcop : IsCoprime ((3 ^ k : ℕ) : ℤ) ((r : ℤ) ^ a) := by
      push_cast
      refine IsCoprime.pow ?_
      rw [Int.prime_three.coprime_iff_not_dvd]
      omega
    exact hcop.dvd_of_dvd_mul_left h
  · intro h
    exact dvd_mul_of_dvd_right h _

/-- The diagonal: `T_n(a, a) = S_n(3^{n+1})`. -/
theorem twoCorr_diag {r : ℕ} (hr : r % 3 = 2) (n a : ℕ) :
    twoCorr r n a a = pairSum r n (3 ^ (n + 1)) := by
  unfold twoCorr pairSum
  refine tsum_congr fun p => ?_
  have e : (r : ℤ) ^ (a + 1) * sibK r p.1 - (r : ℤ) ^ (a + 1) * sibK r p.2
      = (r : ℤ) ^ (a + 1) * ((sibK r p.1 : ℤ) - sibK r p.2) := by ring
  rw [e, if_congr (dvd_iff_of_coprime_three hr _ _ _) rfl rfl]

theorem twoCorr_nonneg (r n a a' : ℕ) : 0 ≤ twoCorr r n a a' :=
  tsum_nonneg fun p => by
    have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> positivity

theorem twoCorr_le (r n a a' : ℕ) : twoCorr r n a a' ≤ 3 ^ (n + 1) := by
  unfold twoCorr
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (3 : ℝ) ^ (n + 1) * (wt p.1 * wt p.2) := by
        refine Summable.tsum_le_tsum (fun p => ?_) (summable_wt_ite _ (by positivity) _)
          ((summable_wt_prod n).mul_left _)
        have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
        split_ifs
        · push_cast; rw [mul_comm]
        · rw [mul_zero]; positivity
    _ = 3 ^ (n + 1) := by rw [tsum_mul_left, (hasSum_wt_prod n).tsum_eq, mul_one]

theorem summable_letG_twoCorr (r n : ℕ) :
    Summable (fun q : ℕ × ℕ => letG q * twoCorr r n q.1 q.2) :=
  Summable.of_nonneg_of_le (fun q => mul_nonneg (letG_nonneg q) (twoCorr_nonneg _ _ _ _))
    (fun q => mul_le_mul_of_nonneg_left (twoCorr_le r n q.1 q.2) (letG_nonneg q))
    (summable_letG.mul_right _)

/-- **The sibling identity, double-sum form.**  For `r ≡ 2 mod 3`,
`U_{n+1} = 3 Σ_{a ≠ a'} 2^{-a-a'-2} T_n(a, a')`. -/
theorem sibUnitMass_succ_eq_double {r : ℕ} (hr : r % 3 = 2) (n : ℕ) :
    sibUnitMass r (n + 1) =
      3 * ∑' q : ℕ × ℕ, letG q * (if q.1 = q.2 then 0 else twoCorr r n q.1 q.2) := by
  rw [sibUnitMass_eq_pairSum, show n + 1 + 1 = n + 2 by ring, pairSum_succ_high,
    pairSum_succ_low]
  set S := pairSum r n (3 ^ (n + 1)) with hS
  have hsplit : ∀ q : ℕ × ℕ, letG q * twoCorr r n q.1 q.2
      = letG q * (if q.1 = q.2 then 0 else twoCorr r n q.1 q.2)
        + (if q.1 = q.2 then letG q * S else 0) := by
    intro q
    split_ifs with h
    · rw [← h, twoCorr_diag hr]; ring
    · ring
  have hs1 : Summable (fun q : ℕ × ℕ => letG q * (if q.1 = q.2 then 0 else twoCorr r n q.1 q.2)) :=
    Summable.of_nonneg_of_le
      (fun q => mul_nonneg (letG_nonneg q) (by split_ifs; exact le_rfl; exact twoCorr_nonneg _ _ _ _))
      (fun q => mul_le_mul_of_nonneg_left (by split_ifs; exact twoCorr_nonneg _ _ _ _; exact le_rfl)
        (letG_nonneg q))
      (summable_letG_twoCorr r n)
  have hdiag : HasSum (fun q : ℕ × ℕ => if q.1 = q.2 then letG q * S else 0) (S / 3) := by
    have hinj : Function.Injective (fun a : ℕ => (a, a)) := fun a b h => by simpa using h
    have hval : HasSum (fun a : ℕ => letG (a, a) * S) (S / 3) := by
      have h4 : HasSum (fun a : ℕ => (1 / 4 : ℝ) ^ (a + 1)) (1 / 3) := by
        have := (summable_quarter_pow_succ).hasSum
        rwa [tsum_quarter_pow_succ] at this
      have hfun : (fun a : ℕ => letG (a, a) * S) = fun a => (1 / 4 : ℝ) ^ (a + 1) * S := by
        funext a; unfold letG; rw [← mul_pow]; norm_num
      rw [hfun, show S / 3 = 1 / 3 * S by ring]
      exact h4.mul_right S
    rw [← hinj.hasSum_iff (f := fun q : ℕ × ℕ => if q.1 = q.2 then letG q * S else 0)
      (fun q hq => by
        simp only [Set.mem_range, not_exists] at hq
        rw [if_neg]
        intro h
        exact hq q.1 (Prod.ext rfl h))]
    have hfun2 : ((fun q : ℕ × ℕ => if q.1 = q.2 then letG q * S else 0) ∘ fun a : ℕ => (a, a))
        = fun a => letG (a, a) * S := by
      funext a; simp
    rw [hfun2]
    exact hval
  rw [tsum_congr hsplit, Summable.tsum_add hs1 hdiag.summable, hdiag.tsum_eq]
  ring

end NormalNumbers.CollatzMirror.Sibling
