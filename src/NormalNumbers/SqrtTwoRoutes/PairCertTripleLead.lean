/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertCell

/-!
# An absorbed triple that contains the leader

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

`PairCertCell.triple_lower` absorbs one opposite-sign middle term `m` by two leader-sign terms
other than the leader.  At a resonant ray the side's leader is an extreme term of the face, and
the only available triple may contain it (the `δ = 1/16` certificate at `s = 1/3` and `2/3`).
Completing the square instead keeps part of the leader: if
`c_m² + 4 c₁ c' ≤ 4 c₁ c₂` (signed by `σ`) and `0 ≤ c' ≤ σ c₂`, then
`|Σ_good| ≥ c' X^a₂ U^b₂`, where `g₂ = (c₂, a₂, b₂)` is the leader.  This is `absorb_middle`
applied with `b = σ c₂ - c'`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- **Good group with a leader-inclusive absorbed triple** `(g1, m, g2)`, `g2` the leader. -/
theorem triple_lower_lead (ts : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (p : ℤ × ℕ × ℕ → Bool)
    (g1 m g2 : ℤ × ℕ × ℕ) (c' : ℤ) (S : Terms)
    (hf1 : (ts.filter p).filter (goodP σ) = ts.filter (goodP σ))
    (hf2 : (ts.filter p).filter (fun t => !goodP σ t) = [m])
    (hS : S.Sublist (ts.filter (goodP σ))) (hperm : S.Perm [g1, g2])
    (hexp : g1.2.1 + g2.2.1 = 2 * m.2.1 ∧ g1.2.2 + g2.2.2 = 2 * m.2.2)
    (hc0 : 0 ≤ c') (hcb : c' ≤ σ * g2.1)
    (hcoef : m.1^2 + 4 * (σ * g1.1) * c' ≤ 4 * g1.1 * g2.1)
    (X U : ℝ) (hX : 0 < X) (hU : 0 < U) :
    |((((c', g2.2.1, g2.2.2) : ℤ × ℕ × ℕ).1 : ℤ) : ℝ)| * X^g2.2.1 * U^g2.2.2 ≤ |sval (ts.filter p) X U| := by
  have hsplit := sval_filter (ts.filter p) (goodP σ) X U
  rw [hf1, hf2] at hsplit
  have hsignG : ∀ t ∈ ts.filter (goodP σ), 0 ≤ σ * t.1 := by
    intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this
  have hsub := sign_sublist _ _ σ X U hX hU hsignG hS
  have hSeq : sval S X U = tval g1 X U + tval g2 X U := by
    have : sval S X U = sval [g1, g2] X U := by
      unfold sval; exact (hperm.map _).sum_eq
    rw [this]; simp [sval]
  have hmem : ∀ t ∈ [g1, g2], 0 ≤ σ * t.1 := fun t ht => hsignG t (hS.subset (hperm.symm.subset ht))
  have h1 := hmem g1 (by simp)
  have hσ2 : (σ:ℝ)^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2z : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- the triple keeps `c'` of the leader
  have htrip : (c':ℝ) * (X^g2.2.1 * U^g2.2.2) ≤
      (σ:ℝ) * (tval g1 X U + tval m X U + tval g2 X U) := by
    unfold tval
    have hb0 : (0:ℝ) ≤ (σ:ℝ) * g2.1 - c' := by
      have : (c':ℤ) ≤ σ * g2.1 := hcb; exact sub_nonneg.mpr (by exact_mod_cast this)
    have hab := absorb_middle (a := (σ:ℝ) * g1.1) (b := (σ:ℝ) * g2.1 - c') (e := -((σ:ℝ) * m.1))
      (p := X^g1.2.1 * U^g1.2.2) (q := X^g2.2.1 * U^g2.2.2) (m := X^m.2.1 * U^m.2.2)
      (by exact_mod_cast h1) hb0 (by positivity) (by positivity)
      (by
        have hz : m.1^2 ≤ 4 * (σ * g1.1) * (σ * g2.1 - c') := by
          have : 4 * (σ * g1.1) * (σ * g2.1 - c') = σ^2 * (4 * g1.1 * g2.1) - 4 * (σ * g1.1) * c' := by
            ring
          rw [this, hσ2z, one_mul]; linarith
        have hr : ((m.1:ℝ))^2 ≤ 4 * ((σ:ℝ) * g1.1) * ((σ:ℝ) * g2.1 - c') := by exact_mod_cast hz
        calc (-((σ:ℝ) * m.1))^2 = (σ:ℝ)^2 * (m.1:ℝ)^2 := by ring
          _ = (m.1:ℝ)^2 := by rw [hσ2, one_mul]
          _ ≤ _ := hr)
      (by
        have e1 : m.2.1 * 2 = g1.2.1 + g2.2.1 := by omega
        have e2 : m.2.2 * 2 = g1.2.2 + g2.2.2 := by omega
        rw [mul_pow, ← pow_mul, ← pow_mul, e1, e2, pow_add, pow_add]; ring)
    nlinarith [hab]
  have hmval : sval [m] X U = tval m X U := by simp [sval]
  have hσabs : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hc'abs : |((c':ℤ):ℝ)| = (c':ℝ) := abs_of_nonneg (by exact_mod_cast hc0)
  calc |((((c', g2.2.1, g2.2.2) : ℤ × ℕ × ℕ).1 : ℤ) : ℝ)| * X^g2.2.1 * U^g2.2.2
      = (c':ℝ) * (X^g2.2.1 * U^g2.2.2) := by
        show |((c':ℤ):ℝ)| * X^g2.2.1 * U^g2.2.2 = _
        rw [hc'abs]; ring
    _ ≤ (σ:ℝ) * sval (ts.filter p) X U := by
        rw [hsplit, mul_add, hmval]; rw [hSeq] at hsub; nlinarith [htrip, hsub]
    _ ≤ |(σ:ℝ) * sval (ts.filter p) X U| := le_abs_self _
    _ = _ := by rw [abs_mul, hσabs, one_mul]

end NormalNumbers.SqrtTwoRoutes.PairCert

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- One absorbed triple with a share `w` of its right end: `σ (g₁ + m) + w X^a₂ U^b₂ ≥ 0`. -/
theorem triple_share (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (g1 m g2 : ℤ × ℕ × ℕ) (w : ℝ) (X U : ℝ)
    (hX : 0 < X) (hU : 0 < U) (h1 : 0 ≤ σ * g1.1) (hw : 0 ≤ w)
    (hexp : g1.2.1 + g2.2.1 = 2 * m.2.1 ∧ g1.2.2 + g2.2.2 = 2 * m.2.2)
    (hcoef : ((m.1:ℝ))^2 ≤ 4 * ((σ:ℝ) * g1.1) * w) :
    0 ≤ (σ:ℝ) * (tval g1 X U + tval m X U) + w * (X^g2.2.1 * U^g2.2.2) := by
  unfold tval
  have hσ2 : (σ:ℝ)^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hab := absorb_middle (a := (σ:ℝ) * g1.1) (b := w) (e := -((σ:ℝ) * m.1))
    (p := X^g1.2.1 * U^g1.2.2) (q := X^g2.2.1 * U^g2.2.2) (m := X^m.2.1 * U^m.2.2)
    (by exact_mod_cast h1) hw (by positivity) (by positivity)
    (by
      calc (-((σ:ℝ) * m.1))^2 = (σ:ℝ)^2 * (m.1:ℝ)^2 := by ring
        _ = (m.1:ℝ)^2 := by rw [hσ2, one_mul]
        _ ≤ _ := hcoef)
    (by
      have e1 : m.2.1 * 2 = g1.2.1 + g2.2.1 := by omega
      have e2 : m.2.2 * 2 = g1.2.2 + g2.2.2 := by omega
      rw [mul_pow, ← pow_mul, ← pow_mul, e1, e2, pow_add, pow_add]; ring)
  nlinarith [hab]

/-- **Good group with two absorbed triples sharing their middle good term** `g₂`:
the chain `g₁, m₁, g₂, m₂, g₃` with `c_{m₁}² ≤ 4 c₁ w` and `c_{m₂}² ≤ 4 (c₂ - w) c₃` (signed by
`σ`, `0 ≤ w ≤ σ c₂`), and a leader outside the chain.  Then `|Σ_good| ≥ |c_lead| X^a U^b`.  The
`δ = 1/16` certificate needs it at `s = 1/2` (piece 14). -/
theorem double_triple_lower (ts : Terms) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (p : ℤ × ℕ × ℕ → Bool)
    (lead g1 m1 g2 m2 g3 : ℤ × ℕ × ℕ) (w : ℤ) (S : Terms)
    (hf1 : (ts.filter p).filter (goodP σ) = ts.filter (goodP σ))
    (hf2 : (ts.filter p).filter (fun t => !goodP σ t) = [m1, m2])
    (hS : S.Sublist (ts.filter (goodP σ))) (hperm : S.Perm [lead, g1, g2, g3])
    (hexp1 : g1.2.1 + g2.2.1 = 2 * m1.2.1 ∧ g1.2.2 + g2.2.2 = 2 * m1.2.2)
    (hexp2 : g3.2.1 + g2.2.1 = 2 * m2.2.1 ∧ g3.2.2 + g2.2.2 = 2 * m2.2.2)
    (hw0 : 0 ≤ w) (hw : w ≤ σ * g2.1)
    (hc1 : m1.1^2 ≤ 4 * (σ * g1.1) * w) (hc2 : m2.1^2 ≤ 4 * (σ * g3.1) * (σ * g2.1 - w))
    (X U : ℝ) (hX : 0 < X) (hU : 0 < U) :
    |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2 ≤ |sval (ts.filter p) X U| := by
  have hsplit := sval_filter (ts.filter p) (goodP σ) X U
  rw [hf1, hf2] at hsplit
  have hsignG : ∀ t ∈ ts.filter (goodP σ), 0 ≤ σ * t.1 := by
    intro t ht; have := (List.mem_filter.mp ht).2; simpa [goodP] using this
  have hsub := sign_sublist _ _ σ X U hX hU hsignG hS
  have hSeq : sval S X U = tval lead X U + tval g1 X U + tval g2 X U + tval g3 X U := by
    have : sval S X U = sval [lead, g1, g2, g3] X U := by
      unfold sval; exact (hperm.map _).sum_eq
    rw [this]; simp [sval]; ring
  have hmem : ∀ t ∈ [lead, g1, g2, g3], 0 ≤ σ * t.1 :=
    fun t ht => hsignG t (hS.subset (hperm.symm.subset ht))
  have hl := hmem lead (by simp)
  have h1 := hmem g1 (by simp)
  have h3 := hmem g3 (by simp)
  have hσ2 : (σ:ℝ)^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have t1 := triple_share σ hσ g1 m1 g2 (w:ℝ) X U hX hU h1 (by exact_mod_cast hw0) hexp1
    (by exact_mod_cast hc1)
  have t2 := triple_share σ hσ g3 m2 g2 ((σ:ℝ) * g2.1 - w) X U hX hU h3
    (by have : (w:ℝ) ≤ (σ:ℝ) * g2.1 := by exact_mod_cast hw
        linarith) hexp2 (by exact_mod_cast hc2)
  have hg2 : (σ:ℝ) * tval g2 X U = (σ:ℝ) * g2.1 * (X^g2.2.1 * U^g2.2.2) := by unfold tval; ring
  have hlead : (σ:ℝ) * tval lead X U = |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2 := by
    unfold tval
    have : |(lead.1:ℝ)| = (σ:ℝ) * lead.1 := by
      rcases hσ with rfl | rfl
      · simp only [Int.cast_one, one_mul]; exact abs_of_nonneg (by exact_mod_cast (by simpa using hl))
      · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
        exact abs_of_nonpos (by have : (0:ℤ) ≤ -lead.1 := by simpa using hl
                                have : (lead.1:ℝ) ≤ 0 := by exact_mod_cast (by omega : lead.1 ≤ 0)
                                exact this)
    rw [this]; ring
  have hmval : sval [m1, m2] X U = tval m1 X U + tval m2 X U := by simp [sval]
  have hσabs : |(σ:ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
  calc |(lead.1:ℝ)| * X^lead.2.1 * U^lead.2.2
      ≤ (σ:ℝ) * sval (ts.filter p) X U := by
        rw [hsplit, mul_add, hmval]; rw [hSeq] at hsub; nlinarith [t1, t2, hsub, hlead, hg2]
    _ ≤ |(σ:ℝ) * sval (ts.filter p) X U| := le_abs_self _
    _ = _ := by rw [abs_mul, hσabs, one_mul]

end NormalNumbers.SqrtTwoRoutes.PairCert
