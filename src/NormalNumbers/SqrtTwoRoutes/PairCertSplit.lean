/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertTrunc

/-!
# The dyadic floor from a chunked truncated expansion

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

`coverC f P` expands the whole form in one kernel computation.  For the largest `δ = 1/16` piece
(`J = 40`, 213 terms) that single `decide +kernel` exceeds the 24 GiB memory guard, mostly in
the quadratic `Poly.normalize` over the full expansion.  The expansion is linear in the form, so
split `f = f₁ ++ ⋯ ++ fₖ`, certify each chunk's truncated expansion `expandC P fᵢ = Eᵢ` against a
literal polynomial in its own kernel check (and its own file), and then check only that the
merged literals `E₁ ++ ⋯ ++ Eₖ` cancel modulo the Pareto ideal (`coverJoin`).
`dyadicFloor_of_split` is the soundness theorem, with the same conclusion as
`dyadicFloor_of_coverC`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- The merged chunk expansions vanish modulo the Pareto ideal. -/
def coverJoin (P : List (ℕ × ℕ)) (Es : List Poly) : Bool :=
  (Poly.cut P (Poly.normalize Es.flatten)).all fun m => m.2.2.2 == 0

theorem eval_expandForm_append (f g : Form) (u Y j : ℤ) :
    (expandForm (f ++ g)).eval u Y j = (expandForm f).eval u Y j + (expandForm g).eval u Y j := by
  simp only [eval_expandForm, Form.eval, List.map_append, List.sum_append]

theorem ev_split (P : List (ℕ × ℕ)) (h t : ℕ) (U0 V0 j : ℤ) (E : ℕ)
    (hE : ∀ q ∈ P, E ≤ h*q.1 + (2*t+1)*q.2) (fs : List Form) (Es : List Poly)
    (hch : List.Forall₂ (fun f e => expandC P f = e) fs Es) :
    (expandForm fs.flatten).eval (2^h * U0) (2^(2*t+1) * V0) j ≡
      Poly.eval Es.flatten (2^h * U0) (2^(2*t+1) * V0) j [ZMOD 2^E] := by
  induction hch with
  | nil => simp [expandForm, Poly.normalize, Poly.eval, Int.ModEq]
  | @cons f e fs Es hfe _ ih =>
    rw [List.flatten_cons, List.flatten_cons, eval_expandForm_append, eval_append]
    refine Int.ModEq.add ?_ ih
    have := ev_expandC P h t U0 V0 j E hE f
    rw [hfe] at this
    exact this.symm

/-- **Soundness of the chunked truncated cover.** -/
theorem dyadicFloor_of_split (f : Form) (P : List (ℕ × ℕ)) (hP : P ≠ [])
    (fs : List Form) (Es : List Poly) (hf : fs.flatten = f)
    (hch : List.Forall₂ (fun f e => expandC P f = e) fs Es)
    (hcov : coverJoin P Es = true) : DyadicFloor f P := by
  subst hf
  intro h t U0 V0 j
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P.toFinset
    (fun q : ℕ × ℕ => h*q.1 + (2*t+1)*q.2) (by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil P hP
      exact ⟨a, List.mem_toFinset.mpr ha⟩)
  refine ⟨q, List.mem_toFinset.mp hq, ?_⟩
  have hE : ∀ q' ∈ P, h*q.1 + (2*t+1)*q.2 ≤ h*q'.1 + (2*t+1)*q'.2 :=
    fun q' hq' => hmin q' (List.mem_toFinset.mpr hq')
  have h1 := ev_split P h t U0 V0 j _ hE fs Es hch
  have h2 := ev_cut P h t U0 V0 j _ hE (Poly.normalize Es.flatten)
  rw [eval_normalize, eval_zero_of_all _ hcov] at h2
  exact Int.modEq_zero_iff_dvd.mp (h1.trans h2.symm)

end NormalNumbers.SqrtTwoRoutes.PairCert
