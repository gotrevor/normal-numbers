/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairCertPoly

/-!
# The dyadic floor by truncated expansion

Read `../../../MAZE.md` and `docs/sqrt-two-routes/pair-checker.md` (design and status).

`coverOK` expands the whole form in `(u, Y, j)` and checks each monomial against the Pareto floor
`P`.  For the `δ = 1/12` pieces this needs over 24 GB in the kernel.  Monomials that dominate a
point of `P` form a monomial ideal whose values at `u = 2^h U0`, `Y = 2^(2t+1) V0` are all
divisible by `2^E` (`E ≤ h α + (2t+1) β` on `P`).  So the expansion may be computed modulo that
ideal, dropping such monomials after every product (`Poly.cut`, `mulC`, `powC`, `expandC`), and
the floor holds as soon as the truncated expansion has only zero coefficients (`coverC`).
`dyadicFloor_of_coverC` is the soundness theorem, with the same conclusion as `dyadic_floor`.
-/

namespace NormalNumbers.SqrtTwoRoutes.PairCert

/-- The dyadic floor of a form: at every admissible scale some Pareto point divides. -/
def DyadicFloor (f : Form) (P : List (ℕ × ℕ)) : Prop :=
  ∀ (h t : ℕ) (U0 V0 j : ℤ), ∃ q ∈ P, (2:ℤ)^(h*q.1 + (2*t+1)*q.2) ∣
    (expandForm f).eval (2^h * U0) (2^(2*t+1) * V0) j

/-- The monomial dominates a point of `P`. -/
def domP (P : List (ℕ × ℕ)) (m : ℕ × ℕ × ℕ × ℤ) : Bool :=
  P.any fun q => decide (q.1 ≤ m.1 ∧ q.2 ≤ m.2.1)

def Poly.cut (P : List (ℕ × ℕ)) (p : Poly) : Poly := p.filter fun m => !domP P m

def Poly.mulC (P : List (ℕ × ℕ)) (p q : Poly) : Poly :=
  Poly.cut P (Poly.normalize (Poly.mulRaw p q))

def Poly.powC (P : List (ℕ × ℕ)) (p : Poly) : ℕ → Poly
  | 0 => Poly.one
  | n + 1 => Poly.mulC P (Poly.powC P p n) p

def termPolyC (P : List (ℕ × ℕ)) (t : ℕ × ℕ × ℕ × ℕ × ℤ) : Poly :=
  Poly.mulC P [(0, 0, 0, t.2.2.2.2)] (Poly.mulC P (Poly.powC P Xp t.1)
    (Poly.mulC P (Poly.powC P Yp t.2.1)
      (Poly.mulC P (Poly.powC P Bp t.2.2.1) (Poly.powC P jp t.2.2.2.1))))

def expandC (P : List (ℕ × ℕ)) (f : Form) : Poly :=
  Poly.cut P (Poly.normalize (f.flatMap (termPolyC P)))

/-- The truncated expansion vanishes: every surviving coefficient is zero. -/
def coverC (f : Form) (P : List (ℕ × ℕ)) : Bool :=
  (expandC P f).all fun m => m.2.2.2 == 0

section Soundness

variable (P : List (ℕ × ℕ)) (h t : ℕ) (U0 V0 j : ℤ) (E : ℕ)

theorem eval_filter (p : Poly) (r : ℕ × ℕ × ℕ × ℤ → Bool) (u Y j : ℤ) :
    Poly.eval p u Y j = Poly.eval (p.filter r) u Y j + Poly.eval (p.filter fun m => !r m) u Y j := by
  induction p with
  | nil => simp [Poly.eval]
  | cons m p ih =>
    cases hr : r m <;>
      simp only [List.filter_cons, hr, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_true, if_false, eval_cons, ih] <;> ring

theorem ev_cut (hE : ∀ q ∈ P, E ≤ h*q.1 + (2*t+1)*q.2) (p : Poly) :
    (Poly.cut P p).eval (2^h * U0) (2^(2*t+1) * V0) j ≡
      p.eval (2^h * U0) (2^(2*t+1) * V0) j [ZMOD 2^E] := by
  have hs := eval_filter p (fun m => !domP P m) (2^h * U0) (2^(2*t+1) * V0) j
  have hd : (2:ℤ)^E ∣ Poly.eval (p.filter fun m => !!domP P m) (2^h * U0) (2^(2*t+1) * V0) j := by
    apply dvd_of_support
    intro m hm _
    have := (List.mem_filter.mp hm).2
    simp only [Bool.not_not, domP, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨q, hq, h1, h2⟩ := this
    calc E ≤ h*q.1 + (2*t+1)*q.2 := hE q hq
      _ ≤ h * m.1 + (2*t+1) * m.2.1 := by gcongr
  rw [Int.modEq_iff_dvd]
  unfold Poly.cut
  rw [hs]; simpa using hd

theorem ev_mulC (hE : ∀ q ∈ P, E ≤ h*q.1 + (2*t+1)*q.2) (p q : Poly) :
    (Poly.mulC P p q).eval (2^h * U0) (2^(2*t+1) * V0) j ≡
      p.eval (2^h * U0) (2^(2*t+1) * V0) j * q.eval (2^h * U0) (2^(2*t+1) * V0) j [ZMOD 2^E] := by
  have := ev_cut P h t U0 V0 j E hE (Poly.normalize (Poly.mulRaw p q))
  rwa [eval_normalize, eval_mulRaw] at this

theorem ev_powC (hE : ∀ q ∈ P, E ≤ h*q.1 + (2*t+1)*q.2) (p : Poly) (n : ℕ) :
    (Poly.powC P p n).eval (2^h * U0) (2^(2*t+1) * V0) j ≡
      (p.eval (2^h * U0) (2^(2*t+1) * V0) j)^n [ZMOD 2^E] := by
  induction n with
  | zero => simp [Poly.powC, Poly.one, Poly.eval]
  | succ n ih =>
    rw [Poly.powC, show ∀ x : ℤ, x^(n+1) = x^n * x from fun x => pow_succ x n]
    exact (ev_mulC P h t U0 V0 j E hE _ _).trans (ih.mul_right _)

theorem ev_expandC (hE : ∀ q ∈ P, E ≤ h*q.1 + (2*t+1)*q.2) (f : Form) :
    (expandC P f).eval (2^h * U0) (2^(2*t+1) * V0) j ≡
      (expandForm f).eval (2^h * U0) (2^(2*t+1) * V0) j [ZMOD 2^E] := by
  rw [eval_expandForm]
  refine (ev_cut P h t U0 V0 j E hE _).trans ?_
  rw [eval_normalize]
  induction f with
  | nil => simp [Poly.eval, Form.eval]
  | cons s f ih =>
    rw [List.flatMap_cons, eval_append]
    simp only [Form.eval, List.map_cons, List.sum_cons]
    refine Int.ModEq.add ?_ ih
    have hm := fun p q => ev_mulC P h t U0 V0 j E hE p q
    have hp := fun p n => ev_powC P h t U0 V0 j E hE p n
    unfold termPolyC
    refine (hm _ _).trans (Int.ModEq.mul_left _ ((hm _ _).trans (Int.ModEq.mul (hp _ _)
      ((hm _ _).trans (Int.ModEq.mul (hp _ _) ((hm _ _).trans (Int.ModEq.mul (hp _ _)
      (hp _ _)))))))) |>.trans ?_
    unfold Int.ModEq
    congr 1
    simp only [Poly.eval, Xp, Yp, Bp, jp, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring

end Soundness

theorem eval_zero_of_all (p : Poly) (hp : p.all (fun m => m.2.2.2 == 0) = true) (u Y j : ℤ) :
    p.eval u Y j = 0 := by
  induction p with
  | nil => simp [Poly.eval]
  | cons m p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hp
    rw [eval_cons, hp.1, ih hp.2]; ring

/-- **Soundness of the truncated cover.** -/
theorem dyadicFloor_of_coverC (f : Form) (P : List (ℕ × ℕ)) (hP : P ≠ [])
    (hcov : coverC f P = true) : DyadicFloor f P := by
  intro h t U0 V0 j
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image P.toFinset
    (fun q : ℕ × ℕ => h*q.1 + (2*t+1)*q.2) (by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil P hP
      exact ⟨a, List.mem_toFinset.mpr ha⟩)
  refine ⟨q, List.mem_toFinset.mp hq, ?_⟩
  have hE : ∀ q' ∈ P, h*q.1 + (2*t+1)*q.2 ≤ h*q'.1 + (2*t+1)*q'.2 :=
    fun q' hq' => hmin q' (List.mem_toFinset.mpr hq')
  have := ev_expandC P h t U0 V0 j _ hE f
  rw [eval_zero_of_all _ hcov] at this
  exact (Int.modEq_zero_iff_dvd.mp this.symm)

end NormalNumbers.SqrtTwoRoutes.PairCert
