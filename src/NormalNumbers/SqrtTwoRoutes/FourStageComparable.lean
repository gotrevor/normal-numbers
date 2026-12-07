/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageComparableCarries

/-!
# A uniform residual lower bound at comparable scales

Read `FourStageComparableCarries.lean`.

* **`residual_lower`**: uniformly over all integer coefficient triples of height at most `KQ`, the
  residual is bounded below unless the form vanishes.  The top three coefficients form a `3 × 3`
  matrix in `A₁, B₁, c` whose determinant vanishes only at `d² = 2he`; the fourth and fifth
  coefficients cannot cancel a nonzero leading integer once `Q` is large.

**Weight.**  Arbitrary integer coefficients, no brute-force search; feeds
`FourStageComparableHeight`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageComparable
open FourStageComparableCarries Matrix
open scoped BigOperators

private def rows (h d e : ℤ) : Matrix (Fin 5) (Fin 3) ℤ :=
  ![![h^2, -h^2*d, 2*h*d^2-h^2*e],
    ![2*h*d, -h*(d^2+h*e), d*(d^2+2*h*e)],
    ![d^2+2*h*e,-2*h*d*e,2*d^2*e],
    ![2*d*e,-h*e^2,d*e^2], ![e^2,0,0]]

private def top (h d e : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  (rows h d e).submatrix (fun i => i.castLE (by decide)) id

private theorem det (h d e : ℤ) :
    (top h d e).det=h^2*(d^2-2*h*e)*(d^4-d^2*h*e+h^2*e^2) := by
  rw [Matrix.det_fin_three]
  change (h^2)*(-h*(d^2+h*e))*(2*d^2*e)-
    (h^2)*(d*(d^2+2*h*e))*(-2*h*d*e)-
    (-h^2*d)*(2*h*d)*(2*d^2*e)+
    (-h^2*d)*(d*(d^2+2*h*e))*(d^2+2*h*e)+
    (2*h*d^2-h^2*e)*(2*h*d)*(-2*h*d*e)-
    (2*h*d^2-h^2*e)*(-h*(d^2+h*e))*(d^2+2*h*e) = _
  ring

private theorem gap {R Q F h : ℤ} {L : Fin 5 → ℤ} (qp : 1≤Q) (hp : 1≤h)
    (rq : 4*R<Q) (rb : ∀ i, |L i|≤R)
    (iden : h^3*F=L 0*Q^4+L 1*Q^3+L 2*Q^2+L 3*Q+L 4)
    (nonzero : ¬ (L 0=0 ∧ L 1=0 ∧ L 2=0)) : Q^2≤2*h^3*|F| := by
  let B := L 0*Q+L 1
  let C := B*Q+L 2
  have q0 : 0≤Q := by omega
  have inj (z w : ℤ) (wb : |w|<Q) (eq : z*Q+w=0) : z=0 ∧ w=0 := by
    by_contra! h
    have zn : z≠0 := by intro hz; simp [hz] at eq; exact h hz eq
    have eq' : z*Q= -w := by omega
    have ab := congrArg abs eq'
    rw [abs_mul,abs_neg,abs_of_nonneg q0] at ab
    have z1 := mul_le_mul_of_nonneg_right (Int.one_le_abs zn) q0
    omega
  have r0 : 0≤R := (abs_nonneg _).trans (rb 0)
  have cn : C≠0 := by
    intro eq
    obtain ⟨bb,l2⟩ := inj B (L 2) (by have := rb 2; omega) eq
    obtain ⟨l0,l1⟩ := inj (L 0) (L 1) (by have := rb 1; omega) bb
    exact nonzero ⟨l0,l1,l2⟩
  have expr : C*Q^2=h^3*F-(L 3*Q+L 4) := by dsimp [C,B]; linear_combination -iden
  have tr := abs_sub (h^3*F) (L 3*Q+L 4)
  rw [←expr,abs_mul C,abs_mul (h^3),abs_of_nonneg (sq_nonneg Q),
    abs_of_nonneg (by positivity : 0≤h^3)] at tr
  have tail := abs_add_le (L 3*Q) (L 4)
  rw [abs_mul,abs_of_nonneg q0] at tail
  nlinarith only [mul_le_mul_of_nonneg_right (Int.one_le_abs cn) (sq_nonneg Q),tr,tail,rb 4,
    mul_le_mul_of_nonneg_right (rb 3) q0,mul_le_mul_of_nonneg_right rq.le q0,
    mul_le_mul_of_nonneg_left qp r0]

/-- Uniform over all integer coefficient triples of height at most K Q
and over all positive Q, at this fixed three-term shape. -/
theorem residual_lower {h d e K : ℤ} (hh : 1≤h) (dd : 1≤d) (ee : 1≤e) (kk : 1≤K)
    (off : d^2≠2*h*e) :
    ∃ C : ℤ, 1≤C ∧ ∀ (Q a b c : ℤ), 1≤Q → |a|≤K*Q → |b|≤K*Q →
      residual h d e Q a b c≠0 → Q^2≤C*|residual h d e Q a b c| := by
  obtain ⟨M,mp,carry⟩ := bounded hh dd ee kk
  let r := rows h d e
  let w (i : Fin 5) := ∑ j : Fin 3, |r i j| *M
  let R := ∑ i : Fin 5, w i
  have wp (i) : 0≤w i := Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (by omega))
  have r0 : 0≤R := Finset.sum_nonneg (fun i _ => wp i)
  let C := (4*R)^2+2*h^3+1
  have hc : 1≤C := by dsimp [C]; nlinarith only [sq_nonneg (4*R),show 0≤h^3 by positivity]
  refine ⟨C,hc,?_⟩
  intro Q a b c qp ah bh fnz
  let F := residual h d e Q a b c
  change Q^2≤C*|F|
  have f1 : 1≤|F| := Int.one_le_abs fnz
  by_cases size : |F|≤Q^2
  case neg => nlinarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg F),show Q^2 < |F| by omega]
  by_cases rq : 4*R<Q
  case neg =>
    have sq := pow_le_pow_left₀ (by omega : 0≤Q) (by omega : Q≤4*R) 2
    have cap : (4*R)^2≤C := by dsimp [C]; nlinarith only [show 0≤h^3 by positivity]
    nlinarith only [sq,cap,mul_le_mul_of_nonneg_left f1 (show 0≤C by omega)]
  let B := h*b+c*Q
  let A := h^3*a+(h*B-c*d)*Q
  let v : Fin 3 → ℤ := ![A,B,c]
  let L (i : Fin 5) := r i 0*A+r i 1*B+r i 2*c
  have leq (i : Fin 5) : (r *ᵥ v) i=L i := by
    change (∑ j : Fin 3, r i j*v j)=L i
    rw [Fin.sum_univ_three]
    rfl
  obtain ⟨ab,bb,cb⟩ := carry Q a b c qp ah bh size
  have vb (i : Fin 3) : |v i|≤M := by fin_cases i <;> first | exact ab | exact bb | exact cb
  have rb (i : Fin 5) : |L i|≤R := by
    rw [←leq]
    change |∑ j, r i j*v j|≤R
    calc
      _ ≤ ∑ j : Fin 3, |r i j*v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ w i := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (vb j) (abs_nonneg _)
      _ ≤ R := Finset.single_le_sum (fun j _ => wp j) (Finset.mem_univ i)
  have iden : h^3*F=L 0*Q^4+L 1*Q^3+L 2*Q^2+L 3*Q+L 4 := by
    change h^3*F = (h^2*A+(-h^2*d)*B+(2*h*d^2-h^2*e)*c)*Q^4+
      ((2*h*d)*A+(-h*(d^2+h*e))*B+(d*(d^2+2*h*e))*c)*Q^3+
      ((d^2+2*h*e)*A+(-2*h*d*e)*B+(2*d^2*e)*c)*Q^2+
      ((2*d*e)*A+(-h*e^2)*B+(d*e^2)*c)*Q+(e^2*A+0*B+0*c)
    dsimp only [F,FourStageComparableCarries.residual,A,B]
    ring
  have n0 : ¬ (L 0=0 ∧ L 1=0 ∧ L 2=0) := by
    rintro ⟨z0,z1,z2⟩
    have ker : (top h d e) *ᵥ v = 0 := by
      funext i; change (r *ᵥ v) (i.castLE (by decide))=0
      rw [leq]; fin_cases i <;> first | exact z0 | exact z1 | exact z2
    have vn : v≠0 := by
      intro eq
      have lzero : L=0 := by funext i; rw [←leq,eq,Matrix.mulVec_zero]
      rw [lzero] at iden
      have prod : h^3*F=0 := by simpa only [Pi.zero_apply,zero_mul,zero_add,add_zero] using iden
      have zf := (mul_eq_zero.mp prod).resolve_left (pow_ne_zero _ (by omega : h≠0))
      exact fnz zf
    have dz := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,vn,ker⟩
    rw [det] at dz
    have pos : 0<d^4-d^2*h*e+h^2*e^2 := by
      nlinarith only [sq_nonneg (2*d^2-h*e),sq_pos_of_pos (show 0<h*e by positivity)]
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by omega : h≠0)) (sub_ne_zero.mpr off))
      pos.ne') dz
  have z := gap qp hh rq rb iden n0
  exact z.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith only [sq_nonneg (4*R)])
    (abs_nonneg F))

end NormalNumbers.SqrtTwoRoutes.FourStageComparable
