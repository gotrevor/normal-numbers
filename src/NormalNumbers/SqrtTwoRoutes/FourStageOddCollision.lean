/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Short exponent collisions modulo `192U + 1`

Read `JointHeightNorm.lean`.

* `near_multiple`: two of the first `33` multiples of `m` have residues modulo `n` close together,
  for `n ≤ 8u + 4`.
* **`rigidity`**: if `M = 192·2^u + 1` and multiplication by `2^n` fixes `A ≠ 0` modulo `M` with `0
  < n ≤ 8u + 4`, then `(2^u)² ≤ (1 + 3^32)³ |A|³`.

**Weight.**  The gain in the `T > 8H`, `U < 8H` corner (`FourStageAsymmetric.upper`), hence in the
global coefficient `7` (`FourStageSeven.uniform_seven`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageOddCollision

/-- Two of the first 33 multiples of m have residues modulo n in the same
bin of width floor(u/3)+1. Their difference approximates a multiple of n. -/
theorem near_multiple (m n u : ℕ) (np : 0<n) (nh : n≤8*u+4) :
    ∃ d q r : ℕ, 0<d ∧ d≤32 ∧ 3*r≤u ∧
      (m*d=n*q+r ∨ m*d+r=n*q) := by
  let B := u/3+1
  have bp : 0<B := by dsimp [B]; omega
  have bn : n≤32*B := by dsimp [B]; omega
  let f (i : Fin 33) : Fin 32 := ⟨(m*i.val%n)/B, by
    apply (Nat.div_lt_iff_lt_mul bp).mpr
    exact (Nat.mod_lt _ np).trans_le bn⟩
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have build (i j : ℕ) (ij : i<j) (jh : j≤32)
      (same : (m*i%n)/B=(m*j%n)/B) :
      ∃ d q r : ℕ, 0<d ∧ d≤32 ∧ 3*r≤u ∧ (m*d=n*q+r ∨ m*d+r=n*q) := by
    let a := m*i%n
    let b := m*j%n
    let qi := m*i/n
    let qj := m*j/n
    have qi_le : qi≤qj := Nat.div_le_div_right (Nat.mul_le_mul_left _ ij.le)
    have D : j=i+(j-i) := by omega
    have Q : qj=qi+(qj-qi) := by omega
    have z1 : a+n*qi=m*i := Nat.mod_add_div _ _
    have z2 : b+n*qj=m*j := Nat.mod_add_div _ _
    rw [D,Nat.mul_add] at z2
    rw [Q,Nat.mul_add] at z2
    have E : b+n*(qj-qi)=a+m*(j-i) := by omega
    have az := Nat.mod_add_div a B
    have bz := Nat.mod_add_div b B
    change a/B=b/B at same
    rw [same] at az
    have ar := Nat.mod_lt a bp
    have br := Nat.mod_lt b bp
    have binEq : B=u/3+1 := rfl
    rcases le_total a b with ab|ba
    · exact ⟨j-i,qj-qi,b-a,by omega,by omega,by omega,Or.inl (by omega)⟩
    · exact ⟨j-i,qj-qi,a-b,by omega,by omega,by omega,Or.inr (by omega)⟩
  have ee := congrArg Fin.val eq
  change (m*x.val%n)/B=(m*y.val%n)/B at ee
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact build _ _ lt (by omega) ee
  · exact build _ _ gt (by omega) ee.symm

private theorem size {M X Y : ℤ} (res : X ≡ Y [ZMOD M]) (ne : X≠Y) : M≤|X-Y| := by
  have d := Int.modEq_iff_dvd.mp res.symm
  have da : M∣|X-Y| := by
    by_cases h : 0≤X-Y
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg (by omega : X-Y<0),dvd_neg]
  exact Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) da

/-- If M=192*2^u+1 and multiplication by 2^n fixes A modulo M,
a short exponent collision forces U² ≤ C |A|³. -/
theorem rigidity {A : ℤ} (u n : ℕ) (np : 0<n) (nh : n≤8*u+4) (an : A≠0)
    (fixing : A*2^n ≡ A [ZMOD 192*(2:ℤ)^u+1]) :
    ((2:ℤ)^u)^2 ≤ (1+3^32)^3*|A|^3 := by
  let U : ℤ := 2^u
  let M := 192*U+1
  let B : ℤ := -3
  let m := u+6
  have up : 1≤U := one_le_pow₀ (by decide : (1:ℤ)≤2)
  change A*2^n ≡ A [ZMOD M] at fixing
  have b : B*2^m ≡ 1 [ZMOD M] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    dsimp [B,m,M,U]; rw [pow_add]; ring
  have orbit (q : ℕ) : A*2^(n*q) ≡ A [ZMOD M] := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,pow_add,←mul_assoc]
      exact (ih.mul_right _).trans fixing
  obtain ⟨d,q,r,dp,dl,rl,eq⟩ := near_multiple m n u np nh
  have bm : B^d*2^(m*d) ≡ 1 [ZMOD M] := by
    simpa only [mul_pow,←pow_mul,one_pow] using b.pow d
  have b3 : (3:ℤ)∣B^d := (show (3:ℤ)∣B by decide).trans (dvd_pow_self B dp.ne')
  have nd (k : ℕ) : ¬(3:ℤ)∣(2:ℤ)^k := by
    intro bad
    have h : (3:ℕ)∣2^k := by exact_mod_cast bad
    exact (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have bdabs : |B^d|≤(3:ℤ)^32 := by
    rw [abs_pow]; exact pow_le_pow_right₀ (by decide : (1:ℤ)≤3) dl
  have r1 : (1:ℤ)≤2^r := one_le_pow₀ (by decide : (1:ℤ)≤2)
  have out : M ≤ |A| *((1+3^32)*2^r) := by
    rcases eq with e|e
    · have rel : A*(B^d*2^r) ≡ A [ZMOD M] := by
        calc
          A*(B^d*2^r) ≡ (A*2^(n*q))*(B^d*2^r) [ZMOD M] := (orbit q).symm.mul_right _
          _ = A*(B^d*2^(m*d)) := by rw [e,pow_add]; ring
          _ ≡ A [ZMOD M] := by simpa using bm.mul_left A
      have ne : A*(B^d*2^r)≠A := by
        intro hh
        have one : B^d*2^r=1 := mul_left_cancel₀ an (by simpa using hh : A*(B^d*2^r)=A*1)
        exact nd 0 (by simpa [one] using dvd_mul_of_dvd_left b3 ((2:ℤ)^r))
      have z := size rel ne
      rw [show A*(B^d*2^r)-A=A*(B^d*2^r-1) by ring,abs_mul] at z
      have tr := abs_sub (B^d*2^r) 1
      rw [abs_mul,abs_one,abs_of_nonneg (by positivity : 0≤(2:ℤ)^r)] at tr
      apply z.trans (mul_le_mul_of_nonneg_left _ (abs_nonneg A))
      nlinarith only [tr,r1,mul_le_mul_of_nonneg_right bdabs (show 0≤(2:ℤ)^r by positivity)]
    · have rel : A*2^r ≡ A*B^d [ZMOD M] := by
        calc
          A*2^r ≡ (B^d*2^(m*d))*(A*2^r) [ZMOD M] := by simpa using bm.symm.mul_right (A*2^r)
          _ = (A*2^(n*q))*B^d := by rw [←e,pow_add]; ring
          _ ≡ A*B^d [ZMOD M] := (orbit q).mul_right _
      have ne : A*2^r≠A*B^d := by
        intro hh
        exact nd r ((mul_left_cancel₀ an hh).symm ▸ b3)
      have z := size rel ne
      rw [show A*2^r-A*B^d=A*(2^r-B^d) by ring,abs_mul] at z
      have tr := abs_sub ((2:ℤ)^r) (B^d)
      rw [abs_of_nonneg (by positivity : 0≤(2:ℤ)^r)] at tr
      apply z.trans (mul_le_mul_of_nonneg_left _ (abs_nonneg A))
      nlinarith only [tr,bdabs,mul_le_mul_of_nonneg_left r1 (show 0≤(3:ℤ)^32 by positivity)]
  have ub : U≤|A| *((1+3^32)*2^r) := le_trans (by dsimp [M]; omega) out
  have cub := pow_le_pow_left₀ (by omega : 0≤U) ub 3
  have rc : ((2:ℤ)^r)^3≤U := by
    rw [←pow_mul]; exact pow_le_pow_right₀ (by decide) (by omega : r*3≤u)
  change U^2≤_
  apply (mul_le_mul_iff_left₀ (by omega : 0<U)).mp
  calc
    U^2*U = U^3 := by ring
    _ ≤ _ := cub
    _ = ((1+3^32)^3*|A|^3)*((2:ℤ)^r)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rc (by positivity)

end NormalNumbers.SqrtTwoRoutes.FourStageOddCollision
