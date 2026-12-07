/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageComparable
import NormalNumbers.SqrtTwoRoutes.JointHeightNorm

/-!
# Exponent `5` on every bounded box of scale ratios

Read `FourStageComparable.lean` and `JointHeightNorm.lean`.

* `linear_height`: the first two norm inequalities bound the linear coefficient.
* `ShapeBound`, **`fixed_shape`**: exponent `5` at every fixed positive scale ratio except `t =
  24u`.
* `bounded_shapes`: one constant for every allowable integer ratio in a prescribed box.
* **`dyadic_box`**: for each `B` one `C(B)` serves every `Q ≥ 1`, `Q ≤ H ≤ 2^B Q` and `S, T, U = 2^i
  Q, 2^j Q, 2^k Q` with `i, j, k ≤ B`: `E ≤ C(B) H⁵` under the usual norm inequalities (dyadic
  shapes miss the ratio `24`).

**Weight.**  The target exponent `5` on every bounded box.  A family with `E/H⁵ → ∞` must leave
every box: the ratio between the largest and smallest of `H, S, T, U` is unbounded along it.  The
global coefficient stays in `[5, 7]` (`FourStageSeven.uniform_seven`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageComparableHeight
open JointHeightNorm

/-- The first two norm inequalities already bound the linear coefficient
in the normalized four-stage form. -/
theorem linear_height {a b c H S T U : ℤ} (hp : 1 ≤ H) (sp : 1 ≤ S) (tp : 1 ≤ T)
    (up : 1 ≤ U) (ha : |a| ≤ H) (first : |value a b c 1 S| * T ≤ H*S)
    (middle : |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T) : |b| ≤ 7*H := by
  let A := value a b c 1 S
  let L := value a b c (4*T+1) (4*T*S)
  have t0 : 0 ≤ T := by omega
  have h0 : 0 ≤ H := by omega
  have eq : 4*T*S*b=(L-(4*T)^2*A)-(8*T+1)*a := by dsimp [A,L,value]; ring
  have tr := abs_sub (L-(4*T)^2*A) ((8*T+1)*a)
  have tr' := abs_sub L ((4*T)^2*A)
  rw [←eq,abs_mul (4*T*S),abs_of_nonneg (by positivity : 0 ≤ 4*T*S),abs_mul (8*T+1),
    abs_of_nonneg (by omega : 0 ≤ 8*T+1)] at tr
  rw [abs_mul,abs_of_nonneg (sq_nonneg (4*T))] at tr'
  change |A| * T ≤ H*S at first
  change |L| * U ≤ H*S*T at middle
  apply (mul_le_mul_iff_left₀ (show 0<4*T*S by positivity)).mp
  have one : H ≤ H*T := by nlinarith only [mul_le_mul_of_nonneg_left tp h0]
  have two : H*T ≤ H*T*S := by nlinarith only [mul_le_mul_of_nonneg_left sp (mul_nonneg h0 t0)]
  nlinarith only [tr,tr',middle,mul_le_mul_of_nonneg_left up (abs_nonneg L),
    mul_le_mul_of_nonneg_right first t0,mul_le_mul_of_nonneg_left ha (show 0 ≤ 8*T+1 by omega),
    one,two,hp]

def ShapeBound (s t u K C : ℤ) : Prop :=
  ∀ (Q a b c H E : ℤ), 1 ≤ Q → Q ≤ H → H ≤ K*Q → 0<E → |a| ≤ H →
    let S := s*Q
    let T := t*Q
    let U := u*Q
    let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
    |value a b c 1 S| * T ≤ H*S →
    |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T →
    F≠0 → E*|F| ≤ H*(S*T*U)^2 → E ≤ C*H^5

/-- Exponent five at every fixed positive scale ratio except t=24u,
uniform in the coefficients and the common scale Q. -/
theorem fixed_shape {s t u K : ℤ} (sp : 1 ≤ s) (tp : 1 ≤ t) (up : 1 ≤ u)
    (kp : 1 ≤ K) (off : t≠24*u) : ∃ C : ℤ, 1 ≤ C ∧ ShapeBound s t u K C := by
  let h := 768*t*u
  let d := 192*u
  let m := 768*s*t*u
  have hh : 1 ≤ h := by change 0<768*t*u; positivity
  have dd : 1 ≤ d := by dsimp [d]; omega
  have mm : 1 ≤ m := by change 0<768*s*t*u; positivity
  have shape : d^2≠2*h*1 := by
    intro eq; apply off
    apply (mul_left_cancel₀ (by omega : u≠0))
    dsimp [h,d] at eq
    nlinarith only [eq]
  let k := 7*m*K
  have kk : 1 ≤ k := by change 0<7*m*K; positivity
  obtain ⟨C,cp,lower⟩ := FourStageComparable.residual_lower hh dd (by decide : (1:ℤ) ≤ 1) kk shape
  refine ⟨C*(s*t*u)^2,by change 0<C*(s*t*u)^2; positivity,?_⟩
  intro Q a b c H E qp qh kh ep ha S T U F first mid nz last
  have hp : 1 ≤ H := by omega
  have q0 : 0 ≤ Q := by omega
  have sPos : 1 ≤ S := by change 0<s*Q; positivity
  have tPos : 1 ≤ T := by change 0<t*Q; positivity
  have uPos : 1 ≤ U := by change 0<u*Q; positivity
  have hb := linear_height hp sPos tPos uPos ha first mid
  have ident : F=FourStageComparableCarries.residual h d 1 Q a (b*m) (c*m^2) := by
    dsimp [F,S,T,U,FourStageComparableCarries.residual,h,d,m,value]; ring
  have kcap : K ≤ k := by
    dsimp [k]; nlinarith only [mul_le_mul_of_nonneg_right mm (by omega : 0 ≤ K),kp]
  have ab := ha.trans (kh.trans (mul_le_mul_of_nonneg_right kcap q0))
  have bb : |b*m| ≤ k*Q := by
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ m)]
    dsimp [k]; nlinarith only [mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ m),
      mul_le_mul_of_nonneg_right kh (by omega : 0 ≤ m)]
  have gain := lower Q a (b*m) (c*m^2) qp ab bb (ident ▸ nz)
  rw [←ident] at gain
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr nz)).mp
  calc
    E*|F|  ≤  H*(S*T*U)^2 := last
    _ = (s*t*u)^2*(H*Q^4)*Q^2 := by dsimp [S,T,U]; ring
    _  ≤  (s*t*u)^2*(H*Q^4)*(C*|F|) := mul_le_mul_of_nonneg_left gain (by positivity)
    _  ≤  (s*t*u)^2*(H*H^4)*(C*|F|) := by gcongr
    _ = _ := by ring

/-- One constant suffices for every allowable integer ratio in a prescribed box. -/
theorem bounded_shapes (R : ℤ) {K : ℤ} (kp : 1 ≤ K) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ s t u : ℤ, 1 ≤ s → s ≤ R → 1 ≤ t → t ≤ R →
      1 ≤ u → u ≤ R → t≠24*u → ShapeBound s t u K C := by
  classical
  let I := {n : ℤ // n ∈ Finset.Icc 1 R}
  let P := {p : I × I × I // p.2.1.val≠24*p.2.2.val}
  let : Fintype I := FinsetCoe.fintype _
  let : Fintype P := by dsimp only [P]; exact Fintype.ofFinite _
  have pos (x : I) : 1 ≤ x.val := (Finset.mem_Icc.mp x.property).1
  have all (p : P) := fixed_shape (pos p.val.1) (pos p.val.2.1) (pos p.val.2.2) kp p.property
  let cst (p : P) := Classical.choose (all p)
  have cert (p : P) : 1 ≤ cst p ∧ ShapeBound p.val.1.val p.val.2.1.val p.val.2.2.val K (cst p) :=
    Classical.choose_spec (all p)
  let total := ∑ p : P, cst p
  have nonneg (p : P) : 0 ≤ cst p := by have := (cert p).1; omega
  have tot : 0 ≤ total := Finset.sum_nonneg (fun i _ => nonneg i)
  refine ⟨total+1,by omega,?_⟩
  intro s t u sp sr tp tr up ur off
  let p : P := ⟨(⟨s,Finset.mem_Icc.mpr ⟨sp,sr⟩⟩,⟨t,Finset.mem_Icc.mpr ⟨tp,tr⟩⟩,
    ⟨u,Finset.mem_Icc.mpr ⟨up,ur⟩⟩),off⟩
  have b : cst p ≤ total := Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ p)
  intro Q a b' c H E qp qh hk ep ha S T U F first mid fnz last
  have z := (cert p).2 Q a b' c H E qp qh hk ep ha first mid fnz last
  have h0 : 0 ≤ H := by omega
  exact z.trans (mul_le_mul_of_nonneg_right (by omega) (pow_nonneg h0 5))

/-- Dyadic shapes cannot have the exceptional ratio 24. Exponents can vary
throughout the entire box, and the height can vary in the same range. -/
theorem dyadic_box (B : ℕ) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ i j k : ℕ, i ≤ B → j ≤ B → k ≤ B →
      ShapeBound (2^i) (2^j) (2^k) (2^B) C := by
  have one (n : ℕ) : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  obtain ⟨C,cp,box⟩ := bounded_shapes ((2:ℤ)^B) (one B)
  refine ⟨C,cp,?_⟩
  intro i j k ib jb kb
  have off : (2:ℤ)^j≠24*2^k := by
    intro eq
    have nat : (2:ℕ)^j=24*2^k := by exact_mod_cast eq
    have bad : 3 ∣ (2:ℕ)^j := nat ▸ dvd_mul_of_dvd_left (by decide : 3∣24) _
    exact (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow bad)
  exact box _ _ _ (one i) (pow_le_pow_right₀ (by decide) ib) (one j)
    (pow_le_pow_right₀ (by decide) jb) (one k) (pow_le_pow_right₀ (by decide) kb) off

end NormalNumbers.SqrtTwoRoutes.FourStageComparableHeight
