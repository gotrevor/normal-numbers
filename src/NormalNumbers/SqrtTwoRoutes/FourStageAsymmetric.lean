/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageSmallLast
import NormalNumbers.SqrtTwoRoutes.FourStageOddCollision

/-!
# The asymmetric corner `T > 8H`, `U < 8H`

Read `FourStageSmallLast.lean` and `FourStageOddCollision.lean`.

* **`upper`**: the form bound with exponent `7` in the corner.  With `V = 192U`, `A = P(1, S)`, `g =
  min(S, U)`, `B = 2a + bS`, `J = (V + 1)(4TA + B) − 4TA`, `K = (V + 2)a + 4TJ` and `F = a + VK`,
  both `K` and `J` are `≡ 2A (mod g)`.  In the hard regime both residues become equalities; `J = 2A`
  makes `(2T)²` fix `2A` modulo `V + 1`, the short exponent collision
  (`FourStageOddCollision.rigidity`) gives `U² ≲ |A|³`, and `F ≡ A (mod g)` with `4|A| < g` gives
  `|A| ≤ |F|`.

**Weight.**  Closes the last region for a global coefficient `7` (`FourStageSeven`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageAsymmetric
open JointHeightNorm

private theorem mult_size {g z : ℤ} (d : g∣z) (hz : z≠0) : g≤|z| := by
  have da : g∣|z| := by
    by_cases h : 0≤z
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg (by omega : z<0),dvd_neg]
  exact Int.le_of_dvd (abs_pos.mpr hz) da

/-- Two successive congruences at the first cut. Offsets K,J are normalized
so each has the same residue 2A at the small common dyadic divisor. -/
theorem upper {a b c H E S T U : ℤ} (s t u : ℕ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (hp : 1≤H) (ep : 0<E) (ha : |a|≤H) (sh : S≤H) (th : T≤H*S)
    (big : 8*H≤T) (us : U≤8*H)
    (an : value a b c 1 S≠0) (first : |value a b c 1 S| * T≤H*S)
    (fnz : value a b c (192*U*(4*T+1)+1) (768*S*T*U)≠0)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤2^165*H^7 := by
  let A := value a b c 1 S
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  let V := 192*U
  let B := 2*a+b*S
  let J := (V+1)*(4*T*A+B)-4*T*A
  let K := (V+2)*a+4*T*J
  let g := min S U
  have fEq : F=a+V*K := by dsimp [F,V,K,J,A,B,value]; ring
  have sp : 1≤S := by rw [sd]; exact one_le_pow₀ (by decide)
  have tp : 1≤T := by rw [td]; exact one_le_pow₀ (by decide)
  have up : 1≤U := by rw [ud]; exact one_le_pow₀ (by decide)
  have gp : 1≤g := le_min sp up
  have vp : 0<V := by dsimp [V]; omega
  have h0 : 0≤H := by omega
  have t0 : 0≤T := by omega
  have s0 : 0≤S := by omega
  have u0 : 0≤U := by omega
  have gs : g≤S := min_le_left _ _
  have gu : g≤U := min_le_right _ _
  have nest {X Y : ℤ} {i j : ℕ} (x : X=2^i) (y : Y=2^j) (xy : X≤Y) : X∣Y := by
    rw [x,y] at xy ⊢
    exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp xy)
  have ds : g∣S := by
    rcases le_total S U with h|h
    · simp [g,min_eq_left h]
    · simpa [g,min_eq_right h] using nest ud sd h
  have du : g∣U := by
    rcases le_total S U with h|h
    · simpa [g,min_eq_left h] using nest sd ud h
    · simp [g,min_eq_right h]
  have dt := ds.trans (nest sd td (by omega))
  have dv : g∣V := dvd_mul_of_dvd_right du _
  have su : S*U≤8*H*g := by
    rcases le_total S U with h|h
    · rw [show g=S by exact min_eq_left h]; nlinarith only [mul_le_mul_of_nonneg_left us s0]
    · rw [show g=U by exact min_eq_right h]
      nlinarith only [mul_le_mul_of_nonneg_right sh u0,mul_nonneg h0 u0]
  change |A| * T≤H*S at first
  change E*|F| ≤ H*(S*T*U)^2 at last
  have f1 : 1≤|F| := Int.one_le_abs fnz
  have ah : |A|≤H := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<T)).mp
    exact first.trans (mul_le_mul_of_nonneg_left (by omega) h0)
  have t2 : T≤H^2 := th.trans (by nlinarith only [mul_le_mul_of_nonneg_left sh h0])
  have coarse : E≤H*(S*T*U)^2 := by nlinarith only [last,mul_le_mul_of_nonneg_left f1 ep.le]
  have easy (v : T*g≤4096*H^2) : E≤2^165*H^7 := by
    have bnd : S*T*U≤32768*H^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right su t0,mul_le_mul_of_nonneg_left v h0]
    calc
      E ≤ H*(S*T*U)^2 := coarse
      _ ≤ H*(32768*H^3)^2 := by gcongr
      _ ≤ 2^165*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  by_cases sep : 64*H*U≤T
  · have z := FourStageSmallLast.upper hp ep sp tp up ha sh th (Or.inr sep) fnz last
    exact z.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  by_cases tiny : U*g≤4*H
  · apply easy
    nlinarith only [mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge sep)) (by omega : 0≤g),
      mul_le_mul_of_nonneg_left tiny h0,sq_nonneg H]
  by_cases ag : g≤4*|A|
  · apply easy
    nlinarith only [mul_le_mul_of_nonneg_left ag t0,first,mul_le_mul_of_nonneg_left sh h0,
      sq_nonneg H]
  have dA : g∣a-A := by
    have h : a-A=S*(-b-c*S) := by dsimp [A,value]; ring
    rw [h]; exact dvd_mul_of_dvd_left ds _
  have dK : g∣K-2*A := by
    have h : K-2*A=V*a+2*(a-A)+T*(4*J) := by dsimp [K]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left dv _) (dvd_mul_of_dvd_right dA _))
      (dvd_mul_of_dvd_left dt _)
  have dJ : g∣J-2*A := by
    have h : J-2*A=V*(4*T*A+B)+2*(a-A)+b*S := by dsimp [J,B]; ring
    rw [h]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left dv _) (dvd_mul_of_dvd_right dA _))
      (dvd_mul_of_dvd_right ds _)
  by_cases kl : K=2*A
  case neg =>
    have z := mult_size dK (sub_ne_zero.mpr kl)
    have tr := abs_sub K (2*A)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at tr
    have kbound : g≤2*|K| := by omega
    have tab := abs_sub F a
    rw [show F-a=V*K by rw [fEq]; ring,abs_mul,abs_of_pos vp] at tab
    dsimp [V] at tab
    have uf : U*g≤4*|F| := by
      nlinarith only [mul_le_mul_of_nonneg_left kbound u0,tab,ha,
        show 4*H<U*g by omega,mul_nonneg u0 (abs_nonneg K)]
    have core : E ≤ 4*H*(8*H)*S*T^2 := by
      apply (mul_le_mul_iff_left₀ (show 0<U*g by positivity)).mp
      nlinarith only [mul_le_mul_of_nonneg_left uf ep.le,last,
        mul_le_mul_of_nonneg_left su (show 0≤H*S*T^2*U by positivity)]
    calc
      E ≤ _ := core
      _ ≤ 4*H*(8*H)*H*(H^2)^2 := by gcongr
      _ ≤ 2^165*H^7 := by nlinarith only [show 0≤H^7 by positivity]
  have rel : 4*T*J=2*A-(V+2)*a := by change (V+2)*a+4*T*J=2*A at kl; omega
  by_cases jl : J=2*A
  case neg =>
    have z := mult_size dJ (sub_ne_zero.mpr jl)
    have tr := abs_sub J (2*A)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at tr
    have jbound : g≤2*|J| := by omega
    have v := abs_sub (2*A) ((V+2)*a)
    rw [←rel,abs_mul (4*T),abs_of_pos (by omega : 0<4*T),abs_mul (2:ℤ) A,
      abs_of_pos (by decide : (0:ℤ)<2),abs_mul (V+2) a,abs_of_pos (by omega : 0<V+2)] at v
    have hv := mul_le_mul_of_nonneg_left ha (show 0≤V+2 by omega)
    dsimp [V] at v hv
    apply easy
    nlinarith only [v,hv,ah,mul_le_mul_of_nonneg_left jbound t0,
      mul_le_mul_of_nonneg_left us h0,
      show H≤H^2 by nlinarith only [hp,mul_nonneg (by omega : 0≤H-1) h0]]
  have div : V+1∣(4*T+2)*A := by
    refine ⟨4*T*A+B,?_⟩
    change (V+1)*(4*T*A+B)-4*T*A=2*A at jl
    linear_combination -jl
  have c1 : (2*A)*(2*T) ≡ -(2*A) [ZMOD V+1] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(2*A)-2*A*(2*T)= -((4*T+2)*A) by ring]
    exact dvd_neg.mpr div
  have fix : (2*A)*(2*T)^2 ≡ 2*A [ZMOD V+1] := by
    calc
      _ = ((2*A)*(2*T))*(2*T) := by ring
      _ ≡ (-(2*A))*(2*T) [ZMOD V+1] := c1.mul_right _
      _ ≡ 2*A [ZMOD V+1] := by simpa using c1.neg
  have hu : H≤U^2 := by nlinarith only [show 4*H<U*g by omega,mul_le_mul_of_nonneg_left gu u0,hp]
  have h4 : T≤U^4 := by nlinarith only [t2,pow_le_pow_left₀ h0 hu 2]
  have ht : t≤4*u := by
    apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
    rw [Nat.mul_comm 4 u,pow_mul,←td,←ud]; exact h4
  have pw : (2:ℤ)^(2+2*t)=(2*T)^2 := by rw [td,pow_add,Nat.mul_comm 2 t,pow_mul]; ring
  have fix' : (2*A)*2^(2+2*t) ≡ 2*A [ZMOD 192*(2:ℤ)^u+1] := by rw [←ud,pw]; exact fix
  have gain := FourStageOddCollision.rigidity u (2+2*t) (by omega) (by omega)
    (mul_ne_zero (by decide) an) fix'
  rw [←ud,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at gain
  have dF : g∣F-A := by
    rw [fEq,show a+V*K-A=(a-A)+V*K by ring]
    exact dvd_add dA (dvd_mul_of_dvd_left dv _)
  have af : |A|≤|F| := by
    by_cases eq : F=A
    · rw [eq]
    · have z := mult_size dF (sub_ne_zero.mpr eq)
      have tr := abs_sub F A
      omega
  have gain' : U^2≤2^165*(|A|^2*|F|) := by
    change U^2≤(1+3^32)^3*(2*|A|)^3 at gain
    calc
      U^2 ≤ _ := gain
      _ = (8*(1+3^32)^3)*((|A|^2)*|A|) := by ring
      _ ≤ 2^165*((|A|^2)*|F|) := by gcongr; norm_num
  have sq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg A) t0) first 2
  have endb : E≤2^165*H^3*S^4 := by
    apply (mul_le_mul_iff_left₀ (by omega : 0 < |F|)).mp
    calc
      E*|F| ≤ H*(S*T*U)^2 := last
      _ = (H*S^2*T^2)*U^2 := by ring
      _ ≤ (H*S^2*T^2)*(2^165*(|A|^2*|F|)) := mul_le_mul_of_nonneg_left gain' (by positivity)
      _ = (2^165*H*S^2*|F|)*(|A| * T)^2 := by ring
      _ ≤ (2^165*H*S^2*|F|)*(H*S)^2 := mul_le_mul_of_nonneg_left sq (by positivity)
      _ = _ := by ring
  calc
    E ≤ _ := endb
    _ ≤ 2^165*H^3*H^4 := by gcongr
    _ = _ := by ring

end NormalNumbers.SqrtTwoRoutes.FourStageAsymmetric
