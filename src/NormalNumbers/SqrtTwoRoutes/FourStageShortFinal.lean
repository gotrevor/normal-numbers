/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageDominantMiddle

/-!
# Exponents `5` and `6` when the last scale is short

Read `FourStageDominantMiddle.lean` and `JointHeightNorm.lean`.

* `locked`: if the projection `2F − WJ` (`V = 192U`, `W = V + 1`, `F = aW² + 4TVJ`) vanishes, the
  odd `W` forces `W² ∣ J` and `TU ≤ 2H`.
* **`profile`**: whenever `U² ≤ H`, uniformly over all admissible dyadic `S, T`, `E ≤ 2^40 H^4
  max(H, U^4)` (with `M ≥ H, U^4` in place of the max).
* **`upper`**: exponent `5` when `U^4 ≤ H`; **`six`**: exponent `6` when `U² ≤ H`.

**Weight.**  A family needing exponent above `6` must leave the region `U ≤ √H` along its violating
subsequence.  The global coefficient stays in `[5, 7]`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageShortFinal
open JointHeightNorm

private theorem mult_size {g x : ℤ} (d : g∣x) (nz : x≠0) : g≤|x| := by
  have da : g∣|x| := by
    by_cases h : 0≤x
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_neg (by omega : x<0),dvd_neg]
  exact Int.le_of_dvd (abs_pos.mpr nz) da

/-- When the projection is exactly zero the odd offset divides the
second-order residual twice. This forces the product TU below the height. -/
theorem locked {a J T U H : ℤ} (t : ℕ) (td : T=2^t) (up : 1≤U)
    (ha : |a|≤H) (jn : J≠0) (eq : (192*U+1-8*T*(192*U))*J=2*a*(192*U+1)^2) :
    T*U≤2*H := by
  let V := 192*U
  let W := V+1
  have tp : 1≤T := by rw [td]; exact one_le_pow₀ (by decide)
  have vp : 0<V := by dsimp [V]; omega
  have wp : 0<W := by dsimp [W]; omega
  have c2 : IsCoprime W 2 := ⟨1,-96*U,by dsimp [W,V]; ring⟩
  have cv : IsCoprime W V := ⟨1,-1,by dsimp [W]; ring⟩
  have c8 : IsCoprime W 8 := by simpa using (c2.pow_right (n:=3))
  have ct : IsCoprime W T := by rw [td]; exact c2.pow_right
  obtain ⟨i,j,bez⟩ := (c8.mul_right ct).mul_right cv
  have cop : IsCoprime W (W-8*T*V) := ⟨i+j,-j,by linear_combination bez⟩
  change (W-8*T*V)*J=2*a*W^2 at eq
  have div : W^2∣(W-8*T*V)*J := ⟨2*a,by rw [eq]; ring⟩
  have jbound := mult_size ((cop.pow_left (m:=2)).dvd_of_dvd_mul_left div) jn
  have tu : T*U≤ -(W-8*T*V) := by
    dsimp [W,V]; nlinarith only [mul_le_mul_of_nonneg_right tp (by omega : 0≤U),up]
  have tpos : 0<T*U := by positivity
  have ae := congrArg abs eq
  rw [abs_mul,abs_of_nonpos (by omega : W-8*T*V≤0),abs_mul (2*a),abs_of_nonneg (sq_nonneg W),
    abs_mul,abs_of_pos (by decide : (0:ℤ)<2)] at ae
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos wp)).mp
  nlinarith only [ae,mul_le_mul tu jbound (sq_nonneg W) (by omega),
    mul_le_mul_of_nonneg_right ha (sq_nonneg W)]

/-- A uniform profile throughout U² ≤ H. Taking M=max H U⁴ gives the
height dependence before replacing U by an endpoint. -/
theorem profile {a b c H E S T U M : ℤ} (s t : ℕ) (sd : S=2^s) (td : T=2^t)
    (hp : 1≤H) (ep : 0<E) (up : 1≤U) (sh : S≤H) (ha : |a|≤H) (short : U^2≤H)
    (hm : H≤M) (um : U^4≤M)
    (an : value a b c 1 S≠0) (first : |value a b c 1 S| * T≤H*S)
    (fnz : value a b c (192*U*(4*T+1)+1) (768*S*T*U)≠0)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤2^40*H^4*M := by
  let A := value a b c 1 S
  let V := 192*U
  let W := V+1
  let J := W*(4*T*A+(2*a+b*S))-4*T*A
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  let g := min S T
  have tp : 1≤T := by rw [td]; exact one_le_pow₀ (by decide)
  have sp : 1≤S := by rw [sd]; exact one_le_pow₀ (by decide)
  have t0 : 0≤T := by omega
  have s0 : 0≤S := by omega
  have u0 : 0≤U := by omega
  have h0 : 0≤H := by omega
  have h5 : 0≤H^5 := by positivity
  have hm5 : 2^40*H^5≤2^40*H^4*M := by
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0≤H^4 by positivity)]
  have m0 : 0≤M := by omega
  have h4m : 0≤H^4*M := mul_nonneg (by positivity) m0
  have vp : 0<V := by dsimp [V]; omega
  have wp : 0<W := by dsimp [W]; omega
  have wu : W≤193*U := by dsimp [V,W]; omega
  have nest {i j : ℕ} (h : (2:ℤ)^i≤2^j) : (2:ℤ)^i∣2^j :=
    pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp h)
  by_cases sep : 1024*H*U≤T
  · have st : S∣T := by
      rw [sd,td]; apply nest; rw [←sd,←td]
      nlinarith only [sep,sh,hp,mul_le_mul_of_nonneg_left up h0]
    have z := FourStageDominantMiddle.upper hp ep sp up st sh ha sep an first last
    nlinarith only [z,h5,hm5]
  change E*|F|≤H*(S*T*U)^2 at last
  have f1 : 1≤|F| := Int.one_le_abs fnz
  have coarse : E≤H*(S*T*U)^2 := by nlinarith only [last,mul_le_mul_of_nonneg_left f1 ep.le]
  have easy (v : T*U≤2*H) : E≤2^40*H^5 := by
    have x := mul_le_mul sh v (show 0≤T*U by positivity) h0
    calc
      E ≤ H*(S*T*U)^2 := coarse
      _ = H*(S*(T*U))^2 := by ring
      _ ≤ H*(H*(2*H))^2 := by gcongr
      _ ≤ 2^40*H^5 := by nlinarith only [h5]
  have fEq : F=a*W^2+4*T*V*J := by dsimp [F,J,W,V,A,value]; ring
  by_cases zero : 2*F=W*J
  · have jn : J≠0 := by intro z; rw [z,mul_zero] at zero; omega
    apply le_trans _ hm5
    apply easy (locked t td up ha jn ?_)
    change (W-8*T*V)*J=2*a*W^2
    linear_combination -zero+2*fEq
  have ds : g∣S := by
    rcases le_total S T with h|h
    · simp [g,min_eq_left h]
    · rw [show g=T by exact min_eq_right h,sd,td]; apply nest; rwa [←sd,←td]
  have dt : g∣T := by
    rcases le_total S T with h|h
    · rw [show g=S by exact min_eq_left h,sd,td]; apply nest; rwa [←sd,←td]
    · simp [g,min_eq_right h]
  have div : g∣2*F-W*J := by
    have id : 2*F-W*J=T*(8*V*J-4*V*W*A)-S*(b*W^2) := by rw [fEq]; dsimp [J,W]; ring
    rw [id]; exact dvd_sub (dvd_mul_of_dvd_left dt _) (dvd_mul_of_dvd_left ds _)
  have gap := mult_size div (sub_ne_zero.mpr zero)
  have tr := abs_sub (2*F) (W*J)
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),abs_of_pos wp] at tr
  have jtr := abs_sub F (a*W^2)
  rw [show F-a*W^2=4*T*V*J by rw [fEq]; ring,abs_mul (4*T*V),
    abs_of_nonneg (by positivity : 0≤4*T*V),abs_mul a,abs_of_nonneg (sq_nonneg W)] at jtr
  dsimp [V] at jtr
  have gt : g*T≤3*T*|F|+37249*H*U^2 := by
    have loss := mul_le_mul ha (pow_le_pow_left₀ wp.le wu 2) (sq_nonneg W) h0
    have tw := mul_le_mul_of_nonneg_right wu (show 0≤T*|J| by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right (gap.trans tr) t0,jtr,loss,tw,
      mul_le_mul_of_nonneg_right tp (abs_nonneg F),show 0≤T*U*|J| by positivity]
  by_cases weak : g*T≤100000*H*U^2
  · rcases le_total S T with st|ts
    · rw [show g=S by exact min_eq_left st] at weak
      have box : S*T*U≤100000*H*U^3 := by
        nlinarith only [mul_le_mul_of_nonneg_right weak u0]
      calc
        E ≤ H*(S*T*U)^2 := coarse
        _ ≤ H*(100000*H*U^3)^2 := by gcongr
        _ = 100000^2*H^3*(U^4*U^2) := by ring
        _ ≤ 100000^2*H^3*(M*H) := by gcongr
        _ ≤ 2^40*H^4*M := by nlinarith only [h4m]
    · rw [show g=T by exact min_eq_right ts] at weak
      have box : T^2*U^2≤100000*H*U^4 := by
        nlinarith only [mul_le_mul_of_nonneg_right weak (sq_nonneg U)]
      calc
        E ≤ H*(S*T*U)^2 := coarse
        _ = H*S^2*(T^2*U^2) := by ring
        _ ≤ H*H^2*(100000*H*U^4) := by gcongr
        _ ≤ H*H^2*(100000*H*M) := by gcongr
        _ ≤ 2^40*H^4*M := by nlinarith only [h4m]
  have gf : g≤6*|F| := by
    apply (mul_le_mul_iff_left₀ (by omega : 0<T)).mp
    nlinarith only [gt,show 100000*H*U^2<g*T by omega,mul_nonneg h0 (sq_nonneg U)]
  have tb : T≤1024*H*U := by omega
  rcases le_total S T with st|ts
  · rw [show g=S by exact min_eq_left st] at gf
    have cut : E≤6*H*S*T^2*U^2 := by
      apply (mul_le_mul_iff_left₀ (by omega : 0<S)).mp
      nlinarith only [last,mul_le_mul_of_nonneg_left gf ep.le]
    calc
      E ≤ _ := cut
      _ ≤ 6*H*H*(1024*H*U)^2*U^2 := by gcongr
      _ = 6291456*H^4*U^4 := by ring
      _ ≤ 6291456*H^4*M := mul_le_mul_of_nonneg_left um (by positivity)
      _ ≤ 2^40*H^4*M := by nlinarith only [h4m]
  · rw [show g=T by exact min_eq_right ts] at gf
    have cut : E≤6*H*S^2*T*U^2 := by
      apply (mul_le_mul_iff_left₀ (by omega : 0<T)).mp
      nlinarith only [last,mul_le_mul_of_nonneg_left gf ep.le]
    calc
      E ≤ _ := cut
      _ ≤ 6*H*H^2*H*H := by gcongr; exact ts.trans sh
      _ ≤ 2^40*H^5 := by nlinarith only [h5]
      _ ≤ _ := hm5

/-- Exponent five up to the fourth root of the height, for all S and T. -/
theorem upper {a b c H E S T U : ℤ} (s t : ℕ) (sd : S=2^s) (td : T=2^t)
    (hp : 1≤H) (ep : 0<E) (up : 1≤U) (sh : S≤H) (ha : |a|≤H) (short : U^4≤H)
    (an : value a b c 1 S≠0) (first : |value a b c 1 S| * T≤H*S)
    (fnz : value a b c (192*U*(4*T+1)+1) (768*S*T*U)≠0)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤2^40*H^5 := by
  have u2 : U^2≤H := (pow_le_pow_right₀ up (by decide : 2≤4)).trans short
  have z := profile s t sd td hp ep up sh ha u2 le_rfl short an first fnz last
  nlinarith only [z]

/-- Exponent six up to the square root of the height, for all S and T. -/
theorem six {a b c H E S T U : ℤ} (s t : ℕ) (sd : S=2^s) (td : T=2^t)
    (hp : 1≤H) (ep : 0<E) (up : 1≤U) (sh : S≤H) (ha : |a|≤H) (short : U^2≤H)
    (an : value a b c 1 S≠0) (first : |value a b c 1 S| * T≤H*S)
    (fnz : value a b c (192*U*(4*T+1)+1) (768*S*T*U)≠0)
    (last : E*|value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E≤2^40*H^6 := by
  have hh : H≤H^2 := by nlinarith only [mul_le_mul_of_nonneg_left hp (by omega : 0≤H)]
  have usq : U^4≤H^2 := by nlinarith only [pow_le_pow_left₀ (sq_nonneg U) short 2]
  have z := profile s t sd td hp ep up sh ha short hh usq an first fnz last
  nlinarith only [z]

end NormalNumbers.SqrtTwoRoutes.FourStageShortFinal
