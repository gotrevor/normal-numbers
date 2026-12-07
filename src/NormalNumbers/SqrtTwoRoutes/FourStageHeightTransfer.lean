/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageWindowHeight
import NormalNumbers.SqrtTwoRoutes.FourStageEight

/-!
# Uniform coefficient `8` for `{1, 31, 33}`

Read `FourStageWindowHeight.lean` and `FourStageEight.lean`.

* `FormBound`: an abstract integer form bound with cost and exponent `β`.
* `splice_of_form`, `window_of_form`, `zero_of_form`: any `FormBound` transfers to splices, legal
  windows and `AtZero`, with no new padding, height or digit argument.
* **`uniform_eight`**: `HeightMenu.Uniform` for menu `{1, 31, 33}`, word `11`, `(17, 8, 947)`.

**Weight.**  Coefficient `8` for this menu, superseded by `FourStageSeven.uniform_seven`
(coefficient `7`, through the same `zero_of_form`).  No normality or recurrence in a prescribed
multiplier follows.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageHeightTransfer
open NormalNumbers TriplePin RigidCert TwoFrequency OneThirtyoneThirtythreeWindow JointHeightNorm
open FourStageShells FourStageWindowSplice FourStageWindowHeight ZeroStartTransfer FourStageEight

/-- Precision bound for integer values at the nested dyadic approximants. -/
def FormBound (cost β : ℕ) : Prop :=
  ∀ {a b c H E : ℤ} (s t u : ℕ) (S T U : ℤ),
    S=2^s → T=2^t → U=2^u → |a|≤H → 1≤H → 0<E → S≤H → T≤H*S →
    value a b c 1 S ≠ 0 → |value a b c 1 S| * T ≤ H*S →
    value a b c (4*T+1) (4*T*S) ≠ 0 →
    value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠ 0 →
    |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T →
    E * |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2 →
    E ≤ 2^cost * H^β

theorem splice_of_form {cost β : ℕ} (bound : FormBound cost β) {a b c H E : ℤ} {z : ℝ} (s t u : ℕ)
    (S T U : ℤ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (irr : Irrational z) (an : a≠0) (root : (a:ℝ)*z^2+b*z+c=0)
    (hp : 1≤H) (ep : 0<E) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H)
    (near : |z-fullQ S T U| * ((S:ℝ)*T*U) ≤ 2000)
    (endNear : |z-fullQ S T U| * (E:ℝ) ≤ 2000) : E ≤ 2^(cost+42*β)*H^β := by
  have sp : 0<S := by rw [sd]; positivity
  have tp : 0<T := by rw [td]; positivity
  have up : 0<U := by rw [ud]; positivity
  let G : ℤ := 2^42*H
  let K : ℝ := (3+(2000+2))*(H:ℝ)*(2000+2)
  have H0 : (0:ℝ)≤H := by exact_mod_cast (show 0≤H by omega)
  have sr : (0:ℝ)<S := by exact_mod_cast sp
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  have ur : (0:ℝ)<U := by exact_mod_cast up
  have limits : 768^2*K ≤ (G:ℝ) := by
    dsimp [G,K]; push_cast; linarith only [H0]
  have K0 : 0≤K := by dsimp [K]; positivity
  have small : K≤(G:ℝ) := by linarith only [limits,K0]
  have small16 : 16*K≤(G:ℝ) := by linarith only [limits,K0]
  obtain ⟨e0,e1,e2,e3⟩ := norm_shells (by omega : 1≤S) (by omega : 1≤T) (by omega : 1≤U)
    (by exact_mod_cast (show 1≤E by omega) : (1:ℝ)≤E) root ha hb hc near endNear
  change |(c:ℝ)| * S ≤ K at e0
  let L := value a b c (4*T+1) (4*T*S)
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  change |(L:ℝ)| * ((S:ℝ)*T*U) ≤ K*(4*T*S:ℝ)^2 at e2
  change |(F:ℝ)| * E ≤ K*(768*S*T*U:ℝ)^2 at e3
  have nz := PairHeightNorm.value_ne irr an root
  have c1 : (1:ℝ)≤|(c:ℝ)| := by
    have h := nz 0 1 (by decide)
    simp [value] at h
    exact_mod_cast Int.one_le_abs h
  have v1 : (1:ℝ)≤|((value a b c 1 S:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs (nz 1 S sp.ne')
  have x1 : S≤G := by
    exact_mod_cast (show (S:ℝ)≤G by nlinarith only [e0,small,mul_le_mul_of_nonneg_right c1 sr.le])
  have x2 : T≤G*S := by
    have aux : (T:ℝ) ≤ (G:ℝ)*S := by
      apply (mul_le_mul_iff_left₀ sr).mp
      change _ ≤ K*(S:ℝ)^2 at e1
      nlinarith only [e1,mul_le_mul_of_nonneg_right v1 (mul_pos sr tr).le,
        mul_le_mul_of_nonneg_right small (sq_nonneg (S:ℝ))]
    exact_mod_cast aux
  have lm : |L| * U ≤ G*S*T := by
    have aux : |(L:ℝ)| * U ≤ (G:ℝ)*S*T := by
      apply (mul_le_mul_iff_left₀ (mul_pos sr tr)).mp
      nlinarith only [e2,mul_le_mul_of_nonneg_right small16 (sq_nonneg ((S:ℝ)*T))]
    exact_mod_cast aux
  have fm : E*|F| ≤ G*(S*T*U)^2 := by
    have aux : (E:ℝ)*|(F:ℝ)| ≤ (G:ℝ)*((S:ℝ)*T*U)^2 := by
      nlinarith only [e3,mul_le_mul_of_nonneg_right limits (sq_nonneg ((S:ℝ)*T*U))]
    exact_mod_cast aux
  have hg : H≤G := by dsimp [G]; omega
  have aa : |a|≤H := by exact_mod_cast ha
  have cut : |value a b c 1 S| * T ≤ G*S := by
    have rr : |((value a b c 1 S:ℤ):ℝ)| * T ≤ (G:ℝ)*S := by
      apply (mul_le_mul_iff_left₀ sr).mp
      change _ ≤ K*(S:ℝ)^2 at e1
      nlinarith only [e1,mul_le_mul_of_nonneg_right small (sq_nonneg (S:ℝ))]
    exact_mod_cast rr
  have comb := bound s t u S T U sd td ud (aa.trans hg) (hp.trans hg) ep
    x1 x2 (nz 1 S sp.ne') cut (nz _ _ (by positivity)) (nz _ _ (by positivity)) lm fm
  calc
    E ≤ 2^cost * G^β := comb
    _ = 2^(cost+42*β)*H^β := by
      change 2^cost*((2^42*H)^β) = _
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add]

theorem window_of_form {cost β : ℕ} (bound : FormBound cost β) {y : ℝ} {a b c H : ℤ} (hi : ℕ)
    (hw : 12 < hi)
    (legal : ∀ j, 0≤j → j<hi → Legal13 y j) (irr : Irrational (3*y)) (an : a≠0)
    (root : (a:ℝ)*(3*y)^2+b*(3*y)+c=0) (hp : 1≤H)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H) :
    (2:ℤ)^(hi-1) ≤ 2^(cost+42*β+50*β)*H^β := by
  obtain ⟨i,j,l,k,ij,jl,late,kb,near⟩ := spaced_window_value y 0 hi (by omega) legal
  simp only [Nat.zero_add] at late near
  let t := j-(i+2)
  let u := l-(j+6)
  have jd : j=i+2+t := by dsimp [t]; omega
  have ld : l=j+6+u := by dsimp [u]; omega
  let S : ℤ := 2^i
  let T : ℤ := 2^t
  let U : ℤ := 2^u
  let E : ℤ := 2^(hi-1)
  have ep : 0<E := by dsimp [E]; positivity
  have sp : (0:ℝ)<S := by dsimp [S]; positivity
  have tp : (0:ℝ)<T := by dsimp [T]; positivity
  have up : (0:ℝ)<U := by dsimp [U]; positivity
  have ee : (E:ℝ)=(2:ℝ)^(hi-1) := by dsimp [E]; push_cast; rfl
  have model : fullQ S T U = 124*(1/(124*(2:ℝ)^i)+1/(124*2^j)+1/(372*2^l)) := by
    rw [ld,jd]; unfold fullQ midQ firstQ
    dsimp [S,T,U]; push_cast
    simp only [pow_add]; norm_num; field_simp; ring
  have eu : (S:ℝ)*T*U ≤ 8*(E:ℝ) := by
    dsimp [S,T,U]; push_cast; rw [←pow_add,←pow_add,ee]
    rw [show (8:ℝ)=2^3 by norm_num,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have power : hi-9-3+11=hi-1 := by omega
  rw [power] at near
  have endNear : |padded y k-fullQ S T U| * (E:ℝ) ≤ 124 := by
    rw [model, padded,←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤124)]
    have h' := (lt_div_iff₀ (show (0:ℝ)<2^(hi-1) by positivity)).mp near
    rw [ee]; linarith only [h']
  have firstNear : |padded y k-fullQ S T U| * ((S:ℝ)*T*U) ≤ 2000 := by
    linarith only [endNear,mul_le_mul_of_nonneg_left eu (abs_nonneg (padded y k-fullQ S T U))]
  obtain ⟨zi,A,B,C,ne,rt,aa,bb,cc⟩ := padded_height kb irr an root ha hb hc
  let G : ℤ := 2^50*H
  have gp : 1≤G := by dsimp [G]; omega
  have ub := splice_of_form bound i t u S T U rfl rfl rfl zi ne rt gp ep
    (by exact_mod_cast aa) (by exact_mod_cast bb) (by exact_mod_cast cc)
    firstNear (endNear.trans (by norm_num))
  calc
    E ≤ 2^(cost+42*β) * G^β := ub
    _ = 2^(cost+42*β+50*β)*H^β := by
      change 2^(cost+42*β)*((2^50*H)^β) = _
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add]

theorem zero_of_form {cost β : ℕ} (bound : FormBound cost β) (bn : 0 < β)
    (large : 12 < cost+42*β+50*β+β+1) :
    AtZero (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) β (cost+42*β+50*β+β+1:ℕ) := by
  intro y a b c H irr an root hp ha hb hc
  let hi := β*Nat.log 2 H+(cost+42*β+50*β+β+1)
  by_contra! no
  have legal (j : ℕ) (_ : 0≤j) (hj : j<hi) : Legal13 y j := by
    have jr : (j:ℝ)<(β:ℝ)*(Nat.log 2 H:ℝ)+(cost+42*β+50*β+β+1:ℕ) := by exact_mod_cast hj
    have one (m : ℕ) (hm : m∈menu) :
        dg ((m:ℝ)*y) j * dg ((m:ℝ)*y) (j+1) = 0 := by
      apply bits_mul_eq_zero (dg_le _ _) (dg_le _ _)
      intro both
      exact no j jr m hm ((TriplePin.occursAt_pair_iff _ _ _ _).2 both)
    exact ⟨⟨one 31 (by decide),one 33 (by decide)⟩,by simpa using one 1 (by decide)⟩
  have ub := window_of_form bound (H:=(H:ℤ)) hi (by dsimp [hi]; omega) legal irr an root
    (by exact_mod_cast hp) (by simpa using ha) (by simpa using hb) (by simpa using hc)
  have hpow : (H:ℤ)<2^(Nat.log 2 H+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) H
  have strict := pow_lt_pow_left₀ hpow (show 0≤(H:ℤ) by positivity) (Nat.ne_of_gt bn)
  have whole := mul_lt_mul_of_pos_left strict (show 0<(2:ℤ)^(cost+42*β+50*β) by positivity)
  rw [←pow_mul,←pow_add] at whole
  have ex : (cost+42*β+50*β)+(Nat.log 2 H+1)*β=hi-1 := by
    dsimp [hi]; rw [Nat.add_mul,one_mul,Nat.mul_comm (Nat.log 2 H) β]; omega
  rw [ex] at whole
  exact (not_lt_of_ge ub) whole

/-- The word 11 has a start in [N,17N+8 floor(log₂ H)+947) in one of y,31y,33y. -/
theorem uniform_eight :
    HeightMenu.Uniform (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 17 8 947 := by
  have z := zero_of_form (cost:=202) (β:=8) integer_eight (by decide) (by decide)
  have zero : AtZero (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 8 947 := by
    convert z using 1 <;> norm_num
  simpa only [show (1:ℝ)+2*8=17 by norm_num] using (menu_uniform_iff menu [1,1] 8 947).mpr zero

end NormalNumbers.SqrtTwoRoutes.FourStageHeightTransfer
