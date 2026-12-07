/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageUpper
import NormalNumbers.SqrtTwoRoutes.FourStageWindowSplice
import NormalNumbers.SqrtTwoRoutes.ZeroStartTransfer

/-!
# A uniform height window for the menu `{1, 31, 33}`, coefficient `9`

Read `FourStageUpper.lean`, `FourStageWindowSplice.lean` and `ZeroStartTransfer.lean`.

* `padded`, `padded_height`: the padded phase and the height of its quadratic.
* `window_precision`: a legal window forces precision against that height.
* `menu`, **`zero_bound`**: `AtZero` for word `11`, menu `{1, 31, 33}`, coefficients `(9, 967)`.
* **`uniform_bound`**: `HeightMenu.Uniform` with `(19, 9, 967)`: every `[N, 19N + 9 log₂ H + 967)`
  has `11` in `y`, `31y` or `33y`, `H` the height of `3y`.

**Weight.**  The first unconditional upper for this menu, superseded by `uniform_eight`
(`FourStageHeightTransfer`).  No normality or recurrence in a prescribed multiplier.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageWindowHeight
open NormalNumbers TriplePin RigidCert TwoFrequency OneThirtyoneThirtythreeWindow
open FourStageUpper FourStageWindowSplice FourStageShells ZeroStartTransfer

noncomputable def padded (y : ℝ) (k : ℕ) := 124*(((k:ℝ)+orb y 3)/2^11)

/-- The fixed prefix trim and the eleven padding bits cost a constant factor
in quadratic height, uniformly over the original integer part. -/
theorem padded_height {y : ℝ} {a b c H : ℤ} {k : ℕ} (small : k<2^11)
    (irr : Irrational (3*y)) (an : a≠0) (root : (a:ℝ)*(3*y)^2+b*(3*y)+c=0)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H) :
    Irrational (padded y k) ∧ ∃ A B C : ℤ, A≠0 ∧
      (A:ℝ)*(padded y k)^2+B*padded y k+C=0 ∧
      |(A:ℝ)|≤2^50*H ∧ |(B:ℝ)|≤2^50*H ∧ |(C:ℝ)|≤2^50*H := by
  let j : ℤ := 3*(⌊8*y⌋-(k:ℤ))
  let w := 8*(3*y)
  let z := padded y k
  have e : 1536*z=31*(w-(j:ℝ)) := by
    change 1536*(124*(((k:ℝ)+Int.fract ((2:ℝ)^3*y))/2^11))=31*(8*(3*y)-(j:ℝ))
    rw [show (2:ℝ)^3=8 by norm_num,Int.fract]
    unfold j; push_cast; ring
  have tr : (a:ℝ)*w^2+((8*b:ℤ):ℝ)*w+((64*c:ℤ):ℝ)=0 := by
    dsimp [w]; push_cast; linear_combination 64*root
  have H0 := (abs_nonneg _).trans ha
  have h0 := Int.fract_nonneg (8*y)
  have h1 := Int.fract_lt_one (8*y)
  have kr : (k:ℝ)≤2047 := by exact_mod_cast (show k≤2047 by omega)
  have dist : |(j:ℝ)-w|≤6144 := by
    dsimp [j,w]; push_cast; unfold Int.fract at h0 h1
    apply abs_le.mpr
    constructor <;> linarith [show 0≤(k:ℝ) by positivity]
  obtain ⟨rr,bb,cc⟩ := translate tr (ha.trans (by linarith : (H:ℝ)≤64*H))
    (show |((8*b:ℤ):ℝ)|≤64*H by push_cast; rw [abs_mul]; norm_num; linarith)
    (show |((64*c:ℤ):ℝ)|≤64*H by push_cast; rw [abs_mul]; norm_num; linarith) dist
  constructor
  · rintro ⟨r,hr⟩
    apply irr
    refine ⟨(1536*(r:ℚ)/31+j)/8,?_⟩
    change (r:ℝ)=z at hr
    push_cast; dsimp [w] at e; linarith only [e,hr]
  let b' := 8*b+2*a*j
  let c' := a*j^2+8*b*j+64*c
  change (a:ℝ)*(w-(j:ℝ))^2+(b':ℝ)*(w-(j:ℝ))+(c':ℝ)=0 at rr
  change |(b':ℝ)|≤_ at bb
  change |(c':ℝ)|≤_ at cc
  refine ⟨1536^2*a,31*1536*b',31^2*c',mul_ne_zero (by norm_num) an,?_,?_,?_,?_⟩
  · change _*z^2+_*z+_=0
    push_cast
    have ew : w-(j:ℝ)=1536*z/31 := by linarith only [e]
    rw [ew] at rr
    linear_combination 31^2*rr
  all_goals push_cast; rw [abs_mul]; norm_num; linarith

/-- A legal zero-start window, measured at its actual padded quadratic root. -/
theorem window_precision {y : ℝ} {a b c H : ℤ} (hi : ℕ) (hw : 12 < hi)
    (legal : ∀ j, 0≤j → j<hi → Legal13 y j) (irr : Irrational (3*y)) (an : a≠0)
    (root : (a:ℝ)*(3*y)^2+b*(3*y)+c=0) (hp : 1≤H)
    (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H) :
    (2:ℤ)^(hi-1) ≤ 2^957*H^9 := by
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
  have ub := splice_upper i t u S T U rfl rfl rfl zi ne rt gp ep
    (by exact_mod_cast aa) (by exact_mod_cast bb) (by exact_mod_cast cc)
    firstNear (endNear.trans (by norm_num))
  calc
    E ≤ 2^507 * G^9 := ub
    _ = 2^957*H^9 := by
      change 2^507*((2^50*H)^9) = _
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add]

/-- The height is the coefficient bound for a quadratic polynomial of 3y. -/
abbrev menu : Finset ℕ := {1,31,33}

theorem zero_bound : AtZero (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 9 967 := by
  intro y a b c H irr an root hp ha hb hc
  let hi := 9*Nat.log 2 H+967
  by_contra! no
  have legal (j : ℕ) (_ : 0≤j) (hj : j<hi) : Legal13 y j := by
    have jr : (j:ℝ)<9*(Nat.log 2 H:ℝ)+967 := by exact_mod_cast hj
    have one (m : ℕ) (hm : m∈menu) :
        dg ((m:ℝ)*y) j * dg ((m:ℝ)*y) (j+1) = 0 := by
      apply bits_mul_eq_zero (dg_le _ _) (dg_le _ _)
      intro both
      exact no j jr m hm ((TriplePin.occursAt_pair_iff _ _ _ _).2 both)
    exact ⟨⟨one 31 (by decide),one 33 (by decide)⟩,by simpa using one 1 (by decide)⟩
  have ub := window_precision (H:=(H:ℤ)) hi (by dsimp [hi]; omega) legal irr an root
    (by exact_mod_cast hp) (by simpa using ha) (by simpa using hb) (by simpa using hc)
  have hpow : (H:ℤ)<2^(Nat.log 2 H+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) H
  have strict := pow_lt_pow_left₀ hpow (show 0≤(H:ℤ) by positivity) (by decide : 9≠0)
  have whole := mul_lt_mul_of_pos_left strict (show 0<(2:ℤ)^957 by positivity)
  rw [←pow_mul,←pow_add] at whole
  have ex : 957+(Nat.log 2 H+1)*9=hi-1 := by dsimp [hi]; omega
  rw [ex] at whole
  exact (not_lt_of_ge ub) whole

/-- For every starting index N, some multiplier in {1,31,33} has 11
starting before 19N+9 floor(log₂ H)+967. -/
theorem uniform_bound :
    HeightMenu.Uniform (fun y j => ∃ m∈menu, OccursAt 2 ((m:ℝ)*y) [1,1] j) 19 9 967 :=
  by simpa only [show (1:ℝ)+2*9=19 by norm_num] using
    (menu_uniform_iff menu [1,1] 9 967).mpr zero_bound

end NormalNumbers.SqrtTwoRoutes.FourStageWindowHeight
