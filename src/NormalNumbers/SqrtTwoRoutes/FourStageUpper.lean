/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageResidues
import NormalNumbers.SqrtTwoRoutes.FourStageShells

/-!
# The arithmetic upper bound for three-scale splices

Read `FourStageResidues.lean` and `FourStageShells.lean`.

* `pow_dvd`: dyadic scales divide in the direction of size.
* `integer_upper`: the integer form of the bound.
* **`splice_upper`**: every irrational quadratic root of height `≤ H` within `2000/E` and
  `2000/(STU)` of `fullQ S T U`, for arbitrary nonnegative dyadic exponents, has `E ≤ 2^507 H^9`.

**Weight.**  Unconditional arithmetic for every three-scale splice, coefficient `9`; sharpened to
`8` in `FourStageEight`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageUpper
open JointHeightNorm FourStageResidues FourStageShells

/-- Dyadic scales are comparable for divisibility in the same direction as size. -/
theorem pow_dvd {s t : ℕ} (h : (2:ℤ)^s ≤ 2^t) : (2:ℤ)^s ∣ 2^t :=
  pow_dvd_pow _ ((pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp h)

/-- Join the two residue estimates and the adjacent-approximant estimate. The
two norm hypotheses are measured in the original coefficients of the quadratic. -/
theorem integer_upper {a b c H E : ℤ} (s t u : ℕ)
    (S T U : ℤ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (an : a≠0) (aH : |a|≤H) (hp : 1≤H) (ep : 0<E)
    (first : S≤H) (second : T≤H*S)
    (middle_ne : value a b c (4*T+1) (4*T*S) ≠ 0)
    (last_ne : value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠ 0)
    (middle : |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T)
    (last : E * |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E ≤ 2^75 * H^9 := by
  have sp : 0<S := by rw [sd]; positivity
  have tp : 0<T := by rw [td]; positivity
  have up : 0<U := by rw [ud]; positivity
  have h0 : 0≤H := by omega
  have t2 : T≤H^2 := second.trans (by nlinarith only [mul_le_mul_of_nonneg_left first h0])
  let L := value a b c (4*T+1) (4*T*S)
  let F := value a b c (192*U*(4*T+1)+1) (768*S*T*U)
  change |L| * U ≤ H*S*T at middle
  change E*|F| ≤ H*(S*T*U)^2 at last
  have coarse : E≤H*(S*T*U)^2 := (by
    have one := Int.one_le_abs last_ne
    change 1≤|F| at one
    linarith only [last,mul_le_mul_of_nonneg_left one ep.le])
  by_cases ts : T≤H
  · let q := 4*S*T
    let R := 64*U
    have qp : 0<q := by dsimp [q]; positivity
    have rp : 0<R := by dsimp [R]; positivity
    have qd : q=2^(2+s+t) := by dsimp [q]; rw [sd,td,pow_add,pow_add]; ring
    have rd : R=2^(6+u) := by dsimp [R]; rw [ud,pow_add]; ring
    have nest : q∣R ∨ R∣q := by
      rw [qd,rd]; rcases le_total (2^(2+s+t):ℤ) (2^(6+u)) with h|h
      · exact Or.inl (pow_dvd h)
      · exact Or.inr (pow_dvd h)
    let p := 3*(4*T+1)
    have lEq : value a (3*b) (9*c) p q = 9*L := by dsimp [p,q,L,value]; ring
    have fEq : value a (3*b) (9*c) (R*p+1) (q*R) = F := by dsimp [p,q,R,F,value]; ring
    have lne : value a (3*b) (9*c) p q ≠ 0 := by rw [lEq]; exact mul_ne_zero (by decide) middle_ne
    have fne : value a (3*b) (9*c) (R*p+1) (q*R) ≠ 0 := by rwa [fEq]
    have lbd : |value a (3*b) (9*c) p q| * R ≤ (576*H)*q := by
      rw [lEq,abs_mul]; dsimp [q,R]; norm_num
      nlinarith only [middle,mul_nonneg (mul_nonneg h0 sp.le) tp.le]
    have fbd : E*|value a (3*b) (9*c) (R*p+1) (q*R)| ≤ (576*H)*(q*R)^2 := by
      rw [fEq]; dsimp [q,R]; nlinarith only [last,mul_nonneg h0 (sq_nonneg (S*T*U))]
    have pair := PeriodicHeightNorm.two_blocks qp rp (show 0<576*H by omega) ep nest
      (show |a|≤576*H by omega) (by norm_num : |(1:ℤ)|≤84) lne fne lbd fbd
    have qh : q ≤ 4*H^2 := by dsimp [q]; nlinarith only [mul_le_mul first ts tp.le h0]
    have h89 : H^8 ≤ H^9 := pow_le_pow_right₀ hp (by decide)
    have h79 : H^7 ≤ H^9 := pow_le_pow_right₀ hp (by decide)
    apply pair.trans
    apply max_le
    · calc
        _ ≤ 168*(576*H)^2*(4*H^2)^3 := by gcongr
        _ ≤ 2^75*H^9 := by nlinarith only [h89,show 0≤H^9 by positivity]
    · calc
        _ ≤ 199148544*(576*H)^3*(4*H^2)^2 := by gcongr
        _ ≤ 2^75*H^9 := by nlinarith only [h79,show 0≤H^9 by positivity]
  by_cases us : U≤H
  · have bnd : S*T*U ≤ H*H^2*H := by gcongr
    have := pow_le_pow_left₀ (by positivity : 0≤S*T*U) bnd 2
    nlinarith only [coarse,mul_le_mul_of_nonneg_left this h0,show 0≤H^9 by positivity]
  have g1 : min (4*T) (64*U) ∣ 4*T := by
    rw [td,ud,show 4*2^t=(2:ℤ)^(2+t) by rw [pow_add]; ring,
      show 64*2^u=(2:ℤ)^(6+u) by rw [pow_add]; ring]
    rcases le_total ((2:ℤ)^(2+t)) (2^(6+u)) with h|h
    · simp [min_eq_left h]
    · rw [min_eq_right h]; exact pow_dvd h
  have g2 : min (4*T) (64*U) ∣ 64*U := by
    rw [td,ud,show 4*2^t=(2:ℤ)^(2+t) by rw [pow_add]; ring,
      show 64*2^u=(2:ℤ)^(6+u) by rw [pow_add]; ring]
    rcases le_total ((2:ℤ)^(2+t)) (2^(6+u)) with h|h
    · rw [min_eq_left h]; exact pow_dvd h
    · simp [min_eq_right h]
  have g3 : min (4*T) (64*U) ∣ 192*U := by
    rw [show 192*U=(64*U)*3 by ring]; exact dvd_mul_of_dvd_left g2 3
  have gainF := splice_gain (a:=a) (b:=b) (c:=c) (S:=S) g1 g3 (le_min (by omega) (by omega)) up.le
  change (384*U-1)*|a| ≤ |F| at gainF
  have gainU : U*|a| ≤ |F| := (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg a)).trans gainF
  have reduced : E*|a| ≤ H*S^2*T^2*U := by
    apply (mul_le_mul_iff_left₀ up).mp
    nlinarith only [last,mul_le_mul_of_nonneg_left gainU ep.le]
  have dvdST : S ∣ 4*T := by
    rw [sd,td,show 4*2^t=(2:ℤ)^(2+t) by rw [pow_add]; ring]
    apply pow_dvd; rw [←sd,pow_add,←td]; norm_num; omega
  have mid := middle_alternative (b:=b) (c:=c) an sp dvdST tp.le
  change 4*T-|a|≤|L| ∨ (L=a ∧ S≤2*|a|) at mid
  have hplus : 1≤|a| := Int.one_le_abs an
  rcases mid with big | ⟨eq,sa⟩
  · have uh : U ≤ H*S := by
      apply (mul_le_mul_iff_left₀ tp).mp
      nlinarith only [middle,mul_le_mul_of_nonneg_right (show T≤|L| by omega) up.le]
    have e1 : E ≤ H*S^2*T^2*U := by linarith only [reduced,mul_le_mul_of_nonneg_left hplus ep.le]
    calc
      E ≤ H*S^2*T^2*U := e1
      _ ≤ H*H^2*(H^2)^2*(H*H) := by
        have u2 : U≤H*H := uh.trans (mul_le_mul_of_nonneg_left first h0)
        gcongr
      _ ≤ 2^75*H^9 := by nlinarith only [show 0≤H^9 by positivity]
  · rw [eq] at middle
    have joint : E*(|a|)^2 ≤ H^2*S^3*T^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right reduced (abs_nonneg a),
        mul_le_mul_of_nonneg_left middle (show 0≤H*S^2*T^2 by positivity)]
    have sqb := pow_le_pow_left₀ sp.le sa 2
    have abb : 0 < (|a|)^2 := by positivity
    have cheap : E ≤ 4*H^2*S*T^3 := by
      apply (mul_le_mul_iff_left₀ abb).mp
      nlinarith only [joint,mul_le_mul_of_nonneg_left sqb (show 0≤H^2*S*T^3 by positivity)]
    calc
      E ≤ 4*H^2*S*T^3 := cheap
      _ ≤ 4*H^2*H*(H^2)^3 := by gcongr
      _ ≤ 2^75*H^9 := by nlinarith only [show 0≤H^9 by positivity]

/-- Uniform separation for every three-scale splice. A quadratic root of
height H whose error is at most 2000/(STU) has precision E ≤ 2^507 H^9
whenever its error is also at most 2000/E. -/
theorem splice_upper {a b c H E : ℤ} {z : ℝ} (s t u : ℕ)
    (S T U : ℤ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (irr : Irrational z) (an : a≠0) (root : (a:ℝ)*z^2+b*z+c=0)
    (hp : 1≤H) (ep : 0<E) (ha : |(a:ℝ)|≤H) (hb : |(b:ℝ)|≤H) (hc : |(c:ℝ)|≤H)
    (near : |z-fullQ S T U| * ((S:ℝ)*T*U) ≤ 2000)
    (endNear : |z-fullQ S T U| * (E:ℝ) ≤ 2000) : E ≤ 2^507*H^9 := by
  have sp : 0<S := by rw [sd]; positivity
  have tp : 0<T := by rw [td]; positivity
  have up : 0<U := by rw [ud]; positivity
  let G : ℤ := 2^48*H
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
  have comb := integer_upper s t u S T U sd td ud an (aa.trans hg) (hp.trans hg) ep
    x1 x2 (nz _ _ (by positivity)) (nz _ _ (by positivity)) lm fm
  calc
    E ≤ 2^75 * G^9 := comb
    _ = 2^507*H^9 := by
      change 2^75*((2^48*H)^9) = _
      rw [mul_pow,←mul_assoc,←pow_mul,←pow_add]

end NormalNumbers.SqrtTwoRoutes.FourStageUpper
