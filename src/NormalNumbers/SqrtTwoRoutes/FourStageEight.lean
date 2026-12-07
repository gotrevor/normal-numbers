/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FourStageOddModulus

/-!
# The integer form bound with coefficient `8`

Read `FourStageOddModulus.lean`.

* **`integer_eight`**: the integer form bound of `FourStageUpper.integer_upper` with exponent `8`
  (from `FourStageResonance` and `FourStageOddModulus`; for `F ≠ A`, `min(S, U)` divides the
  difference).

**Weight.**  Feeds `FourStageHeightTransfer.uniform_eight` (coefficient `8`, superseded by
`FourStageSeven.uniform_seven`).
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageEight
open JointHeightNorm FourStageUpper FourStageOddModulus FourStageShells

/-- Uniform upper for the nested quadratic values, including the value at the first cut. -/
theorem integer_eight {a b c H E : ℤ} (s t u : ℕ)
    (S T U : ℤ) (sd : S=2^s) (td : T=2^t) (ud : U=2^u)
    (aH : |a|≤H) (hp : 1≤H) (ep : 0<E)
    (first : S≤H) (second : T≤H*S)
    (initial_ne : value a b c 1 S ≠ 0)
    (initial : |value a b c 1 S| * T ≤ H*S)
    (middle_ne : value a b c (4*T+1) (4*T*S) ≠ 0)
    (last_ne : value a b c (192*U*(4*T+1)+1) (768*S*T*U) ≠ 0)
    (middle : |value a b c (4*T+1) (4*T*S)| * U ≤ H*S*T)
    (last : E * |value a b c (192*U*(4*T+1)+1) (768*S*T*U)| ≤ H*(S*T*U)^2) :
    E ≤ 2^202 * H^8 := by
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
  by_cases ts : T≤8*H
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
    have qh : q ≤ 32*H^2 := by dsimp [q]; nlinarith only [mul_le_mul first ts tp.le h0]
    have h78 : H^7 ≤ H^8 := pow_le_pow_right₀ hp (by decide)
    apply pair.trans
    apply max_le
    · calc
        _ ≤ 168*(576*H)^2*(32*H^2)^3 := by gcongr
        _ ≤ 2^202*H^8 := by nlinarith only [show 0≤H^8 by positivity]
    · calc
        _ ≤ 199148544*(576*H)^3*(32*H^2)^2 := by gcongr
        _ ≤ 2^202*H^8 := by nlinarith only [h78,show 0≤H^8 by positivity]
  by_cases us : 8*H≤U
  · have bd := FourStageResonance.upper s t u sd td ud hp ep aH first second (by omega) us
      initial_ne initial middle last
    have h58 : H^5 ≤ H^8 := pow_le_pow_right₀ hp (by decide)
    nlinarith only [h58,bd,show 0≤H^8 by positivity]
  let A := value a b c 1 S
  change |A| * T ≤ H*S at initial
  have a1 : 1≤|A| := Int.one_le_abs initial_ne
  have sqS : S^2≤H^2 := pow_le_pow_left₀ sp.le first 2
  have sqT : T^2 ≤ (H^2)^2 := pow_le_pow_left₀ tp.le t2 2
  have sqU : U^2≤(8*H)^2 := pow_le_pow_left₀ up.le (by omega) 2
  by_cases tiny : U^2≤H
  · calc
      E ≤ H*(S*T*U)^2 := coarse
      _ = H*S^2*T^2*U^2 := by ring
      _ ≤ H*(H^2)*(H^2)^2*H := by gcongr
      _ ≤ 2^202*H^8 := by nlinarith only [show 0≤H^8 by positivity]
  have rigid (bd : U≤2^198*(|A|)^2) : E≤2^202*H^8 := by
    have sqI := pow_le_pow_left₀ (mul_nonneg (abs_nonneg A) tp.le) initial 2
    have uk : (T^2*U)≤2^198*(H*S)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left bd (sq_nonneg T),sqI]
    calc
      E ≤ H*(S*T*U)^2 := coarse
      _ = H*S^2*(T^2*U)*U := by ring
      _ ≤ H*H^2*(2^198*(H*H)^2)*(8*H) := by
        have us' : U≤8*H := by omega
        have hs : H*S≤H*H := mul_le_mul_of_nonneg_left first h0
        have usq := pow_le_pow_left₀ (mul_nonneg h0 sp.le) hs 2
        have ub : T^2*U≤2^198*(H*H)^2 := uk.trans (mul_le_mul_of_nonneg_left usq (by positivity))
        gcongr
      _ ≤ 2^202*H^8 := by nlinarith only [show 0≤H^8 by positivity]
  by_cases eq : F=A
  · have cong := final_mod a b c S T U
    change F ≡ A*(16*T^2) [ZMOD 192*U+1] at cong
    rw [eq] at cong
    have uq : 0<u := by
      by_contra! fail
      have u0 : u=0 := by omega
      have U1 : U=1 := by simpa [u0] using ud
      rw [U1] at tiny
      norm_num at tiny
      omega
    have ut : u≤t := by
      apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
      rw [←td,←ud]; omega
    have hu : H≤U^2 := by omega
    have thu : T≤U^4 := by
      have h := pow_le_pow_left₀ h0 hu 2
      nlinarith only [t2,h]
    have ht : t≤4*u := by
      apply (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp
      rw [mul_comm 4 u,pow_mul,←td,←ud]; exact thu
    exact rigid (close_scales t u td ud uq (by omega) ht initial_ne cong.symm)
  let g := min S U
  have gs : g∣S := by
    rcases le_total S U with h|h
    · simp [g,min_eq_left h]
    · rw [show g=U by simp [g,min_eq_right h],sd,ud]; apply pow_dvd; rwa [←ud,←sd]
  have gu : g∣U := by
    rcases le_total S U with h|h
    · rw [show g=S by simp [g,min_eq_left h],sd,ud]; apply pow_dvd; rwa [←ud,←sd]
    · simp [g,min_eq_right h]
  have df : U ∣ F-a := by
    refine ⟨192*(192*U*value a b c (4*T+1) (4*T*S)+2*a*(4*T+1)+b*(4*T*S)),?_⟩
    dsimp [F,value]; ring
  have da : S ∣ A-a := ⟨b+c*S,by dsimp [A,value]; ring⟩
  have dv : g∣F-A := by
    rw [show F-A=(F-a)-(A-a) by ring]; exact dvd_sub (gu.trans df) (gs.trans da)
  have dv' : g∣|F-A| := by
    by_cases pos : 0≤F-A
    · rwa [abs_of_nonneg pos]
    · rw [abs_of_nonpos (by omega)]; exact dvd_neg.mpr dv
  have sum := (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr eq)) dv').trans (abs_sub F A)
  by_cases largeF : g≤2*|F|
  · have base : E*g ≤ 2*H*(S*T*U)^2 := by
      nlinarith only [last,mul_le_mul_of_nonneg_left largeF ep.le]
    by_cases su : S≤U
    · rw [show g=S by simp [g,min_eq_left su]] at base
      have red : E≤2*H*S*T^2*U^2 := by
        apply (mul_le_mul_iff_left₀ sp).mp; nlinarith only [base]
      calc
        E ≤ 2*H*S*T^2*U^2 := red
        _ ≤ 2*H*H*(H^2)^2*(8*H)^2 := by gcongr
        _ ≤ 2^202*H^8 := by nlinarith only [show 0≤H^8 by positivity]
    · rw [show g=U by simp [g,min_eq_right (by omega : U≤S)]] at base
      have red : E≤2*H*S^2*T^2*U := by
        apply (mul_le_mul_iff_left₀ up).mp; nlinarith only [base]
      have uu : U≤8*H := by omega
      calc
        E ≤ 2*H*S^2*T^2*U := red
        _ ≤ 2*H*H^2*(H^2)^2*(8*H) := by gcongr
        _ ≤ 2^202*H^8 := by nlinarith only [show 0≤H^8 by positivity]
  · have ag : g≤2*|A| := by omega
    by_cases su : S≤U
    · rw [show g=S by simp [g,min_eq_left su]] at ag
      have bound := mul_le_mul_of_nonneg_left ag h0
      have k : T≤2*H := by
        apply (mul_le_mul_iff_left₀ (by omega : 0 < |A|)).mp
        nlinarith only [initial,bound]
      omega
    · rw [show g=U by simp [g,min_eq_right (by omega : U≤S)]] at ag
      apply rigid
      nlinarith only [ag,mul_le_mul_of_nonneg_right a1 (abs_nonneg A),sq_nonneg (|A|)]

end NormalNumbers.SqrtTwoRoutes.FourStageEight
