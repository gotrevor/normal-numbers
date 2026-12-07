/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineLower

/-!
# The first `11` of the baseline family is exactly at `5I − 6`

Read `FiveCycleBaselineLower.lean`.

* **`firstHit`**: for `I = 26(n + 1)`, `Q = 2^I`, `67 x(Q)` has `11` starting at `5I − 6`, and no
  member of `{43, 55, 67}` has `11` starting earlier.  At `5I − 7` the anchor residues are `1172,
  2642, 4112` over `8191`; the perturbation `d ∈ (1/30000, 1/3000)` moves `67`'s phase just below
  `1/2`.

**Weight.**  Sharpness of `avoid` up to the additive constant: the exponent-`5` window of
`obstruction` is attained, not just bounded.
-/

namespace NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineFirstHit
open NormalNumbers TriplePin FiveCycleBaselineRoot FiveCycleBaselineWords FiveCycleBaselineLower

set_option maxHeartbeats 600000 in
-- v4.36 port: `Real` arithmetic is no longer irreducible here; elaboration recurses deeper.
set_option maxRecDepth 4000 in
theorem firstHit (n : ℕ) :
    OccursAt 2 (67*x (Q n)) [1,1] (5*I n-6) ∧
    ∀ j<5*I n-6, ∀ m : ℕ, member m → ¬OccursAt 2 ((m:ℝ)*x (Q n)) [1,1] j := by
  let q := Q n
  let L := 5*I n-7
  have qp : 100000≤q := qlo n
  obtain ⟨t,qt⟩ := congruence n
  have e (m : ℕ) := endpoint (m:=m) (n:=n) (I:=I n) (q:=q) rfl rfl qt (by omega)
  have i26 : 26≤I n := by unfold I; omega
  have pow : (2:ℝ)^L*128=(q:ℝ)^5 := by
    change _=((2^(I n):ℕ):ℝ)^5
    push_cast
    rw [←pow_mul,show I n*5=L+7 by dsimp [L]; omega,pow_add]
    norm_num
  have pos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  let v := z q-1/q-(233/214)/(q:ℝ)^3
  obtain ⟨vl,vu⟩ := residual_bounds qp
  change 2≤v*(q:ℝ)^5 at vl
  change v*(q:ℝ)^5≤16 at vu
  have id : anchor q-x q=(107/49146)*v := by
    dsimp only [v,anchor,x]; field_simp [ne_of_gt pos]; ring
  let d := (2:ℝ)^L*(anchor q-x q)
  have de : d*128=107/49146*(v*(q:ℝ)^5) := by
    dsimp [d]; rw [id,←pow]; ring
  have dl : 1/30000 < d := by linarith only [de,vl]
  have du : d < 1/3000 := by linarith only [de,vu]
  have shift (m : ℕ) : (2:ℝ)^L*((m:ℝ)*x q)=(2:ℝ)^L*(m*anchor q)-m*d := by dsimp [d]; ring
  constructor
  · have eq := e 67
    let U := (2:ℝ)^L*(67*anchor q)
    change Int.fract U=(((16*67*5383)%8191:ℕ):ℝ)/8191 at eq
    norm_num at eq
    have s : (2:ℝ)^L*(67*x q)=U-67*d := by simpa only [Nat.cast_ofNat,U] using shift 67
    have val : U=Int.fract U+(⌊U⌋:ℝ) := by rw [Int.fract]; ring
    have last : 5*I n-6=L+1 := by dsimp [L]; omega
    rw [HoleEntropyWall.occurs11_iff,last,pow_succ]
    have mid : (2:ℝ)^L*2*(67*x q)=2*(Int.fract U-67*d)+((2*⌊U⌋:ℤ):ℝ) := by
      push_cast; linarith only [s,val]
    rw [mid,Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨by linarith only [eq,du],by linarith only [eq,dl]⟩]
    constructor <;> linarith only [eq,du,dl]
  · intro j hj m hm
    have m0 : (0:ℝ)≤ m := Nat.cast_nonneg _
    have nd : 0≤anchor q-x q :=
      nonneg_of_mul_nonneg_right (by linarith only [dl] : 0≤d) (by positivity : 0<(2:ℝ)^L)
    have lo : (1:ℝ)/8≤Int.fract ((2:ℝ)^L*(m*anchor q)) := by
      rw [e]; rcases hm with rfl|rfl|rfl <;> norm_num
    have prod := mul_le_mul (mb hm) du.le (by linarith only [dl] : 0≤d) (by norm_num)
    have cut := shadow (j:=j) (L:=L) (by dsimp [L]; omega)
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp nd) m0)
      (by rw [show (2:ℝ)^L*(m*anchor q-m*x q)=m*d by dsimp [d]; ring]; linarith only [lo,prod])
    have bd := (anchor_bounds (j:=j) (I:=I n) (q:=q) rfl qt (by omega) hm).1
    rw [HoleEntropyWall.occurs11_iff]
    exact fun h => (not_le.mpr (cut.trans_lt bd)) h.1

end NormalNumbers.SqrtTwoRoutes.FiveCycleBaselineFirstHit
