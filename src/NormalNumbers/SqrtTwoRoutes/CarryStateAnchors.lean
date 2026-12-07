/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RigidCert

/-!
# Carry-state anchors: every real `(31, 33)` pair state is one of `136` anchored states

Read `RigidCert.lean`.  Used by `OneThirtyoneThirtythreeWindow.lean` in place of a `6138`-state start set.

With `r = fract(2^i y)`, all seven entries of `realPS 31 33 y i` are functions of
`⌊8r⌋, ⌊62r⌋, ⌊66r⌋`, and those floors are constant on a common left-closed grid.

* **`anchor`**: for any finite nonempty family of positive integer scales and `r ∈ [0, 1)`, some
  scale `d` and `k < d` give `⌊m r⌋ = m k / d` for every scale `m` (the largest left endpoint
  `⌊d r⌋/d` works, at breakpoints too).
* `carryBit`, `threeBits`: the carries, output digits and the three digits of `y` at `i` as
  floors of multiples of `r`.
* `decode`, `anchorState`, `starts`: the `136` anchors `k/d`, `d ∈ {8, 62, 66}`, `k < d`.
* **`real_mem`**: `realPS 31 33 y i ∈ starts` for every real `y` and `i`, with no window
  hypothesis.
* `counts` (kernel): `136` anchors, `132` distinct states, `99` with no `11` at the top of `y`.

**Weight.**  An exact description of the reachable state space, replacing a Cartesian start set
of `6138` states by `99`; `anchor` is generic and applies to any finite menu of multipliers.
-/

namespace NormalNumbers.SqrtTwoRoutes.CarryStateAnchors
open NormalNumbers Adder TriplePin RigidCert

/-- A common left endpoint preserves all floors from a finite family of
positive integer scales. Works at breakpoints as well as inside the cells. -/
theorem anchor (scales : Finset ℕ) (ne : scales.Nonempty)
    (pos : ∀ m ∈ scales, 0 < m) {r : ℝ} (r0 : 0≤r) (r1 : r<1) :
    ∃ d ∈ scales, ∃ k<d, ∀ m ∈ scales, ⌊(m:ℝ)*r⌋₊ = m*k/d := by
  let left (m : ℕ) : ℝ := (⌊(m:ℝ)*r⌋₊:ℝ)/m
  obtain ⟨d,hd,best⟩ := Finset.exists_max_image scales left ne
  let k := ⌊(d:ℝ)*r⌋₊
  have dp : (0:ℝ)<d := by exact_mod_cast pos d hd
  have dk : (k:ℝ)≤d*r := Nat.floor_le (by positivity)
  have kd : k<d := by
    exact_mod_cast (show (k:ℝ)<d by nlinarith only [dk,mul_lt_mul_of_pos_left r1 dp])
  refine ⟨d,hd,k,kd,?_⟩
  intro m hm
  have mp : (0:ℝ) < m := by exact_mod_cast pos m hm
  have left_d : left d ≤ r := (div_le_iff₀ dp).mpr (by linarith only [dk])
  have lo := (div_le_iff₀ mp).mp (best m hm)
  have high := Nat.lt_floor_add_one ((m:ℝ)*r)
  have eq : ⌊(m:ℝ)*left d⌋₊=⌊(m:ℝ)*r⌋₊ := by
    apply Nat.floor_eq_iff (by dsimp [left]; positivity)
      |>.mpr
    exact ⟨by linarith only [lo],lt_of_le_of_lt (mul_le_mul_of_nonneg_left left_d mp.le) high⟩
  rw [←eq]
  change ⌊(m:ℝ)*((k:ℝ)/d)⌋₊=_
  rw [←mul_div_assoc,←Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]

private theorem floorPhase (k : ℕ) (t : ℝ) :
    ⌊(k:ℝ)*Int.fract t⌋=⌊(k:ℝ)*t⌋-(k:ℤ)*⌊t⌋ := by
  rw [Int.fract,mul_sub,show (k:ℝ)*(⌊t⌋:ℤ)=(((k:ℤ)*⌊t⌋:ℤ):ℝ) by push_cast; ring,
    Int.floor_sub_intCast]

theorem carryBit (m : ℕ) (y : ℝ) (i : ℕ) :
    ⌊((2*m:ℕ):ℝ)*Int.fract (y*2^i)⌋₊ = 2*(cm m y i).toNat+dg (m*y) i := by
  have nonneg := carryT_nonneg m 0 y 0 i
  change 0≤cm m y i at nonneg
  have h := dg_eq (m*y) i
  unfold rdigit at h
  have fl := floorPhase (2*m) (y*2^i)
  push_cast at fl
  have same : 2*(m:ℝ)*(y*2^i)=((m:ℝ)*y)*2^(i+1) := by ring
  rw [same] at fl
  have cc : cm m y i = ⌊(m:ℝ)*y*2^i⌋-m*⌊y*2^i⌋ := by simp [cm,carryT]
  have cast : (⌊((2*m:ℕ):ℝ)*Int.fract (y*2^i)⌋₊:ℤ)=⌊((2*m:ℕ):ℝ)*Int.fract (y*2^i)⌋ := by
    rw [Int.natCast_floor_eq_floor (by positivity)]
  apply Int.ofNat_inj.mp
  push_cast
  push_cast at cast
  rw [Int.toNat_of_nonneg nonneg,cc]
  linarith only [h,cast,fl]

theorem threeBits (y : ℝ) (i : ℕ) :
    ⌊8*Int.fract (y*2^i)⌋₊=4*dg y i+2*dg y (i+1)+dg y (i+2) := by
  have h0 := dg_eq y i
  have h1 := dg_eq y (i+1)
  have h2 := dg_eq y (i+2)
  unfold rdigit at h0 h1 h2
  have fl := floorPhase 8 (y*2^i)
  norm_num at fl
  have e : 8*(y*2^i)=y*2^(i+2+1) := by ring
  rw [e] at fl
  apply Int.ofNat_inj.mp
  push_cast
  rw [Int.natCast_floor_eq_floor (by positivity)]
  linarith only [fl,h0,h1,h2]

def decode (n a b : ℕ) : PS :=
  ⟨a/2,b/2,n/4,(n/2)%2,n%2,a%2,b%2⟩

def anchorState (d k : ℕ) : PS := decode (8*k/d) (62*k/d) (66*k/d)

/-- 136 anchors with O(1) work each, including four repeated endpoints. -/
def starts : List PS := [8,62,66].flatMap fun d => (List.range d).map (anchorState d)

theorem real_mem (y : ℝ) (i : ℕ) : realPS 31 33 y i ∈ starts := by
  obtain ⟨d,hd,k,hk,same⟩ := anchor ({8,62,66}:Finset ℕ) (by decide)
    (by simp) (Int.fract_nonneg _) (Int.fract_lt_one (y*2^i))
  have h8 := same 8 (by decide)
  have h62 := same 62 (by decide)
  have h66 := same 66 (by decide)
  have b31 := carryBit 31 y i
  have b33 := carryBit 33 y i
  have tri := threeBits y i
  have d0 := dg_le y i
  have d1 := dg_le y (i+1)
  have d2 := dg_le y (i+2)
  have d31 := dg_le (31*y) i
  have d33 := dg_le (33*y) i
  norm_num at h8 h62 h66 b31 b33
  have mem : d∈([8,62,66]:List ℕ) := by simpa using hd
  apply List.mem_flatMap.mpr
  refine ⟨d,mem,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,?_⟩⟩
  unfold anchorState decode realPS
  congr 1 <;> norm_num <;> omega

theorem counts : starts.length=136 ∧ starts.dedup.length=132 ∧
    (starts.dedup.filter fun s => s.y0*s.y1==0).length=99 := by decide +kernel

end NormalNumbers.SqrtTwoRoutes.CarryStateAnchors
