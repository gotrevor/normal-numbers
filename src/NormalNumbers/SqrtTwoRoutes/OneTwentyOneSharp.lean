/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.OneTwentyOneForcing

/-!
# The forcing bounds `10` and `7` are attained

Read `OneTwentyOneForcing.lean`.

* `yes`, `word`, `rawCount`, `count_eq`, `clear_of`: exact digit tests for rationals `a/b`.
* **`ten`**: `x = 33845684689/2^37` is clear for the triple on its first `30` starts and `121 x` has
  `10` hits there.
* **`seven`**: `x = 256156305/1040187392` is clear for the triple forever and `121 x` has `7` hits
  in its first `29` starts.

**Weight.**  Sharpness of `finite_bound` and `infinite_bound`.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneTwentyOneSharp
open NormalNumbers OneTwentyOneForcing

def yes (a b m j : ℕ) : Prop := 3*b ≤ 4*((2^j*(m*a))%b)
instance (a b m j : ℕ) : Decidable (yes a b m j) := inferInstanceAs (Decidable (_ ≤ _))
theorem word (a b m j : ℕ) (bp : 0 < b) :
    OccursAt 2 ((m:ℝ)*((a:ℝ)/b)) [1,1] j ↔ yes a b m j := by
  rw [HoleEntropyWall.occurs11_iff,and_iff_left (Int.fract_lt_one _)]
  have eq : Int.fract ((2:ℝ)^j*(m*((a:ℝ)/b)))=(((2^j*(m*a))%b:ℕ):ℝ)/b := by
    rw [←Int.fract_div_natCast_eq_div_natCast_mod]; push_cast; congr 1; ring
  rw [eq,div_le_div_iff₀ (by norm_num) (by exact_mod_cast bp)]
  unfold yes; exact_mod_cast (show 3*b≤2^j*(m*a)%b*4 ↔ _ by omega)

def rawCount (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rawCount a b j + if yes a b 121 j then 1 else 0

theorem count_eq (a b u : ℕ) (bp : 0 < b) : count ((a:ℝ)/b) 0 u=rawCount a b u := by
  classical
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [count,rawCount,Nat.zero_add,ih,digit]
    have h := word a b 121 u bp
    norm_num only [Nat.cast_ofNat] at h
    simp only [h]

theorem clear_of (a b j : ℕ) (bp : 0 < b)
    (h : ¬yes a b 25 j ∧ ¬yes a b 31 j ∧ ¬yes a b 49 j) : clear ((a:ℝ)/b) j := by
  have a1 := word a b 25 j bp
  have a2 := word a b 31 j bp
  have a3 := word a b 49 j bp
  norm_num only [Nat.cast_ofNat] at a1 a2 a3
  exact ⟨fun o => h.1 (a1.mp o),fun o => h.2.1 (a2.mp o),fun o => h.2.2 (a3.mp o)⟩

/-- A 30-position clear window attaining ten occurrences. -/
theorem ten :
    let x := (33845684689:ℝ)/137438953472
    (∀ j < 30, clear x j) ∧ count x 0 30=10 := by
  let a := 33845684689
  let b := 137438953472
  have bp : 0 < b := by decide
  have chk : ∀ j : Fin 30, ¬yes a b 25 j ∧ ¬yes a b 31 j ∧ ¬yes a b 49 j := by decide +kernel
  change (∀ j < 30, clear ((a:ℝ)/b) j) ∧ count ((a:ℝ)/b) 0 30=10
  exact ⟨fun j hj => clear_of a b j bp (chk ⟨j,hj⟩),(count_eq a b 30 bp).trans (by decide +kernel)⟩

/-- An infinite clear tail attaining seven occurrences in its first 29 starts. -/
theorem seven :
    let x := (256156305:ℝ)/1040187392
    (∀ j, clear x j) ∧ count x 0 29=7 := by
  let a := 256156305
  let b := 1040187392
  have bp : 0 < b := by decide
  have chk : ∀ j : Fin 30, ¬yes a b 25 j ∧ ¬yes a b 31 j ∧ ¬yes a b 49 j := by decide +kernel
  have periodic (j : ℕ) : ∃ i : Fin 30, 2^j%b=2^i.val%b := by
    induction j with
    | zero => exact ⟨0,rfl⟩
    | succ j ih =>
      obtain ⟨i,hi⟩ := ih
      have e : (2^(j+1):ℕ)%b=2^(i.val+1)%b := by
        simp only [pow_succ]
        calc
          _ = (2^j%b*(2%b))%b := Nat.mul_mod _ _ _
          _ = (2^i.val%b*(2%b))%b := by rw [hi]
          _ = _ := (Nat.mul_mod _ _ _).symm
      by_cases endp : i.val=29
      · exact ⟨25,by rw [e,endp]; decide⟩
      · exact ⟨⟨i.val+1,by omega⟩,e⟩
  change (∀ j, clear ((a:ℝ)/b) j) ∧ count ((a:ℝ)/b) 0 29=7
  refine ⟨?_,(count_eq a b 29 bp).trans (by decide +kernel)⟩
  intro j
  obtain ⟨i,eq⟩ := periodic j
  have same (m : ℕ) : yes a b m j ↔ yes a b m i.val := by
    unfold yes
    conv_lhs => rw [Nat.mul_mod (2^j),eq]
    conv_rhs => rw [Nat.mul_mod (2^i.val)]
  apply clear_of a b j bp
  obtain ⟨h1,h2,h3⟩ := chk i
  exact ⟨fun z => h1 ((same 25).mp z),fun z => h2 ((same 31).mp z),fun z => h3 ((same 49).mp z)⟩

end NormalNumbers.SqrtTwoRoutes.OneTwentyOneSharp
