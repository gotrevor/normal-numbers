/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-!
# `121` is not implied by the menu `{25, 31, 49}`

Read `HoleEntropyWall.lean`.

* `member`, `x`: the menu `{25, 31, 49}` and `x n = (81/496)/2^n`.
* `tail` (kernel over the `9` residues of `2^j mod 496`): every dyadic phase of `m · 81/496` is
  below `3/4` for `m` in the menu.
* `padded`: the leading phases `m · (81/496)/2^s` (integer parts `4, 5, 8`) are below `3/4`.
* **`separator`**: for every `n`, `121 x n` has `11` starting at `n`, while `25 x n`, `31 x n`, `49
  x n` avoid `11` at every position.

**Weight.**  A finite separator: the rank-four extension of `(25, 31, 49)` by `121`
(`quad_extend.py`: same component count) does not carry the triple's admissible words.  Says nothing
about infinite recurrence of `11` in `121 y`; the exact interval-graph counts (at most `7` bad
visits with a safe infinite continuation) are computations without a Lean theorem.
-/

namespace NormalNumbers.SqrtTwoRoutes.OneTwentyOneSeparator

open NormalNumbers

def member (m : ℕ) : Prop := m=25 ∨ m=31 ∨ m=49
noncomputable def x (n : ℕ) : ℝ := (81/496)/2^n

private theorem small_residue (j : ℕ) : ∃ i : Fin 9, 2^j % 496 = 2^i.val % 496 := by
  induction j with
  | zero => exact ⟨0,rfl⟩
  | succ j ih =>
    obtain ⟨i,hi⟩ := ih
    have eq : (2^(j+1):ℕ)%496=2^(i.val+1)%496 := by
      simp only [pow_succ]
      calc
        _ = ((2^j%496)*(2%496))%496 := Nat.mul_mod _ _ _
        _ = ((2^i.val%496)*(2%496))%496 := by rw [hi]
        _ = _ := (Nat.mul_mod _ _ _).symm
    by_cases h : i.val=8
    · exact ⟨4, by rw [eq,h]; decide⟩
    · exact ⟨⟨i.val+1,by omega⟩,eq⟩

theorem tail (m j : ℕ) (hm : member m) :
    Int.fract ((2:ℝ)^j*((m:ℝ)*(81/496)))<3/4 := by
  have eq : Int.fract ((2:ℝ)^j*((m:ℝ)*(81/496))) =
      (((2^j*(m*81))%496:ℕ):ℝ)/496 := by
    rw [show (496:ℝ)=((496:ℕ):ℝ) by norm_num,←Int.fract_div_natCast_eq_div_natCast_mod]
    push_cast; congr 1; ring
  obtain ⟨i,hi⟩ := small_residue j
  have rep : 2^j*(m*81)%496=2^i.val*(m*81)%496 := by
    conv_lhs => rw [Nat.mul_mod,hi]
    conv_rhs => rw [Nat.mul_mod]
  have chk : ∀ u : Fin 9, 4*(2^u.val*(25*81)%496)<3*496 ∧
      4*(2^u.val*(31*81)%496)<3*496 ∧ 4*(2^u.val*(49*81)%496)<3*496 := by decide +kernel
  have bd : 4*(2^i.val*(m*81)%496)<3*496 := by
    rcases hm with rfl|rfl|rfl
    · exact (chk i).1
    · exact (chk i).2.1
    · exact (chk i).2.2
  rw [eq,rep,div_lt_div_iff₀ (by norm_num) (by norm_num)]
  exact_mod_cast (show (2^i.val*(m*81)%496)*4<3*496 by omega)

theorem padded (m s : ℕ) (hm : member m) (hs : 0<s) :
    Int.fract ((m:ℝ)*(81/496)/(2:ℝ)^s)<3/4 := by
  by_cases large : 4 ≤ s
  · have p := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) large
    have mb : (m:ℝ)≤49 := by rcases hm with rfl|rfl|rfl <;> norm_num
    have low : 0≤(m:ℝ)*(81/496)/(2:ℝ)^s := by positivity
    have high : (m:ℝ)*(81/496)/(2:ℝ)^s<3/4 := by
      apply (div_lt_iff₀ (by positivity)).2
      linarith only [mb,p]
    rw [Int.fract_eq_self.mpr ⟨low,by linarith only [high]⟩]; exact high
  · have bound : s≤3 := by omega
    interval_cases s <;> rcases hm with rfl|rfl|rfl <;> norm_num [Int.fract]

theorem separator (n : ℕ) :
    OccursAt 2 (121*x n) [1,1] n ∧
      ∀ m : ℕ, member m → ∀ j : ℕ, ¬OccursAt 2 ((m:ℝ)*x n) [1,1] j := by
  have cancel (m : ℝ) : 2^n*(m*x n)=m*(81/496) := by
    unfold x; field_simp
  constructor
  · rw [HoleEntropyWall.occurs11_iff,cancel]; norm_num [Int.fract]
  · intro m hm j
    rw [HoleEntropyWall.occurs11_iff]
    suffices h : Int.fract ((2:ℝ)^j*(m*x n))<3/4 by exact fun z => (not_le.mpr h) z.1
    by_cases late : n≤j
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le late
      rw [pow_add,show (2:ℝ)^n*2^t*(m*x n)=2^t*(2^n*(m*x n)) by ring,cancel]
      exact tail m t hm
    · obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (by omega : j≤n)
      have hs : 0<s := by omega
      rw [e]
      have sc : (2:ℝ)^j*(m*x (j+s))=m*(81/496)/(2:ℝ)^s := by
        unfold x; rw [pow_add]; field_simp
      rw [sc]; exact padded m s hm hs

end NormalNumbers.SqrtTwoRoutes.OneTwentyOneSeparator
