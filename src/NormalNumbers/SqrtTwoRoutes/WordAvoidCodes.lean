/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Disjunctive

/-!
# Aligned word avoidance as base-`2^k` codes

Read `../../../MAZE.md` (row "Density-one square roots").

`allowed_card`: at most
`(b-1)^t` integers spell `t` base-`b` digits all different from `z`.  `label_mem`: avoidance of `w`
at every aligned start `|w| i`, `i < t`, puts `label x |w| t = ⌊frac x · 2^(|w| t)⌋` in the
allowed set.  An independent proof of the counting step of `SqrtDensity` (`card_bad`).
-/

namespace NormalNumbers.SqrtTwoRoutes.WordAvoidCodes
open Finset

/-- Prefix integers formed from t consecutive base-b digits, all different from z. -/
def allowed (b z : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => (allowed b z t).biUnion fun u => ((range b).erase z).image fun a => b*u+a

theorem allowed_card {b z : ℕ} (hz : z < b) (t : ℕ) :
    (allowed b z t).card ≤ (b-1)^t := by
  induction t with
  | zero => simp [allowed]
  | succ t ih =>
    calc (allowed b z (t+1)).card ≤ ∑ u ∈ allowed b z t,
            (((range b).erase z).image fun a => b*u+a).card := card_biUnion_le
         _ ≤ ∑ _ ∈ allowed b z t, (b-1) := sum_le_sum fun _ _ =>
           card_image_le.trans (by simp [card_erase_of_mem (mem_range.mpr hz)])
         _ ≤ _ := by simpa [pow_succ] using Nat.mul_le_mul_right (b-1) ih

/-- The leading k*t fractional bits of x, as an integer. -/
noncomputable def label (x : ℝ) (k t : ℕ) : ℕ := ⌊Int.fract x * (2:ℝ)^(k*t)⌋₊

private theorem label_step (x : ℝ) (k t : ℕ) :
    label x k (t+1) = 2^k * label x k t + ⌊orbit 2 x (k*t)*(2:ℝ)^k⌋₊ := by
  let y := Int.fract x * (2:ℝ)^(k*t)
  have hy : 0 ≤ y := mul_nonneg (Int.fract_nonneg _) (by positivity)
  have hsmall : orbit 2 x (k*t) = Int.fract y := by
    rw [← orbit_fract 2 x]; rfl
  have he : y*(2:ℝ)^k = Int.fract y*2^k + ((2^k*⌊y⌋₊ : ℕ):ℝ) := by
    push_cast
    rw [natCast_floor_eq_intCast_floor hy, ←Int.self_sub_floor]
    ring
  simp only [label,Nat.mul_add,Nat.mul_one,pow_add,hsmall]
  rw [← mul_assoc, he, Nat.floor_add_natCast (mul_nonneg (Int.fract_nonneg _) (by positivity))]
  exact Nat.add_comm _ _

/-- A missing word at the t disjoint aligned starts forces the prefix label into
a set of at most (2^k-1)^t integers. Applies at dyadic boundaries as well. -/
theorem label_mem (x : ℝ) (w : List ℕ) (hw : ∀ a ∈ w, a<2) (t : ℕ)
    (h : ∀ i < t, ¬OccursAt 2 x w (w.length*i)) :
    label x w.length t ∈ allowed (2^w.length) (blockNatVal 2 w) t := by
  induction t with
  | zero =>
    simp [allowed,label,Nat.floor_eq_zero.mpr (Int.fract_lt_one _)]
  | succ t ih =>
    let k := w.length
    let y := orbit 2 x (k*t)
    let b := 2^k
    let a := ⌊y*(2:ℝ)^k⌋₊
    have hy := orbit_mem_Ico 2 x (k*t)
    have hn : 0 ≤ y*(2:ℝ)^k := mul_nonneg hy.1 (by positivity)
    have ha : a < b := by
      apply (Nat.floor_lt hn).mpr
      dsimp [b]; push_cast
      simpa using mul_lt_mul_of_pos_right hy.2 (pow_pos (by norm_num : (0:ℝ)<2) k)
    have hd : a ≠ blockNatVal 2 w := by
      intro eq
      apply h t (by omega)
      rw [occursAt_iff_orbit_mem 2 le_rfl x w hw]
      apply (show ⌊y * (2:ℝ)^k⌋ = (blockNatVal 2 w : ℤ) → _ by
        simpa using (mem_Ico_div_pow_iff_floor_eq 2 le_rfl y k (blockNatVal 2 w)).mpr)
      rw [← Int.natCast_floor_eq_floor hn]
      exact congrArg (Nat.cast : ℕ → ℤ) eq
    rw [label_step]
    refine mem_biUnion.mpr ⟨_,ih (fun i hi => h i (by omega)),?_⟩
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hd, mem_range.mpr ha⟩,rfl⟩

end NormalNumbers.SqrtTwoRoutes.WordAvoidCodes
