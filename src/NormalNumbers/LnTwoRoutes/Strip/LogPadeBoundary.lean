/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Strip.LogPadeDenominator

/-!
# Width-(n+1) windows represent every integer target pair exactly (`sharp_positive`, `all_integer_targets`).
-/

namespace NormalNumbers.LnTwoRoutes.Strip
open NormalNumbers.LnTwoRoutes

private def widthLCM (n : ℕ) := (Finset.range n).lcm fun j => n+j+1

private theorem positive_L (n : ℕ) : 0<widthLCM n :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ => by omega)

private theorem divides_L (n k : ℕ) (hk : 0<k) (hhi : k≤2*n) : k∣widthLCM n := by
  have cover (b : ℕ) (h1 : n<b) (h2 : b≤2*n) : b∣widthLCM n := by
    have hj : b-n-1∈Finset.range n := Finset.mem_range.mpr (by omega)
    have hh := Finset.dvd_lcm (f := fun j => n+j+1) hj
    simpa only [show n+(b-n-1)+1=b by omega,widthLCM] using hh
  by_cases h : n<k
  · exact cover k h hhi
  · let b := (n/k+1)*k
    have he := Nat.mod_add_div n k
    have hrem := Nat.mod_lt n hk
    have hem : b=k*(n/k)+k := by dsimp [b]; ring
    exact dvd_trans (show k∣b from dvd_mul_left _ _) (cover b (by omega) (by omega))

private theorem reciprocal_bezout (n : ℕ) (hn : 0<n) :
    ∃ g : ℕ→ℤ, (∑ j ∈ Finset.range n, ((widthLCM n/(n+j+1):ℕ):ℤ)*g j)=1 := by
  let L := widthLCM n
  let w (j : ℕ) : ℤ := (L/(n+j+1):ℕ)
  let G := (Finset.range n).gcd w
  let a := G.natAbs
  have hL : 0<L := positive_L n
  have hgd (j : ℕ) (hj : j<n) : a∣L/(n+j+1) := by
    have hg : G∣w j := Finset.gcd_dvd (Finset.mem_range.mpr hj)
    simpa only [a,w,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hg
  have hd0 : (n+0+1)∣L := divides_L n _ (by omega) (by omega)
  have hq0 : 0<L/(n+0+1) := Nat.div_pos (Nat.le_of_dvd hL hd0) (by omega)
  have ha : 0<a := Nat.pos_of_dvd_of_pos (hgd 0 hn) hq0
  have haL : a≤L := (Nat.le_of_dvd hq0 (hgd 0 hn)).trans (Nat.div_le_self _ _)
  have hm : L∣L/a := by
    apply Finset.lcm_dvd
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have hd : n+j+1∣L := divides_L n _ (by omega) (by omega)
    obtain ⟨t,ht⟩ := hgd j hjn
    have he := Nat.div_mul_cancel hd
    rw [ht] at he
    have hmul : L=a*((n+j+1)*t) := by rw [← he]; ring
    exact ⟨t,by rw [hmul,Nat.mul_div_cancel_left _ ha]⟩
  have ha1 : a=1 := by
    have hl := Nat.le_of_dvd (Nat.div_pos haL ha) hm
    by_contra! he
    have := Nat.div_lt_self hL (show 1<a by omega)
    omega
  have hab : (a:ℤ)=G := by
    rw [show (a:ℤ)=|G| from Int.natCast_natAbs G,Int.abs_eq_normalize]
    exact Finset.normalize_gcd
  have hone : G=1 := by rw [← hab,ha1]; rfl
  obtain ⟨g,hg⟩ := (Finset.range n).gcd_eq_sum_mul w
  exact ⟨g,hg.symm.trans hone⟩

/-- n+1 consecutive Padé forms, from n through 2n inclusive, produce the
exact vector (1,0), uniformly in n. -/
theorem sharp_positive (hA : ∀ k, ∃ z : ℤ, A k=z) (n : ℕ) (hn : 0<n) :
    ∃ u : ℕ→ℤ, (∑ j ∈ Finset.range (n+1), (u j:ℚ)*A (n+j))=1 ∧
                (∑ j ∈ Finset.range (n+1), (u j:ℚ)*B (n+j))=0 := by
  classical
  let L := widthLCM n
  let v j := padePair (n+j)
  let S : Submodule ℤ (ℚ×ℚ) := Submodule.span ℤ (v '' (Finset.range (n+1) : Set ℕ))
  have hv (j : ℕ) (h : j≤n) : v j∈S :=
    Submodule.subset_span ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
  have stepvec (j : ℕ) (hj : j<n) : (((L/(n+j+1):ℕ):ℚ), (0:ℚ))∈S := by
    obtain ⟨a,ha⟩ := cleared_half hA L (n+j) (fun k h1 h2 => divides_L n k h1 (by omega))
    obtain ⟨b,hb⟩ := cleared_half hA L (n+j+1) (fun k h1 h2 => divides_L n k h1 (by omega))
    have hwr := wronskian (n+j)
    change A (n+j)*B (n+j+1)- A (n+j+1)*B (n+j)=2/((n+j:ℕ)+1:ℚ) at hwr
    field_simp at hwr
    have hd := Nat.div_mul_cancel (divides_L n (n+j+1) (by omega) (by omega))
    have hq : ((L/(n+j+1):ℕ):ℚ)*((n:ℚ)+j+1)=(L:ℚ) := by exact_mod_cast hd
    have he : b • v j-a • v (j+1)=(((L/(n+j+1):ℕ):ℚ),0) := by
      apply Prod.ext
      · change (b:ℚ)*A (n+j)-(a:ℚ)*A (n+j+1)=_
        apply mul_right_cancel₀ (show (n:ℚ)+j+1≠0 by positivity)
        rw [hq,← ha,← hb]; push_cast at hwr
        linear_combination (L:ℚ)/2*hwr
      · change (b:ℚ)*B (n+j)-(a:ℚ)*B (n+j+1)=_
        rw [← ha,← hb]; ring
    rw [← he]
    exact S.sub_mem (S.smul_mem _ (hv _ (by omega))) (S.smul_mem _ (hv _ (by omega)))
  obtain ⟨g,hg⟩ := reciprocal_bezout n hn
  have hsum := S.sum_mem (t := Finset.range n) (fun j hj =>
    S.smul_mem (g j) (stepvec j (Finset.mem_range.mp hj)))
  have htotal : (∑ j ∈ Finset.range n, g j • (((L/(n+j+1):ℕ):ℚ), (0:ℚ)))=(1,0) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      have hr := congrArg (fun z : ℤ => (z:ℚ)) hg
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] at hr
      change (∑ j ∈ Finset.range n, (g j:ℚ)*((L/(n+j+1):ℕ):ℚ))=1
      simpa only [mul_comm (g _:ℚ),L] using hr
    · rw [Prod.snd_sum]; simp
  rw [htotal] at hsum
  obtain ⟨u,hu⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ (v := v)).mp hsum
  refine ⟨u,?_,?_⟩
  · have hh := congrArg Prod.fst hu
    rw [Prod.fst_sum] at hh; exact hh
  · have hh := congrArg Prod.snd hu
    rw [Prod.snd_sum] at hh; exact hh

/-- Every integer vector is realizable in the widened strip, so prescribed
logarithm and constant coefficients can be chosen independently. -/
theorem all_integer_targets (hA : ∀ k, ∃ z : ℤ, A k=z) (n : ℕ) (hn : 0<n) (a b : ℤ) :
    ∃ u : ℕ→ℤ, (∑ j ∈ Finset.range (n+1), (u j:ℚ)*A (n+j))=a ∧
                (∑ j ∈ Finset.range (n+1), (u j:ℚ)*B (n+j))=b := by
  classical
  let L := widthLCM n
  let v j := padePair (n+j)
  let S : Submodule ℤ (ℚ×ℚ) := Submodule.span ℤ (v '' (Finset.range (n+1) : Set ℕ))
  have hv (j : ℕ) (h : j≤n) : v j∈S :=
    Submodule.subset_span ⟨j,Finset.mem_range.mpr (by omega),rfl⟩
  have h10 : ((1:ℚ),(0:ℚ))∈S := by
    obtain ⟨u,h1,h0⟩ := sharp_positive hA n hn
    apply (Submodule.mem_span_image_finset_iff_exists_fun' ℤ (v := v)).2
    refine ⟨u,Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sum]; exact h1
    · rw [Prod.snd_sum]; exact h0
  have stepvec (j : ℕ) (hj : j<n) : ((0:ℚ),2/((n:ℚ)+j+1))∈S := by
    obtain ⟨z0,h0⟩ := hA (n+j)
    obtain ⟨z1,h1⟩ := hA (n+j+1)
    have hw := wronskian (n+j)
    have he : z0 • v (j+1)-z1 • v j=((0:ℚ),2/((n:ℚ)+j+1)) := by
      apply Prod.ext
      · change (z0:ℚ)*A (n+j+1)-(z1:ℚ)*A (n+j)=0
        rw [← h0,← h1]; ring
      · change (z0:ℚ)*B (n+j+1)-(z1:ℚ)*B (n+j)=_
        rw [← h0,← h1]; simpa only [Nat.cast_add] using hw
    rw [← he]; exact S.sub_mem (S.smul_mem _ (hv _ (by omega))) (S.smul_mem _ (hv _ (by omega)))
  obtain ⟨g,hg⟩ := reciprocal_bezout n hn
  let h (j : ℕ) := (L/2:ℕ)*(g j:ℤ)
  have hvsum := S.sum_mem (t := Finset.range n) (fun j hj =>
    S.smul_mem (h j) (stepvec j (Finset.mem_range.mp hj)))
  have h01 : ((0:ℚ), (1:ℚ))∈S := by
    convert hvsum using 1
    apply Prod.ext
    · rw [Prod.fst_sum]; simp
    · rw [Prod.snd_sum]
      have hr := congrArg (fun z : ℤ => (z:ℚ)) hg
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] at hr
      change (1:ℚ) = _
      nth_rw 1 [← hr]
      apply Finset.sum_congr rfl; intro j hj
      change ((L/(n+j+1):ℕ):ℚ)*(g j:ℚ) = (h j:ℚ)*(2/((n:ℚ)+j+1))
      have hd := Nat.div_mul_cancel (divides_L n (n+j+1) (by omega) (by have := Finset.mem_range.mp hj; omega))
      have htwo := Nat.div_mul_cancel (divides_L n 2 (by omega) (by omega))
      have hr1 : ((L/(n+j+1):ℕ):ℚ)*((n:ℚ)+j+1)=(L:ℚ) := by exact_mod_cast hd
      have hr2 : ((L/2:ℕ):ℚ)*2=(L:ℚ) := by exact_mod_cast htwo
      dsimp only [h]; rw [Int.cast_mul,Int.cast_natCast]
      field_simp; linear_combination (g j:ℚ)*hr1 - (g j:ℚ)*hr2
  have hs := S.add_mem (S.smul_mem a h10) (S.smul_mem b h01)
  have hab : a • ((1:ℚ),(0:ℚ)) + b • ((0:ℚ),(1:ℚ))=((a:ℚ),(b:ℚ)) := by ext <;> simp
  rw [hab] at hs
  obtain ⟨u,hu⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ (v := v)).mp hs
  refine ⟨u,?_,?_⟩
  · have hh := congrArg Prod.fst hu; rw [Prod.fst_sum] at hh; exact hh
  · have hh := congrArg Prod.snd hu; rw [Prod.snd_sum] at hh; exact hh

end NormalNumbers.LnTwoRoutes.Strip
