/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Strip.LogPrimeStrip

/-!
# Width-independent rounding penalty for real feasible coefficient vectors.
-/

namespace NormalNumbers.LnTwoRoutes.Strip.Rounding
open Finset

abbrev va (n k : ℕ) : ℝ := (A (n+k):ℚ)
abbrev vb (n k : ℕ) : ℝ := (B (n+k):ℚ)

noncomputable def score (v : ℕ→ℝ) (w : ℕ) (x : ℕ→ℝ) :=
  ∑ k ∈ range w, x k*v k

private def row (n j k : ℕ) : ℤ :=
    (if j=k then (n+j+1:ℕ) else 0)
    -(if j+1=k then (3*(2*(n+j)+3):ℕ) else 0 : ℤ)
    +(if j+2=k then (n+j+2:ℕ) else 0 : ℤ)

private theorem row_view (n j k : ℕ) : (row n j k:ℝ) =
    (if j=k then (n:ℝ)+j+1 else 0)
    -(if j+1=k then 3*(2*((n:ℝ)+j)+3) else 0)
    +(if j+2=k then (n:ℝ)+j+2 else 0) := by
  unfold row; split_ifs <;> push_cast <;> ring

private theorem row_score (n j w : ℕ) (hw : j+2<w) (v : ℕ→ℝ) :
    score v w (fun k => row n j k)=
    ((n:ℝ)+j+1)*v j-3*(2*(n+j)+3)*v (j+1)+((n:ℝ)+j+2)*v (j+2) := by
  simp only [score,row_view,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib]
  simp [show j<w by omega,show j+1<w by omega,hw]

private theorem rec_pair (n j : ℕ) :
    ((n:ℝ)+j+1)*va n j-3*(2*(n+j)+3)*va n (j+1)+((n:ℝ)+j+2)*va n (j+2)=0 ∧
    ((n:ℝ)+j+1)*vb n j-3*(2*(n+j)+3)*vb n (j+1)+((n:ℝ)+j+2)*vb n (j+2)=0 := by
  have ra (s : ℕ) : ((s:ℚ)+1)*A s-3*(2*s+3)*A (s+1)+((s:ℚ)+2)*A (s+2)=0 := by
    change _ - _ + _*((_ - _)/_) = 0
    field_simp; ring
  have rb (s : ℕ) : ((s:ℚ)+1)*B s-3*(2*s+3)*B (s+1)+((s:ℚ)+2)*B (s+2)=0 := by
    change _ - _ + _*((_ - _)/_) = 0
    field_simp; ring
  simp only [va,vb,← Nat.add_assoc]
  constructor
  · simpa only [Nat.cast_add] using (show
      (((n+j:ℕ):ℝ)+1)*(A (n+j):ℝ)-3*(2*(n+j:ℕ)+3:ℝ)*(A (n+j+1):ℝ)+
      (((n+j:ℕ):ℝ)+2)*(A (n+j+2):ℝ)=0 by exact_mod_cast ra (n+j))
  · simpa only [Nat.cast_add] using (show
      (((n+j:ℕ):ℝ)+1)*(B (n+j):ℝ)-3*(2*(n+j:ℕ)+3:ℝ)*(B (n+j+1):ℝ)+
      (((n+j:ℕ):ℝ)+2)*(B (n+j+2):ℝ)=0 by exact_mod_cast rb (n+j))

private theorem score_subrow (v x : ℕ→ℝ) (n j w : ℕ) (a : ℝ) :
    score v w (fun k => x k-a*(row n j k:ℝ))=
      score v w x-a*score v w (fun k => row n j k) := by
  simp only [score,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

private theorem expand_kernel (n len : ℕ) (x : ℕ→ℝ)
    (hA : score (va n) (len+2) x=0) (hB : score (vb n) (len+2) x=0) :
    ∃ a : ℕ→ℝ, ∀ k<len+2, x k=∑ j ∈ range len, a j*(row n j k:ℝ) := by
  induction len generalizing x with
  | zero =>
    have hd : va n 0*vb n 1-va n 1*vb n 0=2/((n:ℝ)+1) := by
      simpa only [va,vb,Nat.add_zero] using (show
        (A n:ℝ)*(B (n+1):ℝ)-(A (n+1):ℝ)*(B n:ℝ)=2/((n:ℝ)+1) by
          have h := congrArg (fun z : ℚ => (z:ℝ)) (wronskian n)
          push_cast at h; exact h)
    have hn : 0<va n 0*vb n 1-va n 1*vb n 0 := by rw [hd]; positivity
    simp only [score,sum_range_succ,sum_range_zero,zero_add] at hA hB
    have hx : x 0=0 := by
      apply (mul_eq_zero.mp (show x 0*(va n 0*vb n 1-va n 1*vb n 0)=0 by
        linear_combination vb n 1*hA - va n 1*hB)).resolve_right hn.ne'
    have hy : x 1=0 := by
      apply (mul_eq_zero.mp (show x 1*(va n 0*vb n 1-va n 1*vb n 0)=0 by
        linear_combination va n 0*hB - vb n 0*hA)).resolve_right hn.ne'
    refine ⟨fun _ => 0, fun k hk => ?_⟩
    interval_cases k <;> simp [hx,hy]
  | succ l ih =>
    let t := x (l+2)/((n:ℝ)+l+2)
    let y k := x k-t*(row n l k:ℝ)
    have hlast : y (l+2)=0 := by simp [y,t,row_view]; field_simp; ring
    have transfer (v : ℕ→ℝ) (hx : score v (l+1+2) x=0)
        (hr : ((n:ℝ)+l+1)*v l-3*(2*(n+l)+3)*v (l+1)+((n:ℝ)+l+2)*v (l+2)=0) :
        score v (l+2) y=0 := by
      have hh := score_subrow v x n l (l+1+2) t
      rw [hx,row_score _ _ _ (by omega) v,hr] at hh
      change score v (l+2+1) y=_ at hh
      simp only [score,sum_range_succ _ (l+2),hlast,zero_mul,add_zero,mul_zero,sub_zero] at hh
      exact hh
    obtain ⟨a,ha⟩ := ih y (transfer _ hA (rec_pair n l).1) (transfer _ hB (rec_pair n l).2)
    refine ⟨Function.update a l t, fun k hk => ?_⟩
    rw [sum_range_succ,Function.update_self]
    have hi : (∑ j ∈ range l, Function.update a l t j*(row n j k:ℝ))=
        ∑ j ∈ range l, a j*(row n j k:ℝ) := by
      apply sum_congr rfl; intro j hj
      rw [Function.update_of_ne (mem_range.mp hj).ne]
    rw [hi]
    have hrep : y k=∑ j ∈ range l, a j*(row n j k:ℝ) := by
      by_cases h : k<l+2
      · exact ha k h
      · have he : k=l+2 := by omega
        rw [he,hlast]
        symm; apply sum_eq_zero; intro j hj
        have hj' := mem_range.mp hj
        simp [row_view,show j≠l+2 by omega,show j≠l+1 by omega,show j≠l by omega]
    rw [← hrep]; dsimp [y]; ring

private theorem sum_rows (n len : ℕ) (c : ℕ→ℝ) (v : ℕ→ℝ)
    (hr : ∀ i<len, score v (len+2) (fun k => row n i k)=0) :
    score v (len+2) (fun k => ∑ i ∈ range len, c i*(row n i k:ℝ))=0 := by
  simp only [score,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_sum,show (∑ k ∈ range (len+2), (row n i k:ℝ)*v k)=0 from hr i (mem_range.mp hi)]
  ring

private theorem column_bound (n len k : ℕ) :
    ∑ j ∈ range len, |(row n j k:ℝ)|≤8*((n:ℝ)+k+2) := by
  let C := (n:ℝ)+k+2
  have hp : 0≤C := by dsimp [C]; positivity
  have hrow (j : ℕ) : |(row n j k:ℝ)|≤
      (if j=k then C else 0)+(if j=k-1 then 6*C else 0)+(if j=k-2 then C else 0) := by
    have ha : |(if j=k then (n:ℝ)+j+1 else 0)|≤(if j=k then C else 0) := by
      by_cases h : j=k
      · subst j; simp [C,abs_of_nonneg (by positivity : 0≤(n:ℝ)+k+1)]
      · simp [h]
    have hb : |(if j+1=k then 3*(2*((n:ℝ)+j)+3) else 0)|≤(if j=k-1 then 6*C else 0) := by
      by_cases h : j+1=k
      · subst k; simp [C,abs_of_nonneg (by positivity : 0≤2*((n:ℝ)+j)+3)]; linarith
      · rw [if_neg h,abs_zero]; split_ifs <;> positivity
    have hc : |(if j+2=k then (n:ℝ)+j+2 else 0)|≤(if j=k-2 then C else 0) := by
      by_cases h : j+2=k
      · subst k; simp [C,abs_of_nonneg (by positivity : 0≤(n:ℝ)+j+2)]
      · rw [if_neg h,abs_zero]; split_ifs <;> positivity
    rw [row_view]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc)
  calc
    _ ≤ _ := sum_le_sum (fun j _ => hrow j)
    _ ≤ 8*C := by
      simp only [sum_add_distrib,sum_ite_eq',mem_range]
      split_ifs <;> linarith

/-- Any real feasible vector is close to an integer feasible vector on the
same fibre, once that fibre contains one integer point. No conditioning of
the Padé coefficient matrix enters the coordinatewise error bound. -/
theorem round_feasible (n len : ℕ) (x : ℕ→ℝ) (y : ℕ→ℤ)
    (hA : score (va n) (len+2) x=score (va n) (len+2) (fun k => y k))
    (hB : score (vb n) (len+2) x=score (vb n) (len+2) (fun k => y k)) :
    ∃ u : ℕ→ℤ,
      score (va n) (len+2) (fun k => u k)=score (va n) (len+2) x ∧
      score (vb n) (len+2) (fun k => u k)=score (vb n) (len+2) x ∧
      ∀ k<len+2, |(u k:ℝ)-x k|≤4*((n:ℝ)+k+2) := by
  let d k := x k-(y k:ℝ)
  have hz (v : ℕ→ℝ) (h : score v (len+2) x=score v (len+2) (fun k => y k)) :
      score v (len+2) d=0 := by
    simp only [score,d,sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr h
  obtain ⟨a,ha⟩ := expand_kernel n len d (hz _ hA) (hz _ hB)
  let b i := ⌊a i+1/2⌋
  let u k := y k+∑ i ∈ range len, b i*row n i k
  have hu k : (u k:ℝ)=(y k:ℝ)+∑ i ∈ range len, (b i:ℝ)*(row n i k:ℝ) := by
    dsimp only [u]; push_cast; rfl
  have preserve (v : ℕ→ℝ)
      (hr : ∀ i<len, score v (len+2) (fun k => row n i k)=0) :
      score v (len+2) (fun k => u k)=score v (len+2) (fun k => y k) := by
    have hh := sum_rows n len (fun i => b i) v hr
    simp only [score,hu,add_mul,sum_add_distrib] at hh ⊢
    linarith
  refine ⟨u,(preserve _ (fun i hi => (row_score _ _ _ (by omega) _).trans (rec_pair n i).1)).trans hA.symm,
    (preserve _ (fun i hi => (row_score _ _ _ (by omega) _).trans (rec_pair n i).2)).trans hB.symm,?_⟩
  intro k hk
  have he : (u k:ℝ)-x k=∑ i ∈ range len, ((b i:ℝ)-a i)*(row n i k:ℝ) := by
    simp only [sub_mul,sum_sub_distrib,← ha k hk,hu,d]; ring
  rw [he]
  calc
    _ ≤ ∑ i ∈ range len, |((b i:ℝ)-a i)*(row n i k:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range len, (1/2:ℝ)*|(row n i k:ℝ)| := by
      apply sum_le_sum; intro i hi
      rw [abs_mul]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have h1 := Int.floor_le (a i+1/2)
      have h2 := Int.lt_floor_add_one (a i+1/2)
      dsimp only [b]; rw [abs_le]; constructor <;> linarith
    _ ≤ _ := by rw [← mul_sum]; linarith [column_bound n len k]

/-- The coefficient budget used by the ln 2 screen, extended to real vectors. -/
noncomputable def budget (n w : ℕ) (v : ℕ→ℝ) :=
  ∑ k ∈ range w, |v k|/(5:ℝ)^(n+k)

private noncomputable def remainder (m : ℕ) : ℝ := (5*(m:ℝ)+12)/5^m

private theorem local_cost (n w : ℕ) :
    (∑ k ∈ range w, 4*((n:ℝ)+k+2)/5^(n+k))+remainder (n+w)≤remainder n := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ]
    have h : 4*((n:ℝ)+w+2)/5^(n+w)+remainder (n+(w+1))≤remainder (n+w) := by
      unfold remainder; rw [← Nat.add_assoc,pow_succ]; push_cast
      field_simp; linarith
    linarith

/-- Width-independent penalty at the actual weights of the ln 2 screen. -/
theorem weighted_rounding (n len : ℕ) (x : ℕ→ℝ) (y : ℕ→ℤ)
    (hA : score (va n) (len+2) x=score (va n) (len+2) (fun k => y k))
    (hB : score (vb n) (len+2) x=score (vb n) (len+2) (fun k => y k)) :
    ∃ u : ℕ→ℤ,
      score (va n) (len+2) (fun k => u k)=score (va n) (len+2) x ∧
      score (vb n) (len+2) (fun k => u k)=score (vb n) (len+2) x ∧
      budget n (len+2) (fun k => u k) ≤ budget n (len+2) x+
        (5*(n:ℝ)+12)/5^n := by
  obtain ⟨u,h1,h2,hc⟩ := round_feasible n len x y hA hB
  refine ⟨u,h1,h2,?_⟩
  have he (k : ℕ) (hk : k<len+2) : |(u k:ℝ)|≤|x k|+4*((n:ℝ)+k+2) := by
    have hx := abs_add_le ((u k:ℝ)-x k) (x k)
    rw [sub_add_cancel] at hx
    linarith [hc k hk]
  unfold budget
  calc
    _ ≤ ∑ k ∈ range (len+2), (|x k|+4*((n:ℝ)+k+2))/(5:ℝ)^(n+k) :=
          sum_le_sum (fun k hk => div_le_div_of_nonneg_right (he _ (mem_range.mp hk)) (by positivity))
    _ ≤ _ := by
      simp only [add_div,sum_add_distrib]
      have htail : 0≤remainder (n+(len+2)) := by unfold remainder; positivity
      have hh := local_cost n (len+2)
      change _ ≤ remainder n at hh
      rw [← add_div]
      change _ ≤ _+remainder n
      linarith

end NormalNumbers.LnTwoRoutes.Strip.Rounding
