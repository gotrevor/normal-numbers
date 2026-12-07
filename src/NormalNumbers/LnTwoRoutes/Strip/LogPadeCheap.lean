/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.LnTwoRoutes.Strip.LogPadeSharp
import NormalNumbers.LnTwoRoutes.Strip.LogPadeRounding
import NormalNumbers.LnTwoRoutes.PadeError

/-!
# `PadeCheapDyadic` is equivalent to arbitrarily close approaches of 2^m ln 2 to integers.
-/
namespace NormalNumbers.LnTwoRoutes.Strip
open NormalNumbers.LnTwoRoutes Finset Filter Topology Rounding

private noncomputable def err (n : ℕ) : ℝ := (A n:ℝ)*Real.log 2-(B n:ℝ)

private theorem one_A (n : ℕ) : 1≤(A n:ℝ) := by
  have h := Finset.single_le_sum (f := PadeIntegral.term n) (fun j _ => Nat.zero_le _)
    (show 0∈range (n+1) by simp)
  simp only [PadeIntegral.term,Nat.choose_zero_right,mul_one] at h
  change 1≤((padePair n).1:ℝ)
  rw [PadeIntegral.padePair_fst_eq]
  exact_mod_cast h

private theorem small_weight (n : ℕ) :
    Tendsto (fun T : ℕ => 1/(5:ℝ)^(n+(T+1))) atTop (𝓝 0) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<5)
  have h' : Tendsto (fun T : ℕ => 1/(5:ℝ)^T) atTop (𝓝 0) := by simpa using h
  have hh := h'.div_const ((5:ℝ)^(n+1))
  simpa only [zero_div] using hh.congr (fun T => by
    rw [show n+(T+1)=T+(n+1) by omega,pow_add]; ring)

private theorem penalty_small (η : ℝ) (hη : 0<η) :
    ∃ n : ℕ, 0<n ∧ (5*(n:ℝ)+12)/5^n<η := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<5)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<5)
  have hh : Tendsto (fun n : ℕ => (5*(n:ℝ)+12)/5^n) atTop (𝓝 0) := by
    convert (h1.const_mul 5).add (h0.const_mul 12) using 1
    · funext n; change (5*(n:ℝ)+12)/5^n = 5*((n:ℝ)^1/5^n)+12*((n:ℝ)^0/5^n); ring
    · ring
  exact ((eventually_gt_atTop 0).and (hh.eventually (gt_mem_nhds hη))).exists

private theorem budget_cast (n w : ℕ) (u : ℕ→ℤ) :
    budget n w (fun k => u k)=(padeErrorBudget n w u:ℝ) := by
  unfold budget padeErrorBudget; push_cast; rfl

private theorem real_anchors (n T : ℕ) (hn : 0<n) (ht : n≤T) (a b : ℤ) :
    ∃ u : ℕ→ℤ, score (va n) (T+2) (fun k => u k)=a ∧
      score (vb n) (T+2) (fun k => u k)=b := by
  obtain ⟨u,hA,hB⟩ := all_integer_targets PadeIntegral.padePair_fst_integral n hn a b
  let v k := if k<n+1 then u k else 0
  have hs (g : ℕ→ℚ) : (∑ k ∈ range (T+2), (v k:ℝ)*(g k:ℝ)) =
      ((∑ k ∈ range (n+1), (u k:ℚ)*g k:ℚ):ℝ) := by
    push_cast
    symm
    calc
      _ = ∑ k ∈ range (n+1), (v k:ℝ)*(g k:ℝ) :=
        sum_congr rfl (fun k hk => by rw [show v k=u k from if_pos (mem_range.mp hk)])
      _ = _ := sum_subset (range_mono (by omega)) (fun k _ h => by rw [show v k=0 from if_neg (mem_range.not.mp h)]; simp)
  refine ⟨v,?_,?_⟩
  · change (∑ k ∈ range (T+2), (v k:ℝ)*(A (n+k):ℝ))=_
    rw [hs,hA]; norm_cast
  · change (∑ k ∈ range (T+2), (v k:ℝ)*(B (n+k):ℝ))=_
    rw [hs,hB]; norm_cast

private theorem two_column (hE : PadeErrorEnvelope) (n : ℕ) (hn : 0<n)
    (a b : ℤ) (η : ℝ) (hη : 0<η)
    (hδ : |(a:ℝ)*Real.log 2-b|<η*err n/4) :
    ∃ (T : ℕ) (x : ℕ→ℝ), n≤T ∧ score (va n) (T+2) x=a ∧
      score (vb n) (T+2) x=b ∧ budget n (T+2) x<η := by
  let δ := (a:ℝ)*Real.log 2-b
  let r T := err (n+(T+1))/(A (n+(T+1)):ℝ)
  have hr : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero (g := fun T : ℕ => 1/(5:ℝ)^(n+(T+1)))
    · intro T; exact div_nonneg (hE _).1.le (by linarith [one_A (n+(T+1))])
    · intro T
      exact (div_le_self (hE _).1.le (one_A _)).trans (hE _).2
    · exact small_weight n
  have hp : 0<err n := (hE n).1
  let lo T := (δ-(a:ℝ)*r T)/(err n-(A n:ℝ)*r T)
  let hi T := ((a:ℝ)-lo T*(A n:ℝ))/(A (n+(T+1)):ℝ)
  have htlo : Tendsto lo atTop (𝓝 (δ/err n)) := by
    simpa [lo,Pi.div_def] using (tendsto_const_nhds.sub (hr.const_mul (a:ℝ))).div
      (tendsto_const_nhds.sub (hr.const_mul (A n:ℝ)))
      (by simpa using hp.ne' : err n-(A n:ℝ)*0≠0)
  have habs : |δ/err n|<η/2 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    change |δ|<_ at hδ; nlinarith
  let K := |(a:ℝ)|+η/2*(A n:ℝ)
  have hsmall : ∀ᶠ T : ℕ in atTop, K*(1/(5:ℝ)^(n+(T+1)))<η/2 := by
    have hh := (small_weight n).const_mul K
    rw [mul_zero] at hh
    exact hh.eventually (gt_mem_nhds (by linarith))
  have hden : ∀ᶠ T : ℕ in atTop, 0<err n-(A n:ℝ)*r T := by
    have hh := (tendsto_const_nhds (x := err n)).sub (hr.const_mul (A n:ℝ))
    simp only [mul_zero,sub_zero] at hh
    exact hh.eventually (lt_mem_nhds hp)
  obtain ⟨T,hT,hlo,hTδ,hD⟩ := ((eventually_ge_atTop n).and
    ((htlo.abs.eventually (gt_mem_nhds habs)).and (hsmall.and hden))).exists
  let j := T+1
  let x k := (if 0=k then lo T else 0)+(if j=k then hi T else 0)
  have hsingle (v : ℕ→ℝ) : score v (T+2) x=lo T*v 0+hi T*v j := by
    simp only [x,score,add_mul,ite_mul,zero_mul,sum_add_distrib]
    simp [j]
  have hau : 0<(A (n+j):ℝ) := by linarith [one_A (n+j)]
  have he1 : hi T*(A (n+j):ℝ)=(a:ℝ)-lo T*(A n:ℝ) := div_mul_cancel₀ _ hau.ne'
  have he2 : r T*(A (n+j):ℝ)=err (n+j) := div_mul_cancel₀ _ hau.ne'
  have he3 : lo T*(err n-(A n:ℝ)*r T)=δ-(a:ℝ)*r T := div_mul_cancel₀ _ hD.ne'
  have he4 : lo T*err n+hi T*err (n+j)=δ := by
    rw [← he2]; linear_combination he3 + r T*he1
  have hhA : score (va n) (T+2) x=a := by
    rw [hsingle]; simpa only [va,Nat.add_zero] using (show lo T*(A n:ℝ)+hi T*(A (n+j):ℝ)=a by linarith)
  have hhB : score (vb n) (T+2) x=b := by
    rw [hsingle]; simp only [vb,Nat.add_zero]; dsimp only [err,δ] at he4
    linear_combination Real.log 2*he1 - he4
  refine ⟨T,x,hT,hhA,hhB,?_⟩
  have hhi : |hi T|≤K := by
    dsimp only [hi]
    rw [abs_div,abs_of_pos hau]
    apply (div_le_self (abs_nonneg _) (one_A _)).trans
    calc
      _ ≤ |(a:ℝ)|+|lo T*(A n:ℝ)| := abs_sub _ _
      _ ≤ K := by rw [abs_mul,abs_of_nonneg (by linarith [one_A n] : 0≤(A n:ℝ))]
                  exact add_le_add_right (mul_le_mul_of_nonneg_right hlo.le (by linarith [one_A n])) _
  have hpoint (k : ℕ) : |x k|/(5:ℝ)^(n+k)=
      (if 0=k then |lo T|/5^n else 0)+(if j=k then |hi T|/5^(n+j) else 0) := by
    by_cases hk : k=0
    · subst k; simp [x,j]
    by_cases he : j=k
    · subst k; simp [x,j]
    · simp [x,Ne.symm hk,he]
  unfold budget
  simp only [hpoint,sum_add_distrib, sum_ite_eq,mem_range]
  rw [if_pos (by omega),if_pos (by dsimp [j]; omega)]
  have hlow : |lo T|/5^n≤|lo T| := div_le_self (abs_nonneg (lo T)) (one_le_pow₀ (by norm_num : (1:ℝ)≤5))
  have hhigh := mul_le_mul_of_nonneg_right hhi (show 0≤1/(5:ℝ)^(n+j) by positivity)
  change K*(1/(5:ℝ)^(n+j))<_ at hTδ
  simp only [mul_one_div] at hhigh hTδ
  linarith only [hlow,hlo,hhigh,hTδ]

/-- Arbitrarily close returns of the ordinary dyadic ln 2 orbit to an integer. -/
def NearIntegers : Prop := ∀ ε : ℝ, 0<ε → ∃ m : ℕ, ∃ z : ℤ,
  |(2:ℝ)^m*Real.log 2-z|<ε

private theorem score_cast (w : ℕ) (u : ℕ→ℤ) (f : ℕ→ℚ) :
    ((∑ i ∈ range w,(u i:ℚ)*f i:ℚ):ℝ) = score (fun i => (f i:ℝ)) w (fun i => u i) := by
  unfold score; push_cast; rfl

/-- For the unrestricted widths in the original Maze statement, arbitrarily
cheap Padé synthesis is exactly the near-integer digit return problem. -/
theorem cheap_iff_near_integers : PadeCheapDyadic ↔ NearIntegers := by
  have hE := PadeError.padeErrorEnvelope
  constructor
  · intro h ε hε
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ)<1)
    obtain ⟨n,w,m,u,z,ha,hb,hcheap⟩ := h k
    refine ⟨m,z,?_⟩
    have ha' := congrArg (fun t : ℚ => (t:ℝ)) ha
    have hb' := congrArg (fun t : ℚ => (t:ℝ)) hb
    push_cast at ha' hb'
    have he : (2:ℝ)^m*Real.log 2-z=∑ i ∈ range w, (u i:ℝ)*err (n+i) := by
      dsimp only [err]
      rw [← ha',← hb',Finset.sum_mul,← sum_sub_distrib]
      apply sum_congr rfl; intro i hi; unfold A B; ring
    have hc : budget n w (fun k => u k)<(1/2:ℝ)^k := by
      rw [budget_cast,div_pow,one_pow]
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using ((Rat.cast_lt (K := ℝ)).2 hcheap)
    rw [he]
    refine (le_trans (abs_sum_le_sum_abs _ _) ?_).trans_lt (hc.trans hk)
    apply sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_pos (show 0<err (n+i) from (hE _).1)]
    calc _ ≤ |(u i:ℝ)| * (1/(5:ℝ)^(n+i)) := mul_le_mul_of_nonneg_left (hE _).2 (abs_nonneg _)
         _ = _ := by ring
  · intro h k
    let η : ℝ := 1/(3*2^k)
    have hη : 0<η := by dsimp [η]; positivity
    obtain ⟨n,hn,hpen⟩ := penalty_small η hη
    have hp : 0<err n := (hE n).1
    obtain ⟨m,z,hδ⟩ := h _ (show 0<η*err n/4 by positivity)
    let a : ℤ := 2^m
    have ha : (a:ℝ)=(2:ℝ)^m := by dsimp [a]; push_cast; rfl
    obtain ⟨T,x,hT,hxA,hxB,hx⟩ := two_column hE n hn a z η hη (by rwa [ha])
    obtain ⟨y,hyA,hyB⟩ := real_anchors n T hn hT a z
    obtain ⟨u,huA,huB,hu⟩ := weighted_rounding n T x y (hxA.trans hyA.symm) (hxB.trans hyB.symm)
    refine ⟨n,T+2,m,u,z,?_,?_,?_⟩
    · apply Rat.cast_injective (α := ℝ)
      rw [score_cast]; push_cast
      exact huA.trans (hxA.trans ha)
    · apply Rat.cast_injective (α := ℝ)
      rw [score_cast]; push_cast
      exact huB.trans hxB
    · have hcost : ((padeErrorBudget n (T+2) u:ℚ):ℝ)<1/(2:ℝ)^k := by
        rw [← budget_cast]
        have he : 3*η=1/(2:ℝ)^k := by dsimp [η]; ring
        linarith
      apply (Rat.cast_lt (K := ℝ)).1
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using hcost

end NormalNumbers.LnTwoRoutes.Strip
