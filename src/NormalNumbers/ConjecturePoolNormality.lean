/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTransfer
import NormalNumbers.ConjecturePoolGrowth
import NormalNumbers.HotSpot

namespace NormalNumbers.ConjecturePoolDigits

/-- The finite row estimate from the independent digit-dictionary branch. -/
def RowPrefixEstimate : Prop :=
  ∀ {a b : ℕ}, 2 ≤ a → 2 ≤ b → ∀ N k m : ℕ, m < b^k →
    |((visitCount (orbit b (concatenation a b)) ((m : ℝ)/(b : ℝ)^k)
        (((m : ℝ)+1)/(b : ℝ)^k) (prefixLength a b N) : ℤ) -
      ((sites a b N (Set.Ico ((m : ℚ)/(b : ℚ)^k)
        (((m : ℚ)+1)/(b : ℚ)^k))).card : ℤ))| ≤ (((k+1)*N : ℕ) : ℤ)


open Filter

private theorem visitCount_mono_len (u : ℕ → ℝ) (l c : ℝ) {n n' : ℕ} (h : n ≤ n') :
    visitCount u l c n ≤ visitCount u l c n' := by
  classical
  unfold visitCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem prefixLength_mono (a b : ℕ) {N M : ℕ} (h : N ≤ M) :
    prefixLength a b N ≤ prefixLength a b M := by
  unfold prefixLength
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem le_prefixLength (a b N : ℕ) (ha : 2 ≤ a) : N ≤ prefixLength a b N := by
  unfold prefixLength
  calc N = ∑ _i ∈ Finset.range N, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      apply List.length_pos_iff.2
      exact Nat.digits_ne_nil_iff_ne_zero.2 (pow_pos (by omega) _).ne'

private theorem sites_card_le_box (a b N : ℕ) (E : Set ℚ) :
    (sites a b N E).card ≤ N*(a*N) := by
  classical
  unfold sites
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem sites_Ico_zero_one {a b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    sites a b N (Set.Ico 0 1) = sites a b N Set.univ := by
  ext ⟨n,j⟩
  rw [mem_sites hb, mem_sites hb]
  simp only [Set.mem_univ, and_true, Set.mem_Ico]
  constructor
  · rintro ⟨h1,h2,h3,h4,_⟩; exact ⟨h1,h2,h3,h4⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨h1,h2,h3,h4,Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Depth zero of the row estimate: prefix length and site total differ by at most N. -/
private theorem prefixLength_sites_univ (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (N : ℕ) :
    prefixLength a b N ≤ (sites a b N Set.univ).card + N ∧
    (sites a b N Set.univ).card ≤ prefixLength a b N + N := by
  classical
  have h := hrow ha hb N 0 0 (by simp)
  have hv : visitCount (orbit b (concatenation a b)) ((0:ℕ)/(b:ℝ)^0) (((0:ℕ)+1)/(b:ℝ)^0)
      (prefixLength a b N) = prefixLength a b N := by
    unfold visitCount
    rw [Finset.filter_true_of_mem, Finset.card_range]
    intro k _
    simp only [Nat.cast_zero, pow_zero, div_one, zero_add]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [hv] at h
  have hs : sites a b N (Set.Ico (((0:ℕ):ℚ)/(b:ℚ)^0) ((((0:ℕ):ℚ)+1)/(b:ℚ)^0)) =
      sites a b N Set.univ := by
    simpa using sites_Ico_zero_one (a := a) hb N
  rw [hs] at h
  simp only [zero_add, one_mul] at h
  constructor <;> [skip; skip] <;> · have := abs_le.1 h; omega

/-- Quadratic upper bound for the prefix length. -/
private theorem prefixLength_le_sq (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (N : ℕ) :
    prefixLength a b N ≤ (a+1)*N^2 := by
  have h1 := (prefixLength_sites_univ hrow ha hb N).1
  have h2 := sites_card_le_box a b N Set.univ
  nlinarith

/-- Quadratic lower bound for the prefix length, eventually. -/
private theorem sq_le_prefixLength (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) {N : ℕ} (hN : 4*(b+1)*(b+1) ≤ N) :
    (N+1)^2 ≤ 8*(b+1)^2 * prefixLength a b N := by
  set t := N/(b+1) with ht
  have hdiv1 : (b+1)*t ≤ N := Nat.mul_div_le N (b+1)
  have hdiv2 : N < (b+1)*(t+1) := by
    rw [ht]; exact Nat.lt_mul_div_succ N (by omega)
  have hsq := sq_le_sites_card ha hb hdiv1
  have h2 := (prefixLength_sites_univ hrow ha hb N).2
  have ht4 : 4*(b+1) ≤ t := by
    rw [ht]; exact (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have hN1 : N + 1 ≤ 2*(b+1)*t := by nlinarith
  have hNt : 2*N ≤ t^2 := by nlinarith
  calc (N+1)^2 ≤ (2*(b+1)*t)^2 := Nat.pow_le_pow_left hN1 2
    _ = 4*(b+1)^2*t^2 := by ring
    _ ≤ 8*(b+1)^2 * prefixLength a b N := by nlinarith


/-- From equidistribution of the orbit, each native cell carries at most a
constant multiple of its share of sites, up to the seam error. -/
private theorem cell_sites_upper (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hE : Equidistributed (orbit b (concatenation a b)))
    (k m : ℕ) : ∀ᶠ N : ℕ in atTop,
      ((sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k))).card : ℝ) ≤
        2*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k + ((k:ℝ)+1)*N := by
  have hbR : (0:ℝ) < (b:ℝ)^k := pow_pos (by exact_mod_cast (by omega : 0 < b)) k
  by_cases hm : m < b^k
  · have hmR : ((m:ℝ)+1) ≤ (b:ℝ)^k := by exact_mod_cast hm
    have T := hE ((m:ℝ)/(b:ℝ)^k) (((m:ℝ)+1)/(b:ℝ)^k) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hbR.le) ((div_le_one hbR).2 hmR)
    have hL : Tendsto (prefixLength a b) atTop atTop :=
      tendsto_atTop_mono (fun N => le_prefixLength a b N ha) tendsto_id
    have hlt : ((m:ℝ)+1)/(b:ℝ)^k - (m:ℝ)/(b:ℝ)^k < 2/(b:ℝ)^k := by
      rw [← sub_div]; exact div_lt_div_of_pos_right (by linarith) hbR
    filter_upwards [(T.comp hL).eventually (gt_mem_nhds hlt), eventually_ge_atTop 1]
      with N hN hN1
    simp only [Function.comp] at hN
    have hLpos : (0:ℝ) < prefixLength a b N := by
      exact_mod_cast (show 0 < prefixLength a b N from
        lt_of_lt_of_le hN1 (le_prefixLength a b N ha))
    have hV := (div_lt_iff₀ hLpos).1 hN
    have hLsq : (prefixLength a b N : ℝ) ≤ ((a:ℝ)+1)*(N:ℝ)^2 := by
      exact_mod_cast prefixLength_le_sq hrow ha hb N
    have hr := (abs_le.1 (hrow ha hb N k m hm)).1
    have hr' : ((sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k))).card : ℝ) ≤
        (visitCount (orbit b (concatenation a b)) ((m : ℝ)/(b : ℝ)^k)
          (((m : ℝ)+1)/(b : ℝ)^k) (prefixLength a b N) : ℝ) + ((k:ℝ)+1)*N := by
      have : ((sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k))).card : ℤ) ≤
          (visitCount (orbit b (concatenation a b)) ((m : ℝ)/(b : ℝ)^k)
            (((m : ℝ)+1)/(b : ℝ)^k) (prefixLength a b N) : ℤ) + (((k+1)*N : ℕ) : ℤ) := by
        linarith
      exact_mod_cast this
    have h2 : 2/(b:ℝ)^k * (prefixLength a b N : ℝ) ≤ 2*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k := by
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hbR.le
    linarith
  · refine Eventually.of_forall fun N => ?_
    have hempty : sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k)) = ∅ := by
      ext ⟨n,j⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      obtain ⟨-,-,-,-,hx⟩ := (mem_sites hb).1 hmem
      have hbQ : (0:ℚ) < (b:ℚ)^k := by positivity
      have h1 : (1:ℚ) ≤ (m:ℚ)/(b:ℚ)^k := by
        rw [le_div_iff₀ hbQ, one_mul]; exact_mod_cast (not_lt.1 hm)
      exact absurd (lt_of_le_of_lt (h1.trans hx.1) (Int.fract_lt_one _)) (lt_irrefl _)
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity


/-- Forward direction: normality gives the uniform interval bound. -/
private theorem siteIntervalUpper_of_equidistributed (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hE : Equidistributed (orbit b (concatenation a b))) :
    SiteIntervalUpper a b := by
  classical
  refine ⟨4*(a+1)*b+1, fun l u hl hlu hu => ?_⟩
  have hb1 : (1:ℚ) < b := by exact_mod_cast hb
  have hb0 : (0:ℚ) < b := by linarith
  have hw : 0 < u - l := sub_pos.2 hlu
  have hex : ∃ k : ℕ, (1:ℚ)/(b:ℚ)^(k+1) < u - l := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hw (show (1:ℚ)/b < 1 by
      rw [div_lt_one hb0]; exact hb1)
    refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [← one_div_pow]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hb0).2 hb1.le) (by omega)
  set k := Nat.find hex with hkdef
  have hk1 : (1:ℚ)/(b:ℚ)^(k+1) < u - l := Nat.find_spec hex
  have hk2 : u - l ≤ (1:ℚ)/(b:ℚ)^k := by
    rcases Nat.eq_zero_or_eq_succ_pred k with h0 | hs
    · rw [h0]; simp; linarith
    · have := Nat.find_min hex (show k.pred < k by omega)
      rw [hs]; push Not at this; exact this
  have hbk : (0:ℚ) < (b:ℚ)^k := pow_pos hb0 k
  set m := ⌊l * (b:ℚ)^k⌋₊ with hmdef
  have hm1 : (m:ℚ) ≤ l * (b:ℚ)^k := Nat.floor_le (by positivity)
  have hm2 : l * (b:ℚ)^k < m + 1 := Nat.lt_floor_add_one _
  have hsub : ∀ N, sites a b N (Set.Ico l u) ⊆
      sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k)) ∪
      sites a b N (Set.Ico (((m+1:ℕ):ℚ)/(b:ℚ)^k) ((((m+1:ℕ):ℚ)+1)/(b:ℚ)^k)) := by
    intro N ⟨n,j⟩ hmem
    obtain ⟨h1,h2,h3,h4,hx⟩ := (mem_sites hb).1 hmem
    rw [Finset.mem_union, mem_sites hb, mem_sites hb]
    have hlo : (m:ℚ)/(b:ℚ)^k ≤ l := by rw [div_le_iff₀ hbk]; exact hm1
    have hhi : u < ((m:ℚ)+2)/(b:ℚ)^k := by
      rw [lt_div_iff₀ hbk]
      have : (u - l) * (b:ℚ)^k ≤ 1 := by rwa [le_div_iff₀ hbk] at hk2
      nlinarith
    by_cases hc : point a b n j < ((m:ℚ)+1)/(b:ℚ)^k
    · exact Or.inl ⟨h1,h2,h3,h4,hlo.trans hx.1, hc⟩
    · refine Or.inr ⟨h1,h2,h3,h4,?_,?_⟩
      · push_cast; exact not_lt.1 hc
      · push_cast; rw [add_assoc, one_add_one_eq_two]; exact hx.2.trans hhi
  have hwR : (0:ℝ) < ((u - l : ℚ) : ℝ) := by exact_mod_cast hw
  filter_upwards [cell_sites_upper hrow ha hb hE k m, cell_sites_upper hrow ha hb hE k (m+1),
    eventually_ge_atTop ⌈2*((k:ℝ)+1)/((u-l : ℚ) : ℝ)⌉₊] with N hA hB hN
  have hcard := (Finset.card_le_card (hsub N)).trans (Finset.card_union_le _ _)
  have hcardR : ((sites a b N (Set.Ico l u)).card : ℝ) ≤ 4*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k +
      2*(((k:ℝ)+1)*N) := by
    have : ((sites a b N (Set.Ico l u)).card : ℝ) ≤
        ((sites a b N (Set.Ico ((m:ℚ)/(b:ℚ)^k) (((m:ℚ)+1)/(b:ℚ)^k))).card : ℝ) +
        ((sites a b N (Set.Ico (((m+1:ℕ):ℚ)/(b:ℚ)^k)
          ((((m+1:ℕ):ℚ)+1)/(b:ℚ)^k))).card : ℝ) := by exact_mod_cast hcard
    have e : 4*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k = 2*(2*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k) := by ring
    linarith
  have hNR : 2*((k:ℝ)+1)/((u-l : ℚ) : ℝ) ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hseam : 2*(((k:ℝ)+1)*N) ≤ ((u-l:ℚ):ℝ) * (N:ℝ)^2 := by
    rw [div_le_iff₀ hwR] at hNR
    have : (0:ℝ) ≤ N := by positivity
    nlinarith
  have hk1R : (1:ℝ)/(b:ℝ)^k < (b:ℝ) * ((u-l:ℚ):ℝ) := by
    have h' : ((1/(b:ℚ)^(k+1) : ℚ) : ℝ) < ((u-l:ℚ):ℝ) := by exact_mod_cast hk1
    push_cast at h' ⊢
    have hbR : (0:ℝ) < b := by exact_mod_cast hb0
    rw [pow_succ, ← div_div, div_lt_iff₀ hbR] at h'
    linarith
  have hmain : 4*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k ≤ 4*((a:ℝ)+1)*b*((u-l:ℚ):ℝ)*(N:ℝ)^2 := by
    have e : 4*((a:ℝ)+1)*(N:ℝ)^2/(b:ℝ)^k = 4*((a:ℝ)+1)*(N:ℝ)^2 * (1/(b:ℝ)^k) := by ring
    rw [e]
    have : 0 ≤ 4*((a:ℝ)+1)*(N:ℝ)^2 := by positivity
    nlinarith
  have hfin : ((sites a b N (Set.Ico l u)).card : ℝ) ≤
      (((4*(a+1)*b+1 : ℕ) : ℚ) * (u - l) * (N:ℚ)^2 : ℚ) := by
    push_cast at hmain hseam ⊢
    nlinarith
  exact_mod_cast hfin


/-- Backward direction: the uniform interval bound gives equidistribution,
through the hot-spot lemma. -/
private theorem equidistributed_of_siteIntervalUpper (hrow : RowPrefixEstimate) {a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (h : SiteIntervalUpper a b) :
    Equidistributed (orbit b (concatenation a b)) := by
  classical
  obtain ⟨C, hC⟩ := h
  apply equidistributed_orbit_of_visit_upper b hb _ (((C:ℝ)+1)*(8*((b:ℝ)+1)^2))
  intro K m hm
  have hbQ : (0:ℚ) < (b:ℚ)^K := pow_pos (by exact_mod_cast (by omega : 0 < b)) K
  have hbR : (0:ℝ) < (b:ℝ)^K := pow_pos (by exact_mod_cast (by omega : 0 < b)) K
  have hmQ : (m:ℚ)+1 ≤ (b:ℚ)^K := by exact_mod_cast hm
  have hcell := hC ((m:ℚ)/(b:ℚ)^K) (((m:ℚ)+1)/(b:ℚ)^K) (by positivity)
    (div_lt_div_of_pos_right (by linarith) hbQ) ((div_le_one hbQ).2 hmQ)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hcell
  set M := M₀ + 4*(b+1)*(b+1) + (K+1)*b^K with hMdef
  filter_upwards [eventually_ge_atTop (prefixLength a b M)] with n hn
  have hex : ∃ N, n < prefixLength a b (N+1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (le_prefixLength a b (n+1) ha)⟩
  set N := Nat.find hex with hNdef
  have hN1 : n < prefixLength a b (N+1) := Nat.find_spec hex
  have hN0 : prefixLength a b N ≤ n := by
    rcases Nat.eq_zero_or_eq_succ_pred N with h0 | hs
    · rw [h0]; simp [prefixLength]
    · have := Nat.find_min hex (show N - 1 < N by omega)
      have e : N - 1 + 1 = N := by omega
      simp only [not_lt] at this
      rwa [e] at this
  have hNM : M ≤ N := by
    by_contra hlt
    have := prefixLength_mono a b (show N+1 ≤ M by omega)
    omega
  have hV : visitCount (orbit b (concatenation a b)) ((m:ℝ)/(b:ℝ)^K) (((m:ℝ)+1)/(b:ℝ)^K) n ≤
      visitCount (orbit b (concatenation a b)) ((m:ℝ)/(b:ℝ)^K) (((m:ℝ)+1)/(b:ℝ)^K)
        (prefixLength a b (N+1)) := visitCount_mono_len _ _ _ hN1.le
  have hr := (abs_le.1 (hrow ha hb (N+1) K m hm)).2
  have hS := hM₀ (N+1) (by omega)
  rw [show ((m:ℚ)+1)/(b:ℚ)^K - (m:ℚ)/(b:ℚ)^K = 1/(b:ℚ)^K by ring] at hS
  have hSR : ((sites a b (N+1) (Set.Ico ((m:ℚ)/(b:ℚ)^K) (((m:ℚ)+1)/(b:ℚ)^K))).card : ℝ) ≤
      (C:ℝ) * (1/(b:ℝ)^K) * ((N:ℝ)+1)^2 := by
    have := (Rat.cast_le (K := ℝ)).2 hS
    push_cast at this
    exact this
  have hrR : (visitCount (orbit b (concatenation a b)) ((m:ℝ)/(b:ℝ)^K) (((m:ℝ)+1)/(b:ℝ)^K)
        (prefixLength a b (N+1)) : ℝ) ≤
      ((sites a b (N+1) (Set.Ico ((m:ℚ)/(b:ℚ)^K) (((m:ℚ)+1)/(b:ℚ)^K))).card : ℝ) +
        ((K:ℝ)+1)*((N:ℝ)+1) := by
    have : (visitCount (orbit b (concatenation a b)) ((m:ℝ)/(b:ℝ)^K) (((m:ℝ)+1)/(b:ℝ)^K)
        (prefixLength a b (N+1)) : ℤ) ≤
        ((sites a b (N+1) (Set.Ico ((m:ℚ)/(b:ℚ)^K) (((m:ℚ)+1)/(b:ℚ)^K))).card : ℤ) +
        (((K+1)*(N+1) : ℕ) : ℤ) := by linarith
    have := (Int.cast_le (R := ℝ)).2 this
    push_cast at this
    exact this
  have hseam : ((K:ℝ)+1)*((N:ℝ)+1) ≤ ((N:ℝ)+1)^2 * (1/(b:ℝ)^K) := by
    have h1 : ((K:ℝ)+1)*(b:ℝ)^K ≤ (N:ℝ)+1 := by
      have : (K+1)*b^K ≤ N+1 := by omega
      exact_mod_cast this
    rw [mul_one_div, le_div_iff₀ hbR]
    have : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
    nlinarith
  have hquad : ((N:ℝ)+1)^2 ≤ 8*((b:ℝ)+1)^2 * n := by
    have h1 := sq_le_prefixLength hrow ha hb (N := N)
      (le_trans (by rw [hMdef]; omega) hNM)
    have h2 : (N+1)^2 ≤ 8*(b+1)^2*n := h1.trans (Nat.mul_le_mul_left _ hN0)
    exact_mod_cast h2
  have hnpos : (0:ℝ) < n := by
    have := le_prefixLength a b N ha
    have h4 : 1 ≤ 4*(b+1)*(b+1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : 0 < n := by omega
    exact_mod_cast this
  have hV' := (Nat.cast_le (α := ℝ)).2 hV
  rw [div_le_iff₀ hnpos]
  have hX : (0:ℝ) < 1/(b:ℝ)^K := by positivity
  have hC0 : (0:ℝ) ≤ C := by positivity
  have key : (visitCount (orbit b (concatenation a b)) ((m:ℝ)/(b:ℝ)^K) (((m:ℝ)+1)/(b:ℝ)^K)
      n : ℝ) ≤ ((C:ℝ)+1) * (1/(b:ℝ)^K) * ((N:ℝ)+1)^2 := by nlinarith
  calc _ ≤ ((C:ℝ)+1) * (1/(b:ℝ)^K) * ((N:ℝ)+1)^2 := key
    _ ≤ ((C:ℝ)+1) * (1/(b:ℝ)^K) * (8*((b:ℝ)+1)^2 * n) := by gcongr
    _ = _ := by ring

/-- The splice from finite counts to the single-base dictionary, using the two
directions of Wall and the hot-spot bound.  Paper proof in the kickoff. -/
theorem siteNormalityDictionary_of_rowPrefixEstimate
    (hrow : RowPrefixEstimate) : SiteNormalityDictionary := by
  intro a b ha hb
  rw [isNormal_iff_equidistributed_orbit b hb]
  exact ⟨siteIntervalUpper_of_equidistributed hrow ha hb,
    equidistributed_of_siteIntervalUpper hrow ha hb⟩

end NormalNumbers.ConjecturePoolDigits
