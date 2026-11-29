/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.AbelianWindowSets
import NormalNumbers.PowerBaseReal

/-!
# C4: an INFINITE exact window set

`probes/c4_block_iid.py` locates a block-i.i.d. witness for `S = {odd lengths}` (verified exactly
up to `L = 41`).  Take blocks of `q = 2` bits driven by a base-`8` normal sequence `c`, with the
"sorted" table

  digit `d < 2 ↦ 00`,  `2 ≤ d < 6 ↦ 10`,  `6 ≤ d ↦ 11`,

so that a block's one-count is `zdig d ∈ {0,1,2}` with the exact Binomial(2,1/2) frequencies
`2/8, 4/8, 2/8`, while the two bit marginals are `P(bit₀ = 1) = 3/4` and `P(bit₁ = 1) = 1/4`.

*Why odd works and even fails.*  A length-`L` window at offset `r ∈ {0,1}` is a whole number of
blocks plus edges.  For `L = 2a+1` the two offsets contribute weight gf `u^{2a}·(1/4 + 3x/4)` and
`u^{2a}·(3/4 + x/4)` where `u = (1+x)/2`; their average is `u^{2a}·(1+x)/2 = u^L`.  In counts this
is exactly PASCAL'S RULE.  For `L = 2a` the offsets contribute `u^{2a}` and
`u^{2a-2}(3/4+x/4)(1/4+3x/4)`, whose average differs already at `j = 0`: `7/(8·4^a)` against the
required `8/(8·4^a)`.

This file develops the counting.  `Zgf` is the digit-sum generating function; everything else is
bookkeeping on top of `Zgf_eq`.
-/

open Filter Finset Topology Polynomial

namespace NormalNumbers.Abelian

open NormalNumbers NormalNumbers.PowerBase NormalNumbers.Walsh

/-- One-count of the two-bit block assigned to the base-eight digit `d`. -/
def zdig (d : ℕ) : ℕ := (if 2 ≤ d then 1 else 0) + (if 6 ≤ d then 1 else 0)

/-- Total one-count of the blocks spelled by a base-eight word. -/
def zsumW (v : List ℕ) : ℕ := (v.map zdig).sum

/-- The generating function of the block one-count over all base-eight words of length `m`. -/
noncomputable def Zgf (m : ℕ) : ℝ[X] := ∑ k ∈ range (8 ^ m), X ^ (zsumW (wordOf 8 m k))

theorem Zgf_zero : Zgf 0 = 1 := by
  simp [Zgf, zsumW]

theorem Zgf_succ (m : ℕ) : Zgf (m + 1) = Zgf m * (∑ d ∈ range 8, X ^ zdig d) := by
  classical
  have hR : Zgf m * (∑ d ∈ range 8, (X : ℝ[X]) ^ zdig d)
      = ∑ p ∈ (range (8 ^ m)) ×ˢ (range 8),
          X ^ (zsumW (wordOf 8 m p.1) + zdig p.2) := by
    rw [Zgf, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by rw [pow_add])
  rw [hR, Zgf]
  have hpow : (8 : ℕ) ^ (m + 1) = 8 ^ m * 8 := by ring
  rw [hpow]
  refine Finset.sum_nbij' (i := fun k => (k / 8, k % 8)) (j := fun p => p.1 * 8 + p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.div_lt_of_lt_mul (by omega)
    · exact Nat.mod_lt _ (by norm_num)
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2 ⊢
    calc p.1 * 8 + p.2 < p.1 * 8 + 8 := by omega
      _ = (p.1 + 1) * 8 := by ring
      _ ≤ 8 ^ m * 8 := Nat.mul_le_mul_right 8 (by omega)
  · intro k _
    exact Nat.div_add_mod' k 8
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h2
    have h3 : (p.1 * 8 + p.2) / 8 = p.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by norm_num : 0 < 8),
        Nat.div_eq_of_lt h2]
      omega
    have h4 : (p.1 * 8 + p.2) % 8 = p.2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h2
    exact Prod.ext h3 h4
  · intro k hk
    rw [Finset.mem_range] at hk
    have hd : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hk8 : k / 8 * 8 + k % 8 = k := Nat.div_add_mod' k 8
    have hw : wordOf 8 (m + 1) k = wordOf 8 m (k / 8) ++ [k % 8] := by
      conv_lhs => rw [← hk8]
      exact wordOf_append 8 m (k / 8) (k % 8) (by norm_num) hd
    rw [hw, zsumW, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl

theorem Zgf_eq (m : ℕ) : Zgf m = C ((2 : ℝ) ^ m) * (1 + X) ^ (2 * m) := by
  have hd : (∑ d ∈ range 8, (X : ℝ[X]) ^ zdig d) = C (2 : ℝ) * (1 + X) ^ 2 := by
    rw [Polynomial.C_ofNat 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zdig]
    norm_num
    ring
  induction m with
  | zero => simp [Zgf_zero]
  | succ m ih =>
      rw [Zgf_succ, ih, hd, show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 from pow_succ 2 m, C_mul,
        show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      ring

/-- **The digit-sum count.**  Exactly `2 ^ m · C(2m, j)` of the `8 ^ m` base-eight words of
length `m` spell blocks with total one-count `j`. -/
theorem zcount_eq (m j : ℕ) :
    ((range (8 ^ m)).filter (fun k => zsumW (wordOf 8 m k) = j)).card
      = 2 ^ m * (2 * m).choose j := by
  classical
  have hcoeff : (Zgf m).coeff j
      = (((range (8 ^ m)).filter (fun k => zsumW (wordOf 8 m k) = j)).card : ℝ) := by
    rw [Zgf, Polynomial.finsetSum_coeff]
    have hterm : ∀ k ∈ range (8 ^ m),
        ((X : ℝ[X]) ^ (zsumW (wordOf 8 m k))).coeff j
          = if zsumW (wordOf 8 m k) = j then (1 : ℝ) else 0 := by
      intro k _
      rw [Polynomial.coeff_X_pow]
      by_cases h : zsumW (wordOf 8 m k) = j
      · simp [h]
      · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]
    rw [Finset.sum_congr rfl hterm, Finset.card_filter]
    push_cast
    rfl
  have hval : (Zgf m).coeff j = (2 : ℝ) ^ m * ((2 * m).choose j : ℝ) := by
    rw [Zgf_eq, Polynomial.coeff_C_mul, add_comm (1 : ℝ[X]) X,
      Polynomial.coeff_X_add_one_pow]
  rw [hcoeff] at hval
  exact_mod_cast hval


/-! ### Window one-counts of the sorted-block witness -/

/-- The "sorted" two-bit table: digit `d` spells `00`, `10`, `11` as `d` crosses `2` and `6`. -/
def sortedTable (r d : ℕ) : ℕ :=
  if r % 2 = 0 then (if d < 2 then 0 else 1) else (if d < 6 then 0 else 1)

theorem winOnes_eq_sum (g : ℕ → ℕ → ℕ) (q L r : ℕ) (v : List ℕ) :
    winOnes g q L r v
      = ∑ i ∈ range L, (if g ((r + i) % q) (v.getD ((r + i) / q) 0) = 1 then 1 else 0) := by
  rw [winOnes, Finset.card_filter]

/-- Summing over `range (2 * a)` two at a time. -/
theorem sum_range_two_mul (f : ℕ → ℕ) (a : ℕ) :
    ∑ i ∈ range (2 * a), f i = ∑ t ∈ range a, (f (2 * t) + f (2 * t + 1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h : 2 * (a + 1) = (2 * a + 1) + 1 := by ring
      rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- `zsumW` as an indexed sum. -/
theorem zsumW_eq_sum (v : List ℕ) :
    zsumW v = ∑ t ∈ range v.length, zdig (v.getD t 0) := by
  induction v with
  | nil => simp [zsumW]
  | cons d w ih =>
      have hz : zsumW (d :: w) = zdig d + zsumW w := by
        simp [zsumW]
      rw [hz, ih]
      simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      have hstep : ∀ t, ((d :: w).getD (t + 1) 0) = w.getD t 0 := by
        intro t; simp [List.getD]
      simp only [hstep]
      have h0 : ((d :: w).getD 0 0) = d := by simp [List.getD]
      rw [h0]
      ring

/-- The one-count contributed by the leading bit of the block spelled by `d`. -/
theorem sortedTable_zero (d : ℕ) : (if sortedTable 0 d = 1 then 1 else 0)
    = (if d < 2 then 0 else 1) := by
  unfold sortedTable
  by_cases h : d < 2 <;> simp [h]

theorem sortedTable_one (d : ℕ) : (if sortedTable 1 d = 1 then 1 else 0)
    = (if d < 6 then 0 else 1) := by
  unfold sortedTable
  by_cases h : d < 6 <;> simp [h]

theorem zdig_eq (d : ℕ) : zdig d = (if d < 2 then 0 else 1) + (if d < 6 then 0 else 1) := by
  unfold zdig
  have h1 : (if 2 ≤ d then 1 else 0) = (if d < 2 then 0 else 1) := by
    by_cases h : 2 ≤ d
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  have h2 : (if 6 ≤ d then 1 else 0) = (if d < 6 then 0 else 1) := by
    by_cases h : 6 ≤ d
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]
  rw [h1, h2]


/-- The window one-count of an ODD-length window at even offset: whole blocks then one edge bit. -/
theorem winOnes_sorted_zero_odd (a : ℕ) (v : List ℕ) :
    winOnes sortedTable 2 (2 * a + 1) 0 v
      = (∑ t ∈ range a, zdig (v.getD t 0)) + (if v.getD a 0 < 2 then 0 else 1) := by
  rw [winOnes_eq_sum, Finset.sum_range_succ, sum_range_two_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    have e1 : (0 + 2 * t) % 2 = 0 := by omega
    have e2 : (0 + 2 * t) / 2 = t := by omega
    have e3 : (0 + (2 * t + 1)) % 2 = 1 := by omega
    have e4 : (0 + (2 * t + 1)) / 2 = t := by omega
    rw [e1, e2, e3, e4, sortedTable_zero, sortedTable_one, zdig_eq]
  · have e1 : (0 + 2 * a) % 2 = 0 := by omega
    have e2 : (0 + 2 * a) / 2 = a := by omega
    rw [e1, e2, sortedTable_zero]

/-- The window one-count of an ODD-length window at odd offset: one edge bit then whole blocks. -/
theorem winOnes_sorted_one_odd (a : ℕ) (v : List ℕ) :
    winOnes sortedTable 2 (2 * a + 1) 1 v
      = (if v.getD 0 0 < 6 then 0 else 1) + ∑ t ∈ range a, zdig (v.getD (t + 1) 0) := by
  rw [winOnes_eq_sum, Finset.sum_range_succ']
  have hmain : ∑ i ∈ range (2 * a),
      (if sortedTable ((1 + (i + 1)) % 2) (v.getD ((1 + (i + 1)) / 2) 0) = 1 then 1 else 0)
      = ∑ t ∈ range a, zdig (v.getD (t + 1) 0) := by
    rw [sum_range_two_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have e1 : (1 + (2 * t + 1)) % 2 = 0 := by omega
    have e2 : (1 + (2 * t + 1)) / 2 = t + 1 := by omega
    have e3 : (1 + (2 * t + 1 + 1)) % 2 = 1 := by omega
    have e4 : (1 + (2 * t + 1 + 1)) / 2 = t + 1 := by omega
    rw [e1, e2, e3, e4, sortedTable_zero, sortedTable_one, zdig_eq]
  rw [hmain]
  have e5 : (1 + 0) % 2 = 1 := by omega
  have e6 : (1 + 0) / 2 = 0 := by omega
  rw [e5, e6, sortedTable_one]
  ring


/-! ### Generating functions of the two offsets -/

/-- The generating function of the length-`L` window one-count at offset `r`, over all base-eight
words of length `S`. -/
noncomputable def Wgf (r L S : ℕ) : ℝ[X] :=
  ∑ k ∈ range (8 ^ S), X ^ (winOnes sortedTable 2 L r (wordOf 8 S k))

theorem edge_zero_gf : (∑ d ∈ range 8, (X : ℝ[X]) ^ (if d < 2 then 0 else 1)) = 2 + 6 * X := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem edge_one_gf : (∑ d ∈ range 8, (X : ℝ[X]) ^ (if d < 6 then 0 else 1)) = 6 + 2 * X := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Even offset: whole blocks then one edge bit — split off the LAST digit. -/
theorem Wgf_zero_odd (a : ℕ) : Wgf 0 (2 * a + 1) (a + 1) = Zgf a * (2 + 6 * X) := by
  classical
  have hR : Zgf a * (2 + 6 * (X : ℝ[X]))
      = ∑ p ∈ (range (8 ^ a)) ×ˢ (range 8),
          X ^ (zsumW (wordOf 8 a p.1) + (if p.2 < 2 then 0 else 1)) := by
    rw [← edge_zero_gf, Zgf, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ => by rw [pow_add])
  rw [hR, Wgf]
  have hpow : (8 : ℕ) ^ (a + 1) = 8 ^ a * 8 := by ring
  rw [hpow]
  refine Finset.sum_nbij' (i := fun k => (k / 8, k % 8)) (j := fun p => p.1 * 8 + p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2 ⊢
    calc p.1 * 8 + p.2 < p.1 * 8 + 8 := by omega
      _ = (p.1 + 1) * 8 := by ring
      _ ≤ 8 ^ a * 8 := Nat.mul_le_mul_right 8 (by omega)
  · intro k _
    exact Nat.div_add_mod' k 8
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h2
    have h3 : (p.1 * 8 + p.2) / 8 = p.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by norm_num : 0 < 8),
        Nat.div_eq_of_lt h2]
      omega
    have h4 : (p.1 * 8 + p.2) % 8 = p.2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h2
    exact Prod.ext h3 h4
  · intro k hk
    rw [Finset.mem_range] at hk
    have hd : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hk8 : k / 8 * 8 + k % 8 = k := Nat.div_add_mod' k 8
    have hw : wordOf 8 (a + 1) k = wordOf 8 a (k / 8) ++ [k % 8] := by
      conv_lhs => rw [← hk8]
      exact wordOf_append 8 a (k / 8) (k % 8) (by norm_num) hd
    congr 1
    rw [winOnes_sorted_zero_odd, hw]
    have hlen : (wordOf 8 a (k / 8)).length = a := length_wordOf 8 a (k / 8)
    have hpre : ∀ t ∈ range a,
        zdig ((wordOf 8 a (k / 8) ++ [k % 8]).getD t 0) = zdig ((wordOf 8 a (k / 8)).getD t 0) := by
      intro t ht
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact Finset.mem_range.mp ht)]
    have hlast : (wordOf 8 a (k / 8) ++ [k % 8]).getD a 0 = k % 8 := by
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]), hlen]
      simp
    rw [Finset.sum_congr rfl hpre, hlast, zsumW_eq_sum, hlen]

/-- Odd offset: one edge bit then whole blocks — split off the FIRST digit. -/
theorem Wgf_one_odd (a : ℕ) : Wgf 1 (2 * a + 1) (a + 1) = (6 + 2 * X) * Zgf a := by
  classical
  have hR : (6 + 2 * (X : ℝ[X])) * Zgf a
      = ∑ p ∈ (range 8) ×ˢ (range (8 ^ a)),
          X ^ ((if p.1 < 6 then 0 else 1) + zsumW (wordOf 8 a p.2)) := by
    rw [← edge_one_gf, Zgf, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add])
  rw [hR, Wgf]
  have hpow : (8 : ℕ) ^ (a + 1) = 8 * 8 ^ a := by ring
  rw [hpow]
  refine Finset.sum_nbij' (i := fun k => (k / 8 ^ a, k % 8 ^ a))
    (j := fun p => p.1 * 8 ^ a + p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ ((Nat.pow_pos (by norm_num : 0 < 8))))⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2 ⊢
    calc p.1 * 8 ^ a + p.2 < p.1 * 8 ^ a + 8 ^ a := by omega
      _ = (p.1 + 1) * 8 ^ a := by ring
      _ ≤ 8 * 8 ^ a := Nat.mul_le_mul_right _ (by omega)
  · intro k _
    exact Nat.div_add_mod' k (8 ^ a)
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h2
    have hp0 : 0 < 8 ^ a := (Nat.pow_pos (by norm_num : 0 < 8))
    have h3 : (p.1 * 8 ^ a + p.2) / 8 ^ a = p.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt h2]
      omega
    have h4 : (p.1 * 8 ^ a + p.2) % 8 ^ a = p.2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h2
    exact Prod.ext h3 h4
  · intro k hk
    rw [Finset.mem_range] at hk
    have hp0 : 0 < 8 ^ a := (Nat.pow_pos (by norm_num : 0 < 8))
    have hlt : k % 8 ^ a < 8 ^ a := Nat.mod_lt _ hp0
    have hdlt : k / 8 ^ a < 8 := Nat.div_lt_of_lt_mul (by omega)
    have hk8 : k / 8 ^ a * 8 ^ a + k % 8 ^ a = k := Nat.div_add_mod' k (8 ^ a)
    have hw : wordOf 8 (a + 1) k = (k / 8 ^ a) :: wordOf 8 a (k % 8 ^ a) := by
      conv_lhs => rw [← hk8]
      exact wordOf_cons 8 a (k % 8 ^ a) (k / 8 ^ a) (by norm_num) hlt hdlt
    congr 1
    rw [winOnes_sorted_one_odd, hw]
    have hlen : (wordOf 8 a (k % 8 ^ a)).length = a := length_wordOf 8 a (k % 8 ^ a)
    have h0 : ((k / 8 ^ a) :: wordOf 8 a (k % 8 ^ a)).getD 0 0 = k / 8 ^ a := by
      simp [List.getD]
    have hstep : ∀ t, ((k / 8 ^ a) :: wordOf 8 a (k % 8 ^ a)).getD (t + 1) 0
        = (wordOf 8 a (k % 8 ^ a)).getD t 0 := by
      intro t; simp [List.getD]
    rw [h0]
    simp only [hstep]
    rw [zsumW_eq_sum, hlen]


/-! ### The odd lengths are exactly abelian -/

theorem coeff_Wgf (r L S j : ℕ) :
    (Wgf r L S).coeff j
      = ∑ k ∈ range (8 ^ S),
          (if winOnes sortedTable 2 L r (wordOf 8 S k) = j then (1 : ℝ) else 0) := by
  classical
  rw [Wgf, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Polynomial.coeff_X_pow]
  by_cases h : winOnes sortedTable 2 L r (wordOf 8 S k) = j
  · simp [h]
  · rw [ite_eq_right (fun hc => h hc.symm), ite_eq_right h]

theorem blockFreq_sorted (S L j : ℕ) :
    blockFreq sortedTable 2 8 S L j
      = ((Wgf 0 L S).coeff j + (Wgf 1 L S).coeff j) / (2 * 8 ^ S) := by
  classical
  rw [blockFreq]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, coeff_Wgf, coeff_Wgf]

/-- **Every odd length is abelian** for the sorted-block witness. -/
theorem blockFreq_sorted_odd (a j : ℕ) :
    blockFreq sortedTable 2 8 (a + 1) (2 * a + 1) j
      = ((2 * a + 1).choose j : ℝ) / 2 ^ (2 * a + 1) := by
  rw [blockFreq_sorted, Wgf_zero_odd, Wgf_one_odd]
  have hsum : Zgf a * (2 + 6 * X) + (6 + 2 * X) * Zgf a
      = C ((8 : ℝ) * 2 ^ a) * (1 + X) ^ (2 * a + 1) := by
    rw [Zgf_eq, show 2 * a + 1 = 2 * a + 1 from rfl, pow_succ, C_mul]
    rw [show (C (8 : ℝ) : ℝ[X]) = 8 from Polynomial.C_ofNat 8]
    ring
  rw [← Polynomial.coeff_add, hsum, Polynomial.coeff_C_mul, add_comm (1 : ℝ[X]) X,
    Polynomial.coeff_X_add_one_pow]
  have h8 : ((8 : ℝ) ^ a) = 2 ^ (2 * a) * 2 ^ a := by
    rw [← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    congr 1
    ring
  rw [show (8 : ℝ) ^ (a + 1) = 8 * 8 ^ a from pow_succ' 8 a, h8,
    show (2 : ℝ) ^ (2 * a + 1) = 2 * 2 ^ (2 * a) from by rw [pow_succ]; ring]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring


/-- **Every odd length is abelian.** -/
theorem isAbelianAt_sorted_odd (c : ℕ → ℕ) (hcB : ∀ m, c m < 8) (hc : IsNormalSequence 8 c)
    (a : ℕ) : IsAbelianAt (blockSeq sortedTable c 2) (2 * a + 1) :=
  (isAbelianAt_blockSeq_iff sortedTable c (by norm_num) (by norm_num) hcB hc
    (2 * a + 1) (a + 1) (by omega)).mpr (fun j _ => blockFreq_sorted_odd a j)


/-! ### The even lengths are never abelian -/

theorem winOnes_sorted_zero_even (a : ℕ) (v : List ℕ) :
    winOnes sortedTable 2 (2 * a) 0 v = ∑ t ∈ range a, zdig (v.getD t 0) := by
  rw [winOnes_eq_sum, sum_range_two_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have e1 : (0 + 2 * t) % 2 = 0 := by omega
  have e2 : (0 + 2 * t) / 2 = t := by omega
  have e3 : (0 + (2 * t + 1)) % 2 = 1 := by omega
  have e4 : (0 + (2 * t + 1)) / 2 = t := by omega
  rw [e1, e2, e3, e4, sortedTable_zero, sortedTable_one, zdig_eq]

/-- An even-length window at odd offset is one edge bit followed by an odd-length window at
even offset. -/
theorem winOnes_sorted_one_even (b d : ℕ) (w : List ℕ) :
    winOnes sortedTable 2 (2 * (b + 1)) 1 (d :: w)
      = (if d < 6 then 0 else 1) + winOnes sortedTable 2 (2 * b + 1) 0 w := by
  rw [winOnes_eq_sum, winOnes_eq_sum, show 2 * (b + 1) = (2 * b + 1) + 1 by ring,
    Finset.sum_range_succ']
  have hterm : ∀ i ∈ range (2 * b + 1),
      (if sortedTable ((1 + (i + 1)) % 2) ((d :: w).getD ((1 + (i + 1)) / 2) 0) = 1
        then 1 else 0)
        = (if sortedTable ((0 + i) % 2) (w.getD ((0 + i) / 2) 0) = 1 then 1 else 0) := by
    intro i _
    have e1 : (1 + (i + 1)) % 2 = (0 + i) % 2 := by omega
    have e2 : (1 + (i + 1)) / 2 = (0 + i) / 2 + 1 := by omega
    have e3 : ((d :: w).getD ((0 + i) / 2 + 1) 0) = w.getD ((0 + i) / 2) 0 := by
      simp [List.getD]
    rw [e1, e2, e3]
  rw [Finset.sum_congr rfl hterm]
  have e5 : (1 + 0) % 2 = 1 := by omega
  have e6 : (1 + 0) / 2 = 0 := by omega
  rw [e5, e6]
  have h0 : ((d :: w).getD 0 0) = d := by simp [List.getD]
  rw [h0, sortedTable_one]
  ring

theorem Wgf_zero_even (b : ℕ) : Wgf 0 (2 * (b + 1)) (b + 2) = Zgf (b + 1) * 8 := by
  classical
  have hR : Zgf (b + 1) * (8 : ℝ[X])
      = ∑ p ∈ (range (8 ^ (b + 1))) ×ˢ (range 8), X ^ (zsumW (wordOf 8 (b + 1) p.1)) := by
    rw [Zgf, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hR, Wgf]
  have hpow : (8 : ℕ) ^ (b + 2) = 8 ^ (b + 1) * 8 := by ring
  rw [hpow]
  refine Finset.sum_nbij' (i := fun k => (k / 8, k % 8)) (j := fun p => p.1 * 8 + p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2 ⊢
    calc p.1 * 8 + p.2 < p.1 * 8 + 8 := by omega
      _ = (p.1 + 1) * 8 := by ring
      _ ≤ 8 ^ (b + 1) * 8 := Nat.mul_le_mul_right 8 (by omega)
  · intro k _
    exact Nat.div_add_mod' k 8
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h2
    have h3 : (p.1 * 8 + p.2) / 8 = p.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by norm_num : 0 < 8),
        Nat.div_eq_of_lt h2]
      omega
    have h4 : (p.1 * 8 + p.2) % 8 = p.2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h2
    exact Prod.ext h3 h4
  · intro k hk
    rw [Finset.mem_range] at hk
    have hd : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have hk8 : k / 8 * 8 + k % 8 = k := Nat.div_add_mod' k 8
    have hw : wordOf 8 (b + 2) k = wordOf 8 (b + 1) (k / 8) ++ [k % 8] := by
      conv_lhs => rw [← hk8]
      exact wordOf_append 8 (b + 1) (k / 8) (k % 8) (by norm_num) hd
    congr 1
    rw [winOnes_sorted_zero_even, hw]
    have hlen : (wordOf 8 (b + 1) (k / 8)).length = b + 1 := length_wordOf 8 (b + 1) (k / 8)
    have hpre : ∀ t ∈ range (b + 1),
        zdig ((wordOf 8 (b + 1) (k / 8) ++ [k % 8]).getD t 0)
          = zdig ((wordOf 8 (b + 1) (k / 8)).getD t 0) := by
      intro t ht
      rw [List.getD_append _ _ _ _ (by rw [hlen]; exact Finset.mem_range.mp ht)]
    rw [Finset.sum_congr rfl hpre, zsumW_eq_sum, hlen]

theorem Wgf_one_even (b : ℕ) :
    Wgf 1 (2 * (b + 1)) (b + 2) = (6 + 2 * X) * Wgf 0 (2 * b + 1) (b + 1) := by
  classical
  have hR : (6 + 2 * (X : ℝ[X])) * Wgf 0 (2 * b + 1) (b + 1)
      = ∑ p ∈ (range 8) ×ˢ (range (8 ^ (b + 1))),
          X ^ ((if p.1 < 6 then 0 else 1)
            + winOnes sortedTable 2 (2 * b + 1) 0 (wordOf 8 (b + 1) p.2)) := by
    rw [← edge_one_gf, Wgf, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => by rw [pow_add])
  rw [hR, Wgf]
  have hpow : (8 : ℕ) ^ (b + 2) = 8 * 8 ^ (b + 1) := by ring
  rw [hpow]
  refine Finset.sum_nbij' (i := fun k => (k / 8 ^ (b + 1), k % 8 ^ (b + 1)))
    (j := fun p => p.1 * 8 ^ (b + 1) + p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega)),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by norm_num : 0 < 8)))⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h1 h2 ⊢
    calc p.1 * 8 ^ (b + 1) + p.2 < p.1 * 8 ^ (b + 1) + 8 ^ (b + 1) := by omega
      _ = (p.1 + 1) * 8 ^ (b + 1) := by ring
      _ ≤ 8 * 8 ^ (b + 1) := Nat.mul_le_mul_right _ (by omega)
  · intro k _
    exact Nat.div_add_mod' k (8 ^ (b + 1))
  · intro p hp
    obtain ⟨-, h2⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at h2
    have hp0 : 0 < 8 ^ (b + 1) := Nat.pow_pos (by norm_num : 0 < 8)
    have h3 : (p.1 * 8 ^ (b + 1) + p.2) / 8 ^ (b + 1) = p.1 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt h2]
      omega
    have h4 : (p.1 * 8 ^ (b + 1) + p.2) % 8 ^ (b + 1) = p.2 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h2
    exact Prod.ext h3 h4
  · intro k hk
    rw [Finset.mem_range] at hk
    have hp0 : 0 < 8 ^ (b + 1) := Nat.pow_pos (by norm_num : 0 < 8)
    have hlt : k % 8 ^ (b + 1) < 8 ^ (b + 1) := Nat.mod_lt _ hp0
    have hdlt : k / 8 ^ (b + 1) < 8 := Nat.div_lt_of_lt_mul (by omega)
    have hk8 : k / 8 ^ (b + 1) * 8 ^ (b + 1) + k % 8 ^ (b + 1) = k :=
      Nat.div_add_mod' k (8 ^ (b + 1))
    have hw : wordOf 8 (b + 2) k
        = (k / 8 ^ (b + 1)) :: wordOf 8 (b + 1) (k % 8 ^ (b + 1)) := by
      conv_lhs => rw [← hk8]
      exact wordOf_cons 8 (b + 1) (k % 8 ^ (b + 1)) (k / 8 ^ (b + 1)) (by norm_num) hlt hdlt
    congr 1
    rw [hw, winOnes_sorted_one_even]


theorem coeff_zero_Zgf (m : ℕ) : (Zgf m).coeff 0 = (2 : ℝ) ^ m := by
  rw [Zgf_eq, Polynomial.coeff_C_mul, add_comm (1 : ℝ[X]) X, Polynomial.coeff_X_add_one_pow]
  simp

/-- **No even length is abelian**: the weight-zero frequency is `7/(32·4^b)` where
`C(2b+2,0)/2^{2b+2} = 8/(32·4^b)`. -/
theorem blockFreq_sorted_even_ne (b : ℕ) :
    blockFreq sortedTable 2 8 (b + 2) (2 * (b + 1)) 0
      ≠ (((2 * (b + 1)).choose 0 : ℝ)) / 2 ^ (2 * (b + 1)) := by
  rw [blockFreq_sorted, Wgf_zero_even, Wgf_one_even, Wgf_zero_odd,
    Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
    coeff_zero_Zgf, coeff_zero_Zgf]
  have c8 : ((8 : ℝ[X])).coeff 0 = 8 := by simp
  have c26 : ((2 + 6 * X : ℝ[X])).coeff 0 = 2 := by simp
  have c62 : ((6 + 2 * X : ℝ[X])).coeff 0 = 6 := by simp
  rw [c8, c26, c62, Nat.choose_zero_right]
  have hA : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have h8b : ((8 : ℝ)) ^ b = ((2 : ℝ) ^ b) ^ 3 := by
    rw [← pow_mul, mul_comm b 3, pow_mul]
    norm_num
  have hden : ((8 : ℝ)) ^ (b + 2) = 64 * ((2 : ℝ) ^ b) ^ 3 := by
    rw [pow_add, h8b]; norm_num; ring
  have hnum : ((2 : ℝ)) ^ (b + 1) = 2 * (2 : ℝ) ^ b := by rw [pow_succ]; ring
  have htgt : ((2 : ℝ)) ^ (2 * (b + 1)) = 4 * ((2 : ℝ) ^ b) ^ 2 := by
    rw [show 2 * (b + 1) = b * 2 + 2 by ring, pow_add, pow_mul]
    norm_num
    ring
  rw [hden, hnum, htgt]
  intro h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hA3 : (0 : ℝ) < ((2 : ℝ) ^ b) ^ 3 := by positivity
  push_cast at h
  nlinarith [hA3, h]

/-- **No even length is abelian** for the sorted-block witness. -/
theorem not_isAbelianAt_sorted_even (c : ℕ → ℕ) (hcB : ∀ m, c m < 8)
    (hc : IsNormalSequence 8 c) (b : ℕ) :
    ¬ IsAbelianAt (blockSeq sortedTable c 2) (2 * (b + 1)) := by
  intro h
  have hk := (isAbelianAt_blockSeq_iff sortedTable c (by norm_num) (by norm_num) hcB hc
    (2 * (b + 1)) (b + 2) (by omega)).mp h 0 (Nat.zero_le _)
  exact blockFreq_sorted_even_ne b hk


/-! ### The headline of this file -/

theorem blockSeq_sortedTable_lt_two (c : ℕ → ℕ) (n : ℕ) : blockSeq sortedTable c 2 n < 2 := by
  unfold blockSeq sortedTable
  split <;> split <;> norm_num

/-- **An INFINITE exact window set.**  Some binary sequence is abelian exactly at the odd
window lengths.  This is a nontrivial instance of `c4_realizable_of_mem_one` that no periodic
sequence can provide (a period-`D` sequence is abelian at no length `≥ D`). -/
theorem c4_realizable_odd :
    ∃ s : ℕ → ℕ, (∀ m, s m < 2) ∧ ∀ L : ℕ, 1 ≤ L → (IsAbelianAt s L ↔ Odd L) := by
  set c := digitOf 8 (Int.fract NormalNumbers.G4.Sched.fullRealW) with hcdef
  have hc8 : ∀ m, c m < 8 := fun m => digitOf_lt 8 (by norm_num) _ m
  have hc : IsNormalSequence 8 c := by
    have h := NormalNumbers.G4.Sched.isNormal_two_pow_fullRealW 3 (by norm_num)
    norm_num [IsNormal] at h
    exact h
  refine ⟨blockSeq sortedTable c 2, blockSeq_sortedTable_lt_two c, fun L hL => ?_⟩
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨b, hb⟩ := hodd
    have hb1 : ∃ b', L = 2 * (b' + 1) := ⟨b - 1, by omega⟩
    obtain ⟨b', rfl⟩ := hb1
    exact not_isAbelianAt_sorted_even c hc8 hc b' h
  · intro hodd
    obtain ⟨a, rfl⟩ := hodd
    have : 2 * a + 1 = 2 * a + 1 := rfl
    exact isAbelianAt_sorted_odd c hc8 hc a

end NormalNumbers.Abelian
