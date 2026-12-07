/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.SixInsufficient
import NormalNumbers.SqrtTwoRoutes.PowThreeCells
import NormalNumbers.SqrtTwoRoutes.TripleCountFive

/-!
# Six translate streams do not suffice, with an irrational witness

An upgrade of `SixInsufficient`: with the period
word `B` (`P = 2288` bits) and its rotation `C = 2^1808 B mod (2^P - 1)`, put
`x = blockReal P (sel IsPow2 B C)` (block `k` is `C` when `k` is a power of two, else `B`).

* `x_irrational`: `sel_irrational_p`, since `B ≠ C`.
* `stream_block`: every stream `m x + j/15` (`m ≤ 5`, `j ≤ 8`) is the block real with blocks
  `m W + j (Q/15)`, `W ∈ {B, C}`: no carries and integer part `0`, since `B < 2^2284`.
* `ones_blocks`: over `k` complete blocks the ones count is `k · pc (m B + j Q/15)`, because the
  rotation `C` has the same popcount per stream (`pc_ok`, kernel check).
* `missing`: `x` never shows `010`, `3x` never shows `000`, `5x` never shows `101`; every triple
  lies in two adjacent blocks (`dg_two`, `tv_two`), and all four block pairs are checked
  (`triple_ok`, kernel check).
* `six_insufficient_irrational`: an IRRATIONAL `x` such that the nine streams `x, 3x, 5x,
  x + j/15 (j = 1, 2, 4, 8), 3x + 1/15, 3x + 2/15` are within `N/215` of `N/2` at every multiple
  of `P`, while no member of `x, 3x, 5x` has all eight triples recurrent.

No graph or cell argument is used: the missing triples are read off directly.  Nothing about
`√2`.
-/

namespace NormalNumbers.SqrtTwoRoutes.IrrationalSix

open NormalNumbers TriplePin OnesTransfer UniversalEscapeWord TranslateRecurrence PeriodicSound
  DiophantineControl PowThreeCells SixInsufficient

/-- The rotated period word. -/
@[irreducible] def C : ℕ := B * 2 ^ 1808 % Q

/-- The block of stream `(m, j)` over the word `W`. -/
def wd (m j W : ℕ) : ℕ := m * W + j * (Q / 15)

/-- The selector blocks. -/
noncomputable def blocks : ℕ → ℕ := sel IsPow2 B C

/-- The irrational witness. -/
noncomputable def x : ℝ := blockReal P blocks

theorem hP : 1 ≤ P := by unfold P; decide

theorem bound_BC : ∀ m ≤ 5, ∀ j ≤ 8, wd m j B + 2 ≤ 2 ^ P ∧ wd m j C + 2 ≤ 2 ^ P := by
  unfold wd C Q P B; decide +kernel

theorem B_ne_C : B ≠ C := by
  intro h
  have : decide (B = C) = true := by rw [decide_eq_true_eq]; exact h
  revert this
  unfold C Q P B; decide +kernel

theorem blocks_mem (k : ℕ) : blocks k = B ∨ blocks k = C := sel_cases _ _ _ k

theorem bound_blocks {m j : ℕ} (hm : m ≤ 5) (hj : j ≤ 8) (k : ℕ) :
    wd m j (blocks k) + 2 ≤ 2 ^ P := by
  rcases blocks_mem k with h | h <;> rw [h]
  · exact (bound_BC m hm j hj).1
  · exact (bound_BC m hm j hj).2

theorem x_irrational : Irrational x := by
  have hb := bound_BC 1 (by norm_num) 0 (by norm_num)
  simp only [wd, one_mul, zero_mul, add_zero] at hb
  exact sel_irrational_p hP pow2_aperiodic B_ne_C hb.1 hb.2

/-! ## Streams are block reals -/

theorem Q_real : (Q : ℝ) = 2 ^ P - 1 := by
  have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  unfold Q; push_cast [this]; ring

theorem stream_block {m j : ℕ} (_hm : m ≤ 5) (_hj : j ≤ 8) :
    stream m j x = blockReal P (fun k => wd m j (blocks k)) := by
  have hb : ∀ k, blocks k + 2 ≤ 2 ^ P := fun k => by
    have := bound_blocks (m := 1) (j := 0) (by norm_num) (by norm_num) k
    simpa [wd] using this
  have h15 : ((Q / 15 : ℕ) : ℝ) = Q / 15 := by
    rw [eq_div_iff (by norm_num)]; exact_mod_cast Q_dvd
  have hQ1 := two_pow_gt_one (p := P) hP
  unfold stream x blockReal wd
  have e : ∀ k : ℕ, (((m * blocks k + j * (Q / 15) : ℕ) : ℝ)) / (2 ^ P) ^ (k + 1) =
      (m : ℝ) * ((blocks k : ℝ) / (2 ^ P) ^ (k + 1)) +
        ((j : ℝ) * ((Q / 15 : ℕ) : ℝ)) / (2 ^ P) ^ (k + 1) := fun k => by
    push_cast; ring
  simp_rw [e]
  rw [((summable_block hP hb).mul_left _).tsum_add (summable_geom_c hP _), tsum_mul_left,
    tsum_geom_c hP, h15, Q_real]
  have hne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith
  field_simp

/-! ## Digits and counts -/

/-- Ones of a `P`-bit block. -/
def pc (W : ℕ) : ℕ := ∑ r ∈ Finset.range P, W / 2 ^ (P - 1 - r) % 2

theorem pc_ok : chosen.all (fun p => decide (pc (wd p.1 p.2 B) = pc (wd p.1 p.2 C)) &&
    decide (215 * ((2 * (pc (wd p.1 p.2 B) : ℤ)) - P).natAbs ≤ 2 * P)) = true := by
  unfold chosen pc wd C Q P B; decide +kernel

theorem chosen_le {p : ℕ × ℕ} (hp : p ∈ chosen) : p.1 ≤ 5 ∧ p.2 ≤ 8 := by
  unfold chosen at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num

theorem ones_blocks {m j : ℕ} (hm : m ≤ 5) (hj : j ≤ 8) (k : ℕ) :
    (onesCount (stream m j x) (P * k) : ℤ) =
      ∑ n ∈ Finset.range k, (pc (wd m j (blocks n)) : ℤ) := by
  rw [HexSixNine.onesCount_int, stream_block hm hj]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show P * (k + 1) = P * k + P by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    unfold pc
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [dg_blockReal hP (bound_blocks hm hj) k r (Finset.mem_range.1 hr)]

/-! ## Missing triples -/

theorem dg_two {D : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ P) (k s : ℕ) (hs : s < 2 * P) :
    dg (blockReal P D) (P * k + s) = (2 ^ P * D k + D (k + 1)) / 2 ^ (2 * P - 1 - s) % 2 := by
  have hpos : 0 < 2 ^ P := Nat.two_pow_pos P
  have hk1 : D (k + 1) < 2 ^ P := by have := hD (k + 1); omega
  rcases Nat.lt_or_ge s P with h | h
  · rw [dg_blockReal hP hD k s h]
    rw [show 2 * P - 1 - s = P + (P - 1 - s) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div hpos, Nat.div_eq_of_lt hk1, add_zero]
  · rw [show P * k + s = P * (k + 1) + (s - P) by ring_nf; omega,
      dg_blockReal hP hD (k + 1) (s - P) (by omega)]
    set e := 2 * P - 1 - s
    have he : P - 1 - (s - P) = e := by omega
    rw [he, show 2 ^ P = 2 ^ e * 2 ^ (P - e) by rw [← pow_add]; congr 1; omega, mul_assoc,
      Nat.mul_add_div (Nat.two_pow_pos e), Nat.add_mod]
    have hev : 2 ^ (P - e) * D k % 2 = 0 := by
      rw [show P - e = (P - e - 1) + 1 by omega, pow_succ]
      simp [Nat.mul_mod, Nat.mul_comm]
    rw [hev, zero_add, Nat.mod_mod]

theorem tv_eq (Z e : ℕ) :
    4 * (Z / 2 ^ (e + 2) % 2) + 2 * (Z / 2 ^ (e + 1) % 2) + Z / 2 ^ e % 2 = Z / 2 ^ e % 8 := by
  rw [pow_succ, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem tv_two' {D : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ P) (k r : ℕ) (hr : r < P) :
    4 * dg (blockReal P D) (P * k + r) + 2 * dg (blockReal P D) (P * k + r + 1) +
      dg (blockReal P D) (P * k + r + 2) =
        (2 ^ P * D k + D (k + 1)) / 2 ^ (2 * P - 3 - r) % 8 := by
  have hP2 : 3 ≤ P := by unfold P; decide
  rw [show P * k + r + 1 = P * k + (r + 1) by ring, show P * k + r + 2 = P * k + (r + 2) by ring,
    dg_two hD k r (by omega), dg_two hD k (r + 1) (by omega),
    dg_two hD k (r + 2) (by omega)]
  have := tv_eq (2 ^ P * D k + D (k + 1)) (2 * P - 3 - r)
  rw [show 2 * P - 3 - r + 2 = 2 * P - 1 - r by omega,
    show 2 * P - 3 - r + 1 = 2 * P - 1 - (r + 1) by omega] at this
  rw [show 2 * P - 1 - (r + 2) = 2 * P - 3 - r by omega]
  exact this

theorem tv_two {D : ℕ → ℕ} (hD : ∀ k, D k + 2 ≤ 2 ^ P) (n : ℕ) :
    4 * dg (blockReal P D) n + 2 * dg (blockReal P D) (n + 1) + dg (blockReal P D) (n + 2) =
      (2 ^ P * D (n / P) + D (n / P + 1)) / 2 ^ (2 * P - 3 - n % P) % 8 := by
  have hr := Nat.mod_lt n (by unfold P; decide : 0 < P)
  have hn : P * (n / P) + n % P = n := Nat.div_add_mod n P
  have := tv_two' hD (n / P) (n % P) hr
  rw [hn] at this
  exact this

/-- Kernel check: member `m` misses triple value `t` over all block pairs and offsets. -/
def tripleMissing (m t : ℕ) : Bool :=
  (List.range P).all fun r => [B, C].all fun W => [B, C].all fun W' =>
    (2 ^ P * wd m 0 W + wd m 0 W') / 2 ^ (2 * P - 3 - r) % 8 != t

theorem triple_ok :
    (tripleMissing 1 2 && tripleMissing 3 0 && tripleMissing 5 5) = true := by
  unfold tripleMissing wd C Q P B; decide +kernel

theorem missing {m t : ℕ} (hm : m ≤ 5) (ht : t < 8) (h : tripleMissing m t = true) (n : ℕ) :
    ¬ OccursAt 2 (stream m 0 x) (DepthOneKeys.word3 t) n := by
  intro hocc
  unfold DepthOneKeys.word3 at hocc
  rw [TripleCountFive.occursAt_triple_iff] at hocc
  obtain ⟨h1, h2, h3⟩ := hocc
  have hv := tv_two (D := fun k => wd m 0 (blocks k)) (bound_blocks hm (by norm_num)) n
  rw [← stream_block hm (by norm_num), h1, h2, h3] at hv
  have hmemW : ∀ k, blocks k ∈ [B, C] := fun k => by
    rcases blocks_mem k with h | h <;> simp [h]
  have a1 := List.all_eq_true.mp h (n % P) (List.mem_range.2 (Nat.mod_lt _ (by unfold P; decide)))
  have a2 := List.all_eq_true.mp a1 _ (hmemW (n / P))
  have a3 := List.all_eq_true.mp a2 _ (hmemW (n / P + 1))
  rw [← hv] at a3
  simp only [bne_iff_ne, ne_eq] at a3
  omega

theorem not_member_x :
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) := by
  have hok := triple_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨t1, t3⟩, t5⟩ := hok
  have e1 : stream 1 0 x = x := by simp [stream]
  have e3 : stream 3 0 x = 3 * x := by simp [stream]
  have e5 : stream 5 0 x = 5 * x := by simp [stream]
  rintro (h | h | h)
  · obtain ⟨n, -, hn⟩ := h 2 (by norm_num) 0
    rw [← e1] at hn
    exact missing (by norm_num) (by norm_num) t1 n hn
  · obtain ⟨n, -, hn⟩ := h 0 (by norm_num) 0
    rw [← e3] at hn
    exact missing (by norm_num) (by norm_num) t3 n hn
  · obtain ⟨n, -, hn⟩ := h 5 (by norm_num) 0
    rw [← e5] at hn
    exact missing (by norm_num) (by norm_num) t5 n hn

/-- **Nonimplication with an irrational witness.**  The plain trio and six translate streams,
balanced within `N/215` at arbitrarily large `N`, do not force a fully recurrent member, even
for irrational `x`. -/
theorem six_insufficient_irrational : ∃ x : ℝ, Irrational x ∧
    (∀ L : ℕ, ∃ N ≥ L, ∀ p ∈ chosen,
      |(onesCount (stream p.1 p.2 x) N : ℝ) - N / 2| ≤ N / 215) ∧
    ¬ ((∀ t < 8, Rec3 x t) ∨ (∀ t < 8, Rec3 (3 * x) t) ∨ ∀ t < 8, Rec3 (5 * x) t) := by
  refine ⟨x, x_irrational, fun L => ⟨P * L, ?_, fun p hp => ?_⟩, not_member_x⟩
  · have : 1 ≤ P := hP
    nlinarith
  · obtain ⟨hm, hj⟩ := chosen_le hp
    have hc := List.all_eq_true.mp pc_ok p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨heq, hbal⟩ := hc
    set c : ℤ := (pc (wd p.1 p.2 B) : ℤ)
    have hsum : ∑ n ∈ Finset.range L, (pc (wd p.1 p.2 (blocks n)) : ℤ) = L * c := by
      rw [Finset.sum_congr rfl fun n _ => show (pc (wd p.1 p.2 (blocks n)) : ℤ) = c by
        rcases blocks_mem n with h | h <;> rw [h]; rw [← heq]]
      simp
    have hb := ones_blocks hm hj L
    rw [hsum] at hb
    have hcz : (215 : ℤ) * |2 * c - P| ≤ 2 * P := by
      have h1 : ((215 * (2 * c - P).natAbs : ℕ) : ℤ) ≤ ((2 * P : ℕ) : ℤ) := by
        exact_mod_cast hbal
      push_cast at h1
      exact h1
    have hr : (215 : ℝ) * |2 * (c : ℝ) - P| ≤ 2 * P := by exact_mod_cast hcz
    have hbr : (onesCount (stream p.1 p.2 x) (P * L) : ℝ) = L * c := by
      have h2 : ((onesCount (stream p.1 p.2 x) (P * L) : ℤ) : ℝ) = (((L : ℤ) * c : ℤ) : ℝ) := by
        rw [hb]
      push_cast at h2
      exact h2
    rw [hbr]
    push_cast
    have hL : (0 : ℝ) ≤ L := by positivity
    rw [show (L : ℝ) * c - P * L / 2 = L * (2 * c - P) / 2 by ring, abs_div, abs_mul,
      abs_of_nonneg hL, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hr hL
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [abs_nonneg (2 * (c : ℝ) - P)]

end NormalNumbers.SqrtTwoRoutes.IrrationalSix
