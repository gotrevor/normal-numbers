/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjecturePoolTwistHistory
import NormalNumbers.ConjecturePoolErdosTwists

/-!
# Uniformity is free: Half-Atom as a statement about finite residues

Companion to `docs/conjecture-pool/strips.md`, E7.1 (category principle) and E7.4.
`TwistShareLe α` lets the scale `r` and the threshold in `N` depend on the twist.  Here it is shown
equivalent to the uniform statement, in which they do not:

* `UniformTwistShareLe α`: for every `ε` there is a scale `r` such that for all large `N`, **every**
  residue `Q` prime to 3 has at most `(α + ε) #sites` near sites through row `N`.
* `twistShareLe_iff_uniform`: `TwistShareLe α ↔ UniformTwistShareLe α` for `0 ≤ α ≤ 1`.
  `halfAtom_iff_uniform` is the case `α = 1/2`.  So Half-Atom is a statement about the finite
  maxima `max_Q #nearSites Q N r` over the units modulo `3^height N`.
* `exists_pow_two_modEq`: `2` is a primitive root modulo `3^B`, in the form used: every unit is
  `a 2^k` with `1 ≤ k ≤ 2·3^(B-1)`.
* `exists_twist_of_nested_step`: nested twists from a one-step lemma with no fixed reset target.
* `small_int_share_of_uniform`, `uniform_small_int_of_halfAtom`: **Half-Atom bounds the integer twists
  uniformly in their size.**  Under Half-Atom, for every `ε` there is a scale `r` with
  `#nearSites Q T r ≤ ε #sites + T (M + r + 2)` for all large `T` and **all** integers `Q ≤ 3^M`
  prime to 3.  This is `NatTwistNoAtom` with the threshold in `T` independent of `Q`, for
  integers of `o(T)` ternary digits.

The gluing behind the equivalence: a residue `Q` with many near sites through row `T` is copied
into rows `k+1, …, k+T` of a twist `c ≡ Q 2^(-k)`; the row `k ≤ 2·3^(B₀-1)` is chosen so that `c`
extends a given twist modulo `3^B₀`, and `T` is taken so large that the `k` extra rows do not
matter.
-/

namespace NormalNumbers.ConjecturePoolDigits.TwistUniform

open TwistReset TwistZones TwistAmplify TwistAmplifySharp TwistShift TwistQuestionE TwistHistory
  Filter

/-! ### `2` is a primitive root modulo `3^B` -/

/-- Every unit modulo `3^B` is `a 2^k` for some `1 ≤ k ≤ 2·3^(B-1)`. -/
theorem exists_pow_two_modEq {a Q B : ℕ} (ha : ¬ 3 ∣ a) (hQ : ¬ 3 ∣ Q) (hB : 1 ≤ B) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 * 3^(B-1) ∧ a * 2^k ≡ Q [MOD 3^B] := by
  have hinj := ConjecturePoolErdosTwists.twistRow_injOn ha hB 1
  have hsub : (Finset.Ico 1 (1 + 2 * 3^(B-1))).image
      (fun n => ConjecturePoolErdosTwists.twistRow a n B) ⊆
      (Finset.range (3^B)).filter fun r => ¬ 3 ∣ r := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (by positivity),
      ConjecturePoolErdosTwists.not_three_dvd_twistRow ha hB n⟩
  have himg : (Finset.Ico 1 (1 + 2 * 3^(B-1))).image
      (fun n => ConjecturePoolErdosTwists.twistRow a n B) =
      (Finset.range (3^B)).filter fun r => ¬ 3 ∣ r := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, ConjecturePoolErdosTwists.card_units_range B hB,
      Nat.card_Ico]
    omega
  have hmem : Q % 3^B ∈ (Finset.range (3^B)).filter fun r => ¬ 3 ∣ r := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), fun h => hQ ?_⟩
    have h3 : 3 ∣ 3^B := dvd_pow_self 3 (by omega)
    exact (Nat.dvd_mod_iff h3).mp h
  rw [← himg] at hmem
  obtain ⟨k, hk, hkQ⟩ := Finset.mem_image.1 hmem
  rw [Finset.mem_Ico] at hk
  exact ⟨k, hk.1, by omega, hkQ⟩

/-! ### Nested twists from a one-step lemma -/

private abbrev GoodU (s : ℕ × ℕ) : Prop := ¬ 3 ∣ s.2 ∧ 1 ≤ height s.1

private abbrev NextU (g : ℝ) (i : ℕ) (a b : ℕ × ℕ) : Prop :=
  height a.1 < height b.1 ∧ b.2 ≡ a.2 [MOD 3^height a.1] ∧ b.2 < 3^height b.1 ∧
  g * ((sites 2 3 b.1 Set.univ).card : ℝ) < ((nearSites b.2 b.1 (i+1)).card : ℝ)

/-- **Nested twists.**  Suppose every unit `c₀` modulo `3^B₀` extends, at every scale `r`, to a
residue `c` modulo `3^height N` with `B₀ < height N` whose near share through row `N` exceeds `g`.
Then one unit twist has near share `> g` at every scale along cutoffs. -/
theorem exists_twist_of_nested_step (g : ℝ)
    (hstep : ∀ r, 1 ≤ r → ∀ c₀ B₀ : ℕ, ¬ 3 ∣ c₀ → 1 ≤ B₀ →
      ∃ N c, B₀ < height N ∧ c ≡ c₀ [MOD 3^B₀] ∧ c < 3^height N ∧
        g * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites c N r).card : ℝ)) :
    ∃ d : ℕ → Fin 3, d 0 ≠ 0 ∧ ∀ r, 1 ≤ r → ∃ᶠ N in atTop,
      g * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites (digitsVal d (height N)) N r).card : ℝ) := by
  classical
  have hG0 : GoodU (2, 1) := by
    have h1 : ¬ 3 ∣ 1 := by decide
    have h2 : 1 ≤ height 2 := Nat.le_log_of_pow_le (by decide) (by norm_num)
    exact ⟨h1, h2⟩
  obtain ⟨f, hf⟩ := exists_seq' GoodU (NextU g) (2, 1) hG0 (by
    rintro i ⟨N₀, c₀⟩ hG
    have hG1 : ¬ 3 ∣ c₀ := hG.1
    have hG2 : 1 ≤ height N₀ := hG.2
    obtain ⟨N, c, h1, h2, h3, h4⟩ := hstep (i+1) (by omega) c₀ (height N₀) hG1 hG2
    have hm : c ≡ c₀ [MOD 3] := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h2
    have hc3 : ¬ 3 ∣ c := fun h3c => hG1 ((hm.dvd_iff (dvd_refl 3)).mp h3c)
    have hN1 : 1 ≤ height N := by omega
    exact ⟨(N, c), ⟨hc3, hN1⟩, h1, h2, h3, h4⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (f i).1 := ⟨fun i => (f i).1, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ i, c i = (f i).2 := ⟨fun i => (f i).2, fun _ => rfl⟩
  have hunit : ∀ i, ¬ 3 ∣ c i := by
    intro i; rw [hc]; exact (hf i).1.1
  have hgrow : ∀ i, height (N i) < height (N (i+1)) := by
    intro i; rw [hN, hN]; exact (hf i).2.1
  have hnest1 : ∀ i, c (i+1) ≡ c i [MOD 3^height (N i)] := by
    intro i; rw [hc, hc, hN]; exact (hf i).2.2.1
  have hlt : ∀ i, c (i+1) < 3^height (N (i+1)) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.1
  have hcount : ∀ i, g * ((sites 2 3 (N (i+1)) Set.univ).card : ℝ) <
      ((nearSites (c (i+1)) (N (i+1)) (i+1)).card : ℝ) := by
    intro i; rw [hc, hN]; exact (hf i).2.2.2.2
  have hBmono : Monotone fun i => height (N i) :=
    monotone_nat_of_le_succ fun i => (hgrow i).le
  have hBge : ∀ i, i ≤ height (N i) := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hgrow i; omega
  have hnest : ∀ i j, i ≤ j → c j ≡ c i [MOD 3^height (N i)] := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Nat.ModEq.refl _
    | succ j hij ih =>
      exact (Nat.ModEq.of_dvd (pow_dvd_pow 3 (hBmono hij)) (hnest1 j)).trans ih
  have hval : ∀ i, 1 ≤ i →
      digitsVal (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
        (height (N i)) = c i := by
    intro i hi
    have h := digitsVal_eq_mod
      (fun p => (⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)) (c i) (height (N i)) (by
        intro p hp
        show c (p+1) / 3^p % 3 = c i / 3^p % 3
        rcases le_total (p+1) i with hle | hle
        · exact (digit_congr' (hnest (p+1) i hle)
            (lt_of_lt_of_le (Nat.lt_succ_self p) (hBge (p+1)))).symm
        · exact digit_congr' (hnest i (p+1) hle) hp)
    rw [h]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact Nat.mod_eq_of_lt (hlt i')
  refine ⟨fun p => ⟨c (p+1) / 3^p % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · intro h0
    have hv0 : c (0+1) / 3^0 % 3 = 0 := congrArg Fin.val h0
    rw [pow_zero, Nat.div_one] at hv0
    exact hunit 1 (Nat.dvd_of_mod_eq_zero hv0)
  · intro r hr
    rw [frequently_atTop]
    intro a
    refine ⟨N (a + r + 1), ?_, ?_⟩
    · have h1 := hBge (a + r + 1)
      have h2 := height_le (N (a + r + 1))
      omega
    · rw [hval (a + r + 1) (by omega)]
      have h1 := hcount (a + r)
      have h2 := Finset.card_le_card
        (nearSites_anti (c (a + r + 1)) (N (a + r + 1)) (show r ≤ a + r + 1 by omega))
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)

/-! ### The gluing step -/

/-- The `k ≤ P` extra rows do not matter once `height T ≥ 8 (P+2)²/ε`. -/
private theorem glue_arith {a ε P x y SN SQ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hP : 0 ≤ P) (hyx : y ≤ x) (hbig : 8 * (P + 2)^2 ≤ ε * y)
    (hSQ : (x + 1) * (y - 1) ≤ 2 * SQ) (hSN : 2 * SN ≤ (x + P + 1) * (y + P + 1)) :
    (a + ε/2) * SN ≤ (a + ε) * SQ := by
  have hP2 : 4 ≤ (P + 2)^2 := by nlinarith [sq_nonneg P, hP]
  have hy0 : 0 ≤ y := by
    by_contra hneg
    push_neg at hneg
    have : ε * y < 0 := mul_neg_of_pos_of_neg hε hneg
    linarith
  have hεy : ε * y ≤ y := mul_le_of_le_one_left hy0 hε1
  have hy32 : 32 ≤ y := by linarith
  have hx0 : 0 ≤ x + 1 := by linarith
  -- `(x+P+1)(y+P+1) ≤ (x+1)(y-1) + (x+1)(P+2)²`
  have h1 : (x + P + 1) * (y + P + 1) =
      (x + 1) * (y - 1) + (x + 1) * (P + 2) + P * (y + 1) + P^2 := by ring
  have h2 : P * (y + 1) ≤ P * (x + 1) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h3 : P^2 ≤ P^2 * (x + 1) := le_mul_of_one_le_right (sq_nonneg P) (by linarith)
  have h4 : 0 ≤ (x + 1) * (2 * P + 2) := mul_nonneg hx0 (by linarith)
  have h5 : (x + P + 1) * (y + P + 1) ≤ (x + 1) * (y - 1) + (x + 1) * (P + 2)^2 := by
    have e : (x + 1) * (P + 2)^2 =
        (x + 1) * (P + 2) + P * (x + 1) + P^2 * (x + 1) + (x + 1) * (2 * P + 2) := by ring
    linarith
  -- `4 (P+2)² ≤ ε (y - 1)`
  have h6 : 4 * (P + 2)^2 ≤ ε * (y - 1) := by
    have h : ε ≤ ε * y / 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ y) hε.le
      linarith
    have e : ε * (y - 1) = ε * y - ε := by ring
    linarith
  have h7 : (x + 1) * (4 * (P + 2)^2) ≤ (x + 1) * (ε * (y - 1)) :=
    mul_le_mul_of_nonneg_left h6 hx0
  have hA0 : 0 ≤ a + ε/2 := by linarith
  have hA2 : a + ε/2 ≤ 2 := by linarith
  have hQ0 : 0 ≤ (x + 1) * (P + 2)^2 := mul_nonneg hx0 (sq_nonneg _)
  have h8 : (a + ε/2) * (2 * SN) ≤ (a + ε/2) * ((x + 1) * (y - 1) + (x + 1) * (P + 2)^2) :=
    mul_le_mul_of_nonneg_left (hSN.trans h5) hA0
  have h9 : (a + ε/2) * ((x + 1) * (P + 2)^2) ≤ 2 * ((x + 1) * (P + 2)^2) :=
    mul_le_mul_of_nonneg_right hA2 hQ0
  have h10 : (a + ε) * ((x + 1) * (y - 1)) ≤ (a + ε) * (2 * SQ) :=
    mul_le_mul_of_nonneg_left hSQ (by linarith)
  have e1 : (a + ε/2) * ((x + 1) * (y - 1) + (x + 1) * (P + 2)^2) =
      (a + ε/2) * ((x + 1) * (y - 1)) + (a + ε/2) * ((x + 1) * (P + 2)^2) := by ring
  have e2 : (a + ε) * ((x + 1) * (y - 1)) =
      (a + ε/2) * ((x + 1) * (y - 1)) + (x + 1) * (ε * (y - 1)) / 2 := by ring
  have e3 : (x + 1) * (4 * (P + 2)^2) = 4 * ((x + 1) * (P + 2)^2) := by ring
  linarith

/-- One gluing step: a residue with near share `> α + ε` through some far row `T`, at scale `r`, is
copied below row `k ≤ 2·3^(B₀-1)` of an extension of `c₀ mod 3^B₀`, with near share `> α + ε/2`. -/
private theorem glue_step {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hbad : ∀ r, 1 ≤ r → ∃ᶠ N in atTop, ∃ Q, ¬ 3 ∣ Q ∧
      (α + ε) * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites Q N r).card : ℝ))
    {r : ℕ} (hr : 1 ≤ r) (c₀ B₀ : ℕ) (hc₀ : ¬ 3 ∣ c₀) (hB₀ : 1 ≤ B₀) :
    ∃ N c, B₀ < height N ∧ c ≡ c₀ [MOD 3^B₀] ∧ c < 3^height N ∧
      (α + ε/2) * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites c N r).card : ℝ) := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * 3^(B₀-1) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ, Λ = ⌈8 * ((P:ℝ) + 2)^2 / ε⌉₊ + B₀ + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT, Q, hQ, hQnear⟩ := (frequently_atTop.mp (hbad r hr)) (2 * Λ + 2)
  have hhT : Λ ≤ height T := le_trans (by omega) (half_le_height T)
  obtain ⟨k, hk1, hkP, hkmod⟩ := exists_pow_two_modEq hc₀ hQ hB₀
  rw [← hP] at hkP
  -- the twist: `c ≡ Q * 2^(-k)` modulo `3^height (k+T)`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Nat.totient (3^height (k+T)) := ⟨_, rfl⟩
  have hφpos : 0 < φ := by rw [hφ]; exact Nat.totient_pos.mpr (by positivity)
  have h2φ : 2^φ ≡ 1 [MOD 3^height (k+T)] := by
    rw [hφ]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨c, hcdef⟩ : ∃ c, c = (Q * (2^(φ-1))^k) % 3^height (k+T) := ⟨_, rfl⟩
  have hclt : c < 3^height (k+T) := by rw [hcdef]; exact Nat.mod_lt _ (by positivity)
  have hc : c * 2^k ≡ Q [MOD 3^height (k+T)] := by
    have h1 : c ≡ Q * (2^(φ-1))^k [MOD 3^height (k+T)] := by
      rw [hcdef]; exact Nat.mod_modEq _ _
    have h2 := h1.mul_right (2^k)
    have e : Q * (2^(φ-1))^k * 2^k = Q * (2^φ)^k := by
      rw [mul_assoc, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hφpos]
    rw [e] at h2
    have h3 := (h2φ.pow k).mul_left Q
    rw [one_pow, mul_one] at h3
    exact h2.trans h3
  have hB : B₀ < height (k+T) := by
    have h1 : height T ≤ height (k+T) := hmono' (by omega)
    omega
  have hcc : c ≡ c₀ [MOD 3^B₀] := by
    have h1 : c * 2^k ≡ Q [MOD 3^B₀] := Nat.ModEq.of_dvd (pow_dvd_pow 3 hB.le) hc
    exact Nat.ModEq.cancel_right_of_coprime
      (Nat.Coprime.pow B₀ k (by norm_num : Nat.Coprime 3 2)) (h1.trans hkmod.symm)
  -- the count: the copy alone
  have hq3 : Q ≤ 3^Q := (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hamp := reset_card_ge (M := Q) (r := r) hq3 hc
  have hcopy : (nearSites Q T r).card ≤ (nearSites c (k+T) r).card :=
    le_trans (Nat.le_add_left _ _) hamp
  have hcopyr : ((nearSites Q T r).card : ℝ) ≤ ((nearSites c (k+T) r).card : ℝ) := by
    exact_mod_cast hcopy
  -- site counts
  have hS1 := le_two_mul_card_sites T
  have hS2 := two_mul_card_sites_le (k+T)
  have hhk : height (k+T) ≤ height T + P + 1 := by
    have h1 := hsub' k T
    have h2 := height_le k
    omega
  have hSQ : ((T:ℝ) + 1) * ((height T : ℝ) - 1) ≤ 2 * ((sites 2 3 T Set.univ).card : ℝ) := by
    have h : ((T:ℝ) + 1) * (height T : ℝ) ≤
        2 * ((sites 2 3 T Set.univ).card : ℝ) + ((T:ℝ) + 1) := by
      exact_mod_cast hS1
    linarith
  have hSN : 2 * ((sites 2 3 (k+T) Set.univ).card : ℝ) ≤
      ((T:ℝ) + P + 1) * ((height T : ℝ) + P + 1) := by
    have h1 : k + T + 1 ≤ T + P + 1 := by omega
    have h : 2 * (sites 2 3 (k+T) Set.univ).card ≤ (T + P + 1) * (height T + P + 1) :=
      hS2.trans (Nat.mul_le_mul h1 hhk)
    exact_mod_cast h
  have hyx : (height T : ℝ) ≤ T := by exact_mod_cast height_le T
  have hbig : 8 * ((P:ℝ) + 2)^2 ≤ ε * height T := by
    have h1 : 8 * ((P:ℝ) + 2)^2 / ε ≤ (⌈8 * ((P:ℝ) + 2)^2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2' : ⌈8 * ((P:ℝ) + 2)^2 / ε⌉₊ ≤ height T := by omega
    have h2 : (⌈8 * ((P:ℝ) + 2)^2 / ε⌉₊ : ℝ) ≤ height T := by exact_mod_cast h2'
    have h3 : 8 * ((P:ℝ) + 2)^2 / ε ≤ height T := h1.trans h2
    rw [div_le_iff₀ hε] at h3
    linarith
  have key := glue_arith hα0 hα1 hε hε1 (Nat.cast_nonneg P) hyx hbig hSQ hSN
  exact ⟨k+T, c, hB, hcc, hclt, by linarith⟩

/-! ### The uniform statement -/

/-- **The uniform share bound**: one scale `r` and one threshold in `N` serve every residue prime
to 3. -/
def UniformTwistShareLe (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ N in atTop, ∀ Q : ℕ, ¬ 3 ∣ Q →
    ((nearSites Q N r).card : ℝ) ≤ (α + ε) * (sites 2 3 N Set.univ).card

/-- The twist with first digit `d 0 ≠ 0` is a unit. -/
private theorem digitsVal_mod_three (d : ℕ → Fin 3) {B : ℕ} (hB : 1 ≤ B) :
    digitsVal d B % 3 = d 0 := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  unfold digitsVal
  rw [Finset.sum_range_succ']
  have h : ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^(i+1) =
      3 * ∑ i ∈ Finset.range B, (d (i+1) : ℕ) * 3^i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (d 0).isLt

theorem twistShareLe_of_uniform {α : ℝ} (h : UniformTwistShareLe α) : TwistShareLe α := by
  intro d hd ε hε
  obtain ⟨r, hr, hev⟩ := h ε hε
  refine ⟨r, hr, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 2] with N hN hN2
  have hH : 1 ≤ height N := by
    apply Nat.le_log_of_pow_le (by decide)
    calc 3^1 ≤ 2^2 := by norm_num
      _ ≤ 2^N := Nat.pow_le_pow_right (by norm_num) hN2
  have hd' : (d 0 : ℕ) ≠ 0 := fun h0 => hd (Fin.ext (by simp [h0]))
  have hc : ¬ 3 ∣ digitsVal d (height N) := by
    rw [Nat.dvd_iff_mod_eq_zero, digitsVal_mod_three d hH]
    exact hd'
  exact hN _ hc

theorem uniform_of_twistShareLe {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (h : TwistShareLe α) :
    UniformTwistShareLe α := by
  intro ε hε
  by_contra hne
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε']; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hbad : ∀ r, 1 ≤ r → ∃ᶠ N in atTop, ∃ Q, ¬ 3 ∣ Q ∧
      (α + ε') * ((sites 2 3 N Set.univ).card : ℝ) < ((nearSites Q N r).card : ℝ) := by
    intro r hr
    by_contra hfr
    apply hne
    refine ⟨r, hr, (Filter.not_frequently.mp hfr).mono fun N hN Q hQ => ?_⟩
    have h1 : ¬ ((α + ε') * ((sites 2 3 N Set.univ).card : ℝ) <
        ((nearSites Q N r).card : ℝ)) := fun h2 => hN ⟨Q, hQ, h2⟩
    have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right (by linarith : α + ε' ≤ α + ε) hS
    have h4 := not_lt.mp h1
    linarith
  obtain ⟨d, hd0, hd⟩ := exists_twist_of_nested_step (α + ε'/2)
    (fun r hr c₀ B₀ hc₀ hB₀ => glue_step hα0 hα1 hε'0 hε'1 hbad hr c₀ B₀ hc₀ hB₀)
  obtain ⟨r, hr, hev⟩ := h d hd0 (ε'/4) (by linarith)
  obtain ⟨N, h1, h2⟩ := ((hd r hr).and_eventually hev).exists
  have hS : (0:ℝ) ≤ (sites 2 3 N Set.univ).card := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_right (by linarith : α + ε'/4 ≤ α + ε'/2) hS
  linarith

/-- **Uniformity is free.**  A bound on the atoms of all twists, with scale and threshold depending
on the twist, is the same as the bound with one scale and one threshold for all residues. -/
@[blueprint (title := "Twist atom bounds are uniform: one scale and one threshold serve every residue")]
theorem twistShareLe_iff_uniform {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    TwistShareLe α ↔ UniformTwistShareLe α :=
  ⟨uniform_of_twistShareLe hα0 hα1, twistShareLe_of_uniform⟩

/-- **Half-Atom is a statement about finite residues**: for every `ε` some scale `r` has
`max_Q #nearSites Q N r ≤ (1/2 + ε) #sites` for all large `N`, the maximum over the residues `Q`
prime to 3. -/
@[blueprint (title := "Half-Atom is equivalent to its uniform form over all residues modulo 3^height N")]
theorem halfAtom_iff_uniform : HalfAtom ↔ UniformTwistShareLe (1/2) :=
  halfAtom_iff.trans (twistShareLe_iff_uniform (by norm_num) (by norm_num))

/-! ### Integer twists, uniformly in their size -/

/-- The finite form.  If every residue prime to 3 has at most `(1/2 + ε₁) #sites` near sites through
every row `N ≥ N₀`, then every integer `Q ≤ 3^M` prime to 3 has at most
`8 ε₁ #sites + T (M + r + 2)` near sites through row `T ≥ max N₀ 6`: reset to `Q` at row `T` and cut
at `2T`; the zero zone alone is half the triangle. -/
theorem small_int_share_of_uniform {ε₁ : ℝ} (hε₁ : 0 < ε₁) {r N₀ : ℕ}
    (hU : ∀ N, N₀ ≤ N → ∀ c : ℕ, ¬ 3 ∣ c →
      ((nearSites c N r).card : ℝ) ≤ (1/2 + ε₁) * (sites 2 3 N Set.univ).card)
    {T Q M : ℕ} (hT : N₀ ≤ T) (hT6 : 6 ≤ T) (hQ : ¬ 3 ∣ Q) (hQM : Q ≤ 3^M) :
    ((nearSites Q T r).card : ℝ) ≤
      8 * ε₁ * (sites 2 3 T Set.univ).card + (T:ℝ) * ((M:ℝ) + r + 2) := by
  -- the twist: `c ≡ Q * 2^(-T)` modulo `3^height (T+T)`
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Nat.totient (3^height (T+T)) := ⟨_, rfl⟩
  have hφpos : 0 < φ := by rw [hφ]; exact Nat.totient_pos.mpr (by positivity)
  have h2φ : 2^φ ≡ 1 [MOD 3^height (T+T)] := by
    rw [hφ]; exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right _ (by norm_num))
  obtain ⟨c, hcdef⟩ : ∃ c, c = (Q * (2^(φ-1))^T) % 3^height (T+T) := ⟨_, rfl⟩
  have hc : c * 2^T ≡ Q [MOD 3^height (T+T)] := by
    have h1 : c ≡ Q * (2^(φ-1))^T [MOD 3^height (T+T)] := by
      rw [hcdef]; exact Nat.mod_modEq _ _
    have h2 := h1.mul_right (2^T)
    have e : Q * (2^(φ-1))^T * 2^T = Q * (2^φ)^T := by
      rw [mul_assoc, ← mul_pow, ← pow_succ, Nat.sub_add_cancel hφpos]
    rw [e] at h2
    have h3 := (h2φ.pow T).mul_left Q
    rw [one_pow, mul_one] at h3
    exact h2.trans h3
  have hh3 : 3 ≤ height T := le_trans (by omega) (half_le_height T)
  have hhTT : 1 ≤ height (T+T) := le_trans (by omega) (hmono' (Nat.le_add_left T T))
  have hc3 : ¬ 3 ∣ c := by
    intro h3
    have hm : c * 2^T ≡ Q [MOD 3] := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) hc
    exact hQ ((hm.dvd_iff (dvd_refl 3)).mp (Dvd.dvd.mul_right h3 _))
  have hamp := reset_card_ge (M := M) (r := r) hQM hc
  have hUN := hU (T+T) (by omega) c hc3
  have hS2 := two_mul_card_sites_le (T+T)
  have hS1 := le_two_mul_card_sites T
  have hhsub := hsub' T T
  have hhle := height_le T
  -- to the reals
  have hZ : (T:ℝ) * ((height T : ℝ) - ((M:ℝ) + r)) ≤ ((T * (height T - (M + r)) : ℕ) : ℝ) := by
    have h1 := cast_sub_ge (height T) (M + r)
    rw [Nat.cast_mul]
    have h2 : (height T : ℝ) - ((M:ℝ) + r) ≤ ((height T - (M + r) : ℕ) : ℝ) := by
      have e : ((M + r : ℕ) : ℝ) = (M:ℝ) + r := Nat.cast_add M r
      rw [e] at h1
      exact h1
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg T)
  have hampr : ((T * (height T - (M + r)) : ℕ) : ℝ) + ((nearSites Q T r).card : ℝ) ≤
      ((nearSites c (T+T) r).card : ℝ) := by
    have h : T * (height T - (M + r)) + (nearSites Q T r).card ≤ (nearSites c (T+T) r).card := by
      omega
    exact_mod_cast h
  have hS2r : 2 * ((sites 2 3 (T+T) Set.univ).card : ℝ) ≤
      (2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1) := by
    have h1 : T + T + 1 ≤ 2 * T + 1 := by omega
    have h2 : height (T+T) ≤ 2 * height T + 1 := by omega
    have h : 2 * (sites 2 3 (T+T) Set.univ).card ≤ (2 * T + 1) * (2 * height T + 1) :=
      hS2.trans (Nat.mul_le_mul h1 h2)
    exact_mod_cast h
  have hS1r : ((T:ℝ) + 1) * ((height T : ℝ) - 1) ≤ 2 * ((sites 2 3 T Set.univ).card : ℝ) := by
    have h : ((T:ℝ) + 1) * (height T : ℝ) ≤
        2 * ((sites 2 3 T Set.univ).card : ℝ) + ((T:ℝ) + 1) := by
      exact_mod_cast hS1
    linarith
  have hx6 : (6:ℝ) ≤ T := by exact_mod_cast hT6
  have hy3 : (3:ℝ) ≤ height T := by exact_mod_cast hh3
  have hyx : (height T : ℝ) ≤ T := by exact_mod_cast hhle
  have hp1 : 0 ≤ (T:ℝ) * ((height T : ℝ) - 3) := mul_nonneg (by linarith) (by linarith)
  have h8 : (2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1) ≤
      8 * (((T:ℝ) + 1) * ((height T : ℝ) - 1)) := by
    have e : 8 * (((T:ℝ) + 1) * ((height T : ℝ) - 1)) -
        (2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1) =
        4 * ((T:ℝ) * ((height T : ℝ) - 3)) + 2 * (T:ℝ) + 6 * (height T : ℝ) - 9 := by ring
    linarith
  have hB' : (1/2 + ε₁) * (2 * ((sites 2 3 (T+T) Set.univ).card : ℝ)) ≤
      (1/2 + ε₁) * ((2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hS2r (by linarith)
  have hE : ε₁ * ((2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1)) ≤
      ε₁ * (8 * (2 * ((sites 2 3 T Set.univ).card : ℝ))) :=
    mul_le_mul_of_nonneg_left (h8.trans (by linarith)) hε₁.le
  have e1 : (1/2 + ε₁) * ((2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1)) =
      2 * ((T:ℝ) * (height T : ℝ)) + (T:ℝ) + (height T : ℝ) + 1/2 +
        ε₁ * ((2 * (T:ℝ) + 1) * (2 * (height T : ℝ) + 1)) := by ring
  have e2 : (T:ℝ) * ((height T : ℝ) - ((M:ℝ) + r)) =
      (T:ℝ) * (height T : ℝ) - (T:ℝ) * ((M:ℝ) + r) := by ring
  have e3 : (T:ℝ) * ((M:ℝ) + r + 2) = (T:ℝ) * ((M:ℝ) + r) + 2 * (T:ℝ) := by ring
  linarith

/-- **Half-Atom bounds the integer twists uniformly in their size.**  Under Half-Atom, for every
`ε` there is a scale `r` such that for all large `T`, every integer `Q ≤ 3^M` prime to 3 has at
most `ε #sites + T (M + r + 2)` near sites through row `T`.  The threshold in `T` does not depend
on `Q`; for `M ≤ δ T` the bound is `(ε + O(δ)) #sites`. -/
@[blueprint (title := "Half-Atom implies no atom for integer twists uniformly in their size, up to 3^(o(T))")]
theorem uniform_small_int_of_halfAtom (h : HalfAtom) :
    ∀ ε : ℝ, 0 < ε → ∃ r, 1 ≤ r ∧ ∀ᶠ T in atTop, ∀ Q M : ℕ, ¬ 3 ∣ Q → Q ≤ 3^M →
      ((nearSites Q T r).card : ℝ) ≤
        ε * (sites 2 3 T Set.univ).card + (T:ℝ) * ((M:ℝ) + r + 2) := by
  intro ε hε
  obtain ⟨r, hr, hev⟩ := (halfAtom_iff_uniform.mp h) (ε/8) (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_ge_atTop (N₀ + 6)] with T hT Q M hQ hQM
  have h1 := small_int_share_of_uniform (ε₁ := ε/8) (by linarith) (r := r) (N₀ := N₀)
    (fun N hN c hc => hN₀ N hN c hc) (by omega : N₀ ≤ T) (by omega) hQ hQM
  have e : 8 * (ε/8) = ε := by ring
  rw [e] at h1
  exact h1

end NormalNumbers.ConjecturePoolDigits.TwistUniform
