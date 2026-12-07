/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.RidoutLines

/-!
# Multiscale growth of the first-escape schedule (P4)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts") and `RidoutLines`.
`RidoutLines.sched_growth` charges every bad block a doubling, so the growth bound carries
`2^N(ε)`.  Here each block is charged by the FIRST level at which it is not bad.

* Levels `η_l = 2^l ε`, `l ≤ M`.  `lev i` = the first `l ≤ M` with block `i` NOT `Bad` at `η_l`,
  or `M + 1` if it is bad at every level (`lev_spec`).
* `step_ratio`: `a_(i+1) + K ≤ f(lev i) (a_i + K)` with `f k = 1 + 2^k ε` for `k ≤ M` (not bad at
  level `k` means the first escape comes within `⌈η_k a⌉`) and `f (M + 1) = 2` (the
  `escape_block` cap), `K = C + 1 + 1/ε`.
* `growth_prod`: `a_t + K ≤ (Π_(i<t) f(lev i)) (B + K)`.
* `coef_levels`: the `RidoutLines.coef_lines` bound with `2^N` replaced by that level product;
  `linesAt_levels`: `BugeaudEvertseLines` supplies `N l = beCount (2^l ε)` at every level.
* `levels_growth`: if at most `N l` blocks are bad at level `l` (for each `l ≤ M`), then
  `a_t + K ≤ (1 + ε)^t · Π_(k=1)^(M+1) f(k)^(N (k-1)) · (B + K)`: a block at `lev = k ≥ 1` is bad
  at level `k - 1`, so it is counted there; each factor is at least `1`.

* `beCount_le`: `beCount ((1/2)^j) ≤ 2^40 (j + 1) 8^j`.
* `level_sum_le`: `Σ_(k=1)^(s+1) beCount(2^(k-1) (1/2)^s) 2^k (1/2)^s ≤ (4/3) 2^41 (s + 1) 4^s`.
* `levels_explicit` (conditional on `BugeaudEvertseLines`): with `ε = (1/2)^s`, `M = s`, the
  published counts at every level, and `log f ≤ f - 1`, for every `h, P ≥ 1` past the level-`0`
  thresholds, `a_t + K ≤ exp(t/2^s + (4/3) 2^41 (s + 1) 4^s) (B + K)`, `K = C + 1 + 2^s`.

Weight.  Against `RidoutLines.sched_growth` at `ε = 2^(-s)` (whose `2^beCount` costs
`log 2 · beCount(2^(-s)) ~ 2^32 8^s s` in the exponent), the excess is `~ 2^41 s 4^s`: an
exponent saving `8^s → 4^s`.  Choosing `2^s ~ (t/s)^(1/3)` would give `log(a_t/(B+K)) =
O(t^(2/3) (log t)^(1/3))`; that optimisation is NOT stated here, only the finite inequality
(it is stated, all the way to `GapSieve.CoverAt`, in `RidoutCover`).  The
constant `2^41` makes it vacuous below astronomically large `t`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RidoutLevels

open Finset EscapeBlocks RidoutLines

section

variable {θ : ℝ}

open Classical in
/-- The first level `l ≤ M` at which the block from `a` is not bad (`M + 1` if none). -/
noncomputable def levAt (θ ε : ℝ) (M a : ℕ) : ℕ :=
  Nat.find (⟨M + 1, Or.inl rfl⟩ : ∃ l, l = M + 1 ∨ ¬ Bad θ (2 ^ l * ε) a)

theorem lev_spec (ε : ℝ) (M a : ℕ) :
    levAt θ ε M a ≤ M + 1 ∧ (∀ l < levAt θ ε M a, Bad θ (2 ^ l * ε) a) ∧
      (levAt θ ε M a ≤ M → ¬ Bad θ (2 ^ levAt θ ε M a * ε) a) := by
  classical
  have hex : ∃ l, l = M + 1 ∨ ¬ Bad θ (2 ^ l * ε) a := ⟨M + 1, Or.inl rfl⟩
  have hle : levAt θ ε M a ≤ M + 1 := Nat.find_min' hex (Or.inl rfl)
  refine ⟨hle, fun l hl => ?_, fun hM => ?_⟩
  · have := Nat.find_min hex hl
    push Not at this
    exact this.2
  · rcases Nat.find_spec hex with h | h
    · exact absurd hM (by unfold levAt at *; omega)
    · exact h

/-- The per-level growth factor. -/
noncomputable def fac (ε : ℝ) (M k : ℕ) : ℝ := if k ≤ M then 1 + 2 ^ k * ε else 2

theorem one_le_fac {ε : ℝ} (hε : 0 < ε) (M k : ℕ) : 1 ≤ fac ε M k := by
  unfold fac; split_ifs <;> [nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]; norm_num]

/-- **One step**: `a' + K ≤ f(lev) (a + K)`. -/
theorem step_ratio {C : ℕ}
    (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ)) {ε : ℝ} (hε : 0 < ε)
    (M a : ℕ) :
    ((firstEsc θ a + 1 : ℕ) : ℝ) + (C + 1 + 1 / ε) ≤
      fac ε M (levAt θ ε M a) * (a + (C + 1 + 1 / ε)) := by
  set K : ℝ := C + 1 + 1 / ε with hK
  obtain ⟨-, -, hnot⟩ := lev_spec (θ := θ) ε M a
  obtain ⟨k, hk⟩ : ∃ k, levAt θ ε M a = k := ⟨_, rfl⟩
  rw [hk] at hnot ⊢
  have hKε : 1 ≤ ε * K := by
    rw [hK, mul_add, mul_one_div_cancel hε.ne']
    have : 0 ≤ ε * (C + 1) := by positivity
    linarith
  have hK1 : (C : ℝ) + 1 ≤ K := by
    rw [hK]; have : 0 < 1 / ε := by positivity
    linarith
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  unfold fac
  split_ifs with hkM
  · -- not bad at level `k`: the first escape is within `⌈2^k ε a⌉`
    have hb := hnot hkM
    unfold Bad at hb
    push Not at hb
    obtain ⟨j, hj1, hj2, hj3⟩ := hb
    have hfe := (firstEsc_spec θ ⟨j, hj1, hj3⟩).2.2 j hj1 hj3
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hc : (⌈2 ^ k * ε * a⌉₊ : ℝ) < 2 ^ k * ε * a + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hfe' : ((firstEsc θ a + 1 : ℕ) : ℝ) ≤ a + ⌈2 ^ k * ε * a⌉₊ := by
      have : firstEsc θ a + 1 ≤ a + ⌈2 ^ k * ε * a⌉₊ := by omega
      exact_mod_cast this
    have hkK : 1 ≤ 2 ^ k * ε * K := by nlinarith
    nlinarith
  · -- the `escape_block` cap
    obtain ⟨j, hj1, hj2, hj3⟩ := hesc a
    have hfe := (firstEsc_spec θ ⟨j, hj1, hj3⟩).2.2 j hj1 hj3
    have hfe' : ((firstEsc θ a + 1 : ℕ) : ℝ) ≤ 2 * a + C + 1 := by
      have : firstEsc θ a + 1 ≤ 2 * a + C + 1 := by omega
      exact_mod_cast this
    linarith

/-- **Product form of the growth.** -/
theorem growth_prod {C : ℕ}
    (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ)) {ε : ℝ} (hε : 0 < ε)
    (M B t : ℕ) :
    (sched θ B t : ℝ) + (C + 1 + 1 / ε) ≤
      (∏ i ∈ range t, fac ε M (levAt θ ε M (sched θ B i))) * (B + (C + 1 + 1 / ε)) := by
  induction t with
  | zero => simp [sched]
  | succ t ih =>
    rw [prod_range_succ]
    have hs := step_ratio hesc hε M (sched θ B t)
    have hf := one_le_fac hε M (levAt θ ε M (sched θ B t))
    have hst : sched θ B (t + 1) = firstEsc θ (sched θ B t) + 1 := rfl
    rw [hst]
    calc ((firstEsc θ (sched θ B t) + 1 : ℕ) : ℝ) + (C + 1 + 1 / ε)
        ≤ fac ε M (levAt θ ε M (sched θ B t)) * (sched θ B t + (C + 1 + 1 / ε)) := hs
      _ ≤ fac ε M (levAt θ ε M (sched θ B t)) *
            ((∏ i ∈ range t, fac ε M (levAt θ ε M (sched θ B i))) * (B + (C + 1 + 1 / ε))) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by ring

open Classical in
/-- **Multiscale growth.**  If at most `N l` of the first `t` blocks are bad at level `l`, for each
`l ≤ M`, then `a_t + K ≤ (1 + ε)^t Π_(k=1)^(M+1) f(k)^(N (k-1)) (B + K)`. -/
theorem levels_growth {C : ℕ}
    (hesc : ∀ a, ∃ j, a ≤ j ∧ j ≤ 2 * a + C ∧ 1 / 8 ≤ dn (4 ^ j * θ)) {ε : ℝ} (hε : 0 < ε)
    (M B t : ℕ) (N : ℕ → ℕ)
    (hcount : ∀ l ≤ M, ((range t).filter fun i => Bad θ (2 ^ l * ε) (sched θ B i)).card ≤ N l) :
    (sched θ B t : ℝ) + (C + 1 + 1 / ε) ≤
      (1 + ε) ^ t * (∏ k ∈ Ico 1 (M + 2), fac ε M k ^ N (k - 1)) * (B + (C + 1 + 1 / ε)) := by
  set lev : ℕ → ℕ := fun i => levAt θ ε M (sched θ B i) with hlev
  have hg := growth_prod hesc hε M B t
  have hBK : (0 : ℝ) ≤ B + (C + 1 + 1 / ε) := by positivity
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ hBK)
  -- regroup by level
  rw [← prod_fiberwise_of_maps_to (g := lev) (t := range (M + 2))
    (fun i _ => mem_range.2 (by
      have := (lev_spec (θ := θ) ε M (sched θ B i)).1
      simp only [hlev]; omega))]
  have hfib : ∀ k ∈ range (M + 2),
      ∏ i ∈ (range t).filter (fun i => lev i = k), fac ε M (lev i) =
        fac ε M k ^ ((range t).filter (fun i => lev i = k)).card := fun k _ => by
    rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  rw [prod_congr rfl hfib, range_eq_Ico, ← prod_Ico_consecutive _ (Nat.zero_le 1) (by omega),
    Nat.Ico_succ_singleton, prod_singleton]
  have hf0 : fac ε M 0 = 1 + ε := by unfold fac; simp
  apply mul_le_mul _ _ (prod_nonneg fun k _ => pow_nonneg (by linarith [one_le_fac hε M k]) _)
    (by positivity)
  · rw [hf0]
    apply pow_le_pow_right₀ (by linarith)
    exact (card_filter_le _ _).trans (card_range t).le
  · apply prod_le_prod₀ (fun k _ => pow_nonneg (by linarith [one_le_fac hε M k]) _)
    intro k hk
    have hk' := mem_Ico.1 hk
    apply pow_le_pow_right₀ (one_le_fac hε M k)
    refine le_trans (card_le_card fun i hi => ?_) (hcount (k - 1) (by omega))
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨hi1, ?_⟩
    have := (lev_spec (θ := θ) ε M (sched θ B i)).2.1 (k - 1)
      (by rw [show levAt θ ε M (sched θ B i) = lev i from rfl, hi2]; omega)
    exact this

end

open Classical in
/-- **Per-frequency Fourier bound with multiscale growth**: the `coef_lines` conclusion with
`2^N` replaced by `Π_(k=1)^(M+1) f(k)^(N (k-1))`, given line counts `N l` at every level
`η_l = 2^l ε`, `l ≤ M`.  The level-`l` threshold `2^(4/η_l) ≤ 2^(4/ε)` follows from level `0`. -/
theorem coef_levels {ε : ℝ} (hε : 0 < ε) (M : ℕ) (N : ℕ → ℕ)
    (hLN : ∀ l ≤ M, LinesAt (2 ^ l * ε) (N l)) :
    ∀ P h C B t U : ℕ, 0 < P → 0 < h → P * (h + P) ≤ 2 * 4 ^ C → 0 < B →
      4 * ((h : ℝ) + P) < 4 ^ B → (2 : ℝ) ^ (4 / ε) < 4 ^ B →
      (1 + ε) ^ t * (∏ k ∈ Ico 1 (M + 2), fac ε M k ^ N (k - 1)) * (B + (C + 1 + 1 / ε)) ≤
        U + (C + 1 + 1 / ε) →
      ‖∑ S ∈ (Ico B U).powerset, ee (h * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2))‖ ≤
        2 ^ (Ico B U).card * (15 / 16) ^ t := by
  intro P h C B t U hP hh hC hB hT1 hT2 hU
  set θ : ℝ := (h : ℝ) / (P * √2) with hθ
  have hesc := hesc_of P h C hP hh hC
  have hmono := sched_mono hesc B
  have hcount : ∀ l ≤ M,
      ((range t).filter fun i => Bad θ (2 ^ l * ε) (sched θ B i)).card ≤ N l := by
    intro l hl
    have hηl : 0 < 2 ^ l * ε := by positivity
    have hT2l : (2 : ℝ) ^ (4 / (2 ^ l * ε)) < 4 ^ B := by
      refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hT2
      have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ hηl hε]; nlinarith
    exact bad_count hηl (hLN l hl) P h C B t hP hh hC hB hT1 hT2l
  have hg := levels_growth hesc hε M B t N hcount
  have hatU : sched θ B t ≤ U := by
    have : (sched θ B t : ℝ) ≤ U := by linarith
    exact_mod_cast this
  have hBat : B ≤ sched θ B t := hmono (Nat.zero_le t)
  have e0 : ∀ S : Finset ℕ, (h : ℝ) * ∑ j ∈ S, ((4 ^ j : ℕ) : ℝ) / (P * √2) =
      ∑ j ∈ S, ((h * 4 ^ j : ℕ) : ℝ) / (P * √2) := fun S => by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  simp only [e0]
  rw [prod_formula, norm_prod, Nat.card_Ico, ← prod_Ico_consecutive _ hBat hatU]
  have hall : (range t).filter (RidoutCount.Esc P h (sched θ B)) = range t := by
    refine filter_true_of_mem fun i _ => ?_
    obtain ⟨h1, h2, -⟩ := firstEsc_spec θ (exists_esc hesc (sched θ B i))
    exact ⟨firstEsc θ (sched θ B i), h1, Nat.lt_succ_self _, by rwa [cast_theta]⟩
  have h1 := RidoutCount.coef_bound_count P h (sched θ B) hmono t
  rw [hall, card_range] at h1
  have h2 := RidoutCount.block_trivial P h (sched θ B t) U
  calc (∏ j ∈ Ico B (sched θ B t), ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖) *
        ∏ j ∈ Ico (sched θ B t) U, ‖1 + ee ((h * 4 ^ j : ℕ) / (P * √2))‖
      ≤ (2 ^ (sched θ B t - B) * (15 / 16) ^ t) * 2 ^ (U - sched θ B t) :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 2 ^ (U - B) * (15 / 16) ^ t := by
        rw [show U - B = (sched θ B t - B) + (U - sched θ B t) by omega, pow_add]; ring

/-- The published counts at every level, from `BugeaudEvertseLines`. -/
theorem linesAt_levels (hBE : BugeaudEvertseLines) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∀ l ≤ M, LinesAt (2 ^ l * ε) (beCount (2 ^ l * ε)) :=
  fun l _ => hBE _ (by positivity)

/-- **The published count at a dyadic level**: `beCount ((1/2)^j) ≤ 2^40 (j + 1) 8^j`
(`1 + 2^j ≤ 2^(j+1)`, `log 12 ≤ 4 log 2`, `log((1 + 2^j) log 12) ≤ (j + 3) log 2`). -/
theorem beCount_le (j : ℕ) : (beCount ((1 / 2 : ℝ) ^ j) : ℝ) ≤ 2 ^ 40 * (j + 1) * 8 ^ j := by
  have hinv : 1 / (1 / 2 : ℝ) ^ j = 2 ^ j := by rw [one_div_pow, one_div_one_div]
  unfold beCount
  rw [hinv]
  set A : ℝ := 1 + 2 ^ j with hA
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA2 : A ≤ 2 * 2 ^ j := by rw [hA]; linarith
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl12 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hl12' : 1 ≤ Real.log 12 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hAl : 1 ≤ A * Real.log 12 := by nlinarith
  have hAl2 : A * Real.log 12 ≤ 2 ^ (j + 3) := by
    have : A * Real.log 12 ≤ (2 * 2 ^ j) * 4 := by
      apply mul_le_mul hA2 (by linarith) (by linarith) (by positivity)
    rw [pow_add]; linarith
  have hlog : Real.log (A * Real.log 12) ≤ (j + 3) * Real.log 2 := by
    calc Real.log (A * Real.log 12) ≤ Real.log (2 ^ (j + 3)) :=
          Real.log_le_log (by linarith) hAl2
      _ = (j + 3) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have hlog0 : 0 ≤ Real.log (A * Real.log 12) := Real.log_nonneg hAl
  have hA3 : A ^ 3 ≤ 8 * 8 ^ j := by
    calc A ^ 3 ≤ (2 * 2 ^ j) ^ 3 := pow_le_pow_left₀ (by linarith) hA2 3
      _ = 8 * 8 ^ j := by rw [mul_pow, ← pow_mul, mul_comm j 3, pow_mul]; norm_num
  set X : ℝ := 2 ^ 32 * A ^ 3 * Real.log 12 * Real.log (A * Real.log 12) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ 2 ^ 32 * (8 * 8 ^ j) * (4 * 0.6931471808) * ((j + 3) * 0.6931471808) := by
    rw [hX]
    have e1 : Real.log 12 ≤ 4 * 0.6931471808 := by linarith
    have e2 : Real.log (A * Real.log 12) ≤ (j + 3) * 0.6931471808 := by
      have : (j + 3 : ℝ) * Real.log 2 ≤ (j + 3) * 0.6931471808 :=
        mul_le_mul_of_nonneg_left hl2.le (by positivity)
      linarith
    gcongr
  have hc := Nat.ceil_lt_add_one hX0
  have h8 : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set c : ℝ := 0.6931471808
  have er : (2 : ℝ) ^ 32 * (8 * 8 ^ j) * (4 * c) * ((j + 3) * c) =
      (2 ^ 32 * 32 * c ^ 2) * ((j + 3) * 8 ^ j) := by ring
  have hc2 : (2 : ℝ) ^ 32 * 32 * c ^ 2 ≤ 2 ^ 32 * 16 := by norm_num
  have hw : (0 : ℝ) ≤ (j + 3) * 8 ^ j := by positivity
  have k1 : X ≤ 2 ^ 32 * 16 * ((j + 3) * 8 ^ j) := by
    rw [er] at hXle; exact hXle.trans (mul_le_mul_of_nonneg_right hc2 hw)
  have hw1 : (1 : ℝ) ≤ (j + 1) * 8 ^ j := by nlinarith
  have k2 : (j + 3 : ℝ) * 8 ^ j ≤ 3 * ((j + 1) * 8 ^ j) := by nlinarith
  have : (⌈X⌉₊ : ℝ) ≤ 2 ^ 32 * 48 * ((j + 1) * 8 ^ j) + 1 := by nlinarith
  nlinarith

/-- `2^l (1/2)^s = (1/2)^(s - l)` for `l ≤ s`. -/
theorem two_pow_mul_half_pow {l s : ℕ} (hl : l ≤ s) :
    (2 : ℝ) ^ l * (1 / 2) ^ s = (1 / 2) ^ (s - l) := by
  rw [show s = (s - l) + l by omega, pow_add, Nat.add_sub_cancel]
  rw [show (2 : ℝ) ^ l * ((1 / 2) ^ (s - l) * (1 / 2) ^ l) = (1 / 2) ^ (s - l) * (2 * (1 / 2)) ^ l
    by rw [mul_pow]; ring]
  norm_num

/-- The level sum: `Σ_(k=1)^(s+1) beCount(2^(k-1) (1/2)^s) · 2^k (1/2)^s ≤ (4/3) 2^41 (s+1) 4^s`. -/
theorem level_sum_le (s : ℕ) :
    ∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * (1 / 2 : ℝ) ^ s) : ℝ) * (2 ^ k * (1 / 2) ^ s) ≤
      4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s := by
  have hterm : ∀ k ∈ Ico 1 (s + 2),
      (beCount (2 ^ (k - 1) * (1 / 2 : ℝ) ^ s) : ℝ) * (2 ^ k * (1 / 2) ^ s) ≤
        2 ^ 41 * (s + 1) * 4 ^ (s + 1 - k) := by
    intro k hk
    have hk' := mem_Ico.1 hk
    have e1 : (2 : ℝ) ^ (k - 1) * (1 / 2) ^ s = (1 / 2) ^ (s + 1 - k) := by
      rw [two_pow_mul_half_pow (by omega)]; congr 1; omega
    have e2 : (2 : ℝ) ^ k * (1 / 2) ^ s = 2 * (2 ^ (k - 1) * (1 / 2) ^ s) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]; ring
    rw [e2, e1]
    have hb := beCount_le (s + 1 - k)
    have hj : ((s + 1 - k : ℕ) : ℝ) ≤ s := by exact_mod_cast (show s + 1 - k ≤ s by omega)
    have e3 : (8 : ℝ) ^ (s + 1 - k) * (1 / 2) ^ (s + 1 - k) = 4 ^ (s + 1 - k) := by
      rw [← mul_pow]; norm_num
    calc (beCount ((1 / 2 : ℝ) ^ (s + 1 - k)) : ℝ) * (2 * (1 / 2) ^ (s + 1 - k))
        ≤ (2 ^ 40 * ((s + 1 - k : ℕ) + 1) * 8 ^ (s + 1 - k)) * (2 * (1 / 2) ^ (s + 1 - k)) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 2 ^ 41 * ((s + 1 - k : ℕ) + 1) * (8 ^ (s + 1 - k) * (1 / 2) ^ (s + 1 - k)) := by ring
      _ = 2 ^ 41 * ((s + 1 - k : ℕ) + 1) * 4 ^ (s + 1 - k) := by rw [e3]
      _ ≤ 2 ^ 41 * (s + 1) * 4 ^ (s + 1 - k) := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  have hrefl : ∑ k ∈ Ico 1 (s + 2), (4 : ℝ) ^ (s + 1 - k) = ∑ j ∈ range (s + 1), (4 : ℝ) ^ j := by
    rw [sum_Ico_reflect (fun j => (4 : ℝ) ^ j) 1 (n := s + 1) (m := s + 2) le_rfl, range_eq_Ico]
    rw [show s + 1 + 1 - (s + 2) = 0 by omega, show s + 1 + 1 - 1 = s + 1 by omega]
  rw [hrefl, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1), pow_succ]
  have h4 : (0 : ℝ) < 4 ^ s := by positivity
  have hs : (0 : ℝ) ≤ s + 1 := by positivity
  have : ((4 : ℝ) ^ s * 4 - 1) / (4 - 1) ≤ 4 / 3 * 4 ^ s := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  calc 2 ^ 41 * ((s : ℝ) + 1) * (((4 : ℝ) ^ s * 4 - 1) / (4 - 1))
      ≤ 2 ^ 41 * ((s : ℝ) + 1) * (4 / 3 * 4 ^ s) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s := by ring

open Classical in
/-- **The explicit finite multiscale inequality** (with the published counts
`beCount (2^l (1/2)^s)` at levels `l ≤ s`): for every `h, P ≥ 1` past the level-`0` thresholds,
`a_t + K ≤ exp(t/2^s + (4/3)·2^41 (s + 1) 4^s) (B + K)`, `K = C + 1 + 2^s`. -/
theorem levels_explicit (hBE : BugeaudEvertseLines) (s : ℕ) :
    ∀ P h C B t : ℕ, 0 < P → 0 < h → P * (h + P) ≤ 2 * 4 ^ C → 0 < B →
      4 * ((h : ℝ) + P) < 4 ^ B → (2 : ℝ) ^ (4 / (1 / 2 : ℝ) ^ s) < 4 ^ B →
      (sched ((h : ℝ) / (P * √2)) B t : ℝ) + (C + 1 + 1 / (1 / 2 : ℝ) ^ s) ≤
        Real.exp (t / 2 ^ s + 4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s) *
          (B + (C + 1 + 1 / (1 / 2 : ℝ) ^ s)) := by
  intro P h C B t hP hh hC hB hT1 hT2
  set ε : ℝ := (1 / 2 : ℝ) ^ s with hεdef
  have hε : 0 < ε := by positivity
  set θ : ℝ := (h : ℝ) / (P * √2) with hθ
  have hesc := hesc_of P h C hP hh hC
  have hcount : ∀ l ≤ s, ((range t).filter fun i => Bad θ (2 ^ l * ε) (sched θ B i)).card ≤
      beCount (2 ^ l * ε) := by
    intro l hl
    have hηl : 0 < 2 ^ l * ε := by positivity
    have hT2l : (2 : ℝ) ^ (4 / (2 ^ l * ε)) < 4 ^ B := by
      refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hT2
      have h2l : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ hηl hε]; nlinarith
    exact bad_count hηl (hBE _ hηl) P h C B t hP hh hC hB hT1 hT2l
  have hg := levels_growth hesc hε s B t (fun l => beCount (2 ^ l * ε)) hcount
  have hBK : (0 : ℝ) ≤ B + (C + 1 + 1 / ε) := by positivity
  refine hg.trans (mul_le_mul_of_nonneg_right ?_ hBK)
  have h1 : (1 + ε) ^ t ≤ Real.exp (t / 2 ^ s) := by
    have e : (t : ℝ) / 2 ^ s = t * ε := by rw [hεdef, one_div_pow]; ring
    rw [e, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) t
  have hfac : ∀ k ∈ Ico 1 (s + 2), fac ε s k ≤ Real.exp (2 ^ k * ε) := by
    intro k hk
    have hk' := mem_Ico.1 hk
    unfold fac
    split_ifs with hks
    · linarith [Real.add_one_le_exp (2 ^ k * ε)]
    · have hk1 : k = s + 1 := by omega
      have e : (2 : ℝ) ^ k * ε = 2 := by
        rw [hk1, hεdef, pow_succ, one_div_pow]; field_simp
      rw [e]; linarith [Real.add_one_le_exp (2 : ℝ)]
  have hprod : ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε) ≤
      Real.exp (∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * ε) : ℝ) * (2 ^ k * ε)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun k _ => pow_nonneg (by linarith [one_le_fac hε s k]) _) ?_
    intro k hk
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith [one_le_fac hε s k]) (hfac k hk) _
  have hsum : ∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * ε) : ℝ) * (2 ^ k * ε) ≤
      4 / 3 * 2 ^ 41 * (s + 1) * 4 ^ s := level_sum_le s
  rw [Real.exp_add]
  have hpe : 0 ≤ ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε) :=
    prod_nonneg fun k _ => pow_nonneg (by linarith [one_le_fac hε s k]) _
  calc (1 + ε) ^ t * ∏ k ∈ Ico 1 (s + 2), fac ε s k ^ beCount (2 ^ (k - 1) * ε)
      ≤ Real.exp (t / 2 ^ s) *
          Real.exp (∑ k ∈ Ico 1 (s + 2), (beCount (2 ^ (k - 1) * ε) : ℝ) * (2 ^ k * ε)) :=
        mul_le_mul h1 hprod hpe (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) (Real.exp_pos _).le

end NormalNumbers.SqrtTwoRoutes.RidoutLevels
