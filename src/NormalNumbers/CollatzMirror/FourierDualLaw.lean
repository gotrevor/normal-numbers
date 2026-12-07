/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.FourierDualKilled
import NormalNumbers.CollatzMirror.BinomialLocal

/-!
# The capped gap law: anti-concentration and Chebyshev

Lane G, lap 4.  Ingredient (2) of the plan for `DeepDecay`.  `lawE G j` is the law of the sum
`B_j = b₁ + ⋯ + b_j` of `j` Pascal gaps capped at `G` (`FourierDualKilled.lean`).

* `lawE_point_le`: `P(B_j = M) ≤ 1/(2√(2j))`.  The uncapped law is negative binomial,
  `P(B_{j+1} = M) = C(M-1, 2j+1) 2^{-M}` (`nb`, `sum_pasP_mul_nb`: upper Vandermonde), and
  `C(n, k) 2^{-n} ≤ 1/√(n+1)` (`BinomialLocal.choose_div_two_pow_le`).
* `lawE_cheb`: `P(|B_j - μ j| ≥ y) ≤ 20 j / y²`, `μ = muG G` the capped mean, from the finite
  moment identities `sum_pasP` (`1 - (G+1)2^{-G}`), `sum_pasP_mul` (`4 - (G²+3G+4)2^{-G}`),
  `sum_pasP_mul_sq` (`20 - (G³+5G²+14G+20)2^{-G}`); `muG_le`, `le_muG`: `|μ - 4| ≤ 2G²2^{-G}`.
-/

namespace NormalNumbers.ConjecturePoolCollatzFourier

open Finset

/-! ## Binomial identities -/

/-- Hockey stick. -/
theorem sum_range_choose_hockey (q : ℕ) : ∀ N : ℕ,
    ∑ l ∈ range (N + 1), l.choose q = (N + 1).choose (q + 1) := by
  intro N
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Nat.choose_succ_succ, Nat.choose_zero_succ, add_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ' (N + 1) q]
    ring

/-- Upper Vandermonde with one factor linear: `Σ_i i C(N - i, q) = C(N + 1, q + 2)`. -/
theorem sum_range_mul_choose_sub (q : ℕ) : ∀ N : ℕ,
    ∑ i ∈ range (N + 1), i * (N - i).choose q = (N + 1).choose (q + 2) := by
  intro N
  induction N with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < q + 2 by omega)]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero, show ∀ i, N + 1 - (i + 1) = N - i from fun i => by omega,
      add_mul, one_mul, Finset.sum_add_distrib, ih]
    have hrefl : ∑ i ∈ range (N + 1), (N - i).choose q = ∑ i ∈ range (N + 1), i.choose q := by
      have := Finset.sum_range_reflect (fun i => i.choose q) (N + 1)
      simp only [Nat.add_sub_cancel] at this
      exact this
    rw [hrefl, sum_range_choose_hockey, Nat.choose_succ_succ' (N + 1) (q + 1)]
    ring

/-- The convolution sum of the negative binomial step, in `ℕ`. -/
theorem sum_range_pred_mul_choose {q : ℕ} (hq : 1 ≤ q) (M : ℕ) :
    ∑ b ∈ range (M + 1), (b - 1) * (M - b - 1).choose q = (M - 1).choose (q + 2) := by
  rcases Nat.lt_or_ge M 2 with hM | hM
  · interval_cases M
    · simp
    · simp [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show 0 < q by omega)]
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 2 := ⟨M - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [show ∀ i, i + 1 - 1 = i from fun i => by omega,
    show ∀ i, N + 2 - (i + 1) - 1 = N - i from fun i => by omega,
    show N + 1 - 1 = N by omega, show N + 2 - 1 = N + 1 by omega, Nat.sub_self,
    Nat.choose_eq_zero_of_lt (show 0 < q by omega), mul_zero, add_zero, zero_tsub, zero_mul]
  exact sum_range_mul_choose_sub q N

/-! ## The negative binomial law -/

/-- The uncapped law of `B_j`: `P(B_0 = M) = [M = 0]`, `P(B_{j+1} = M) = C(M-1, 2j+1) 2^{-M}`. -/
noncomputable def nb : ℕ → ℕ → ℝ
  | 0, M => if M = 0 then 1 else 0
  | j + 1, M => ((M - 1).choose (2 * j + 1) : ℝ) / 2 ^ M

theorem nb_zero (M : ℕ) : nb 0 M = if M = 0 then 1 else 0 := by rw [nb]

theorem nb_succ (j M : ℕ) : nb (j + 1) M = ((M - 1).choose (2 * j + 1) : ℝ) / 2 ^ M := by
  rw [nb]

theorem nb_nonneg (j M : ℕ) : 0 ≤ nb j M := by
  rcases j with _ | j
  · rw [nb_zero]; split_ifs <;> norm_num
  · rw [nb_succ]; positivity

/-- **The negative binomial step.** -/
theorem sum_pasP_mul_nb (j M : ℕ) :
    ∑ b ∈ range (M + 1), pasP b * nb j (M - b) = nb (j + 1) M := by
  rcases j with _ | i
  · rw [nb_succ]
    rw [Finset.sum_eq_single M]
    · rw [Nat.sub_self, nb_zero, if_pos rfl, mul_one, show 2 * 0 + 1 = 1 by rfl,
        Nat.choose_one_right]
      unfold pasP
      rw [one_div_pow]
      ring
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [nb_zero, if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) h
  · have hN := sum_range_pred_mul_choose (q := 2 * i + 1) (by omega) M
    simp only [nb_succ]
    unfold pasP
    have hterm : ∀ b ∈ range (M + 1), (1 / 2 : ℝ) ^ b * ((b - 1 : ℕ) : ℝ) *
        (((M - b - 1).choose (2 * i + 1) : ℕ) / 2 ^ (M - b)) =
        (((b - 1) * (M - b - 1).choose (2 * i + 1) : ℕ) : ℝ) / 2 ^ M := by
      intro b hb
      rw [Finset.mem_range] at hb
      have h2 : (2 : ℝ) ^ M = 2 ^ b * 2 ^ (M - b) := by rw [← pow_add]; congr 1; omega
      rw [h2, one_div_pow]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
    congr 1
    exact_mod_cast hN

/-- **Anti-concentration of the negative binomial.** -/
theorem nb_le (j M : ℕ) (hj : 1 ≤ j) : nb j M ≤ 1 / (2 * √(2 * j)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [nb_succ]
  rcases Nat.lt_or_ge M (2 * i + 2) with hM | hM
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero, zero_div]
    positivity
  have h := NormalNumbers.CollatzMirror.BinomialLocal.choose_div_two_pow_le (M - 1) (2 * i + 1)
  have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = M := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hM1] at h
  have h2 : ((M - 1).choose (2 * i + 1) : ℝ) / 2 ^ M =
      (1 / 2) * (((M - 1).choose (2 * i + 1) : ℝ) / 2 ^ (M - 1)) := by
    have : (2 : ℝ) ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; field_simp
  rw [h2]
  have hsq : √(2 * ((i + 1 : ℕ) : ℝ)) ≤ √(M : ℝ) := by
    apply Real.sqrt_le_sqrt
    have : ((2 * i + 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    push_cast at this ⊢; linarith
  have hpos : 0 < √(2 * ((i + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  calc (1 / 2) * (((M - 1).choose (2 * i + 1) : ℝ) / 2 ^ (M - 1)) ≤ (1 / 2) * (1 / √(M : ℝ)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ (1 / 2) * (1 / √(2 * ((i + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = 1 / (2 * √(2 * ((i + 1 : ℕ) : ℝ))) := by field_simp

/-- The capped law is dominated by the negative binomial. -/
theorem lawE_point_le_nb (G : ℕ) : ∀ j c M : ℕ,
    lawE G j (fun m => if c + m = M then 1 else 0) ≤ if c ≤ M then nb j (M - c) else 0 := by
  intro j
  induction j with
  | zero =>
    intro c M
    rw [lawE_zero]
    by_cases h : c + 0 = M
    · rw [if_pos h, if_pos (by omega), show M - c = 0 by omega, nb_zero, if_pos rfl]
    · rw [if_neg h]; split_ifs <;> [exact nb_nonneg _ _; exact le_rfl]
  | succ j ih =>
    intro c M
    rw [lawE_succ]
    have hb : ∀ b ∈ range (G + 1), pasP b * lawE G j (fun m => if c + (b + m) = M then 1 else 0)
        ≤ pasP b * (if c + b ≤ M then nb j (M - (c + b)) else 0) := by
      intro b _
      refine mul_le_mul_of_nonneg_left ?_ (pasP_nonneg b)
      have := ih (c + b) M
      simp only [add_assoc] at this
      exact this
    refine (Finset.sum_le_sum hb).trans ?_
    by_cases hcM : c ≤ M
    · rw [if_pos hcM, ← sum_pasP_mul_nb]
      calc ∑ b ∈ range (G + 1), pasP b * (if c + b ≤ M then nb j (M - (c + b)) else 0)
          = ∑ b ∈ range (G + 1), (if b ∈ range (M - c + 1) then
              pasP b * nb j (M - c - b) else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases h : c + b ≤ M
            · rw [if_pos h, if_pos (by rw [Finset.mem_range]; omega),
                show M - (c + b) = M - c - b by omega]
            · rw [if_neg h, if_neg (by rw [Finset.mem_range]; omega), mul_zero]
        _ = ∑ b ∈ range (G + 1) ∩ range (M - c + 1), pasP b * nb j (M - c - b) := by
            rw [← Finset.sum_filter]; congr 1
        _ ≤ ∑ b ∈ range (M - c + 1), pasP b * nb j (M - c - b) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun b _ _ => mul_nonneg (pasP_nonneg b) (nb_nonneg _ _))
    · rw [if_neg hcM]
      refine le_of_eq (Finset.sum_eq_zero fun b _ => ?_)
      rw [if_neg (by omega), mul_zero]

/-- **Anti-concentration of the capped gap sum**: `P(B_j = M) ≤ 1/(2√(2j))`. -/
theorem lawE_point_le (G j M : ℕ) (hj : 1 ≤ j) :
    lawE G j (fun m => if m = M then 1 else 0) ≤ 1 / (2 * √(2 * j)) := by
  have := lawE_point_le_nb G j 0 M
  simp only [zero_add, zero_le, if_true, Nat.sub_zero] at this
  exact this.trans (nb_le j M hj)

/-! ## Moments of the capped gap -/

theorem sum_pasP (G : ℕ) : ∑ b ∈ range (G + 1), pasP b = 1 - ((G : ℝ) + 1) * (1 / 2) ^ G := by
  induction G with
  | zero => simp [pasP]
  | succ G ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pasP
    rw [show G + 1 - 1 = G by omega]
    push_cast
    ring

theorem sum_pasP_mul (G : ℕ) : ∑ b ∈ range (G + 1), pasP b * b =
    4 - ((G : ℝ) ^ 2 + 3 * G + 4) * (1 / 2) ^ G := by
  induction G with
  | zero => simp [pasP]
  | succ G ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pasP
    rw [show G + 1 - 1 = G by omega]
    push_cast
    ring

theorem sum_pasP_mul_sq (G : ℕ) : ∑ b ∈ range (G + 1), pasP b * (b : ℝ) ^ 2 =
    20 - ((G : ℝ) ^ 3 + 5 * G ^ 2 + 14 * G + 20) * (1 / 2) ^ G := by
  induction G with
  | zero => simp [pasP]
  | succ G ih =>
    rw [Finset.sum_range_succ, ih]
    unfold pasP
    rw [show G + 1 - 1 = G by omega]
    push_cast
    ring

/-- The capped mass. -/
noncomputable def massG (G : ℕ) : ℝ := ∑ b ∈ range (G + 1), pasP b

/-- The capped mean `μ = Σ p_b b / Σ p_b`. -/
noncomputable def muG (G : ℕ) : ℝ := (∑ b ∈ range (G + 1), pasP b * b) / massG G

theorem massG_ge_half {G : ℕ} (hG : 3 ≤ G) : 1 / 2 ≤ massG G := by
  unfold massG
  rw [sum_pasP]
  -- `(G + 1) 2^{-G} ≤ 1/2` for `G ≥ 3`
  have key : ∀ n : ℕ, ((n : ℝ) + 3 + 1) * (1 / 2) ^ (n + 3) ≤ 1 / 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h : ((n + 1 : ℕ) : ℝ) + 3 + 1 ≤ 2 * ((n : ℝ) + 3 + 1) := by push_cast; linarith
      calc (((n + 1 : ℕ) : ℝ) + 3 + 1) * (1 / 2) ^ (n + 1 + 3)
          = (((n + 1 : ℕ) : ℝ) + 3 + 1) * ((1 / 2) * (1 / 2) ^ (n + 3)) := by ring
        _ ≤ (2 * ((n : ℝ) + 3 + 1)) * ((1 / 2) * (1 / 2) ^ (n + 3)) := by gcongr
        _ = ((n : ℝ) + 3 + 1) * (1 / 2) ^ (n + 3) := by ring
        _ ≤ 1 / 2 := ih
  obtain ⟨n, rfl⟩ : ∃ n, G = n + 3 := ⟨G - 3, by omega⟩
  have := key n
  push_cast at this ⊢
  linarith

theorem massG_le_one (G : ℕ) : massG G ≤ 1 := sum_pasP_le_one G

theorem massG_pos {G : ℕ} (hG : 3 ≤ G) : 0 < massG G := by
  have := massG_ge_half hG; linarith

/-- The capped mean is at most `4`. -/
theorem muG_le {G : ℕ} (hG : 3 ≤ G) : muG G ≤ 4 := by
  unfold muG
  rw [div_le_iff₀ (massG_pos hG)]
  unfold massG
  rw [sum_pasP_mul, sum_pasP]
  have : (0 : ℝ) ≤ (G : ℝ) * (G - 1) * (1 / 2) ^ G := by
    have : (1 : ℝ) ≤ G := by exact_mod_cast (show 1 ≤ G by omega)
    have : (0 : ℝ) ≤ (G : ℝ) - 1 := by linarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg G) this) (by positivity)
  linarith

/-- The capped mean is at least `4 - 2G² 2^{-G}`. -/
theorem le_muG {G : ℕ} (hG : 3 ≤ G) : 4 - 2 * (G : ℝ) ^ 2 * (1 / 2) ^ G ≤ muG G := by
  have hm := massG_ge_half hG
  have hmpos := massG_pos hG
  unfold muG
  rw [le_div_iff₀ hmpos]
  have hs := sum_pasP_mul G
  have ha : massG G = 1 - ((G : ℝ) + 1) * (1 / 2) ^ G := sum_pasP G
  rw [hs]
  -- `4 a - Σ p b = G (G - 1) 2^{-G} ≤ 2 G² 2^{-G} a` since `a ≥ 1/2`
  have hp : (0 : ℝ) ≤ (1 / 2) ^ G := by positivity
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have e : 4 * massG G - (4 - ((G : ℝ) ^ 2 + 3 * G + 4) * (1 / 2) ^ G) =
      (G : ℝ) * (G - 1) * (1 / 2) ^ G := by rw [ha]; ring
  have h2 : (G : ℝ) * (G - 1) * (1 / 2) ^ G ≤ 2 * (G : ℝ) ^ 2 * (1 / 2) ^ G * massG G := by
    have h3 : (G : ℝ) * (G - 1) ≤ (G : ℝ) ^ 2 := by
      have : (G : ℝ) * (G - 1) = (G : ℝ) ^ 2 - G := by ring
      linarith
    have h4 : (G : ℝ) ^ 2 * (1 / 2) ^ G ≤ 2 * (G : ℝ) ^ 2 * (1 / 2) ^ G * massG G := by
      have h0 : (0 : ℝ) ≤ (G : ℝ) ^ 2 * (1 / 2) ^ G := by positivity
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * massG G by linarith) h0
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 hp
    linarith
  linarith

/-! ## Chebyshev -/

theorem lawE_sum_mul_const (G j : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    lawE G j (fun m => f m * c) = lawE G j f * c := by
  rw [show (fun m => f m * c) = (fun m => c * f m) from funext fun m => mul_comm _ _,
    lawE_const_mul, mul_comm]

/-- The capped variance proxy: `Σ p_b (b - μ)² ≤ 20`. -/
theorem sum_pasP_var_le {G : ℕ} (hG : 3 ≤ G) :
    ∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2 ≤ 20 := by
  have hmpos := massG_pos hG
  have hmean : ∑ b ∈ range (G + 1), pasP b * b = muG G * massG G := by
    unfold muG; field_simp
  have e : ∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2 =
      ∑ b ∈ range (G + 1), pasP b * (b : ℝ) ^ 2 - muG G ^ 2 * massG G := by
    have : ∀ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2 =
        pasP b * (b : ℝ) ^ 2 - 2 * muG G * (pasP b * b) + muG G ^ 2 * pasP b := by
      intro b _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hmean]
    unfold massG; ring
  rw [e, sum_pasP_mul_sq]
  have : 0 ≤ muG G ^ 2 * massG G := mul_nonneg (sq_nonneg _) hmpos.le
  have : (0 : ℝ) ≤ ((G : ℝ) ^ 3 + 5 * G ^ 2 + 14 * G + 20) * (1 / 2) ^ G := by positivity
  linarith

/-- **The second moment of the capped gap sum about `μ j` grows at most linearly.** -/
theorem lawE_sq_le {G : ℕ} (hG : 3 ≤ G) : ∀ j : ℕ,
    lawE G j (fun m => ((m : ℝ) - muG G * j) ^ 2) ≤ 20 * j := by
  have hmpos := massG_pos hG
  have hm1 := massG_le_one G
  have hmean : ∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) = 0 := by
    have : ∑ b ∈ range (G + 1), pasP b * b = muG G * massG G := by unfold muG; field_simp
    rw [show (∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G)) =
        ∑ b ∈ range (G + 1), pasP b * b - muG G * massG G by
      unfold massG; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring]
    rw [this, sub_self]
  intro j
  induction j with
  | zero => rw [lawE_zero]; simp
  | succ j ih =>
    rw [lawE_succ]
    set X1 := lawE G j (fun m => (m : ℝ) - muG G * j)
    set X0 := lawE G j (fun _ => (1 : ℝ))
    set X2 := lawE G j (fun m => ((m : ℝ) - muG G * j) ^ 2)
    have hX0 : X0 ≤ 1 := lawE_one_le G j
    have hX2 : 0 ≤ X2 := lawE_nonneg G j _ fun m => sq_nonneg _
    have hexp : ∀ b : ℕ, lawE G j (fun m => (((b + m : ℕ) : ℝ) - muG G * ((j + 1 : ℕ) : ℝ)) ^ 2)
        = ((b : ℝ) - muG G) ^ 2 * X0 + 2 * ((b : ℝ) - muG G) * X1 + X2 := by
      intro b
      have : (fun m : ℕ => (((b + m : ℕ) : ℝ) - muG G * ((j + 1 : ℕ) : ℝ)) ^ 2) =
          fun m : ℕ => (((b : ℝ) - muG G) ^ 2 * 1 + 2 * ((b : ℝ) - muG G) *
            ((m : ℝ) - muG G * j)) + ((m : ℝ) - muG G * j) ^ 2 := by
        funext m; push_cast; ring
      rw [this, lawE_add, lawE_add, lawE_const_mul, lawE_const_mul]
    simp only [hexp]
    have e : ∑ b ∈ range (G + 1), pasP b * (((b : ℝ) - muG G) ^ 2 * X0 +
        2 * ((b : ℝ) - muG G) * X1 + X2) =
        (∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2) * X0 +
        2 * X1 * (∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G)) + massG G * X2 := by
      unfold massG
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, hmean, mul_zero, add_zero]
    have hv := sum_pasP_var_le hG
    have hv0 : 0 ≤ ∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2 :=
      Finset.sum_nonneg fun b _ => mul_nonneg (pasP_nonneg b) (sq_nonneg _)
    have hX00 : 0 ≤ X0 := lawE_nonneg G j _ fun _ => zero_le_one
    have hA : (∑ b ∈ range (G + 1), pasP b * ((b : ℝ) - muG G) ^ 2) * X0 ≤ 20 :=
      (mul_le_of_le_one_right hv0 hX0).trans hv
    have hB : massG G * X2 ≤ X2 := mul_le_of_le_one_left hX2 hm1
    push_cast
    linarith

/-- **Chebyshev for the capped gap sum.** -/
theorem lawE_cheb {G : ℕ} (hG : 3 ≤ G) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    lawE G j (fun m => if y ≤ |(m : ℝ) - muG G * j| then 1 else 0) ≤ 20 * j / y ^ 2 := by
  have h : ∀ m : ℕ, (if y ≤ |(m : ℝ) - muG G * j| then (1 : ℝ) else 0) ≤
      ((m : ℝ) - muG G * j) ^ 2 * (1 / y ^ 2) := by
    intro m
    split_ifs with hm
    · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      have := sq_le_sq' (by linarith [abs_nonneg ((m : ℝ) - muG G * j)]) hm
      rwa [sq_abs] at this
    · positivity
  calc lawE G j (fun m => if y ≤ |(m : ℝ) - muG G * j| then 1 else 0)
      ≤ lawE G j (fun m => ((m : ℝ) - muG G * j) ^ 2 * (1 / y ^ 2)) := lawE_mono G j _ _ h
    _ = lawE G j (fun m => ((m : ℝ) - muG G * j) ^ 2) * (1 / y ^ 2) := lawE_sum_mul_const _ _ _ _
    _ ≤ 20 * j * (1 / y ^ 2) := mul_le_mul_of_nonneg_right (lawE_sq_le hG j) (by positivity)
    _ = 20 * j / y ^ 2 := by ring

end NormalNumbers.ConjecturePoolCollatzFourier
