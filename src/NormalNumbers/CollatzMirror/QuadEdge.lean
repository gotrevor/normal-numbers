/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.NewtonStrata

/-!
# The quadratic stratum is bounded by its critical value tail (lane G, lap 31)

`quadStratumBounded_of_tail : QuadCriticalTail → QuadStratumBounded`.

Per pair (`quad_term_le`): take the critical point `s₀` of `quadStratum_localQuad` with
`3^{n+6} ∣ F'(s₀)` and let `K'` be the exact valuation of the critical value `V = F(s₀)`, capped at
`n + 1`.  If `K' < 5` or `K' − 5` is odd there is no root (`card_roots_eq_zero_of_critical`); if
`K' = 5 + 2m ≤ n` the contribution is `≤ 2·3^{5+m}` (`card_roots_le_of_critical`); if
`3^{n+1} ∣ V` it is `≤ 3^{n+1−j}`, `j = ⌊(n−3)/2⌋` (`card_roots_le_of_critical_deep`).  In every
case the contribution is at most `243 + Σ_{K ≤ n+1} 2·3^{⌊(K+5)/2⌋+1}·[critical event K]`, and the
sum over pairs is bounded by the node.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial
open NormalNumbers.CollatzMirror.Ratio (wt wt_nonneg)

section Critical

variable {F G : ℤ[X]} {V lam u s₀ : ℤ} {α : ℕ}

/-- A root whose offset is divisible by `3^j` forces `3^K ∣ V` for `K ≤ α + 2j`, `K ≤ L`. -/
theorem dvd_V_of_root (hF : LocalQuad F V lam u s₀ α G) {L K j : ℕ} (hKL : K ≤ L)
    (hj : K ≤ α + 2 * j) (hl : (3 : ℤ) ^ L ∣ lam) {s : ℤ} (hs : (3 : ℤ) ^ L ∣ F.eval s)
    (hx : (3 : ℤ) ^ j ∣ s - s₀) : (3 : ℤ) ^ K ∣ V := by
  obtain ⟨y, hy⟩ := hx
  have hK : (3 : ℤ) ^ K ∣ 3 ^ L := pow_dvd_pow 3 hKL
  have hid : V = F.eval s - lam * (s - s₀) -
      3 ^ α * (s - s₀) ^ 2 * (u + 3 * ((s - s₀) * G.eval s)) := by rw [hF s]; ring
  rw [hid]
  refine dvd_sub (dvd_sub (hK.trans hs) (dvd_mul_of_dvd_left (hK.trans hl) _)) ?_
  have h2 : (s - s₀) ^ 2 = 3 ^ (2 * j) * y ^ 2 := by rw [hy]; ring
  rw [h2]
  have h3 : (3 : ℤ) ^ K ∣ 3 ^ α * 3 ^ (2 * j) := by rw [← pow_add]; exact pow_dvd_pow 3 hj
  exact dvd_trans h3 ⟨y ^ 2 * (u + 3 * ((s - s₀) * G.eval s)), by ring⟩

/-- No roots when the critical value has valuation `K < α`, or `K − α` odd. -/
theorem card_roots_eq_zero_of_critical (hF : LocalQuad F V lam u s₀ α G) (hu : ¬ (3 : ℤ) ∣ u)
    {L K : ℕ} (hKL : K < L) (hV : (3 : ℤ) ^ K ∣ V) (hV' : ¬ (3 : ℤ) ^ (K + 1) ∣ V)
    (hl : (3 : ℤ) ^ L ∣ lam) (hcase : K < α ∨ ∃ m, K = α + 2 * m + 1) (M : ℕ) :
    ((range (3 ^ M)).filter (fun s : ℕ => (3 : ℤ) ^ L ∣ F.eval (s : ℤ))).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s _ hs
  rcases hcase with h | ⟨m, rfl⟩
  · exact hV' (dvd_V_of_root hF (j := 0) (by omega) (by omega) hl hs (by simp))
  · have hK : (3 : ℤ) ^ (α + 2 * m + 1) ∣ 3 ^ L := pow_dvd_pow 3 hKL.le
    have hx := three_pow_dvd_of_root hF hu hV (hK.trans hl) (hK.trans hs) m le_rfl
    exact hV' (dvd_V_of_root hF (j := m + 1) (by omega) (by omega) hl hs hx)

end Critical

/-- The exact valuation below a non-divisibility. -/
theorem exists_exact_val (V : ℤ) : ∀ K : ℕ, ¬ (3 : ℤ) ^ (K + 1) ∣ V →
    ∃ K' ≤ K, (3 : ℤ) ^ K' ∣ V ∧ ¬ (3 : ℤ) ^ (K' + 1) ∣ V
  | 0, h => ⟨0, le_rfl, by simp, h⟩
  | K + 1, h => by
      by_cases h' : (3 : ℤ) ^ (K + 1) ∣ V
      · exact ⟨K + 1, le_rfl, h', h⟩
      · obtain ⟨K', hK', h1, h2⟩ := exists_exact_val V K h'
        exact ⟨K', by omega, h1, h2⟩

open Classical in
/-- The critical event at depth `K`. -/
def CritEvent (e K : ℕ) (w w' : List ℕ) : Prop :=
  ∃ s₀ : ℤ, (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e w w').derivative.eval s₀ ∧
    (3 : ℤ) ^ K ∣ (pairPolyS e w w').eval s₀

open Classical in
/-- **Per-pair bound in the quadratic stratum.** -/
theorem quad_term_le {e n : ℕ} {w w' : List ℕ} (hq : QuadStratum e w w') :
    (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n ≤
      243 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
        (if CritEvent e K w w' then 1 else 0) := by
  have hsum0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
      (if CritEvent e K w w' then 1 else 0) :=
    sum_nonneg fun K _ => by split_ifs <;> positivity
  have hterm : ∀ K ∈ range (n + 2), CritEvent e K w w' →
      2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
        (if CritEvent e K w w' then 1 else 0) := by
    intro K hK hev
    have := single_le_sum (f := fun K => 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
      (if CritEvent e K w w' then 1 else 0)) (fun K _ => by split_ifs <;> positivity) hK
    simpa [hev] using this
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  have hval : (3 : ℝ) ^ (n + 1) * diskCount e n w w' / 3 ^ n = 3 * diskCount e n w w' := by
    field_simp; ring
  rw [hval]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have hc : (diskCount e n w w' : ℝ) ≤ 81 := by
      have := diskCount_le_pow e n w w'
      have h81 : 3 ^ n ≤ 81 := by
        calc 3 ^ n ≤ 3 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 81 := by norm_num
      exact_mod_cast this.trans h81
    linarith
  obtain ⟨s₀, u, G, hu, hl, hF⟩ := quadStratum_localQuad hq (n + 6)
  have hl1 : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').derivative.eval s₀ :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hl
  rw [diskCount_eq_card_pairPolyS]
  by_cases hV : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').eval s₀
  · -- invisible critical value
    have hc := card_roots_le_of_critical_deep hF hu (L := n + 1) (j := (n - 3) / 2) (by omega)
      (by omega) hV hl1 n
    have hev : CritEvent e (n + 1) w w' :=
      ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hl, hV⟩
    have hT := hterm (n + 1) (mem_range.2 (by omega)) hev
    have hc' : (3 : ℝ) * (((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
        (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ 2 * (3 : ℝ) ^ ((n + 1 + 5) / 2 + 1) := by
      have h1 : (((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
          (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ (3 : ℝ) ^ (n - (n - 3) / 2) := by
        exact_mod_cast hc
      have h2 : (3 : ℝ) * 3 ^ (n - (n - 3) / 2) ≤ 2 * (3 : ℝ) ^ ((n + 1 + 5) / 2 + 1) := by
        rw [← pow_succ']
        have : (3 : ℝ) ^ (n - (n - 3) / 2 + 1) ≤ (3 : ℝ) ^ ((n + 1 + 5) / 2 + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [pow_pos (by norm_num : (0 : ℝ) < 3) ((n + 1 + 5) / 2 + 1)]
      linarith
    linarith
  · obtain ⟨K', hK'n, hK'1, hK'2⟩ := exists_exact_val _ n hV
    have hlK : (3 : ℤ) ^ (n + 1) ∣ (pairPolyS e w w').derivative.eval s₀ := hl1
    rcases Nat.lt_or_ge K' 5 with h5 | h5
    · rw [card_roots_eq_zero_of_critical hF hu (by omega) hK'1 hK'2 hlK (Or.inl h5) n]
      push_cast; linarith
    obtain ⟨m, hm | hm⟩ : ∃ m, K' = 5 + 2 * m ∨ K' = 5 + 2 * m + 1 :=
      ⟨(K' - 5) / 2, by omega⟩
    · subst hm
      have hc := card_roots_le_of_critical hF hu (L := n + 1) (m := m) (by omega) hK'1 hK'2 hlK n
      have hev : CritEvent e (5 + 2 * m) w w' :=
        ⟨s₀, dvd_trans (pow_dvd_pow 3 (by omega)) hl, hK'1⟩
      have hT := hterm (5 + 2 * m) (mem_range.2 (by omega)) hev
      have hidx : n - (n + 1 - 5 - m) = 4 + m := by omega
      rw [hidx] at hc
      have h1 : (((range (3 ^ n)).filter (fun s : ℕ => (3 : ℤ) ^ (n + 1) ∣
          (pairPolyS e w w').eval (s : ℤ))).card : ℝ) ≤ 2 * (3 : ℝ) ^ (4 + m) := by
        exact_mod_cast hc
      have h2 : (3 : ℝ) * (2 * 3 ^ (4 + m)) ≤ 2 * (3 : ℝ) ^ ((5 + 2 * m + 5) / 2 + 1) := by
        have hidx2 : (5 + 2 * m + 5) / 2 + 1 = (4 + m) + 2 := by omega
        rw [hidx2, pow_add _ (4 + m) 2]
        have : (0 : ℝ) < 3 ^ (4 + m) := by positivity
        nlinarith
      linarith
    · rw [card_roots_eq_zero_of_critical hF hu (by omega) hK'1 hK'2 hlK
        (Or.inr ⟨m, by omega⟩) n]
      push_cast; linarith

/-- `Σ_{K < N} x^{⌊K/2⌋} ≤ 2/(1 − x)` for `0 ≤ x < 1`. -/
theorem sum_range_pow_half_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ K ∈ range N, x ^ (K / 2) ≤ 2 / (1 - x) := by
  have hpair : ∀ N, ∑ K ∈ range (2 * N), x ^ (K / 2) = 2 * ∑ J ∈ range N, x ^ J := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, show (2 * N + 1) / 2 = N by omega, show 2 * N / 2 = N by omega]
      ring
  have hgeom : ∀ N, ∑ J ∈ range N, x ^ J ≤ 1 / (1 - x) := by
    intro N
    have h := mul_neg_geom_sum x N
    rw [le_div_iff₀ (by linarith)]
    have : 0 ≤ x ^ N := pow_nonneg hx0 N
    nlinarith [h]
  calc ∑ K ∈ range N, x ^ (K / 2) ≤ ∑ K ∈ range (2 * N), x ^ (K / 2) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => pow_nonneg hx0 _
    _ = 2 * ∑ J ∈ range N, x ^ J := hpair N
    _ ≤ 2 * (1 / (1 - x)) := by linarith [hgeom N]
    _ = 2 / (1 - x) := by ring

open Classical in
/-- **Edge: the critical value tail bounds the quadratic stratum.** -/
@[blueprint (title := "Objective B: the quadratic Newton stratum is bounded once the critical value tail QuadCriticalTail holds")]
theorem quadStratumBounded_of_tail (h : QuadCriticalTail) : QuadStratumBounded := by
  obtain ⟨C, κ, hκ0, hκ, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h0 := hC 3 0 0 (by norm_num)
    have hnn : (0 : ℝ) ≤ ∑' p : (Fin 0 → ℕ) × (Fin 0 → ℕ), wt p.1 * wt p.2 *
        (if QuadStratum 3 (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
          (3 : ℤ) ^ (0 + 5) ∣ (pairPolyS 3 (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
          (3 : ℤ) ^ 0 ∣ (pairPolyS 3 (List.ofFn p.1) (List.ofFn p.2)).eval s₀
          then (1 : ℝ) else 0) :=
      tsum_nonneg fun p => by
        have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
    have h1 := hnn.trans h0
    simpa using h1
  have h3κ : 0 < 1 - 3 * κ := by linarith
  set B : ℝ := 243 + 162 * C * (2 / (1 - 3 * κ)) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    have h2 := div_pos (by norm_num : (0 : ℝ) < 2) h3κ
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 162) hC0) h2.le
    linarith
  refine ⟨B, fun e n he => ?_⟩
  have he1 : (1 : ℝ) ≤ e + 1 := by have : (0 : ℝ) ≤ e := e.cast_nonneg; linarith
  suffices hs : diskCollQuad e n ≤ B by nlinarith
  -- the indicator of the node, pair by pair
  set ind : ℕ → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun K p => wt p.1 * wt p.2 *
    (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) ∧ ∃ s₀ : ℤ,
      (3 : ℤ) ^ (K + 5) ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).derivative.eval s₀ ∧
      (3 : ℤ) ^ K ∣ (pairPolyS e (List.ofFn p.1) (List.ofFn p.2)).eval s₀ then (1 : ℝ) else 0)
    with hind
  have hind0 : ∀ K p, 0 ≤ ind K p := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2; split_ifs <;> positivity
  have hindle : ∀ K p, ind K p ≤ wt p.1 * wt p.2 := fun K p => by
    simp only [hind]; have := wt_nonneg p.1; have := wt_nonneg p.2
    split_ifs <;> nlinarith
  have hsind : ∀ K, Summable (ind K) := fun K =>
    Summable.of_nonneg_of_le (hind0 K) (hindle K) (hasSum_wt_prod n).summable
  have hpt : ∀ p : (Fin n → ℕ) × (Fin n → ℕ), wt p.1 * wt p.2 *
      (if QuadStratum e (List.ofFn p.1) (List.ofFn p.2) then
        (3 : ℝ) ^ (n + 1) * diskCount e n (List.ofFn p.1) (List.ofFn p.2) / 3 ^ n else 0) ≤
      243 * (wt p.1 * wt p.2) + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p := by
    intro p
    have hw : 0 ≤ wt p.1 * wt p.2 := mul_nonneg (wt_nonneg _) (wt_nonneg _)
    have hs0 : 0 ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p :=
      sum_nonneg fun K _ => mul_nonneg (by positivity) (hind0 K p)
    by_cases hq : QuadStratum e (List.ofFn p.1) (List.ofFn p.2)
    · rw [if_pos hq]
      have hb := quad_term_le (n := n) hq
      have heq : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p =
          wt p.1 * wt p.2 * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
            (if CritEvent e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun K _ => ?_
        simp only [hind]
        by_cases hE : CritEvent e K (List.ofFn p.1) (List.ofFn p.2)
        · rw [if_pos hE, if_pos]
          · ring
          · exact ⟨hq, hE⟩
        · rw [if_neg hE, if_neg]
          · ring
          · exact fun h => hE h.2
      rw [heq]
      calc _ ≤ wt p.1 * wt p.2 * (243 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) *
            (if CritEvent e K (List.ofFn p.1) (List.ofFn p.2) then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hb hw
        _ = _ := by ring
    · rw [if_neg hq, mul_zero]; nlinarith
  have hsR : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) => 243 * (wt p.1 * wt p.2) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p) :=
    ((hasSum_wt_prod n).summable.mul_left 243).add
      (summable_sum fun K _ => (hsind K).mul_left _)
  unfold diskCollQuad
  calc _ ≤ ∑' p : (Fin n → ℕ) × (Fin n → ℕ), (243 * (wt p.1 * wt p.2) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ind K p) :=
        Summable.tsum_le_tsum hpt (summable_stratum_term (QuadStratum e) e n) hsR
    _ = 243 + ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ∑' p, ind K p := by
        rw [Summable.tsum_add ((hasSum_wt_prod n).summable.mul_left 243)
          (summable_sum fun K _ => (hsind K).mul_left _), tsum_mul_left,
          (hasSum_wt_prod n).tsum_eq, mul_one,
          Summable.tsum_finsetSum fun K _ => (hsind K).mul_left _]
        congr 1
        exact sum_congr rfl fun K _ => tsum_mul_left
    _ ≤ 243 + ∑ K ∈ range (n + 2), 162 * C * (3 * κ) ^ (K / 2) := by
        refine add_le_add le_rfl (sum_le_sum fun K _ => ?_)
        have hnode := hC e n K he
        have hpow : (3 : ℝ) ^ ((K + 5) / 2 + 1) ≤ 81 * 3 ^ (K / 2) := by
          have : (K + 5) / 2 + 1 ≤ K / 2 + 4 := by omega
          calc (3 : ℝ) ^ ((K + 5) / 2 + 1) ≤ 3 ^ (K / 2 + 4) :=
                pow_le_pow_right₀ (by norm_num) this
            _ = 81 * 3 ^ (K / 2) := by rw [pow_add]; ring
        have hk : ∑' p, ind K p ≤ C * κ ^ (K / 2) := hnode
        have hk0 : 0 ≤ ∑' p, ind K p := tsum_nonneg (hind0 K)
        calc 2 * (3 : ℝ) ^ ((K + 5) / 2 + 1) * ∑' p, ind K p
            ≤ 2 * (81 * 3 ^ (K / 2)) * (C * κ ^ (K / 2)) := by
              apply mul_le_mul (by linarith) hk hk0 (by positivity)
          _ = 162 * C * (3 * κ) ^ (K / 2) := by rw [mul_pow]; ring
    _ ≤ B := by
        rw [← mul_sum, hB]
        have := sum_range_pow_half_le (x := 3 * κ) (by positivity) (by linarith) (n + 2)
        have : 0 ≤ 162 * C := mul_nonneg (by norm_num) hC0
        nlinarith

end NormalNumbers.CollatzMirror.Sibling
