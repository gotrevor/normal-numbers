/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicShape

/-!
# The cubic stratum: the non-degenerate critical class (lane G, lap 40)

At the critical level `ω = v_3 W = 7 + 2λ` of the inflection form, the same-class difference
quotient is `3^{7+2λ}(w₀ + u c² + 3⋯)`.  If `3 ∤ w₀ + u` the class is simple
(`dvd_sub_of_critnd`, `card_critnd_le`); the other case is `cubic_critClass_card_le`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

section Infl

variable {F H : ℤ[X]} {V W Q u t : ℤ}

/-- **Non-degenerate critical class: simple.** -/
theorem dvd_sub_of_critnd (hF : InflForm F V W Q u t H) {l N : ℕ} {w₀ c : ℤ}
    (hW : W = 3 ^ (7 + 2 * l) * w₀) (hnd : ¬ (3 : ℤ) ∣ w₀ + u) (hc : ¬ (3 : ℤ) ∣ c)
    (hQ : (3 : ℤ) ^ (8 + l) ∣ Q) (hN : 7 + 2 * l ≤ N) {s₁ s₂ : ℤ} (h1 : (3 : ℤ) ^ N ∣ F.eval s₁)
    (h2 : (3 : ℤ) ^ N ∣ F.eval s₂)
    (hc1 : (3 : ℤ) ^ (l + 1) ∣ s₁ - t - c * 3 ^ l) (hc2 : (3 : ℤ) ^ (l + 1) ∣ s₂ - t - c * 3 ^ l) :
    (3 : ℤ) ^ (N - (7 + 2 * l)) ∣ s₁ - s₂ := by
  obtain ⟨q, hq⟩ := inflForm_sub hF s₁ s₂
  obtain ⟨k₁, hk₁⟩ := hc1
  obtain ⟨k₂, hk₂⟩ := hc2
  obtain ⟨Q', hQ'⟩ := hQ
  obtain ⟨j, hj⟩ := sq_sub_one_of_not_dvd hc
  have ha : s₁ - t = 3 ^ l * (c + 3 * k₁) := by linear_combination hk₁
  have hb : s₂ - t = 3 ^ l * (c + 3 * k₂) := by linear_combination hk₂
  set r : ℤ := Q' * (c + 3 * k₁ + (c + 3 * k₂)) + u * j + u * (c * (k₁ + k₂) +
      (k₁ ^ 2 + k₁ * k₂ + k₂ ^ 2)) +
    3 ^ l * (((c + 3 * k₁) ^ 3 + (c + 3 * k₁) ^ 2 * (c + 3 * k₂) + (c + 3 * k₁) * (c + 3 * k₂) ^ 2 +
      (c + 3 * k₂) ^ 3) * H.eval s₁ + 3 ^ l * (c + 3 * k₂) ^ 4 * q) with hr
  have hbr : W + Q * ((s₁ - t) + (s₂ - t)) +
      3 ^ 6 * u * ((s₁ - t) ^ 2 + (s₁ - t) * (s₂ - t) + (s₂ - t) ^ 2) +
      3 ^ 8 * (((s₁ - t) ^ 3 + (s₁ - t) ^ 2 * (s₂ - t) + (s₁ - t) * (s₂ - t) ^ 2 + (s₂ - t) ^ 3) *
        H.eval s₁ + (s₂ - t) ^ 4 * q) = 3 ^ (7 + 2 * l) * ((w₀ + u) + 3 * r) := by
    rw [hr, hW, hQ', ha, hb]
    linear_combination (3 ^ (7 + 2 * l) * u) * hj
  rw [hbr] at hq
  exact dvd_sub_of_bracket hN h1 h2 hq (three_not_dvd_unit_add hnd)

end Infl

section Count

variable {F H : ℤ[X]} {V W Q u t : ℤ}

/-- **Non-degenerate critical class count.** -/
theorem card_critnd_le (hF : InflForm F V W Q u t H) {l N M : ℕ} {w₀ c : ℤ}
    (hW : W = 3 ^ (7 + 2 * l) * w₀) (hnd : ¬ (3 : ℤ) ∣ w₀ + u) (hc : ¬ (3 : ℤ) ∣ c)
    (hQ : (3 : ℤ) ^ (N + 8) ∣ Q) :
    (levelSet F t M N l c).card ≤
      if (3 : ℤ) ^ (min N (6 + 3 * l)) ∣ V then 3 ^ (M - max (N - (7 + 2 * l)) (l + 1)) else 0 := by
  refine card_le_ite (card_le_of_int_dvd (filter_subset _ _) fun s hs s' hs' => ?_) ?_
  · refine dvd_max_of_dvd ?_ (levelSet_sub_dvd hs hs')
    rcases Nat.lt_or_ge N (7 + 2 * l) with hN | hN
    · rw [show N - (7 + 2 * l) = 0 by omega, pow_zero]; exact one_dvd _
    · exact dvd_sub_of_critnd hF hW hnd hc (dvd_trans (pow_dvd_pow 3 (by omega)) hQ) hN
        (mem_filter.1 hs).2.1 (mem_filter.1 hs').2.1 (mem_filter.1 hs).2.2 (mem_filter.1 hs').2.2
  · rintro ⟨s, hs⟩
    have h1 := (mem_filter.1 hs).2.1
    obtain ⟨a, ha⟩ := levelSet_off_dvd hs
    obtain ⟨q', hq'⟩ := hQ
    refine dvd_V_of_infl_root hF (min_le_left _ _) h1 ?_ ?_ ?_ ?_
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : 6 + 3 * l ≤ 7 + 2 * l + l))) ⟨w₀ * a, ?_⟩
      rw [hW, ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_left _ _).trans (by omega : N ≤ N + 8)))
        ⟨q' * ((s : ℤ) - t) ^ 2, ?_⟩
      rw [hq']; ring
    · refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨u * a ^ 3, ?_⟩
      rw [ha]; ring
    · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
        (by omega : 6 + 3 * l ≤ 8 + 4 * l))) ⟨a ^ 4 * H.eval (s : ℤ), ?_⟩
      rw [ha]; ring

/-- **The gate of a level class**: a root at level `l` forces `3^{min(N, 6+3l)} ∣ V`. -/
theorem levelSet_gate (hF : InflForm F V W Q u t H) {l N M : ℕ} {c : ℤ}
    (hW : (3 : ℤ) ^ (6 + 2 * l) ∣ W) (hQ : (3 : ℤ) ^ (N + 8) ∣ Q) {s : ℕ}
    (hs : s ∈ levelSet F t M N l c) : (3 : ℤ) ^ (min N (6 + 3 * l)) ∣ V := by
  have h1 := (mem_filter.1 hs).2.1
  obtain ⟨a, ha⟩ := levelSet_off_dvd hs
  obtain ⟨w', hw'⟩ := hW
  obtain ⟨q', hq'⟩ := hQ
  refine dvd_V_of_infl_root hF (min_le_left _ _) h1 ?_ ?_ ?_ ?_
  · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
      (by omega : 6 + 3 * l ≤ 6 + 2 * l + l))) ⟨w' * a, ?_⟩
    rw [hw', ha]; ring
  · refine dvd_trans (pow_dvd_pow 3 ((min_le_left _ _).trans (by omega : N ≤ N + 8)))
      ⟨q' * ((s : ℤ) - t) ^ 2, ?_⟩
    rw [hq']; ring
  · refine dvd_trans (pow_dvd_pow 3 (min_le_right _ _)) ⟨u * a ^ 3, ?_⟩
    rw [ha]; ring
  · refine dvd_trans (pow_dvd_pow 3 ((min_le_right _ _).trans
      (by omega : 6 + 3 * l ≤ 8 + 4 * l))) ⟨a ^ 4 * H.eval (s : ℤ), ?_⟩
    rw [ha]; ring

end Count

/-! ### The per-class bound -/

/-- The inflection event: an approximate inflection point (precision `P`) at which
`3^a ∣ G'` and `3^b ∣ G`. -/
def InflEv (P a b : ℕ) (G : ℤ[X]) : Prop :=
  ∃ t : ℤ, (3 : ℤ) ^ P ∣ (hasseDeriv 2 G).eval t ∧ (3 : ℤ) ^ a ∣ G.derivative.eval t ∧
    (3 : ℤ) ^ b ∣ G.eval t

theorem card_levelSet_le_pow (F : ℤ[X]) (t : ℤ) (M N l : ℕ) (c : ℤ) :
    (levelSet F t M N l c).card ≤ 3 ^ (M - (l + 1)) :=
  card_le_of_int_dvd (filter_subset _ _) fun _ hs _ hs' => levelSet_sub_dvd hs hs'

open Classical in
/-- **Per class** (level `l`, class `c`, disk normalization range `3^n`, modulus `3^{n+1}`):
`≤ 3^{9+2l}` on the inflection event at heights `(6+2l, 6+3l)`, plus the critical-value terms on
the inflection event at `(7+2l, 6+3l)` and `CritEvP (8+2l) K`. -/
theorem cubic_class_le {G : ℤ[X]} (hG : CubicShape G) {n : ℕ} {t u : ℤ} {H : ℤ[X]}
    (hu3 : ¬ (3 : ℤ) ∣ u) (hQ : (3 : ℤ) ^ (2 * n + 10) ∣ (hasseDeriv 2 G).eval t)
    (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hF : InflForm G (G.eval t) (G.derivative.eval t) ((hasseDeriv 2 G).eval t) u t H)
    {ω l : ℕ} (hωn : ω ≤ n + 1) (hWω : (3 : ℤ) ^ ω ∣ G.derivative.eval t)
    (hWex : ω < n + 1 → ¬ (3 : ℤ) ^ (ω + 1) ∣ G.derivative.eval t) (hl : 6 + 2 * l ≤ ω)
    {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) :
    ((levelSet G t n (n + 1) l c).card : ℝ) ≤
      3 ^ (9 + 2 * l) * (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
        (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧ CritEvP (8 + 2 * l) K G
          then 1 else 0) := by
  have hS0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
      (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧ CritEvP (8 + 2 * l) K G
        then 1 else 0) := sum_nonneg fun K _ => by split_ifs <;> positivity
  rcases (levelSet G t n (n + 1) l c).eq_empty_or_nonempty with he | ⟨s, hs⟩
  · rw [he, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ 3 ^ (9 + 2 * l) * (if InflEv (2 * n + 10) (6 + 2 * l)
        (min (n + 1) (6 + 3 * l)) G then 1 else 0) := by split_ifs <;> positivity
    linarith
  have hQ8 : (3 : ℤ) ^ (n + 1 + 8) ∣ (hasseDeriv 2 G).eval t :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hQ
  have hW62 : (3 : ℤ) ^ (6 + 2 * l) ∣ G.derivative.eval t := dvd_trans (pow_dvd_pow 3 hl) hWω
  have hgate := levelSet_gate hF hW62 hQ8 hs
  have hIE : InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G := ⟨t, hQ, hW62, hgate⟩
  rw [if_pos hIE, mul_one]
  -- a natural-number bound `3^e` with `e ≤ 9 + 2l` suffices in most cases
  have hpow : ∀ e : ℕ, e ≤ 9 + 2 * l → (levelSet G t n (n + 1) l c).card ≤ 3 ^ e →
      ((levelSet G t n (n + 1) l c).card : ℝ) ≤ 3 ^ (9 + 2 * l) + ∑ K ∈ range (n + 2),
        2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
          (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧
            CritEvP (8 + 2 * l) K G then 1 else 0) := by
    intro e he hc'
    have h1 : ((levelSet G t n (n + 1) l c).card : ℝ) ≤ 3 ^ e := by exact_mod_cast hc'
    have h2 : (3 : ℝ) ^ e ≤ 3 ^ (9 + 2 * l) := pow_le_pow_right₀ (by norm_num) he
    linarith
  have hite : ∀ (P : Prop) [Decidable P] (B : ℕ), (if P then B else 0) ≤ B := fun P _ B => by
    split_ifs <;> omega
  by_cases hsmall : n + 1 ≤ 7 + 2 * l
  · exact hpow (n - (l + 1)) (by omega) (card_levelSet_le_pow _ _ _ _ _ _)
  rcases Nat.lt_or_ge ω (8 + 2 * l) with hω | hω
  swap
  · exact hpow _ (by omega) ((card_levelSet_le hF hu3 hc hWω hω hQ8).trans (hite _ _))
  obtain hω6 | hω7 : ω = 6 + 2 * l ∨ ω = 7 + 2 * l := by omega
  · exact hpow _ (by omega)
      ((card_wclass_le hF hωn hWω hWex (by omega) hQ8).trans (hite _ _))
  -- the critical level
  obtain ⟨w₀, hw₀⟩ := hWω
  have hW : G.derivative.eval t = 3 ^ (7 + 2 * l) * w₀ := by rw [hw₀, hω7]
  by_cases hnd : (3 : ℤ) ∣ w₀ + u
  swap
  · exact hpow _ (by omega) ((card_critnd_le hF hW hnd hc hQ8).trans (hite _ _))
  have hQc : (3 : ℤ) ^ (8 + 2 * l) ∣ (hasseDeriv 2 G).eval t :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hQ
  have hcc := cubic_critClass_card_le hG hQc hu hu3 hW hnd hc (n - l - 1)
  rw [show n - l - 1 + (l + 1) = n by omega, show n - l - 1 + (l + 2) = n + 1 by omega,
    show n + 1 + 1 = n + 2 by omega] at hcc
  have hIE7 : InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G :=
    ⟨t, hQ, ⟨w₀, hW⟩, hgate⟩
  have hsum : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2 + 1) *
      (if CritEvP (8 + 2 * l) K G then 1 else 0) ≤
      3 ^ (l + 2) * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
        (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧
          CritEvP (8 + 2 * l) K G then 1 else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun K _ => ?_
    have h3 : (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2 + 1) ≤ 3 ^ (l + 2) * 3 ^ ((K + (9 + 3 * l)) / 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hE : CritEvP (8 + 2 * l) K G
    · rw [if_pos hE, if_pos ⟨hIE7, hE⟩]; nlinarith
    · rw [if_neg hE, if_neg (fun h => hE h.2)]; simp
  have hpos : (0 : ℝ) < 3 ^ (l + 2) := by positivity
  have hk : (3 : ℝ) ^ (9 + 3 * l + 2) = 3 ^ (l + 2) * 3 ^ (9 + 2 * l) := by
    rw [← pow_add]; congr 1; ring
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add]
  linarith

end NormalNumbers.CollatzMirror.Sibling

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

open Classical in
/-- **The per-pair count of the cubic stratum (abstract shape).**  In the disk normalization
(range `3^n`, modulus `3^{n+1}`) the roots of a polynomial of `CubicShape` number at most a sum of
inflection-event terms: the inner roots `3^ω` on `InflEv ω (ω + ⌊(ω−4)/2⌋)`, and per level `l`
`2·3^{9+2l}` on `InflEv (6+2l) (6+3l)` plus the critical-value terms
`4·3^{⌊(K+9+3l)/2⌋}` on `InflEv (7+2l) (6+3l) ∧ CritEvP (8+2l) K` (heights capped at `n + 1`). -/
@[blueprint (title := "Cubic stratum (abstract shape): per-polynomial root count bounded by inflection events and critical-value events")]
theorem cubic_rootSet_le {G : ℤ[X]} (hG : CubicShape G) (n : ℕ) :
    ((rootSet G n (n + 1)).card : ℝ) ≤
      ∑ ω ∈ range (n + 2), (3 : ℝ) ^ ω *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) +
      ∑ l ∈ range (n + 1), 2 * ((3 : ℝ) ^ (9 + 2 * l) *
        (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
        ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
          (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧
            CritEvP (8 + 2 * l) K G then 1 else 0)) := by
  obtain ⟨t, u, H, hu3, hQ, hu, hF⟩ := cubicShape_inflForm hG (2 * n + 10)
  obtain ⟨ω, hωn, hWω, hWex⟩ : ∃ ω, ω ≤ n + 1 ∧ (3 : ℤ) ^ ω ∣ G.derivative.eval t ∧
      (ω < n + 1 → ¬ (3 : ℤ) ^ (ω + 1) ∣ G.derivative.eval t) := by
    by_cases hWN : (3 : ℤ) ^ (n + 1) ∣ G.derivative.eval t
    · exact ⟨n + 1, le_rfl, hWN, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨K', hK', h1, h2⟩ := exists_exact_val _ n hWN
      exact ⟨K', by omega, h1, fun _ => h2⟩
  have hQ8 : (3 : ℤ) ^ (n + 1 + 8) ∣ (hasseDeriv 2 G).eval t :=
    dvd_trans (pow_dvd_pow 3 (by omega)) hQ
  set l₀ := (ω - 4) / 2 with hl₀
  have hcov := card_rootSet_le_cover G t n (n + 1) l₀
  have hcovR : ((rootSet G n (n + 1)).card : ℝ) ≤ ((innerSet G t n (n + 1) l₀).card : ℝ) +
      ∑ l ∈ range l₀, (((levelSet G t n (n + 1) l 1).card : ℝ) +
        ((levelSet G t n (n + 1) l 2).card : ℝ)) := by exact_mod_cast hcov
  -- inner
  have hin := card_innerSet_le hF hωn hWω hWex hQ8 (l₀ := l₀) (by omega) (M := n)
  have hinR : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ ∑ ω ∈ range (n + 2), (3 : ℝ) ^ ω *
      (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) := by
    split_ifs at hin with hV
    · have hIE : InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G := ⟨t, hQ, hWω, hV⟩
      have h1 : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ 3 ^ ω := by
        have : (innerSet G t n (n + 1) l₀).card ≤ 3 ^ ω :=
          hin.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      refine h1.trans ?_
      have := single_le_sum (f := fun ω => (3 : ℝ) ^ ω *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0))
        (fun ω _ => by split_ifs <;> positivity) (mem_range.2 (show ω < n + 2 by omega))
      simpa [hIE] using this
    · have h0 : (innerSet G t n (n + 1) l₀).card = 0 := by omega
      rw [h0, Nat.cast_zero]
      exact sum_nonneg fun ω _ => by split_ifs <;> positivity
  -- levels
  set T : ℕ → ℝ := fun l => (3 : ℝ) ^ (9 + 2 * l) *
      (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
      ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2) *
        (if InflEv (2 * n + 10) (7 + 2 * l) (min (n + 1) (6 + 3 * l)) G ∧
          CritEvP (8 + 2 * l) K G then 1 else 0) with hT
  have hT0 : ∀ l, 0 ≤ T l := fun l => by
    simp only [hT]
    refine add_nonneg (by split_ifs <;> positivity) (sum_nonneg fun K _ => ?_)
    split_ifs <;> positivity
  have hlev : ∑ l ∈ range l₀, (((levelSet G t n (n + 1) l 1).card : ℝ) +
      ((levelSet G t n (n + 1) l 2).card : ℝ)) ≤ ∑ l ∈ range (n + 1), 2 * T l := by
    calc _ ≤ ∑ l ∈ range l₀, 2 * T l := by
          refine sum_le_sum fun l hl => ?_
          have hl' : 6 + 2 * l ≤ ω := by
            have h1 : l + 1 ≤ (ω - 4) / 2 := by have := mem_range.1 hl; rw [← hl₀]; omega
            have h2 := (Nat.le_div_iff_mul_le (by norm_num)).1 h1
            omega
          have h1 := cubic_class_le hG hu3 hQ hu hF hωn hWω hWex hl' (c := 1) (by norm_num)
          have h2 := cubic_class_le hG hu3 hQ hu hF hωn hWω hWex hl' (c := 2) (by norm_num)
          simp only [hT]; linarith
      _ ≤ ∑ l ∈ range (n + 1), 2 * T l :=
          sum_le_sum_of_subset_of_nonneg (fun x hx => by
            rw [mem_range] at hx ⊢
            have h := Nat.div_le_self (ω - 4) 2
            rw [← hl₀] at h
            omega)
            fun l _ _ => by have := hT0 l; positivity
  calc _ ≤ _ := hcovR
    _ ≤ _ := add_le_add hinR hlev

end NormalNumbers.CollatzMirror.Sibling
