/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.CollatzMirror.CubicMass

/-!
# `Cubic7`: the sharp, class-local critical term (lane G, lap 42)

`cubic_class_le` charges the critical level a term `2·3^{⌊(K+9+3l)/2⌋}` on `CritEvP (8+2l) K`.
Two losses make it unusable for the probability side:

* **a factor `3^{l+1}`**: `cubic_critClass_card_le` bounds `3^{l+2}·#class`, and the division was
  done lossily.  The true term is `2·3^{⌊(K+7+l)/2⌋}`.  Against the mass `(65/189)^{2l}(5/9)^{l}`
  of the inflection steps and `(5/9)^{K−3l}` of the critical steps, the lossy term grows like
  `27·(65/189)^2·(5/9) ≈ 1.78` per level; the sharp one decays like `9·(65/189)^2·(5/9) ≈ 0.59`.
* **the location of the critical point**: `CritEvP` is existential over all of `ℤ`.  The
  critical steps read the value at a prefix-determined point, and `F'` has two critical points
  near `t` (classes `y ≡ ±1`); the step must know which.  `CritEvLoc α K m t c G` keeps the
  witness in the class `t + 3^m c + 3^{m+1} ℤ`.

* `critEvLoc_of_comp`, `cubic_critClass_card_le_loc`: the critical-class count with the
  localized event.
* `CubicCritEv`, `cubicLevelTermC`, `cubic_class_le_sharp`, `cubic_rootSet_le_sharp`: the per-pair
  count with the sharp, class-local critical terms and the caps of `cubic_rootSet_le_cap`.
-/

namespace NormalNumbers.CollatzMirror.Sibling

open Finset Polynomial

/-! ### The localized critical event -/

/-- The critical event at height `α` and depth `K`, with the critical point in the class
`t + 3^m c + 3^{m+1} ℤ`. -/
def CritEvLoc (α K m : ℕ) (t c : ℤ) (G : ℤ[X]) : Prop :=
  ∃ z : ℤ, (3 : ℤ) ^ (K + α) ∣ G.derivative.eval (t + 3 ^ m * c + 3 ^ (m + 1) * z) ∧
    (3 : ℤ) ^ K ∣ G.eval (t + 3 ^ m * c + 3 ^ (m + 1) * z)

theorem critEvLoc_of_comp {G : ℤ[X]} {t c q : ℤ} {α m K : ℕ}
    (h : CritEvP (α + (m + 1)) K
      (G.comp (C (t + 3 ^ m * c + 3 ^ (m + 1) * q) + C ((3 : ℤ) ^ (m + 1)) * X))) :
    CritEvLoc α K m t c G := by
  obtain ⟨z, h1, h0⟩ := h
  have hpt : t + 3 ^ m * c + 3 ^ (m + 1) * q + 3 ^ (m + 1) * z =
      t + 3 ^ m * c + 3 ^ (m + 1) * (q + z) := by ring
  refine ⟨q + z, ?_, ?_⟩
  · rw [derivative_comp] at h1
    simp only [eval_mul, eval_comp, eval_add, eval_C, eval_X, derivative_add, derivative_C,
      derivative_mul, derivative_X, zero_add, mul_one, zero_mul] at h1
    rw [show K + (α + (m + 1)) = (m + 1) + (K + α) by ring, pow_add, hpt] at h1
    exact (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ (m + 1) ≠ 0)).1 h1
  · simpa [hpt] using h0

open Classical in
/-- **Critical-class count, localized.**  As `cubic_critClass_card_le`, with the critical events
kept in the class: `CritEvLoc (8+2m) K m t c G`. -/
theorem cubic_critClass_card_le_loc {G : ℤ[X]} (hG : CubicShape G) {t u w₀ : ℤ} {m : ℕ}
    (hQ : (3 : ℤ) ^ (8 + 2 * m) ∣ (hasseDeriv 2 G).eval t) (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hu3 : ¬ (3 : ℤ) ∣ u) (hW : G.derivative.eval t = 3 ^ (7 + 2 * m) * w₀)
    (hcrit : (3 : ℤ) ∣ w₀ + u) {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) (R : ℕ) :
    (3 : ℝ) ^ (m + 2) * ((levelSet G t (R + (m + 1)) (R + (m + 2)) m c).card : ℝ) ≤
      3 ^ (9 + 3 * m + 2) + ∑ K ∈ range (R + (m + 2) + 1),
        2 * (3 : ℝ) ^ ((K + (9 + 3 * m)) / 2 + 1) *
          (if CritEvLoc (8 + 2 * m) K m t c G then 1 else 0) := by
  have hb : (0 : ℤ) < 3 ^ (m + 1) := by positivity
  set b : ℤ := t + c * 3 ^ m with hbdef
  obtain ⟨a, ha_eq, ha_lt⟩ : ∃ a : ℕ, (a : ℤ) = b % 3 ^ (m + 1) ∧ a < 3 ^ (m + 1) := by
    refine ⟨(b % 3 ^ (m + 1)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hb.ne'), ?_⟩
    have h1 := Int.emod_lt_of_pos b hb
    have h2 := Int.emod_nonneg b hb.ne'
    have : ((b % 3 ^ (m + 1)).toNat : ℤ) < ((3 ^ (m + 1) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h2]; push_cast; exact h1
    exact_mod_cast this
  obtain ⟨q, hq⟩ : (3 : ℤ) ^ (m + 1) ∣ (a : ℤ) - b := by
    exact ⟨-(b / 3 ^ (m + 1)), by rw [ha_eq, Int.emod_def]; ring⟩
  have hay : (a : ℤ) = t + 3 ^ m * (c + 3 * q) := by
    rw [pow_succ] at hq; linear_combination hq + hbdef
  have hay' : (a : ℤ) = t + 3 ^ m * c + 3 ^ (m + 1) * q := by rw [hay]; ring
  have hy : ¬ (3 : ℤ) ∣ c + 3 * q := three_not_dvd_unit_add hc
  have hP := cubic_crit_quadShapeA hG hQ hu hu3 hW hcrit hy
  rw [← hay] at hP
  have hset : levelSet G t (R + (m + 1)) (R + (m + 2)) m c =
      (range (3 ^ (R + (m + 1)))).filter
        (fun s : ℕ => s % 3 ^ (m + 1) = a ∧ (3 : ℤ) ^ (R + (m + 2)) ∣ G.eval (s : ℤ)) := by
    unfold levelSet
    refine filter_congr fun s _ => ?_
    have key : (3 : ℤ) ^ (m + 1) ∣ (s : ℤ) - t - c * 3 ^ m ↔ s % 3 ^ (m + 1) = a := by
      rw [show (s : ℤ) - t - c * 3 ^ m = (s : ℤ) - b by rw [hbdef]; ring,
        Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, ← ha_eq]
      have hc' : ((s % 3 ^ (m + 1) : ℕ) : ℤ) = (s : ℤ) % 3 ^ (m + 1) := by push_cast; rfl
      rw [← hc']
      exact Nat.cast_inj
    rw [key, and_comm]
  rw [hset, card_filter_affine_class G ha_lt R (R + (m + 2))]
  have hmain := quadShapeA_card_le hP (d := m + 2) (by omega) R
  refine hmain.trans (add_le_add le_rfl (sum_le_sum fun K _ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hE : CritEvP (9 + 3 * m) K (G.comp (C (a : ℤ) + C ((3 : ℤ) ^ (m + 1)) * X))
  · have hE' : CritEvP ((8 + 2 * m) + (m + 1)) K
        (G.comp (C (t + 3 ^ m * c + 3 ^ (m + 1) * q) + C ((3 : ℤ) ^ (m + 1)) * X)) := by
      rw [← hay', show 8 + 2 * m + (m + 1) = 9 + 3 * m by ring]; exact hE
    rw [if_pos hE, if_pos (critEvLoc_of_comp hE')]
  · rw [if_neg hE]; split_ifs <;> norm_num

/-! ### The sharp per-class and per-pair counts -/

/-- The critical-level event of class `c` at level `l` and depth `K`: an approximate inflection
point `t` with `3^{7+2l} ∣ G'(t)`, `3^{min(n+1, 6+3l)} ∣ G(t)`, and a critical point of depth `K`
in the class `t + 3^l c + 3^{l+1} ℤ`. -/
def CubicCritEv (n l K : ℕ) (c : ℤ) (G : ℤ[X]) : Prop :=
  ∃ t : ℤ, (3 : ℤ) ^ (2 * n + 10) ∣ (hasseDeriv 2 G).eval t ∧
    (3 : ℤ) ^ (7 + 2 * l) ∣ G.derivative.eval t ∧ (3 : ℤ) ^ (min (n + 1) (6 + 3 * l)) ∣ G.eval t ∧
    CritEvLoc (8 + 2 * l) K l t c G

open Classical in
/-- The sharp per-class term at level `l`, class `c`. -/
noncomputable def cubicLevelTermC (n l : ℕ) (c : ℤ) (G : ℤ[X]) : ℝ :=
  (3 : ℝ) ^ (9 + 2 * l) *
      (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0) +
    ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
      (if CubicCritEv n l K c G then 1 else 0)

theorem cubicLevelTermC_nonneg (n l : ℕ) (c : ℤ) (G : ℤ[X]) : 0 ≤ cubicLevelTermC n l c G := by
  unfold cubicLevelTermC
  refine add_nonneg (by split_ifs <;> positivity) (sum_nonneg fun K _ => ?_)
  split_ifs <;> positivity

open Classical in
/-- **Per class, sharp**: `≤ 3^{9+2l}` on the inflection event at heights `(6+2l, 6+3l)`, plus
`2·3^{⌊(K+7+l)/2⌋}` on the class-local critical event `CubicCritEv n l K c`. -/
theorem cubic_class_le_sharp {G : ℤ[X]} (hG : CubicShape G) {n : ℕ} {t u : ℤ} {H : ℤ[X]}
    (hu3 : ¬ (3 : ℤ) ∣ u) (hQ : (3 : ℤ) ^ (2 * n + 10) ∣ (hasseDeriv 2 G).eval t)
    (hu : (hasseDeriv 3 G).eval t = 3 ^ 6 * u)
    (hF : InflForm G (G.eval t) (G.derivative.eval t) ((hasseDeriv 2 G).eval t) u t H)
    {ω l : ℕ} (hωn : ω ≤ n + 1) (hWω : (3 : ℤ) ^ ω ∣ G.derivative.eval t)
    (hWex : ω < n + 1 → ¬ (3 : ℤ) ^ (ω + 1) ∣ G.derivative.eval t) (hl : 6 + 2 * l ≤ ω)
    {c : ℤ} (hc : ¬ (3 : ℤ) ∣ c) :
    ((levelSet G t n (n + 1) l c).card : ℝ) ≤ cubicLevelTermC n l c G := by
  unfold cubicLevelTermC
  have hS0 : (0 : ℝ) ≤ ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
      (if CubicCritEv n l K c G then 1 else 0) := sum_nonneg fun K _ => by split_ifs <;> positivity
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
  have hpow : ∀ e : ℕ, e ≤ 9 + 2 * l → (levelSet G t n (n + 1) l c).card ≤ 3 ^ e →
      ((levelSet G t n (n + 1) l c).card : ℝ) ≤ 3 ^ (9 + 2 * l) + ∑ K ∈ range (n + 2),
        2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) * (if CubicCritEv n l K c G then 1 else 0) := by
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
  have hcc := cubic_critClass_card_le_loc hG hQc hu hu3 hW hnd hc (n - l - 1)
  rw [show n - l - 1 + (l + 1) = n by omega, show n - l - 1 + (l + 2) = n + 1 by omega,
    show n + 1 + 1 = n + 2 by omega] at hcc
  have hsum : ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2 + 1) *
      (if CritEvLoc (8 + 2 * l) K l t c G then 1 else 0) ≤
      3 ^ (l + 2) * ∑ K ∈ range (n + 2), 2 * (3 : ℝ) ^ ((K + (7 + l)) / 2) *
        (if CubicCritEv n l K c G then 1 else 0) := by
    rw [mul_sum]
    refine sum_le_sum fun K _ => ?_
    have h3 : (3 : ℝ) ^ ((K + (9 + 3 * l)) / 2 + 1) = 3 ^ (l + 2) * 3 ^ ((K + (7 + l)) / 2) := by
      rw [← pow_add]; congr 1; omega
    by_cases hE : CritEvLoc (8 + 2 * l) K l t c G
    · rw [if_pos hE, if_pos ⟨t, hQ, ⟨w₀, hW⟩, hgate, hE⟩, h3]; ring_nf; exact le_rfl
    · rw [if_neg hE]; simp only [mul_zero]
      exact mul_nonneg (by positivity) (by split_ifs <;> positivity)
  have hpos : (0 : ℝ) < 3 ^ (l + 2) := by positivity
  have hk : (3 : ℝ) ^ (9 + 3 * l + 2) = 3 ^ (l + 2) * 3 ^ (9 + 2 * l) := by
    rw [← pow_add]; congr 1; ring
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add]
  linarith

open Classical in
/-- **The per-pair count of the cubic stratum, sharp.**  Inner term capped as in
`cubic_rootSet_le_cap`; each level class `c ∈ {1, 2}` charged
`min(cubicLevelTermC n l c, 3^{n−(l+1)}·[InflEv (6+2l) (6+3l)])`. -/
@[blueprint (title := "Cubic stratum: per-polynomial root count with caps and sharp class-local critical terms")]
theorem cubic_rootSet_le_sharp {G : ℤ[X]} (hG : CubicShape G) (n : ℕ) :
    ((rootSet G n (n + 1)).card : ℝ) ≤
      ∑ ω ∈ range (n + 2), (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) +
      ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ), min (cubicLevelTermC n l c G)
        ((3 : ℝ) ^ (n - (l + 1)) *
          (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0)) := by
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
  have hinR : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ ∑ ω ∈ range (n + 2),
      (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0) := by
    split_ifs at hin with hV
    · have hIE : InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G := ⟨t, hQ, hWω, hV⟩
      have h1 : ((innerSet G t n (n + 1) l₀).card : ℝ) ≤ 3 ^ min ω (n - (ω - 4) / 2) := by
        have : (innerSet G t n (n + 1) l₀).card ≤ 3 ^ min ω (n - (ω - 4) / 2) :=
          hin.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      refine h1.trans ?_
      have := single_le_sum (f := fun ω => (3 : ℝ) ^ min ω (n - (ω - 4) / 2) *
        (if InflEv (2 * n + 10) ω (min (n + 1) (ω + (ω - 4) / 2)) G then 1 else 0))
        (fun ω _ => by split_ifs <;> positivity) (mem_range.2 (show ω < n + 2 by omega))
      simpa [hIE] using this
    · have h0 : (innerSet G t n (n + 1) l₀).card = 0 := by omega
      rw [h0, Nat.cast_zero]
      exact sum_nonneg fun ω _ => by split_ifs <;> positivity
  -- levels
  set T : ℕ → ℤ → ℝ := fun l c => min (cubicLevelTermC n l c G)
      ((3 : ℝ) ^ (n - (l + 1)) *
        (if InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G then 1 else 0)) with hT
  have hT0 : ∀ l c, 0 ≤ T l c := fun l c => by
    simp only [hT]
    exact le_min (cubicLevelTermC_nonneg n l c G) (by split_ifs <;> positivity)
  have hcls : ∀ l, 6 + 2 * l ≤ ω → ∀ c : ℤ, ¬ (3 : ℤ) ∣ c →
      ((levelSet G t n (n + 1) l c).card : ℝ) ≤ T l c := by
    intro l hl c hc
    simp only [hT]
    refine le_min (cubic_class_le_sharp hG hu3 hQ hu hF hωn hWω hWex hl hc) ?_
    rcases (levelSet G t n (n + 1) l c).eq_empty_or_nonempty with he | ⟨s, hs⟩
    · rw [he, card_empty, Nat.cast_zero]
      split_ifs <;> positivity
    have hW62 : (3 : ℤ) ^ (6 + 2 * l) ∣ G.derivative.eval t := dvd_trans (pow_dvd_pow 3 hl) hWω
    have hIE : InflEv (2 * n + 10) (6 + 2 * l) (min (n + 1) (6 + 3 * l)) G :=
      ⟨t, hQ, hW62, levelSet_gate hF hW62 hQ8 hs⟩
    rw [if_pos hIE, mul_one]
    exact_mod_cast card_levelSet_le_pow _ _ _ _ _ _
  have hlev : ∑ l ∈ range l₀, (((levelSet G t n (n + 1) l 1).card : ℝ) +
      ((levelSet G t n (n + 1) l 2).card : ℝ)) ≤
      ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ), T l c := by
    have hpair : ∀ l, ∑ c ∈ ({1, 2} : Finset ℤ), T l c = T l 1 + T l 2 := fun l => by
      rw [sum_pair (by norm_num)]
    calc _ ≤ ∑ l ∈ range l₀, ∑ c ∈ ({1, 2} : Finset ℤ), T l c := by
          refine sum_le_sum fun l hl => ?_
          have hl' : 6 + 2 * l ≤ ω := by
            have h1 : l + 1 ≤ (ω - 4) / 2 := by have := mem_range.1 hl; rw [← hl₀]; omega
            have h2 := (Nat.le_div_iff_mul_le (by norm_num)).1 h1
            omega
          rw [hpair]
          exact add_le_add (hcls l hl' 1 (by norm_num)) (hcls l hl' 2 (by norm_num))
      _ ≤ ∑ l ∈ range (n + 1), ∑ c ∈ ({1, 2} : Finset ℤ), T l c :=
          sum_le_sum_of_subset_of_nonneg (fun x hx => by
            rw [mem_range] at hx ⊢
            have h := Nat.div_le_self (ω - 4) 2
            rw [← hl₀] at h
            omega)
            fun l _ _ => by rw [hpair]; have := hT0 l 1; have := hT0 l 2; positivity
  calc _ ≤ _ := hcovR
    _ ≤ _ := add_le_add hinR hlev

end NormalNumbers.CollatzMirror.Sibling
