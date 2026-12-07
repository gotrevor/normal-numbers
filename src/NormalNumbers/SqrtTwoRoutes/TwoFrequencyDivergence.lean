/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall
import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!
# Two harmonics diverge on every irrational tail avoiding `11` 📈

Sharpens a lower bound from an unpublished draft (not part of this repository); the lemmas it
needs are proved here in the exact form.  `W u = 3√3 sin u + cos 3u`, `u_n = 2π 2^n x`,
`x_n = fract (2^n x)`.

* **`step_identity`** (exact, no hypothesis): `W u = 1 + 3 (B (2u) - B u) + 4 (c + 1/2)(c - 1)²`
  with `B u = cos (u - 4π/3)`, `c = cos (u - 2π/3)`.
* **`sum_identity`**: `Σ_{j<T} W(u_{m+j}) = T + 3 (B(u_{m+T}) - B(u_m)) + Σ_{j<T} slack (m+j)`,
  `slack n = 4 (c_n + 1/2)(c_n - 1)²`, `c_n = cos (2π (x_n - 1/3))` (`cos_orb`).
* `slack_nonneg`: `x_n ≤ 2/3` (no `11` at `n`) gives `slack n ≥ 0`.
* **`slack_hit`**: `x_n ∈ [1/2, 5/8]` (the `100` cylinder is `[1/2, 5/8)`) gives `slack n ≥ 1`:
  `θ ∈ [π/3, 7π/12]`, `c ∈ [-sin(π/12), 1/2] ⊆ [-1/3, 1/2]`, and
  `4(c + 1/2)(c - 1)² - 1 = (1 - 2c)(1 + 2c - 2c²) ≥ 0` there (sharper than `1/6`).
* **`avoid_count`**: no `11` from `m` gives `T - 6 + hits m T ≤ Σ_{j<T} W(u_{m+j})`,
  `hits m T = #{j < T : x_{m+j} ∈ [1/2, 5/8]}`.
* **`hit_infinitely`**: for IRRATIONAL `x` with `x_n ≤ 2/3` for all `n ≥ m`, `x_n ∈ [1/2, 5/8]`
  for infinitely many `n`.  Otherwise every late `x_n` is `< 1/2` or in `(5/8, 2/3]`; all `< 1/2`
  doubles to `x_N = 0`; a high one has `x_{n+2} - 2/3 = 4 (x_n - 2/3)` forever, so `x_n = 2/3`.
  Both are rational (`irr_orb`).
* **`avoid_diverge`**: irrational `x` avoiding `11` from `m`:
  `Σ_{j<T} (W(u_{m+j}) - 1) → +∞`.
* **`eleven_of_not_tendsto`**: irrational `x`, any `m`: if those partial sums do not tend to `+∞`,
  then `11` occurs at some `n ≥ m`.
* `SumUpperBound` (Maze reopen `Prop`) and `eleven_of_sumUpperBound`: bounded-above late windows
  of `√2` would give `11` after every `m`.

* Quantitative (`Ω(log T)`): `sep_sqrt_two` (`|q √2 - p| ≥ 1/(4q)`); `orb_lower`
  (`x_n ≥ 1/(4·2^n)`), `orb_two_thirds` (`|2/3 - x_i| ≥ 1/(36·2^i)`); **`window_hit`**: for any `x`
  with that separation and orbit `≤ 2/3` from `m`, every window `[n, 4n + 4]` (`n ≥ m`) holds a hit
  (low run `a ≤ n + 1`, then the high run's `2/3 - x` grows `4^k` and escapes by `k = n + 1`);
  `hits_iter` (`k` hits before `step^[k] m`, `step n = 4n + 5`); **`log_lower`**:
  `4^k (m + 2) ≤ m + T` gives `Σ_{j<T} (W - 1) ≥ k - 6`; **`sqrt_two_log`**: if `√2` avoids `11`
  from `m`, then `Σ_{j<T} (W(u_{m+j}) - 1) ≥ ⌊log₄ ((m + T)/(m + 2))⌋ - 6` for every `T`.

* All algebraic irrationals: `Sep x C e` (`|q x - p| ≥ C/q^e`); `orb_lower_gen`,
  `orb_two_thirds_gen`; **`window_hit_gen`** (`2^L C ≥ 1`: a hit in every `[n, n + Kg e L n]`,
  `Kg e L n = (2e² + 3e) n + (2e + 3) L + 2e`, i.e. runs of length `O_e(n + log(1/C))`);
  `stepg_eq` (`n ↦ growR e · n + growS e L`, `growR e = (2e+1)(e+1)`), `hits_iter_gen`,
  **`log_lower_gen`**; **`sep_of_algebraic`** (Mathlib's `Liouville.exists_pos_real_of_irrational_root`
  on an integer polynomial, `e = deg + 1`); **`algebraic_log`**: for every irrational `x` with
  `IsAlgebraic ℚ x` there are `r ≥ 2`, `s` such that avoidance of `11` from `m` gives
  `Σ_{j<T} (W - 1) ≥ ⌊log_r ((m + T)/(m + s))⌋ - 6` for every `T`.

Weight (sign and scope).  SIGN: under avoidance the two-harmonic sum is biased UPWARD, without
bound.  This is a necessary consequence of avoidance, not cancellation for `√2`: an upper bound
on `Σ (W - 1)` along late windows of `√2` would be needed to conclude, and nothing here supplies
one.  Elementary.  The `√2` rate is conditional on avoidance from `m` (expected false), so `sqrt_two_log`
is a quantitative form of a necessary bias, not information about the actual digits; the
degree-`d` version is `algebraic_log` (constants depend on `x`, not explicit; Liouville's
exponent, not the sharp one).  No overlap found in the Maze (grep: two-frequency, harmonic).
Numeric check: `experiments/two_frequency_check.py`.
-/

namespace NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence

open Real Finset NormalNumbers NormalNumbers.SqrtTwoRoutes.HoleEntropyWall Filter

noncomputable def angle (x : ℝ) (n : ℕ) : ℝ := 2 * π * (2 ^ n * x)
noncomputable def test (u : ℝ) : ℝ := 3 * √3 * sin u + cos (3 * u)
noncomputable def boundary (u : ℝ) : ℝ := cos (u - 4 * π / 3)
/-- `x_n = fract (2^n x)`. -/
noncomputable def orb (x : ℝ) (n : ℕ) : ℝ := Int.fract (2 ^ n * x)
/-- `c_n = cos (u_n - 2π/3)`. -/
noncomputable def cn (x : ℝ) (n : ℕ) : ℝ := cos (angle x n - 2 * π / 3)
/-- The per-step slack `4 (c_n + 1/2)(c_n - 1)²`. -/
noncomputable def slack (x : ℝ) (n : ℕ) : ℝ := 4 * (cn x n + 1 / 2) * (cn x n - 1) ^ 2

/-! ## The exact step -/

theorem step_identity (u : ℝ) :
    test u = 1 + 3 * (boundary (2 * u) - boundary u) +
      4 * (cos (u - 2 * π / 3) + 1 / 2) * (cos (u - 2 * π / 3) - 1) ^ 2 := by
  set θ := u - 2 * π / 3
  have h : 3 * cos θ - 3 * cos (2 * θ) + cos (3 * θ) =
      1 + 4 * (cos θ + 1 / 2) * (cos θ - 1) ^ 2 := by
    rw [cos_two_mul, cos_three_mul]; ring
  have hdiff : cos θ - boundary u = √3 * sin u := by
    simp only [θ, boundary]
    rw [cos_sub, cos_sub, show 4 * π / 3 = 2 * π - (2 * π / 3) by ring, cos_two_pi_sub,
      sin_two_pi_sub, show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]; ring
  have h2 : cos (2 * θ) = boundary (2 * u) := by simp only [θ, boundary]; congr 1; ring
  have h3 : cos (3 * θ) = cos (3 * u) := by
    rw [show 3 * θ = 3 * u - 2 * π by simp only [θ]; ring, cos_sub_two_pi]
  rw [h2, h3] at h
  unfold test
  linarith

lemma angle_succ (x : ℝ) (n : ℕ) : angle x (n + 1) = 2 * angle x n := by
  simp only [angle, pow_succ]; ring

theorem sum_identity (x : ℝ) (m T : ℕ) :
    ∑ j ∈ range T, test (angle x (m + j)) =
      T + 3 * (boundary (angle x (m + T)) - boundary (angle x m)) +
        ∑ j ∈ range T, slack x (m + j) := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ, ih, step_identity (angle x (m + k)),
      show m + (k + 1) = (m + k) + 1 by ring, angle_succ]
    simp only [slack, cn]; push_cast; ring

/-! ## The slack -/

lemma cos_orb (x : ℝ) (n : ℕ) : cn x n = cos (2 * π * orb x n - 2 * π / 3) := by
  unfold cn angle orb
  set y := 2 ^ n * x
  have he : 2 * π * y - 2 * π / 3 =
      (2 * π * Int.fract y - 2 * π / 3) + (⌊y⌋ : ℝ) * (2 * π) := by
    calc 2 * π * y - 2 * π / 3 = 2 * π * ((⌊y⌋ : ℝ) + Int.fract y) - 2 * π / 3 := by
          rw [Int.floor_add_fract]
      _ = _ := by ring
  rw [he, cos_add_int_mul_two_pi]

lemma slack_nonneg {x : ℝ} {n : ℕ} (h : orb x n ≤ 2 / 3) : 0 ≤ slack x n := by
  have hc : -(1 / 2 : ℝ) ≤ cn x n := by
    rw [cos_orb]
    set q := 2 * π * orb x n - 2 * π / 3
    have h0 : 0 ≤ orb x n := Int.fract_nonneg _
    have ha : |q| ≤ 2 * π / 3 := by
      simp only [q]; rw [abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    have hcos := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg q)
      (show 2 * π / 3 ≤ π by linarith [Real.pi_pos]) ha
    rw [Real.cos_abs, show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at hcos
    linarith
  unfold slack
  have : 0 ≤ cn x n + 1 / 2 := by linarith
  positivity

/-- **A `100` window pays at least `1`.** -/
lemma slack_hit {x : ℝ} {n : ℕ} (h : orb x n ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) : 1 ≤ slack x n := by
  obtain ⟨h1, h2⟩ := h
  set θ := 2 * π * orb x n - 2 * π / 3
  have hθ1 : π / 3 ≤ θ := by simp only [θ]; nlinarith [Real.pi_pos]
  have hθ2 : θ ≤ 7 * π / 12 := by simp only [θ]; nlinarith [Real.pi_pos]
  have hup : cos θ ≤ 1 / 2 := by
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ π / 3)
      (by linarith [Real.pi_pos] : θ ≤ π) hθ1
    rwa [cos_pi_div_three] at this
  have hlo : -(1 / 3 : ℝ) ≤ cos θ := by
    have h7 := cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos] : 0 ≤ θ)
      (by linarith [Real.pi_pos] : 7 * π / 12 ≤ π) hθ2
    rw [show 7 * π / 12 = π / 12 + π / 2 by ring, cos_add_pi_div_two] at h7
    have hs := Real.sin_le (by linarith [Real.pi_pos] : 0 ≤ π / 12)
    have := Real.pi_le_four
    linarith
  rw [← cos_orb] at hup hlo
  set c := cn x n
  have hA : 0 ≤ 1 - 2 * c := by linarith
  have hB : 0 ≤ 1 + 2 * c - 2 * c ^ 2 := by nlinarith
  unfold slack
  have e : 4 * (c + 1 / 2) * (c - 1) ^ 2 - 1 = (1 - 2 * c) * (1 + 2 * c - 2 * c ^ 2) := by ring
  nlinarith [mul_nonneg hA hB]

/-! ## Counting the `100` windows -/

open scoped Classical in
/-- `#{j < T : x_{m+j} ∈ [1/2, 5/8]}`. -/
noncomputable def hits (x : ℝ) (m T : ℕ) : ℕ :=
  ((range T).filter fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)).card

/-- **Every `100` window adds `1`.** -/
theorem avoid_count {x : ℝ} {m : ℕ} (h : ∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) (T : ℕ) :
    (T : ℝ) - 6 + hits x m T ≤ ∑ j ∈ range T, test (angle x (m + j)) := by
  classical
  have horb : ∀ n ≥ m, orb x n ≤ 2 / 3 := (avoid11_iff_orbit_le x m).1 h
  rw [sum_identity]
  have hb1 := neg_one_le_cos (angle x (m + T) - 4 * π / 3)
  have hb2 := cos_le_one (angle x m - 4 * π / 3)
  have hS : (hits x m T : ℝ) ≤ ∑ j ∈ range T, slack x (m + j) := by
    unfold hits
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_le_sum; intro j _
    split_ifs with hj
    · exact slack_hit hj
    · exact slack_nonneg (horb _ (by omega))
  unfold boundary
  linarith

lemma hits_mono (x : ℝ) (m : ℕ) {T T' : ℕ} (h : T ≤ T') : hits x m T ≤ hits x m T' := by
  unfold hits
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-! ## Irrational tails hit `[1/2, 5/8]` infinitely often -/

lemma irr_orb {x : ℝ} (hx : Irrational x) (n : ℕ) : Irrational (orb x n) := by
  have h : Irrational (((2 ^ n : ℕ) : ℝ) * x) := hx.natCast_mul (by positivity)
  push_cast at h
  unfold orb; rw [Int.fract]
  exact h.sub_intCast _

lemma orb_succ (x : ℝ) (n : ℕ) : orb x (n + 1) = Int.fract (2 * orb x n) := by
  unfold orb
  have e : 2 ^ (n + 1) * x = 2 * Int.fract (2 ^ n * x) + ((2 * ⌊2 ^ n * x⌋ : ℤ) : ℝ) := by
    have := Int.floor_add_fract (2 ^ n * x); push_cast; rw [pow_succ]; linarith
  rw [e, Int.fract_add_intCast]

lemma orb_succ_lo {x : ℝ} {n : ℕ} (h : orb x n < 1 / 2) : orb x (n + 1) = 2 * orb x n := by
  rw [orb_succ, Int.fract_eq_self.2 ⟨by have := Int.fract_nonneg (2 ^ n * x); unfold orb; linarith,
    by linarith⟩]

lemma orb_succ_hi {x : ℝ} {n : ℕ} (h : 1 / 2 ≤ orb x n) : orb x (n + 1) = 2 * orb x n - 1 := by
  rw [orb_succ, Int.fract_eq_iff]
  have := Int.fract_lt_one (2 ^ n * x)
  refine ⟨by linarith, by unfold orb at h ⊢; linarith, 1, by push_cast; ring⟩

/-- **Infinitely many hits.** -/
theorem hit_infinitely {x : ℝ} (hx : Irrational x) {m : ℕ} (h : ∀ n ≥ m, orb x n ≤ 2 / 3) :
    ∀ N, ∃ n ≥ N, orb x n ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
  intro N0
  by_contra hno
  push Not at hno
  set N := max N0 m
  -- every late point is low or high
  have hdi : ∀ n ≥ N, orb x n < 1 / 2 ∨ (5 / 8 < orb x n ∧ orb x n ≤ 2 / 3) := by
    intro n hn
    have h1 := h n (le_trans (le_max_right _ _) hn)
    have h2 := hno n (le_trans (le_max_left _ _) hn)
    by_cases hlo : orb x n < 1 / 2
    · exact Or.inl hlo
    · right; refine ⟨?_, h1⟩
      by_contra h3; exact h2 ⟨by linarith, by linarith⟩
  by_cases hA : ∀ n ≥ N, orb x n < 1 / 2
  · -- pure doubling: `x_N = 0`
    have hpow : ∀ k : ℕ, orb x (N + k) = 2 ^ k * orb x N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N + (k + 1) = (N + k) + 1 by ring, orb_succ_lo (hA _ (by omega)), ih, pow_succ]
        ring
    have hpos : 0 < orb x N := lt_of_le_of_ne (Int.fract_nonneg _) (irr_orb hx N).ne_zero.symm
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 2 / orb x N) (by norm_num : (1 : ℝ) < 2)
    have := hA (N + k) (by omega)
    rw [hpow, ← lt_div_iff₀ hpos] at this
    linarith
  · push Not at hA
    obtain ⟨n0, hn0, hge⟩ := hA
    have hhi0 : 5 / 8 < orb x n0 ∧ orb x n0 ≤ 2 / 3 := by
      rcases hdi n0 hn0 with h' | h'
      · linarith
      · exact h'
    -- `x_{n0+2k} - 2/3 = 4^k (x_{n0} - 2/3)`, and stays high
    have hrec : ∀ k : ℕ, (5 / 8 < orb x (n0 + 2 * k) ∧ orb x (n0 + 2 * k) ≤ 2 / 3) ∧
        orb x (n0 + 2 * k) - 2 / 3 = 4 ^ k * (orb x n0 - 2 / 3) := by
      intro k
      induction k with
      | zero => simp [hhi0]
      | succ k ih =>
        obtain ⟨⟨h1, h2⟩, h3⟩ := ih
        have e1 := orb_succ_hi (x := x) (n := n0 + 2 * k) (by linarith)
        have e2 := orb_succ_lo (x := x) (n := n0 + 2 * k + 1) (by rw [e1]; linarith)
        have hidx : n0 + 2 * (k + 1) = n0 + 2 * k + 1 + 1 := by ring
        rw [hidx, e2, e1]
        have hval : 2 * (2 * orb x (n0 + 2 * k) - 1) = 4 * orb x (n0 + 2 * k) - 2 := by ring
        rw [hval]
        have hd := hdi (n0 + 2 * k + 1 + 1) (by omega)
        rw [e2, e1, hval] at hd
        refine ⟨?_, ?_⟩
        · rcases hd with hd | hd
          · linarith
          · exact hd
        · rw [pow_succ]; linarith
    have hne : orb x n0 ≠ 2 / 3 := by
      have := (irr_orb hx n0).ne_rat (2 / 3); push_cast at this; exact this
    have hδ : 0 < 2 / 3 - orb x n0 := by
      rcases lt_or_eq_of_le hhi0.2 with h' | h'
      · linarith
      · exact absurd h' hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 24 / (2 / 3 - orb x n0)) (by norm_num : (1 : ℝ) < 4)
    obtain ⟨⟨h1, -⟩, h3⟩ := hrec k
    rw [div_lt_iff₀ hδ] at hk
    nlinarith

/-- The hit count is unbounded. -/
lemma hits_unbounded {x : ℝ} (hx : Irrational x) {m : ℕ} (h : ∀ n ≥ m, orb x n ≤ 2 / 3) :
    ∀ B : ℕ, ∃ T, B ≤ hits x m T := by
  classical
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨n, hn, hhit⟩ := hit_infinitely hx h (m + T)
    refine ⟨n - m + 1, ?_⟩
    have hsub : (range T).filter (fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) ⊆
        (range (n - m + 1)).filter (fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) :=
      Finset.filter_subset_filter _ (Finset.range_mono (by omega))
    have hnot : n - m ∉ (range T).filter (fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hin : n - m ∈ (range (n - m + 1)).filter
        (fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rwa [show m + (n - m) = n by omega]⟩
    have hlt : hits x m T < hits x m (n - m + 1) := by
      unfold hits
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun he => hnot (he ▸ hin)⟩)
    omega

/-! ## Divergence -/

/-- **Divergence under avoidance.** -/
theorem avoid_diverge {x : ℝ} (hx : Irrational x) {m : ℕ}
    (h : ∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) :
    Tendsto (fun T : ℕ => ∑ j ∈ range T, (test (angle x (m + j)) - 1)) atTop atTop := by
  have horb := (avoid11_iff_orbit_le x m).1 h
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨T0, hT0⟩ := hits_unbounded hx horb (⌈b⌉₊ + 6)
  refine ⟨T0, fun T hT => ?_⟩
  have hc := avoid_count h T
  have hm := hits_mono x m hT
  have hmR : ((⌈b⌉₊ + 6 : ℕ) : ℝ) ≤ hits x m T := by exact_mod_cast hT0.trans hm
  have hb : b ≤ (⌈b⌉₊ : ℝ) := Nat.le_ceil b
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast at hmR
  linarith

/-- **Recurrence criterion.**  For irrational `x`: if the partial sums of `W - 1` from `m` do not
tend to `+∞`, then `11` occurs at some `n ≥ m`. -/
theorem eleven_of_not_tendsto {x : ℝ} (hx : Irrational x) (m : ℕ)
    (h : ¬ Tendsto (fun T : ℕ => ∑ j ∈ range T, (test (angle x (m + j)) - 1)) atTop atTop) :
    ∃ n ≥ m, OccursAt 2 x [1, 1] n := by
  by_contra hn
  push Not at hn
  exact h (avoid_diverge hx hn)

/-! ## Quantitative: `Ω(log T)` for `√2` under avoidance -/

/-- `|q √2 - p| ≥ 1/(4q)`. -/
lemma sep_sqrt_two {q : ℕ} (hq : 0 < q) (p : ℤ) :
    1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * √2 - p| := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : √2 < 3 / 2 := by
    rw [show (3 : ℝ) / 2 = √((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 0 < √2 := by positivity
  set D : ℤ := 2 * q ^ 2 - p ^ 2
  have hD : D ≠ 0 := by
    intro hD0
    have hZ : 2 * (q : ℤ) ^ 2 = p ^ 2 := by simp only [D] at hD0; linarith
    have hR : 2 * (q : ℝ) ^ 2 = (p : ℝ) ^ 2 := by exact_mod_cast hZ
    have h2 : ((q : ℝ) * √2) ^ 2 = (p : ℝ) ^ 2 := by rw [mul_pow, hs]; linarith
    have h3 : (q : ℝ) * √2 = |(p : ℝ)| := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < q * √2)]; exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h2
    have h4 : √2 = ((|p| / q : ℚ) : ℝ) := by
      push_cast; rw [← h3]; try field_simp
    exact irrational_sqrt_two.ne_rat _ h4
  have hD1 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have hprod : (D : ℝ) = ((q : ℝ) * √2 - p) * ((q : ℝ) * √2 + p) := by
    simp only [D]; push_cast; ring_nf; rw [hs]; try ring
  by_contra hlt
  push Not at hlt
  have hlt' : |(q : ℝ) * √2 - p| < 1 / 4 := lt_of_lt_of_le hlt (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hplus : |(q : ℝ) * √2 + p| ≤ 1 / 4 + 2 * √2 * q := by
    have : (q : ℝ) * √2 + p = 2 * ((q : ℝ) * √2) - ((q : ℝ) * √2 - p) := by ring
    rw [this]
    calc _ ≤ |2 * ((q : ℝ) * √2)| + |(q : ℝ) * √2 - p| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_pos (by positivity)]; linarith
  have h1 : |(D : ℝ)| < 1 := by
    rw [hprod, abs_mul]
    calc |(q : ℝ) * √2 - p| * |(q : ℝ) * √2 + p|
        ≤ |(q : ℝ) * √2 - p| * (1 / 4 + 2 * √2 * q) :=
          mul_le_mul_of_nonneg_left hplus (abs_nonneg _)
      _ < 1 / (4 * q) * (1 / 4 + 2 * √2 * q) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
      _ = 1 / (16 * q) + √2 / 2 := by field_simp; ring
      _ < 1 := by
          have : 1 / (16 * (q : ℝ)) ≤ 1 / 16 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
  linarith

/-- `x_n ≥ 1/(4 · 2^n)` from the separation at `q = 2^n`. -/
lemma orb_lower {x : ℝ} (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * x - p|)
    (n : ℕ) : 1 / (4 * (2 : ℝ) ^ n) ≤ orb x n := by
  have h := hsep (2 ^ n) (by positivity) ⌊2 ^ n * x⌋
  push_cast at h
  unfold orb
  rwa [Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at h

/-- `|2/3 - x_i| ≥ 1/(36 · 2^i)` from the separation at `q = 3 · 2^i`. -/
lemma orb_two_thirds {x : ℝ} (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * x - p|)
    (i : ℕ) : 1 / (36 * (2 : ℝ) ^ i) ≤ |2 / 3 - orb x i| := by
  have h := hsep (3 * 2 ^ i) (by positivity) (3 * ⌊2 ^ i * x⌋ + 2)
  push_cast at h
  have e : (3 : ℝ) * 2 ^ i * x - (3 * (⌊2 ^ i * x⌋ : ℝ) + 2) = -3 * (2 / 3 - orb x i) := by
    unfold orb; rw [Int.fract]; ring
  rw [e, abs_mul, show |(-3 : ℝ)| = 3 by norm_num] at h
  have e2 : 1 / (4 * (3 * (2 : ℝ) ^ i)) = 3 * (1 / (36 * 2 ^ i)) := by field_simp; ring
  rw [e2] at h
  linarith

/-- **A hit in every window `[n, 4n + 4]`.** -/
theorem window_hit {x : ℝ}
    (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * x - p|)
    {m : ℕ} (horb : ∀ n ≥ m, orb x n ≤ 2 / 3) {n : ℕ} (hn : m ≤ n) :
    ∃ j ≤ 3 * n + 4, orb x (n + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
  by_contra hno
  push Not at hno
  set K := 3 * n + 4
  have hdi : ∀ j ≤ K, orb x (n + j) < 1 / 2 ∨ (5 / 8 < orb x (n + j) ∧ orb x (n + j) ≤ 2 / 3) := by
    intro j hj
    have h1 := horb (n + j) (by omega)
    by_cases hlo : orb x (n + j) < 1 / 2
    · exact Or.inl hlo
    · right; refine ⟨?_, h1⟩
      by_contra h3; exact hno j hj ⟨by linarith, by linarith⟩
  have hlow := orb_lower hsep n
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- doubling while low
  have hdbl : ∀ a ≤ K, (∀ j < a, orb x (n + j) < 1 / 2) → orb x (n + a) = 2 ^ a * orb x n := by
    intro a _ hlowa
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show n + (a + 1) = (n + a) + 1 by ring, orb_succ_lo (hlowa a (by omega)),
        ih (by omega) (fun j hj => hlowa j (by omega)), pow_succ]
      ring
  by_cases hA : ∀ j ≤ K, orb x (n + j) < 1 / 2
  · have e := hdbl K le_rfl (fun j hj => hA j hj.le)
    have h1 := hA K le_rfl
    rw [e] at h1
    -- `2^K / (4 · 2^n) < 1/2`
    have : (2 : ℝ) ^ K * (1 / (4 * 2 ^ n)) < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlow (by positivity)) h1
    have hK : (2 : ℝ) ^ K = 2 ^ n * 2 ^ (2 * n + 4) := by rw [← pow_add]; congr 1; omega
    rw [hK] at this
    have h16 : (16 : ℝ) ≤ 2 ^ (2 * n + 4) := by
      rw [pow_add]; norm_num; exact one_le_pow₀ (by norm_num)
    field_simp at this
    nlinarith
  · push Not at hA
    -- the first high index
    have hex : ∃ a, a ≤ K ∧ ¬ orb x (n + a) < 1 / 2 := by
      obtain ⟨j, hj, hj2⟩ := hA; exact ⟨j, hj, not_lt.2 hj2⟩
    classical
    set a := Nat.find hex
    have haK : a ≤ K := (Nat.find_spec hex).1
    have hahi : ¬ orb x (n + a) < 1 / 2 := (Nat.find_spec hex).2
    have hbefore : ∀ j < a, orb x (n + j) < 1 / 2 := by
      intro j hj
      by_contra hc
      exact Nat.find_min hex hj ⟨by omega, hc⟩
    have hhigh0 : 5 / 8 < orb x (n + a) ∧ orb x (n + a) ≤ 2 / 3 := by
      rcases hdi a haK with h' | h'
      · exact absurd h' hahi
      · exact h'
    -- `a ≤ n + 1`
    have ha : a ≤ n + 1 := by
      have e := hdbl a haK hbefore
      have h0 : (2 : ℝ) ^ a * orb x n ≤ 2 / 3 := by rw [← e]; exact hhigh0.2
      have h1 : (2 : ℝ) ^ a * (1 / (4 * 2 ^ n)) ≤ 2 / 3 :=
        le_trans (mul_le_mul_of_nonneg_left hlow (by positivity)) h0
      by_contra hc
      have hpow : (2 : ℝ) ^ a ≥ 2 ^ n * 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2 : ℝ) ^ n * 4 * (1 / (4 * 2 ^ n)) ≤ 2 / 3 :=
        le_trans (mul_le_mul_of_nonneg_right hpow (by positivity)) h1
      field_simp at this
      linarith
    -- the high run: `2/3 - x_{n+a+2k} = 4^k (2/3 - x_{n+a})`
    have hrec : ∀ k : ℕ, a + 2 * k ≤ K → (5 / 8 < orb x (n + a + 2 * k) ∧ orb x (n + a + 2 * k) ≤ 2 / 3) ∧
        2 / 3 - orb x (n + a + 2 * k) = 4 ^ k * (2 / 3 - orb x (n + a)) := by
      intro k
      induction k with
      | zero => intro _; simp [hhigh0]
      | succ k ih =>
        intro hk
        obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
        have e1 := orb_succ_hi (x := x) (n := n + a + 2 * k) (by linarith)
        have e2 := orb_succ_lo (x := x) (n := n + a + 2 * k + 1) (by rw [e1]; linarith)
        have hidx : n + a + 2 * (k + 1) = n + a + 2 * k + 1 + 1 := by ring
        rw [hidx, e2, e1]
        have hd := hdi (a + 2 * k + 1 + 1) (by omega)
        rw [show n + (a + 2 * k + 1 + 1) = n + a + 2 * k + 1 + 1 by ring, e2, e1] at hd
        refine ⟨?_, ?_⟩
        · rcases hd with hd | hd
          · linarith
          · exact hd
        · rw [pow_succ]; linarith
    obtain ⟨⟨hk1, -⟩, hk2⟩ := hrec (n + 1) (by omega)
    have hsepa := orb_two_thirds hsep (n + a)
    rw [abs_of_nonneg (by linarith [hhigh0.2])] at hsepa
    -- `4^(n+1) / (36 · 2^(n+a)) < 1/24` is impossible for `a ≤ n + 1`
    have hlt : (4 : ℝ) ^ (n + 1) * (1 / (36 * 2 ^ (n + a))) < 1 / 24 := by
      calc _ ≤ (4 : ℝ) ^ (n + 1) * (2 / 3 - orb x (n + a)) :=
            mul_le_mul_of_nonneg_left hsepa (by positivity)
        _ = 2 / 3 - orb x (n + a + 2 * (n + 1)) := hk2.symm
        _ < 1 / 24 := by linarith
    have h4 : (4 : ℝ) ^ (n + 1) = 2 ^ (n + a) * 2 ^ (n + 2 - a) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ≤ 2 ^ (n + 2 - a) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h4] at hlt
    have hpa : (0 : ℝ) < 2 ^ (n + a) := by positivity
    field_simp at hlt
    nlinarith

open scoped Classical in
/-- A hit in `[n, n')` raises the count. -/
lemma hits_step {x : ℝ} {m n n' i : ℕ} (hmn : m ≤ n) (hi1 : n ≤ i) (hi2 : i < n')
    (hit : orb x i ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) : hits x m (n - m) < hits x m (n' - m) := by
  unfold hits
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset_filter _ (Finset.range_mono (by omega)), ?_⟩
  intro he
  have hin : i - m ∈ (range (n' - m)).filter (fun j => orb x (m + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rwa [show m + (i - m) = i by omega]⟩
  rw [← he] at hin
  simp only [Finset.mem_filter, Finset.mem_range] at hin
  omega

/-- The window map `n ↦ 4n + 5`. -/
def step (n : ℕ) : ℕ := 4 * n + 5

lemma step_iter_le (m k : ℕ) : step^[k] m + 2 ≤ 4 ^ k * (m + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    show 4 * step^[k] m + 5 + 2 ≤ 4 ^ k * 4 * (m + 2)
    nlinarith

lemma step_iter_ge (m k : ℕ) : m ≤ step^[k] m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show m ≤ 4 * step^[k] m + 5
    omega

/-- `k` hits before `step^[k] m`. -/
lemma hits_iter {x : ℝ}
    (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * x - p|)
    {m : ℕ} (horb : ∀ n ≥ m, orb x n ≤ 2 / 3) (k : ℕ) : k ≤ hits x m (step^[k] m - m) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set n := step^[k] m
    have hmn : m ≤ n := step_iter_ge m k
    obtain ⟨j, hj, hhit⟩ := window_hit hsep horb hmn
    have := hits_step (x := x) (m := m) (n := n) (n' := step n) (i := n + j) hmn (by omega)
      (by show n + j < 4 * n + 5; omega) hhit
    omega

/-- **`Ω(log T)` under avoidance, for every real with `|q x - p| ≥ 1/(4q)`.**  If `11` is avoided
from `m` on and `4^k (m + 2) ≤ m + T`, then `Σ_{j<T} (W(u_{m+j}) - 1) ≥ k - 6`. -/
theorem log_lower {x : ℝ}
    (hsep : ∀ q : ℕ, 0 < q → ∀ p : ℤ, 1 / (4 * (q : ℝ)) ≤ |(q : ℝ) * x - p|)
    {m : ℕ} (h : ∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) {k T : ℕ} (hT : 4 ^ k * (m + 2) ≤ m + T) :
    (k : ℝ) - 6 ≤ ∑ j ∈ range T, (test (angle x (m + j)) - 1) := by
  have horb := (avoid11_iff_orbit_le x m).1 h
  have hk := hits_iter hsep horb k
  have hle : step^[k] m - m ≤ T := by have := step_iter_le m k; omega
  have hk' : (k : ℝ) ≤ hits x m T := by exact_mod_cast hk.trans (hits_mono x m hle)
  have hc := avoid_count h T
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith

/-- **The `√2` statement.**  If `√2` avoids `11` from `m` on, then for every `T`:
`Σ_{j<T} (W(u_{m+j}) - 1) ≥ log₄ ((m + T)/(m + 2)) - 6` (floor of the logarithm). -/
theorem sqrt_two_log {m : ℕ} (h : ∀ n ≥ m, ¬ OccursAt 2 (Real.sqrt 2) [1, 1] n) (T : ℕ) :
    (Nat.log 4 ((m + T) / (m + 2)) : ℝ) - 6 ≤
      ∑ j ∈ range T, (test (angle (Real.sqrt 2) (m + j)) - 1) := by
  by_cases hk0 : Nat.log 4 ((m + T) / (m + 2)) = 0
  · rw [hk0]
    have hc := avoid_count h T
    have : (0 : ℝ) ≤ hits (Real.sqrt 2) m T := Nat.cast_nonneg _
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith
  apply log_lower (fun q hq p => sep_sqrt_two hq p) h
  have h1 := Nat.pow_log_le_self 4 (x := (m + T) / (m + 2))
  have h0 : (m + T) / (m + 2) ≠ 0 := by
    intro h0; rw [h0] at hk0; simp at hk0
  · have := h1 h0
    calc 4 ^ Nat.log 4 ((m + T) / (m + 2)) * (m + 2) ≤ (m + T) / (m + 2) * (m + 2) :=
          Nat.mul_le_mul_right _ this
      _ ≤ m + T := Nat.div_mul_le_self _ _

/-! ## All algebraic irrationals: a named separation `C / q^e` -/

/-- **Diophantine separation** `|q x - p| ≥ C / q^e` for all `q ≥ 1`, `p`. -/
def Sep (x C : ℝ) (e : ℕ) : Prop := ∀ q : ℕ, 0 < q → ∀ p : ℤ, C / (q : ℝ) ^ e ≤ |(q : ℝ) * x - p|

lemma orb_lower_gen {x C : ℝ} {e : ℕ} (hsep : Sep x C e) (n : ℕ) :
    C / (2 : ℝ) ^ (n * e) ≤ orb x n := by
  have h := hsep (2 ^ n) (by positivity) ⌊2 ^ n * x⌋
  push_cast at h
  rw [← pow_mul, Int.self_sub_floor, abs_of_nonneg (Int.fract_nonneg _)] at h
  exact h

lemma orb_two_thirds_gen {x C : ℝ} {e : ℕ} (hsep : Sep x C e) (i : ℕ) :
    C / (3 ^ (e + 1) * (2 : ℝ) ^ (i * e)) ≤ |2 / 3 - orb x i| := by
  have h := hsep (3 * 2 ^ i) (by positivity) (3 * ⌊2 ^ i * x⌋ + 2)
  push_cast at h
  have e1 : (3 : ℝ) * 2 ^ i * x - (3 * (⌊2 ^ i * x⌋ : ℝ) + 2) = -3 * (2 / 3 - orb x i) := by
    unfold orb; rw [Int.fract]; ring
  rw [e1, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, mul_pow, ← pow_mul] at h
  have e2 : C / ((3 : ℝ) ^ e * 2 ^ (i * e)) = 3 * (C / (3 ^ (e + 1) * 2 ^ (i * e))) := by
    rw [pow_succ]; field_simp
  rw [e2] at h
  linarith

/-- The window length `A + 2 k0`, `A = e n + L`, `k0 = e (n + A) + e + L`. -/
def Kg (e L n : ℕ) : ℕ := (e * n + L) + 2 * (e * (n + (e * n + L)) + e + L)

/-- **A hit in every window `[n, n + Kg e L n]`** under the separation `C / q^e`, `2^L C ≥ 1`. -/
theorem window_hit_gen {x C : ℝ} {e L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C)
    (hsep : Sep x C e) {m : ℕ} (horb : ∀ n ≥ m, orb x n ≤ 2 / 3) {n : ℕ} (hn : m ≤ n) :
    ∃ j ≤ Kg e L n, orb x (n + j) ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
  by_contra hno
  push Not at hno
  set A := e * n + L with hAdef
  set k0 := e * (n + A) + e + L with hk0def
  set K := Kg e L n
  have hK : K = A + 2 * k0 := rfl
  have hdi : ∀ j ≤ K, orb x (n + j) < 1 / 2 ∨ (5 / 8 < orb x (n + j) ∧ orb x (n + j) ≤ 2 / 3) := by
    intro j hj
    have h1 := horb (n + j) (by omega)
    by_cases hlo : orb x (n + j) < 1 / 2
    · exact Or.inl hlo
    · right; refine ⟨?_, h1⟩
      by_contra h3; exact hno j hj ⟨by linarith, by linarith⟩
  have hlow := orb_lower_gen hsep n
  have hdbl : ∀ a ≤ K, (∀ j < a, orb x (n + j) < 1 / 2) → orb x (n + a) = 2 ^ a * orb x n := by
    intro a _ hlowa
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show n + (a + 1) = (n + a) + 1 by ring, orb_succ_lo (hlowa a (by omega)),
        ih (by omega) (fun j hj => hlowa j (by omega)), pow_succ]
      ring
  have hne : n * e = e * n := mul_comm n e
  -- `2^b x_n ≥ 2^(b - n e) C` for `b ≥ n e`
  have hscale : ∀ b, n * e ≤ b → (2 : ℝ) ^ (b - n * e) * C ≤ 2 ^ b * orb x n := by
    intro b hb
    have e1 : (2 : ℝ) ^ b = 2 ^ (b - n * e) * 2 ^ (n * e) := by rw [← pow_add]; congr 1; omega
    calc (2 : ℝ) ^ (b - n * e) * C = 2 ^ b * (C / 2 ^ (n * e)) := by rw [e1]; field_simp
      _ ≤ 2 ^ b * orb x n := mul_le_mul_of_nonneg_left hlow (by positivity)
  by_cases hAll : ∀ j ≤ K, orb x (n + j) < 1 / 2
  · have hEq := hdbl K le_rfl (fun j hj => hAll j hj.le)
    have h1 := hAll K le_rfl
    rw [hEq] at h1
    have hb : n * e + L ≤ K := by omega
    have h2 := hscale K (by omega)
    have h3 : (2 : ℝ) ^ L ≤ 2 ^ (K - n * e) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · push Not at hAll
    have hex : ∃ a, a ≤ K ∧ ¬ orb x (n + a) < 1 / 2 := by
      obtain ⟨j, hj, hj2⟩ := hAll; exact ⟨j, hj, not_lt.2 hj2⟩
    classical
    set a := Nat.find hex
    have haK : a ≤ K := (Nat.find_spec hex).1
    have hahi : ¬ orb x (n + a) < 1 / 2 := (Nat.find_spec hex).2
    have hbefore : ∀ j < a, orb x (n + j) < 1 / 2 := by
      intro j hj; by_contra hc; exact Nat.find_min hex hj ⟨by omega, hc⟩
    have hhigh0 : 5 / 8 < orb x (n + a) ∧ orb x (n + a) ≤ 2 / 3 := by
      rcases hdi a haK with h' | h'
      · exact absurd h' hahi
      · exact h'
    -- `a ≤ A`
    have ha : a ≤ A := by
      by_contra hc
      have hEq := hdbl a haK hbefore
      have h2 := hscale a (by omega)
      have h3 : (2 : ℝ) ^ (L + 1) ≤ 2 ^ (a - n * e) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [← hEq] at h2
      have : (2 : ℝ) ^ (L + 1) * C = 2 * (2 ^ L * C) := by rw [pow_succ]; ring
      nlinarith [hhigh0.2]
    -- the high run
    have hrec : ∀ k : ℕ, a + 2 * k ≤ K → (5 / 8 < orb x (n + a + 2 * k) ∧ orb x (n + a + 2 * k) ≤ 2 / 3) ∧
        2 / 3 - orb x (n + a + 2 * k) = 4 ^ k * (2 / 3 - orb x (n + a)) := by
      intro k
      induction k with
      | zero => intro _; simp [hhigh0]
      | succ k ih =>
        intro hk
        obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
        have e1 := orb_succ_hi (x := x) (n := n + a + 2 * k) (by linarith)
        have e2 := orb_succ_lo (x := x) (n := n + a + 2 * k + 1) (by rw [e1]; linarith)
        have hidx : n + a + 2 * (k + 1) = n + a + 2 * k + 1 + 1 := by ring
        rw [hidx, e2, e1]
        have hd := hdi (a + 2 * k + 1 + 1) (by omega)
        rw [show n + (a + 2 * k + 1 + 1) = n + a + 2 * k + 1 + 1 by ring, e2, e1] at hd
        refine ⟨?_, ?_⟩
        · rcases hd with hd | hd
          · linarith
          · exact hd
        · rw [pow_succ]; linarith
    obtain ⟨⟨hk1, -⟩, hk2⟩ := hrec k0 (by omega)
    have hsepa := orb_two_thirds_gen hsep (n + a)
    rw [abs_of_nonneg (by linarith [hhigh0.2])] at hsepa
    -- `4^k0 · C / (3^(e+1) 2^((n+a)e)) ≥ 1/3`
    have hexp : (n + a) * e + 2 * e + L ≤ 2 * k0 := by
      have : (n + a) * e ≤ e * (n + A) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left e (by omega)
      omega
    have h4 : (2 : ℝ) ^ ((n + a) * e) * 4 ^ e * 2 ^ L ≤ 4 ^ k0 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h34 : (3 : ℝ) ^ e ≤ 4 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
    have hlow3 : 1 / 3 ≤ (4 : ℝ) ^ k0 * (C / (3 ^ (e + 1) * 2 ^ ((n + a) * e))) := by
      have hpos : (0 : ℝ) < 3 ^ (e + 1) * 2 ^ ((n + a) * e) := by positivity
      rw [mul_div_assoc', le_div_iff₀ hpos, pow_succ]
      have h2pos : (0 : ℝ) < 2 ^ ((n + a) * e) := by positivity
      have s1 : (2 : ℝ) ^ ((n + a) * e) * 4 ^ e * (2 ^ L * C) ≤ 4 ^ k0 * C := by
        have := mul_le_mul_of_nonneg_right h4 hC.le
        calc _ = (2 : ℝ) ^ ((n + a) * e) * 4 ^ e * 2 ^ L * C := by ring
          _ ≤ _ := this
      have s2 : (2 : ℝ) ^ ((n + a) * e) * 4 ^ e ≤ 2 ^ ((n + a) * e) * 4 ^ e * (2 ^ L * C) :=
        le_mul_of_one_le_right (by positivity) hL
      have s3 : (2 : ℝ) ^ ((n + a) * e) * 3 ^ e ≤ 2 ^ ((n + a) * e) * 4 ^ e :=
        mul_le_mul_of_nonneg_left h34 h2pos.le
      have s4 : 1 / 3 * (3 ^ e * 3 * (2 : ℝ) ^ ((n + a) * e)) = 2 ^ ((n + a) * e) * 3 ^ e := by ring
      linarith
    have : (4 : ℝ) ^ k0 * (C / (3 ^ (e + 1) * 2 ^ ((n + a) * e))) ≤
        (4 : ℝ) ^ k0 * (2 / 3 - orb x (n + a)) := mul_le_mul_of_nonneg_left hsepa (by positivity)
    linarith

/-- The window map `n ↦ n + Kg e L n + 1 = growR e * n + growS e L`. -/
def stepg (e L n : ℕ) : ℕ := n + Kg e L n + 1

/-- Growth factor `(2e+1)(e+1)`. -/
def growR (e : ℕ) : ℕ := (2 * e + 1) * (e + 1)
/-- Offset `(2e+3)L + 2e + 1`. -/
def growS (e L : ℕ) : ℕ := (2 * e + 3) * L + 2 * e + 1

lemma stepg_eq (e L n : ℕ) : stepg e L n = growR e * n + growS e L := by
  unfold stepg Kg growR growS; ring

lemma growR_ge (e : ℕ) (he : 1 ≤ e) : 2 ≤ growR e := by unfold growR; nlinarith

lemma stepg_iter_le {e : ℕ} (he : 1 ≤ e) (L m k : ℕ) :
    (stepg e L)^[k] m + growS e L ≤ growR e ^ k * (m + growS e L) := by
  have hr := growR_ge e he
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', stepg_eq, pow_succ]
    set y := (stepg e L)^[k] m
    have h2 : 2 * growS e L ≤ growR e * growS e L := Nat.mul_le_mul_right _ hr
    calc growR e * y + growS e L + growS e L ≤ growR e * (y + growS e L) := by
          rw [Nat.mul_add]; omega
      _ ≤ growR e * (growR e ^ k * (m + growS e L)) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

lemma stepg_iter_ge (e L m k : ℕ) : m ≤ (stepg e L)^[k] m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show m ≤ (stepg e L)^[k] m + Kg e L ((stepg e L)^[k] m) + 1
    omega

lemma hits_iter_gen {x C : ℝ} {e L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C)
    (hsep : Sep x C e) {m : ℕ} (horb : ∀ n ≥ m, orb x n ≤ 2 / 3) (k : ℕ) :
    k ≤ hits x m ((stepg e L)^[k] m - m) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set n := (stepg e L)^[k] m
    have hmn : m ≤ n := stepg_iter_ge e L m k
    obtain ⟨j, hj, hhit⟩ := window_hit_gen hC hL hsep horb hmn
    have := hits_step (x := x) (m := m) (n := n) (n' := stepg e L n) (i := n + j) hmn (by omega)
      (by show n + j < n + Kg e L n + 1; omega) hhit
    omega

/-- **`Ω(log T)` under the separation `C / q^e`** (`e ≥ 1`, `2^L C ≥ 1`): if `11` is avoided from
`m` and `growR e ^ k (m + growS e L) ≤ m + T`, then `Σ_{j<T} (W - 1) ≥ k - 6`. -/
theorem log_lower_gen {x C : ℝ} {e L : ℕ} (hC : 0 < C) (hL : 1 ≤ (2 : ℝ) ^ L * C) (he : 1 ≤ e)
    (hsep : Sep x C e) {m : ℕ} (h : ∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) {k T : ℕ}
    (hT : growR e ^ k * (m + growS e L) ≤ m + T) :
    (k : ℝ) - 6 ≤ ∑ j ∈ range T, (test (angle x (m + j)) - 1) := by
  have horb := (avoid11_iff_orbit_le x m).1 h
  have hk := hits_iter_gen hC hL hsep horb k
  have hle : (stepg e L)^[k] m - m ≤ T := by have := stepg_iter_le he L m k; omega
  have hk' : (k : ℝ) ≤ hits x m T := by exact_mod_cast hk.trans (hits_mono x m hle)
  have hc := avoid_count h T
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith

/-- **Liouville gives the separation** for every algebraic irrational (constants depend on `x`). -/
theorem sep_of_algebraic {x : ℝ} (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℕ, 1 ≤ e ∧ Sep x C e := by
  obtain ⟨f, hf0, hfx⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 ha
  have hfx' : Polynomial.eval x (Polynomial.map (algebraMap ℤ ℝ) f) = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hfx
  obtain ⟨A, hA, hlv⟩ := Liouville.exists_pos_real_of_irrational_root hx hf0 hfx'
  set D := f.natDegree
  refine ⟨1 / A, by positivity, D + 1, by omega, fun q hq p => ?_⟩
  have h := hlv p (q - 1)
  have hqc : ((q - 1 : ℕ) : ℝ) + 1 = q := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hqc] at h
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have habs : |(q : ℝ) * x - p| = q * |x - p / q| := by
    rw [show (q : ℝ) * x - p = q * (x - p / q) by field_simp, abs_mul, abs_of_pos hq0]
  rw [habs, div_div, div_le_iff₀ (by positivity)]
  have hpow : (q : ℝ) ^ D ≤ q ^ (D + 1) * q := by
    rw [pow_succ, mul_assoc]
    have : (1 : ℝ) ≤ q * q := by nlinarith
    nlinarith [pow_pos hq0 D]
  have hn : 0 ≤ |x - p / q| * A := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpow hn]

/-- **Every algebraic irrational, under avoidance: `Ω(log T)`.**  There are `r ≥ 2` and `s`
(depending on `x`) such that if `x` avoids `11` from `m`, then for every `T`:
`Σ_{j<T} (W(u_{m+j}) - 1) ≥ ⌊log_r ((m + T)/(m + s))⌋ - 6`. -/
theorem algebraic_log {x : ℝ} (hx : Irrational x) (ha : IsAlgebraic ℚ x) :
    ∃ r s : ℕ, 2 ≤ r ∧ ∀ m : ℕ, (∀ n ≥ m, ¬ OccursAt 2 x [1, 1] n) → ∀ T : ℕ,
      (Nat.log r ((m + T) / (m + s)) : ℝ) - 6 ≤ ∑ j ∈ range T, (test (angle x (m + j)) - 1) := by
  obtain ⟨C, hC, e, he, hsep⟩ := sep_of_algebraic hx ha
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (1 / C) (by norm_num : (1 : ℝ) < 2)
  have hL' : 1 ≤ (2 : ℝ) ^ L * C := by rw [div_lt_iff₀ hC] at hL; linarith
  refine ⟨growR e, growS e L, growR_ge e he, fun m h T => ?_⟩
  by_cases hk0 : Nat.log (growR e) ((m + T) / (m + growS e L)) = 0
  · rw [hk0]
    have hc := avoid_count h T
    have : (0 : ℝ) ≤ hits x m T := Nat.cast_nonneg _
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast; linarith
  apply log_lower_gen hC hL' he hsep h
  have h0 : (m + T) / (m + growS e L) ≠ 0 := by intro h0; rw [h0] at hk0; simp at hk0
  have h1 := Nat.pow_log_le_self (growR e) h0
  calc growR e ^ Nat.log (growR e) ((m + T) / (m + growS e L)) * (m + growS e L)
      ≤ (m + T) / (m + growS e L) * (m + growS e L) := Nat.mul_le_mul_right _ h1
    _ ≤ m + T := Nat.div_mul_le_self _ _

/-- Reopen condition for the Maze row: some late windows of `√2` keep `Σ (W - 1)` bounded above
(with `eleven_of_not_tendsto` this gives `11` in `√2` after every `m`). -/
def SumUpperBound : Prop :=
  ∀ m : ℕ, ∃ B : ℝ, ∀ T0 : ℕ, ∃ T ≥ T0,
    ∑ j ∈ range T, (test (angle (Real.sqrt 2) (m + j)) - 1) ≤ B

/-- The reopen condition does give recurrence of `11` in `√2`. -/
theorem eleven_of_sumUpperBound (h : SumUpperBound) : ∀ m, ∃ n ≥ m, OccursAt 2 (Real.sqrt 2) [1, 1] n := by
  intro m
  apply eleven_of_not_tendsto irrational_sqrt_two m
  intro ht
  obtain ⟨B, hB⟩ := h m
  obtain ⟨T0, hT0⟩ := (tendsto_atTop_atTop.1 ht) (B + 1)
  obtain ⟨T, hT, hle⟩ := hB T0
  have := hT0 T hT
  linarith

end NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence

#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.avoid_diverge
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.eleven_of_not_tendsto
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.avoid_count
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.sqrt_two_log
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.log_lower
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.algebraic_log
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.log_lower_gen
#print axioms NormalNumbers.SqrtTwoRoutes.TwoFrequencyDivergence.eleven_of_sumUpperBound
