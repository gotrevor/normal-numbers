/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.PairHeight

/-!
# Height classification of the finite menus `{1, 3}` and `{1, 3, 5}`

Read `HeightTrio.lean`, `DelayedTrio.lean` and `PairHeight.lean`.

`Uniform P α β γ`: for every irrational quadratic `3x` with coefficients `≤ H` and every `N`, some
start `i ∈ [N, αN + β log₂ H + γ)` satisfies `P x i`.  `P` is `Hit` for the pair `{1, 3}` and
`TrioHit 5` for the trio `{1, 3, 5}`.

* **`pair_coefficient`**: `Uniform Hit 4 3 23` (`PairHeight.pair_height_window`), and for `β < 3`
  no `α, γ` work (`PairHeight.pair_height_coeff`, small-root family at `N = 0`).
* **`trio_coefficient`**: `Uniform (TrioHit 5) 2 1 10` (`HeightTrio.height_window`), and for `β < 1`
  no `α, γ` work (`trio_height_lower`, the `DelayedTrio` family at `N = 6` with `s → ∞`).
* **`trio_slope`**: at `β = 1` the least slope is `2` (`DelayedTrio.no_slope_below_two`).
* **`separation`**: the trio window with coefficient `1` holds, while every pair window with
  coefficient below `3` fails.

So the least log-height coefficient is exactly `3` for the pair and exactly `1` for the trio.  The
infimum of the pair's admissible slopes at `β = 3` lies in `[2, 3]`.  The upper end is
`PairHeightNorm.pair_uniform_three`, from the joint-norm window `max(3N + 2 log H, 2N + 3 log H)`.
The lower end is `PairDiagonal.slope_at_three`.  The exact value, and whether it is attained, are
OPEN.

**Weight.**  An exact classification of the height cost of both menus, with Lean-backed arrows in
both directions.  Every lower bound varies the quadratic, so no single number is involved, and `√2`
at its fixed height is untouched.
-/

namespace NormalNumbers.SqrtTwoRoutes.HeightMenu

open NormalNumbers NormalNumbers.SqrtTwoRoutes TriplePin PairSqrtCount TrioEleven HeightTrio

/-- **A uniform window** `[N, αN + β log₂ H + γ)` for the hit predicate `P`. -/
def Uniform (P : ℝ → ℕ → Prop) (α β γ : ℝ) : Prop :=
  ∀ (x : ℝ) (a b c : ℤ) (H : ℕ), Irrational (3 * x) → a ≠ 0 →
    (a : ℝ) * (3 * x) ^ 2 + b * (3 * x) + c = 0 → 1 ≤ H →
    |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
    ∀ N : ℕ, ∃ i : ℕ, N ≤ i ∧ (i : ℝ) < α * N + β * Nat.log 2 H + γ ∧ P x i

theorem pair_upper : Uniform Hit 4 3 23 := by
  intro x a b c H hy ha0 root hH ha hb hc N
  obtain ⟨i, h1, h2, h3⟩ := PairHeight.pair_height_window hy ha0 root hH ha hb hc N
  exact ⟨i, h1, by exact_mod_cast h2, h3⟩

theorem pair_lower {α β γ : ℝ} (hβ : β < 3) : ¬Uniform Hit α β γ :=
  PairHeight.pair_height_coeff hβ

theorem trio_upper : Uniform (TrioHit 5) 2 1 10 := by
  intro x a b c H hy ha0 root hH ha hb hc N
  obtain ⟨i, h1, h2, h3⟩ := height_window hy ha0 root hH ha hb hc N
  refine ⟨i, h1, ?_, h3⟩
  have : (i : ℝ) < ((2 * N + (Nat.log 2 H + 10) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this; linarith

/-- **The trio needs log-height coefficient at least `1`.** -/
theorem trio_height_lower {α β γ : ℝ} (hβ : β < 1) : ¬Uniform (TrioHit 5) α β γ := by
  intro hall
  obtain ⟨n, hn⟩ := exists_nat_gt ((6 * |α| + 11 * |β| + |γ|) / (1 - β))
  obtain ⟨ha, hb, hc⟩ := DelayedTrio.xd_height (N := 6) (s := n) (by norm_num)
  obtain ⟨i, h1, h2, hit⟩ := hall (DelayedTrio.xd 6 n) _ _ _ (DelayedTrio.hgt 6 n)
    (DelayedTrio.xd_irrational (by norm_num)) (by norm_num) (DelayedTrio.xd_root 6 n)
    Nat.one_le_two_pow ha hb hc 6
  rw [DelayedTrio.log_hgt] at h2
  have hi : 15 + n ≤ i := by
    by_contra hlt
    exact DelayedTrio.gap (by norm_num) i h1 (by omega) hit
  have hi' : 15 + (n : ℝ) ≤ i := by exact_mod_cast hi
  push_cast at h2
  have hpos : 0 < 1 - β := by linarith
  have := (div_lt_iff₀ hpos).mp hn
  have := le_abs_self α
  have := le_abs_self γ
  have := neg_abs_le β
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith [abs_nonneg α, abs_nonneg β, abs_nonneg γ]

theorem trio_slope_lower {α γ : ℝ} (hα : α < 2) : ¬Uniform (TrioHit 5) α 1 γ := by
  intro hall
  refine DelayedTrio.no_slope_below_two (β := γ) hα ?_
  intro x a b c H hy ha0 root hH ha hb hc N
  obtain ⟨i, h1, h2, h3⟩ := hall x a b c H hy ha0 root hH ha hb hc N
  exact ⟨i, h1, by linarith, h3⟩

/-- **Pair: the least log-height coefficient is exactly `3`.** -/
theorem pair_coefficient :
    (∃ α γ : ℝ, Uniform Hit α 3 γ) ∧ ∀ β : ℝ, β < 3 → ∀ α γ : ℝ, ¬Uniform Hit α β γ :=
  ⟨⟨4, 23, pair_upper⟩, fun _ hβ _ _ => pair_lower hβ⟩

/-- **Trio: the least log-height coefficient is exactly `1`.** -/
theorem trio_coefficient :
    (∃ α γ : ℝ, Uniform (TrioHit 5) α 1 γ) ∧
      ∀ β : ℝ, β < 1 → ∀ α γ : ℝ, ¬Uniform (TrioHit 5) α β γ :=
  ⟨⟨2, 10, trio_upper⟩, fun _ hβ _ _ => trio_height_lower hβ⟩

/-- **Trio: at coefficient `1` the least slope is exactly `2`.** -/
theorem trio_slope :
    Uniform (TrioHit 5) 2 1 10 ∧ ∀ α : ℝ, α < 2 → ∀ γ : ℝ, ¬Uniform (TrioHit 5) α 1 γ :=
  ⟨trio_upper, fun _ hα _ => trio_slope_lower hα⟩

/-- **Separation**: the trio pays `log₂ H`; the pair cannot pay less than `3 log₂ H`. -/
theorem separation :
    Uniform (TrioHit 5) 2 1 10 ∧ ∀ α β γ : ℝ, β < 3 → ¬Uniform Hit α β γ :=
  ⟨trio_upper, fun _ _ _ hβ => pair_lower hβ⟩

end NormalNumbers.SqrtTwoRoutes.HeightMenu
