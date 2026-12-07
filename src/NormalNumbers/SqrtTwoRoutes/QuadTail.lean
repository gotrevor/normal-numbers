/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.FamilyFloor

/-!
# Binary tails of a quadratic stay quadratic, at height `4 H 2^N`

Read `../../../MAZE.md` (row "Universal quadratic first-hit (tail height)").

If `a x² + b x + c = 0`, `T = 2^N`, `m = ⌊T x⌋` and `y = fract (T x)`, then substituting
`x = (y + m) / T` and clearing `T²` gives
`a y² + (2 a m + b T) y + (a m² + b m T + c T²) = 0` (`tail_root`).  For `0 ≤ x < 1` and
`|a|, |b| ≤ H` the middle coefficient is at most `3 H T`, and the constant, which looks like
`O(H T²)`, equals `-(a y² + (2 a m + b T) y)` and so is at most `4 H T` (`tail_height`).
No bound on `c` is used: the root pins it (`|c| ≤ 2 H` anyway).

**POSITIVE (scale law), with two consequences.**
* `allQuadHit_iff`: the weak statement `AllQuadHit`, "every irrational quadratic root in
  `(0, 1)` has an `11` somewhere", is *equivalent* to recurrence of `11` in every irrational
  quadratic.  Apply the hypothesis to every tail.
* `deadline_of_firstHitBound`: a uniform first-hit bound `FirstHitBound f` (every irrational
  root in `(0, 1)` of a triple of height `≤ H` has an `11` at a start `≤ f H`) yields, for a root
  with `|a|, |b| ≤ H` and every `N`, an `11` starting in `[N, N + f (4 H 2^N)]`.
  `f H ≤ A log₂ (2H) + B` would therefore give linear gaps.  That logarithmic form is a named
  conjecture, strictly stronger than the universal recurrence; the finite table in
  `experiments/quad_height/` is not evidence for any particular `A`, `B`.

`exists_firstHitBound_iff`: *some* `FirstHitBound f` exists iff `AllQuadHit` (the height box
is finite).  A computable bound also follows, by exhaustive exact digit search in the box (not
formalized here); only an explicit growth restriction (e.g. logarithmic) is genuinely stronger.

**Scope.**  `AllQuadHit` quantifies over *all* irrational quadratics, so it is not the
integral-square-root subfamily of `EarlyEleven` (`√N`, only `a = 1, b = 0`), and the plain
equivalence needs no effective bound.  Both reopen Props are open; nothing here proves an `11`.
-/

namespace NormalNumbers.SqrtTwoRoutes.QuadTail

open NormalNumbers TriplePin FamilyFloor

/-- **The tail identity.**  `fract (2^N x)` is a root of the shifted integer quadratic. -/
theorem tail_root (a b c : ℤ) (x : ℝ) (N : ℕ) (h : a * x ^ 2 + b * x + c = 0) :
    (a : ℝ) * Int.fract (2 ^ N * x) ^ 2
      + ((2 * a * ⌊(2 : ℝ) ^ N * x⌋ + b * 2 ^ N : ℤ) : ℝ) * Int.fract (2 ^ N * x)
      + ((a * ⌊(2 : ℝ) ^ N * x⌋ ^ 2 + b * ⌊(2 : ℝ) ^ N * x⌋ * 2 ^ N + c * 4 ^ N : ℤ) : ℝ)
      = 0 := by
  have hy : Int.fract ((2 : ℝ) ^ N * x) = 2 ^ N * x - ⌊(2 : ℝ) ^ N * x⌋ := rfl
  rw [hy]
  push_cast
  have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
  rw [h4]
  linear_combination ((2 : ℝ) ^ N * 2 ^ N) * h

/-- **Height of the tail.**  For `0 ≤ x < 1` and `|a|, |b| ≤ H` (`c` is pinned by the root), the
tail quadratic has coefficients bounded by `4 H 2^N`. -/
theorem tail_height (a b c : ℤ) (H : ℕ) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) (h : a * x ^ 2 + b * x + c = 0) :
    |a| ≤ 4 * (H : ℤ) * 2 ^ N ∧
    |2 * a * ⌊(2 : ℝ) ^ N * x⌋ + b * 2 ^ N| ≤ 4 * (H : ℤ) * 2 ^ N ∧
    |a * ⌊(2 : ℝ) ^ N * x⌋ ^ 2 + b * ⌊(2 : ℝ) ^ N * x⌋ * 2 ^ N + c * 4 ^ N|
      ≤ 4 * (H : ℤ) * 2 ^ N := by
  set m := ⌊(2 : ℝ) ^ N * x⌋ with hm
  have hT : (1 : ℤ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (by positivity)
  have hm1 : m < 2 ^ N := by
    rw [hm, Int.floor_lt]; push_cast
    have : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  have hH : (0 : ℤ) ≤ H := by positivity
  set B := 2 * a * m + b * 2 ^ N with hB
  have hB3 : |B| ≤ 3 * H * 2 ^ N := by
    calc |B| ≤ |2 * a * m| + |b * 2 ^ N| := abs_add_le _ _
      _ = 2 * |a| * m + |b| * 2 ^ N := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0, abs_of_pos (by norm_num : (0:ℤ) < 2),
            abs_of_pos (by positivity : (0:ℤ) < 2 ^ N)]
      _ ≤ 2 * H * 2 ^ N + H * 2 ^ N := by
          have h1 : |a| * m ≤ H * 2 ^ N :=
            mul_le_mul ha hm1.le hm0 hH
          have h2 : |b| * 2 ^ N ≤ H * 2 ^ N := mul_le_mul_of_nonneg_right hb (by positivity)
          nlinarith
      _ = 3 * H * 2 ^ N := by ring
  refine ⟨?_, by nlinarith, ?_⟩
  · nlinarith
  -- constant = -(a y² + B y) as reals, with 0 ≤ y < 1
  have hr := tail_root a b c x N h
  rw [← hm] at hr
  set y := Int.fract ((2 : ℝ) ^ N * x) with hyd
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  set C := a * m ^ 2 + b * m * 2 ^ N + c * 4 ^ N with hC
  have hCr : (C : ℝ) = -((a : ℝ) * y ^ 2 + (B : ℝ) * y) := by linarith
  have key : |(C : ℝ)| ≤ (H : ℝ) + 3 * H * 2 ^ N := by
    rw [hCr, abs_neg]
    have ha' : |(a : ℝ)| ≤ H := by exact_mod_cast ha
    have hB' : |(B : ℝ)| ≤ 3 * H * 2 ^ N := by exact_mod_cast hB3
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    calc |(a : ℝ) * y ^ 2 + B * y| ≤ |(a : ℝ) * y ^ 2| + |(B : ℝ) * y| := abs_add_le _ _
      _ = |(a : ℝ)| * y ^ 2 + |(B : ℝ)| * y := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ y ^ 2), abs_of_nonneg hy0]
      _ ≤ (H : ℝ) + 3 * H * 2 ^ N := by
          have e1 := mul_le_mul ha' hy2 (sq_nonneg y) (by positivity)
          have e2 := mul_le_mul hB' hy1.le hy0 (by positivity)
          linarith
  have key' : |C| ≤ H + 3 * H * 2 ^ N := by
    have : ((|C| : ℤ) : ℝ) ≤ ((H + 3 * H * 2 ^ N : ℤ) : ℝ) := by push_cast; exact key
    exact_mod_cast this
  nlinarith

/-- Reading the binary tail: digits of `fract (2^N x)` are the digits of `x` shifted by `N`. -/
theorem occurs_tail (x : ℝ) (N n : ℕ) (h : OccursAt 2 (Int.fract (2 ^ N * x)) [1, 1] n) :
    OccursAt 2 x [1, 1] (n + N) := by
  have hd : ∀ i, dg (Int.fract (2 ^ N * x)) i = dg x (i + N) := by
    intro i
    rw [← dg_two_pow_mul]
    unfold dg
    rw [Int.fract_fract]
  rw [occursAt_pair_iff] at h ⊢
  rw [hd, hd] at h
  rw [show n + N + 1 = n + 1 + N by ring]
  exact h

/-- A nonzero-leading integer quadratic root that is irrational has an irrational tail in
`(0, 1)`. -/
theorem tail_irrational (x : ℝ) (hx : Irrational x) (N : ℕ) :
    Irrational (Int.fract (2 ^ N * x)) ∧ 0 < Int.fract (2 ^ N * x) ∧ Int.fract (2 ^ N * x) < 1 := by
  have hirr : Irrational ((2 : ℝ) ^ N * x) := by
    have := hx.ratCast_mul (q := (2 : ℚ) ^ N) (by positivity)
    simpa using this
  have hf : Irrational (Int.fract ((2 : ℝ) ^ N * x)) := by
    rw [Int.fract]; exact hirr.sub_intCast _
  refine ⟨hf, ?_, Int.fract_lt_one _⟩
  rcases (Int.fract_nonneg ((2 : ℝ) ^ N * x)).lt_or_eq with h | h
  · exact h
  · exact absurd ⟨0, by rw [← h]; simp⟩ hf

/-- **Reopen Prop (weak universal).**  Every irrational quadratic root in `(0, 1)` has an `11`
somewhere in its binary expansion. -/
def AllQuadHit : Prop :=
  ∀ a b c : ℤ, a ≠ 0 → ∀ x : ℝ, Irrational x → 0 < x → x < 1 →
    a * x ^ 2 + b * x + c = 0 → ∃ n, OccursAt 2 x [1, 1] n

/-- **POSITIVE.**  `AllQuadHit` is equivalent to: every irrational real root of a
nonzero-leading integer quadratic has `11` at arbitrarily late positions. -/
theorem allQuadHit_iff : AllQuadHit ↔
    ∀ a b c : ℤ, a ≠ 0 → ∀ x : ℝ, Irrational x → a * x ^ 2 + b * x + c = 0 →
      ∀ M, ∃ n, M ≤ n ∧ OccursAt 2 x [1, 1] n := by
  constructor
  · intro hA a b c ha x hx hroot M
    obtain ⟨hy, hy0, hy1⟩ := tail_irrational x hx M
    obtain ⟨n, hn⟩ := hA _ _ _ ha _ hy hy0 hy1 (by exact_mod_cast tail_root a b c x M hroot)
    exact ⟨n + M, by omega, occurs_tail x M n hn⟩
  · intro hR a b c ha x hx _ _ hroot
    obtain ⟨n, -, hn⟩ := hR a b c ha x hx hroot 0
    exact ⟨n, hn⟩

/-- **Reopen Prop (uniform).**  A first-hit bound depending only on the height. -/
def FirstHitBound (f : ℕ → ℕ) : Prop :=
  ∀ H : ℕ, ∀ a b c : ℤ, a ≠ 0 → |a| ≤ H → |b| ≤ H → |c| ≤ H →
    ∀ x : ℝ, Irrational x → 0 < x → x < 1 → a * x ^ 2 + b * x + c = 0 →
      ∃ n, n ≤ f H ∧ OccursAt 2 x [1, 1] n

/-- **POSITIVE (positional deadline).**  Under `FirstHitBound f`, a root of height `≤ H` in
`[0, 1)` has an `11` starting in `[N, N + f (4 H 2^N)]` for every `N`. -/
theorem deadline_of_firstHitBound {f : ℕ → ℕ} (hf : FirstHitBound f)
    (a b c : ℤ) (ha0 : a ≠ 0) (H : ℕ) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (x : ℝ) (hx : Irrational x) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hroot : a * x ^ 2 + b * x + c = 0) (N : ℕ) :
    ∃ n, N ≤ n ∧ n ≤ N + f (4 * H * 2 ^ N) ∧ OccursAt 2 x [1, 1] n := by
  obtain ⟨hy, hy0, hy1⟩ := tail_irrational x hx N
  obtain ⟨h1, h2, h3⟩ := tail_height a b c H ha hb x hx0 hx1 N hroot
  obtain ⟨n, hn, hocc⟩ := hf (4 * H * 2 ^ N) _ _ _ ha0 (by exact_mod_cast h1)
    (by exact_mod_cast h2) (by exact_mod_cast h3) _ hy hy0 hy1
    (by exact_mod_cast tail_root a b c x N hroot)
  exact ⟨n + N, by omega, by omega, occurs_tail x N n hocc⟩

/-! ## A uniform bound exists iff the weak universal statement holds -/

open Classical in
/-- The first start of `11` (`0` if there is none). -/
noncomputable def firstHit (y : ℝ) : ℕ :=
  if h : ∃ n, OccursAt 2 y [1, 1] n then Nat.find h else 0

theorem firstHit_spec (y : ℝ) (h : ∃ n, OccursAt 2 y [1, 1] n) :
    OccursAt 2 y [1, 1] (firstHit y) := by
  classical
  unfold firstHit; rw [dif_pos h]; exact Nat.find_spec h

/-- The two roots `(-b ± √D) / (2a)`. -/
noncomputable def rootP (a b c : ℤ) : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

noncomputable def rootM (a b c : ℤ) : ℝ := (-b - Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

theorem root_cases (a b c : ℤ) (ha : a ≠ 0) (x : ℝ) (h : a * x ^ 2 + b * x + c = 0) :
    x = rootP a b c ∨ x = rootM a b c := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hsq : (2 * a * x + b) ^ 2 = (b : ℝ) ^ 2 - 4 * a * c := by
    linear_combination (4 * (a : ℝ)) * h
  have habs : |2 * a * x + b| = Real.sqrt ((b : ℝ) ^ 2 - 4 * a * c) := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  rcases abs_eq (Real.sqrt_nonneg _) |>.mp habs with e | e
  · left; rw [rootP, ← e]; field_simp; ring
  · right; rw [rootM, show -(b : ℝ) - Real.sqrt _ = -b + (-(Real.sqrt _)) by ring, ← e]
    field_simp; ring

/-- The box of triples of height `≤ H`. -/
noncomputable def box (H : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H ×ˢ Finset.Icc (-(H : ℤ)) H

/-- The largest first hit over the (at most two) roots of every triple in the box. -/
noncomputable def boxBound (H : ℕ) : ℕ :=
  (box H).sup fun t => firstHit (rootP t.1 t.2.1 t.2.2) + firstHit (rootM t.1 t.2.1 t.2.2)

/-- **POSITIVE (scope theorem).**  Some uniform first-hit bound exists iff `AllQuadHit`: the
height box is finite and each triple has at most two roots.  (Computability of some bound also
follows by exhaustive search, not formalized.)  Only an explicit growth restriction on `f`, e.g.
a *logarithmic* one, is stronger than the universal recurrence. -/
theorem exists_firstHitBound_iff : (∃ f, FirstHitBound f) ↔ AllQuadHit := by
  constructor
  · rintro ⟨f, hf⟩ a b c ha x hx h0 h1 hr
    set H := max (max a.natAbs b.natAbs) c.natAbs
    have hA : |a| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have hB : |b| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have hC : |c| ≤ (H : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    obtain ⟨n, -, hn⟩ := hf H a b c ha hA hB hC x hx h0 h1 hr
    exact ⟨n, hn⟩
  · intro hA
    refine ⟨boxBound, fun H a b c ha0 ha hb hc x hx h0 h1 hr => ?_⟩
    refine ⟨firstHit x, ?_, firstHit_spec x (hA a b c ha0 x hx h0 h1 hr)⟩
    have hmem : (a, b, c) ∈ box H := by
      rw [abs_le] at ha hb hc
      simp only [box, Finset.mem_product, Finset.mem_Icc]
      exact ⟨ha, hb, hc⟩
    have hle := Finset.le_sup (f := fun t : ℤ × ℤ × ℤ =>
      firstHit (rootP t.1 t.2.1 t.2.2) + firstHit (rootM t.1 t.2.1 t.2.2)) hmem
    simp only at hle
    unfold boxBound
    rcases root_cases a b c ha0 x hr with e | e <;> rw [e] <;> omega

end NormalNumbers.SqrtTwoRoutes.QuadTail
