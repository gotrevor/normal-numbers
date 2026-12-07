/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopSquare

/-!
# The floor of the top-half count, and the pencil-zero node

Lane E, lap 9.

* `card_F_eq`: there are exactly `fib (k + 2)` free numbers below `2^k`.
* `not_free_rate_eight_fifths`: so the free numbers themselves (the characteristic-2 sibling of
  the joint count, where squaring is the spread map and keeps every free number free) grow faster
  than `(8/5)^k`.  `TopQueue.topJ_below_golden` is therefore a statement about carries.
* `topJ_card_ge`: the floor, `fib (n/2 + 2) ≤ #TopJ n` (from `X = 2^(n-1) + μ`, `μ` free and
  below `2^(n/2)`, where `X·X / 2^n = 2^(n-2) + μ`).  `TopJ` grows, so no bound through it can show
  that a pencil has no exception.
* `PencilZero` (open node): every root in `(0,1)` of `x² - 2^L x + c`, `1 ≤ c < 2^L`, has an `11`.

**Why the floor walls `PencilZero` for tree counts.**  The root `x` of `x² - 2^L x + c` has
`2^L x = c + x²`, so its bits `[0, L)` are `c` and its bits `[L, 2L)` are the top of `x²`.  A tree
on the bits of `c` read from the top sees these two blocks, whose joint count is `TopJ L`; its
third block (bits `[2L, 3L)`, the next bits of `x²`) depends on every bit of `c`, because the carry
into a window of a square comes from the bits below it.  Every exception of the pencil lies in
`TopJ L` (`TopSquare.pencil_mem_topJ`), and `TopJ L` is at least `φ^(L/2)`, so a zero needs a
mechanism that controls a third block.  Heuristically a zero needs about `L / log₂ (2/φ) ≈ 3.3 L`
bits of the root.  The proved zeros on this pencil (`CubeBlock.cubePencil_no_exception`, `c` up to
about `2^(L/2)`) come from 2-adic rigidity of the lowest displayed bits, a different mechanism.
-/

namespace NormalNumbers.BorelClass.TopFloor

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare

/-! ## Concatenation of free numbers -/

theorem testBit_two_pow_add_of_lt {k μ i : ℕ} (hμ : μ < 2 ^ k) :
    (2 ^ k + μ).testBit i = (decide (i = k) || μ.testBit i) := by
  rcases lt_trichotomy i k with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]
    simp [h.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hμ]
    simp
  · have h1 : 2 ^ k + μ < 2 ^ i := by
      calc 2 ^ k + μ < 2 ^ k + 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hμ (Nat.pow_le_pow_right (by norm_num) h.le))]
    simp [h.ne']

/-- A leading one two places above a free number keeps it free. -/
theorem free_two_pow_add {k μ : ℕ} (hf : Free μ) (hμ : 2 * μ < 2 ^ k) : Free (2 ^ k + μ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : μ = 0 := by simp at hμ; omega
    subst this
    decide
  have hμk : μ < 2 ^ k := by omega
  rw [free_iff_testBit] at hf ⊢
  intro i ⟨h1, h2⟩
  rw [testBit_two_pow_add_of_lt hμk] at h1 h2
  -- `μ < 2^(k-1)`, so bit `k - 1` of `μ` is clear
  have hbit : μ.testBit (k - 1) = false := by
    apply Nat.testBit_eq_false_of_lt
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hbitk1 : μ.testBit (k + 1) = false := Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hμk (Nat.pow_le_pow_right (by norm_num) (by omega)))
  by_cases hi : i = k
  · subst hi
    simp [hbitk1] at h2
  · by_cases hi1 : i + 1 = k
    · have : i = k - 1 := by omega
      subst this
      simp [hbit, hi] at h1
    · simp [hi, hi1] at h1 h2
      exact hf i ⟨h1, h2⟩

theorem free_two_mul {y : ℕ} (hf : Free y) : Free (2 * y) := by
  rw [free_iff_testBit] at hf ⊢
  intro i ⟨h1, h2⟩
  rcases i with _ | i
  · simp [Nat.testBit_zero] at h1
  · rw [show 2 * y = y * 2 ^ 1 by ring, Nat.testBit_mul_two_pow] at h1 h2
    simp at h1 h2
    exact hf i ⟨by simpa using h1, by simpa using h2⟩

theorem free_four_mul_add_one {y : ℕ} (hf : Free y) : Free (4 * y + 1) := by
  rw [free_iff_testBit] at hf ⊢
  have e : ∀ j, (4 * y + 1).testBit (j + 2) = y.testBit j := by
    intro j
    have : 4 * y + 1 = 1 + 2 * (2 * y) := by ring
    rw [this, Nat.testBit_succ, Nat.testBit_succ]
    · congr 1
      omega
  have e1 : (4 * y + 1).testBit 1 = false := by
    have : 4 * y + 1 = 1 + 2 * (2 * y) := by ring
    rw [this, Nat.testBit_succ]
    simp [Nat.testBit_zero]
    omega
  intro i ⟨h1, h2⟩
  rcases i with _ | _ | i
  · rw [e1] at h2; exact absurd h2 (by simp)
  · rw [e1] at h1; exact absurd h1 (by simp)
  · rw [show i + 1 + 1 = i + 2 by ring, e] at h1
    rw [show i + 1 + 1 + 1 = (i + 1) + 2 by ring, e] at h2
    exact hf i ⟨h1, h2⟩

/-! ## The count of free numbers -/

/-- At least `fib (m + 2)` free numbers below `2^m` (injections `y ↦ 2y` and `y ↦ 4y + 1`). -/
theorem card_F_ge (m : ℕ) : Nat.fib (m + 2) ≤ (F m).card := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more m ih1 ih2 =>
    rw [Nat.fib_add_two]
    have hE : ((F (m + 1)).image fun y => 2 * y) ⊆ F (m + 2) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [mem_F] at hy ⊢
      refine ⟨?_, free_two_mul hy.2⟩
      have := hy.1
      rw [pow_succ] at this ⊢
      omega
    have hO : ((F m).image fun y => 4 * y + 1) ⊆ F (m + 2) := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [mem_F] at hy ⊢
      refine ⟨?_, free_four_mul_add_one hy.2⟩
      have := hy.1
      rw [pow_succ, pow_succ]
      omega
    have hdisj : Disjoint ((F (m + 1)).image fun y => 2 * y) ((F m).image fun y => 4 * y + 1) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx hx'
      obtain ⟨y, _, rfl⟩ := hx
      obtain ⟨z, _, hz⟩ := hx'
      omega
    have hc1 : ((F (m + 1)).image fun y => 2 * y).card = (F (m + 1)).card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    have hc2 : ((F m).image fun y => 4 * y + 1).card = (F m).card :=
      Finset.card_image_of_injective _ (fun a b h => by simp at h; omega)
    have := Finset.card_le_card (Finset.union_subset hE hO)
    rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at this
    rw [show m + 2 + 1 = m + 1 + 2 by ring]
    omega

/-- **Exactly `fib (k + 2)` free numbers below `2^k`.** -/
@[blueprint (title := "Exactly fib(k+2) numbers below 2^k have no 11 in binary")]
theorem card_F_eq (k : ℕ) : (F k).card = Nat.fib (k + 2) :=
  le_antisymm (card_F_le k) (card_F_ge k)

/-- `161^n ≤ fib (n + 2) · 100^n` (`1.61 < φ`). -/
theorem fib_lower (n : ℕ) : 161 ^ n ≤ Nat.fib (n + 2) * 100 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih1 ih2 =>
    have h4 : Nat.fib (n + 2 + 2) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
      rw [show n + 2 + 2 = (n + 2) + 2 by rfl, Nat.fib_add_two]
    rw [h4]
    have ih2' : 161 ^ (n + 1) ≤ Nat.fib (n + 3) * 100 ^ (n + 1) := ih2
    calc 161 ^ (n + 2) = 161 ^ n * 25921 := by ring
      _ ≤ 161 ^ n * 10000 + 161 ^ (n + 1) * 100 := by
          rw [pow_succ]; nlinarith [Nat.zero_le (161 ^ n)]
      _ ≤ Nat.fib (n + 2) * 100 ^ n * 10000 + Nat.fib (n + 3) * 100 ^ (n + 1) * 100 := by
          gcongr
      _ = (Nat.fib (n + 2) + Nat.fib (n + 3)) * 100 ^ (n + 2) := by ring

/-- Bernoulli: `800^k (160 + k) ≤ 805^k · 160`. -/
theorem bernoulli_805 (k : ℕ) : 800 ^ k * (160 + k) ≤ 805 ^ k * 160 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc 800 ^ (k + 1) * (160 + (k + 1)) = 800 ^ k * (128800 + 800 * k) := by ring
      _ ≤ 800 ^ k * (128800 + 805 * k) := by gcongr; omega
      _ = 805 * (800 ^ k * (160 + k)) := by ring
      _ ≤ 805 * (805 ^ k * 160) := by gcongr
      _ = 805 ^ (k + 1) * 160 := by ring

/-- **The sibling contrast.**  The free numbers grow faster than `(8/5)^k`.  In the
characteristic-2 sibling squaring is the spread map, so every free number has a free square and
the sibling's joint count is all of `F k`; hence `TopQueue.topJ_below_golden` (`O((8/5)^n)`) and
`SquareWindow.Bodd_card_le` are statements about carries. -/
@[blueprint (title := "Sibling contrast: the 11-free numbers are not O((8/5)^k)")]
theorem not_free_rate_eight_fifths : ¬ ∃ C : ℕ, ∀ k, 5 ^ k * (F k).card ≤ C * 8 ^ k := by
  rintro ⟨C, hC⟩
  set k := 160 * C + 1 with hk
  have h1 := hC k
  rw [card_F_eq] at h1
  have h2 := fib_lower k
  have h3 := bernoulli_805 k
  -- `805^k ≤ C 800^k`
  have h4 : 805 ^ k ≤ C * 800 ^ k := by
    have e1 : (805 : ℕ) ^ k = 5 ^ k * 161 ^ k := by rw [← mul_pow]; norm_num
    have e2 : (800 : ℕ) ^ k = 8 ^ k * 100 ^ k := by rw [← mul_pow]; norm_num
    rw [e1, e2]
    calc 5 ^ k * 161 ^ k ≤ 5 ^ k * (Nat.fib (k + 2) * 100 ^ k) := Nat.mul_le_mul_left _ h2
      _ = (5 ^ k * Nat.fib (k + 2)) * 100 ^ k := by ring
      _ ≤ (C * 8 ^ k) * 100 ^ k := Nat.mul_le_mul_right _ h1
      _ = C * (8 ^ k * 100 ^ k) := by ring
  have hpos : 0 < 800 ^ k := by positivity
  have : 800 ^ k * (160 + k) ≤ C * 800 ^ k * 160 := h3.trans (Nat.mul_le_mul_right _ h4)
  have h5 : 800 ^ k * (160 + k) ≤ 800 ^ k * (160 * C) := by
    calc 800 ^ k * (160 + k) ≤ C * 800 ^ k * 160 := this
      _ = 800 ^ k * (160 * C) := by ring
  have := Nat.le_of_mul_le_mul_left h5 hpos
  omega

/-! ## The floor of `TopJ` -/

/-- `X = 2^(n-1) + μ` with `μ` free and below `2^(n/2)` lies in `TopJ n` (`n ≥ 6`): `X·X / 2^n =
2^(n-2) + μ` exactly. -/
theorem lift_mem_topJ {n μ : ℕ} (hn : 6 ≤ n) (hf : Free μ) (hμ : μ < 2 ^ (n / 2)) :
    2 ^ (n - 1) + μ ∈ TopJ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hh : (m + 6) / 2 ≤ m + 3 := by omega
  have h2 : 2 * (m + 6) / 2 ≤ m + 6 := by omega
  have hμ3 : 2 * μ < 2 ^ (m + 4) := by
    have : 2 ^ ((m + 6) / 2) ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) hh
    rw [pow_succ]; omega
  have hμ5 : 2 * μ < 2 ^ (m + 5) := by
    have : 2 ^ (m + 4) ≤ 2 ^ (m + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsq : μ * μ < 2 ^ (m + 6) := by
    calc μ * μ < 2 ^ ((m + 6) / 2) * 2 ^ ((m + 6) / 2) := Nat.mul_lt_mul'' hμ hμ
      _ = 2 ^ ((m + 6) / 2 + (m + 6) / 2) := by rw [← pow_add]
      _ ≤ 2 ^ (m + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX : (2 ^ (m + 6 - 1) + μ) * (2 ^ (m + 6 - 1) + μ) / 2 ^ (m + 6) = 2 ^ (m + 4) + μ := by
    rw [show m + 6 - 1 = m + 5 by omega]
    have e : (2 ^ (m + 5) + μ) * (2 ^ (m + 5) + μ) = μ * μ + (2 ^ (m + 4) + μ) * 2 ^ (m + 6) := by
      ring
    rw [e, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hsq, zero_add]
  rw [mem_TopJ, hX]
  refine ⟨?_, ?_, Or.inl (free_two_pow_add hf hμ3)⟩
  · rw [show m + 6 - 1 = m + 5 by omega]
    have : 2 ^ (m + 6) = 2 ^ (m + 5) + 2 ^ (m + 5) := by ring
    omega
  · rw [show m + 6 - 1 = m + 5 by omega]
    exact free_two_pow_add hf hμ5

/-- **The floor.**  `fib (n/2 + 2) ≤ #TopJ n` for `n ≥ 6`: the top-half joint count grows at least
like `φ^(n/2)`, so `TopJ` cannot certify that a pencil has no exception. -/
@[blueprint (title := "Floor: #TopJ n ≥ fib(n/2 + 2), so the two-block count never certifies a zero")]
theorem topJ_card_ge (n : ℕ) (hn : 6 ≤ n) : Nat.fib (n / 2 + 2) ≤ (TopJ n).card := by
  rw [← card_F_eq]
  refine Finset.card_le_card_of_injOn (fun μ => 2 ^ (n - 1) + μ) ?_ ?_
  · intro μ hμ
    rw [Finset.mem_coe, mem_F] at hμ
    exact lift_mem_topJ hn hμ.2 hμ.1
  · intro a _ b _ h
    simpa using h

/-! ## The pencil-zero node -/

/-- **Open node: the whole pencil has no exception.**  Every root `x ∈ (0, 1)` of
`x² - 2^L x + c` with `1 ≤ c < 2^L` has an `11` in its binary expansion (in the notation of
`TopSquare.pencil_mem_topJ`: some `⌊2^(n+2) x⌋ ≡ 3 (mod 4)`).

Such a root is irrational (a rational root of a monic integer polynomial is an integer).  It is a
consequence of `QuadTail.AllQuadHit` restricted to one explicit family of about `2H` members at
height `H`; the family is not closed under the shift (`frac (2x)` leaves it once a one is
shifted out), so it is not the recurrent form.

Proved part: `CubeBlock.cubePencil_no_exception` (`L ≥ 10`, `15c⁴ + 5c < 4^L`, about
`c < 2^(L/2)`), and `pencil_hit_pow_two` for `c` a power of two.  Evidence for the rest
(`experiments/ruler_zero/probe6_topjoint.py pencil`, exact integer square roots): for `L ≤ 18`
every root has an `11` within `6L` bits except the family `c = 2^e`.  Heuristic: the number of
`c < 2^L` whose root is free to depth `D` is about `2^L (φ/2)^D`, below `1` from `D ≈ 3.3 L`.
What walls it: `topJ_card_ge` (tree counts see only two `L`-blocks). -/
def PencilZero : Prop :=
  ∀ (L c : ℕ) (x : ℝ), 1 ≤ c → c < 2 ^ L → 0 < x → x < 1 → x ^ 2 - 2 ^ L * x + c = 0 →
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3

/-- Degenerate cases of the node: for `L ≤ 1` the hypotheses are inconsistent (`L = 0`: no `c`;
`L = 1`: `c = 1`, double root `1`). -/
theorem pencilZero_small (L c : ℕ) (x : ℝ) (hL : L ≤ 1) (hc1 : 1 ≤ c) (hc : c < 2 ^ L)
    (_hx0 : 0 < x) (hx1 : x < 1) (hroot : x ^ 2 - 2 ^ L * x + c = 0) : False := by
  interval_cases L
  · simp at hc; omega
  · have hc' : c = 1 := by simp at hc; omega
    subst hc'
    have : (x - 1) ^ 2 = 0 := by push_cast at hroot; nlinarith
    have : x = 1 := by nlinarith [sq_nonneg (x - 1)]
    linarith

/-- The edge, restated: the exceptions of the pencil at `L` are at most `#TopJ L`, and that bound
is never below `fib (L/2 + 2)`.  The pencil is exception-free exactly when this count is zero,
which the bound cannot see. -/
theorem pencilSet_subset_topJ (L : ℕ) : pencilSet L ⊆ ↑(TopJ L) := pencilSet_subset L

end NormalNumbers.BorelClass.TopFloor
