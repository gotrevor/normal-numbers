/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.EscapeBlocks

/-!
# Bad shifts of the support recurrence are differences of hole starts

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", off-resonance sieve).

`Misses X t L`: the closed arc `[t, t + L]` (mod 1) contains no point of `X`.  The fibbinary
support recurrence is `Z_(j+1) = A ∪ (B + c)` with `A = Z_j`, `B = Z_(j-1)`, `c = 2^j θ`.
* `hole_split`: an `L`-hole of `A ∪ (B + c)` at `t` is an `L`-hole of `A` at `t` and of `B` at
  `t - c`, so every bad shift lies in `E_L(A) - E_L(B)` (the exact form; this is the
  direction a contraction proof uses).
* `pair_window`: if the `L`-holes of `A` start in `(u, u + δ)` and those of `B` in `(v, v + ε)`
  (mod 1), a hole of `A ∪ (B + c)` puts `c` within `δ + ε` of `u - v`.
* `self_pair`: with a common window (`u = v`) the step fails only when `dn (2^j θ) < δ + ε`: a
  DYADIC Diophantine condition.
* `union_misses_iff`, `bad_eq`: the converse holds, so the bad-shift set is EXACTLY
  `E_L(A) - E_L(B)`; `misses_iff_gap`: for finite `X`, `E_L(X)` is the union of the gap-start
  intervals `(p, next p - L)` (stated with an explicit predecessor, no sorting).

**POSITIVE (kernel), exact.**  It isolates the dyadic part of the bad set.  Numerically
(fib_bad_pairs) the sparse failures are of this dyadic or small-cofactor form, while the binding
pairs for `1/√2` are cross pairs.  OPEN: separation of the cross-pair integers `2^j - F_i + F_k` at
scale `1/M_j`.
-/

namespace NormalNumbers.SqrtTwoRoutes.FibBadShift
open EscapeBlocks

/-- The closed arc `[t, t + L]` mod 1 contains no point of `X`. -/
def Misses (X : Set ℝ) (t L : ℝ) : Prop :=
  ∀ x ∈ X, ∀ k : ℤ, ¬ (t ≤ x + k ∧ x + k ≤ t + L)

/-- A hole of the union is a hole of both parents, at offset `c`. -/
theorem hole_split {A B : Set ℝ} {c t L : ℝ}
    (h : Misses (A ∪ (fun b => b + c) '' B) t L) : Misses A t L ∧ Misses B (t - c) L := by
  refine ⟨fun x hx k => h x (Or.inl hx) k, fun b hb k hk => ?_⟩
  exact h (b + c) (Or.inr ⟨b, hb, rfl⟩) k ⟨by linarith [hk.1], by linarith [hk.2]⟩

theorem dn_le_abs_add_int (x : ℝ) (k : ℤ) : dn x ≤ |x + k| := by
  unfold dn
  have := round_le x (-k)
  simpa [sub_eq_add_neg] using this

/-- **One pair of windows.**  If the `L`-holes of `A` start in `(u, u + δ)` and those of `B` in
`(v, v + ε)` (mod 1), an `L`-hole of `A ∪ (B + c)` puts `c` within `δ + ε` of `u - v` mod 1. -/
theorem pair_window {A B : Set ℝ} {c t L u v δ ε : ℝ}
    (hwA : ∀ s, Misses A s L → ∃ k : ℤ, u < s + k ∧ s + k < u + δ)
    (hwB : ∀ s, Misses B s L → ∃ k : ℤ, v < s + k ∧ s + k < v + ε)
    (h : Misses (A ∪ (fun b => b + c) '' B) t L) : dn (c - (u - v)) < δ + ε := by
  obtain ⟨hA, hB⟩ := hole_split h
  obtain ⟨k1, h1, h2⟩ := hwA t hA
  obtain ⟨k2, h3, h4⟩ := hwB (t - c) hB
  have := dn_le_abs_add_int (c - (u - v)) (k1 - k2)
  push_cast at this
  exact lt_of_le_of_lt this (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- **Self-pair (dyadic) case**: both parents' holes start in the same window, so the step fails
only if the shift `c = 2^j θ` is within `δ + ε` of an integer. -/
theorem self_pair {A B : Set ℝ} {c t L u δ ε : ℝ}
    (hwA : ∀ s, Misses A s L → ∃ k : ℤ, u < s + k ∧ s + k < u + δ)
    (hwB : ∀ s, Misses B s L → ∃ k : ℤ, u < s + k ∧ s + k < u + ε)
    (h : Misses (A ∪ (fun b => b + c) '' B) t L) : dn c < δ + ε := by
  simpa using pair_window hwA hwB h

/-- **Exact.**  A hole of the union is exactly a pair of parent holes at offset `c`. -/
theorem union_misses_iff {A B : Set ℝ} {c t L : ℝ} :
    Misses (A ∪ (fun b => b + c) '' B) t L ↔ Misses A t L ∧ Misses B (t - c) L := by
  refine ⟨hole_split, fun ⟨hA, hB⟩ x hx k hk => ?_⟩
  rcases hx with hx | ⟨b, hb, rfl⟩
  · exact hA x hx k hk
  · exact hB b hb k ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- **The bad-shift set is `E_L(A) - E_L(B)`** (exact form). -/
theorem bad_eq (A B : Set ℝ) (L : ℝ) :
    {c | ∃ t, Misses (A ∪ (fun b => b + c) '' B) t L} =
      {c | ∃ t s, Misses A t L ∧ Misses B s L ∧ c = t - s} := by
  ext c
  simp only [Set.mem_ofPred_eq, union_misses_iff]
  constructor
  · rintro ⟨t, hA, hB⟩; exact ⟨t, t - c, hA, hB, by ring⟩
  · rintro ⟨t, s, hA, hB, rfl⟩; exact ⟨t, hA, by simpa using hB⟩

/-- **Hole starts are gap-start intervals.**  For a finite nonempty `X`, the arc `[t, t + L]`
misses `X + ℤ` iff some point `p = x + k` of `X + ℤ` lies below `t` with no point of `X + ℤ` in
`(p, t + L]`, i.e. `t ∈ (p, next p - L)`. -/
theorem misses_iff_gap {X : Finset ℝ} (hX : X.Nonempty) {t L : ℝ} :
    Misses (X : Set ℝ) t L ↔ ∃ x ∈ X, ∃ k : ℤ, x + k < t ∧
      ∀ y ∈ X, ∀ m : ℤ, y + m ≤ x + k ∨ t + L < y + m := by
  constructor
  · intro h
    let f : ℝ → ℝ := fun y => y + ⌈t - 1 - y⌉
    have hf (y : ℝ) : t - 1 ≤ f y ∧ f y < t := by
      have h1 := Int.le_ceil (t - 1 - y)
      have h2 := Int.ceil_lt_add_one (t - 1 - y)
      exact ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
    obtain ⟨x, hx, hmax⟩ := X.exists_max_image f hX
    refine ⟨x, hx, ⌈t - 1 - x⌉, (hf x).2, fun y hy m => ?_⟩
    by_cases hq : y + m < t
    · left
      by_cases hq1 : t - 1 ≤ y + m
      · have hm : m = ⌈t - 1 - y⌉ := by
          rw [eq_comm, Int.ceil_eq_iff]; constructor <;> linarith
        have := hmax y hy
        simp only [f] at this ⊢
        rw [hm]; exact this
      · have := (hf x).1; simp only [f] at this; linarith
    · right
      by_contra hc
      exact h y (by exact_mod_cast hy) m ⟨by linarith, by linarith⟩
  · rintro ⟨x, hx, k, hxk, hall⟩ y hy m hm
    rcases hall y (by exact_mod_cast hy) m with h1 | h1
    · linarith [hm.1]
    · linarith [hm.2]

end NormalNumbers.SqrtTwoRoutes.FibBadShift
