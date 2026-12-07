/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.Emergence.Transverse

/-!
# The sporadic lock at `q = 3`: digits avoid `00`, itinerary avoids `11`

`Transverse.lean` records that for `3x + 1` the joint tree of "binary digits avoid `00`" and
"itinerary avoids `11`" has exactly `n - 1` nodes at level `n`, with no local explanation.  Here
is the explanation: the constraint pins the orbit to two families of *exact affine states*, and
in each of them the next digits are forced.

Write `z_m = x / 2 ^ m` (the digits of `x` from position `m` on) and `x_m` for the `m`-th iterate.

* **Phase C**: `x_m = 3 z_m + 1`.  Reached at `m = 2` (digits `1 0`) or `m = 3` (digits `0 1 0`);
  no other start survives (`z ≡ 3 (mod 4)` gives itinerary `1 1`, `z ≡ 0 (mod 4)` is `0 0`, and
  `z ≡ 2 (mod 4)` needs `z ≡ 2 (mod 8)` for the odd iterate `z / 2` to be `1 (mod 4)`).
  In phase C: digits `1 0` return to phase C (`phaseC_step`); digits `0 ·` give
  `x_m ≡ 3 (mod 4)`, itinerary `1 1`; digits `1 1` force a third digit `0` and lead to phase G
  (`phaseC_defect`).
* **Phase G_k**: `x_m = 3 ^ k z_m + 3 ^ (k - 1) + 1`, `k ≥ 2`, entered right after a digit `0`.
  The previous digit is `0`, so `z_m` is odd; `z_m ≡ 3 (mod 4)` gives
  `x_m ≡ 2 · 3 ^ (k - 1) + 1 ≡ 3 (mod 4)`, itinerary `1 1`; so the digits are `1 0`, and
  `phaseG_step` lands in phase `G_(k + 1)`, again right after a digit `0`.  Phase G never ends.

So a survivor reads: an optional `0`, then `1 0 1 0 …`, with at most one doubled `1`
(`locked_shape`), and the tree has linearly many nodes (`jointCount_le_linear`).  The 2-adic
points that survive have eventually alternating digits: they are rational, with `3 x ∈ ℤ` up to a
power of two.

**Why this cell and not its neighbours.**  The states are exact because the additive constant
of `x_m = 3 ^ t z_m + a_m` stays inside a one-parameter family (`1`, then `3 ^ (k - 1) + 1`).
For a generic cell the constants `a_m` wander and the next digits see an effectively random
residue, which is the independence regime.  This file does not prove that dichotomy; it proves
one locked cell completely.

Brute-force check of every claim for `n ≤ 18`, with a control that fails:
`experiments/conjugate_drift/locked_cell.py`.

**Weight.**  A complete elementary proof of one rigid cell: the first instance where "simple in
binary and simple in `3x + 1`" is shown to force a rational point by an argument rather than a
count.  It is one cell of one map; the growth law for the independent cells and the criterion for
locking remain open.
-/

namespace NormalNumbers.Emergence.LockedCell

open NormalNumbers.ConjugateDrift.Parallels NormalNumbers.Emergence.Transverse

/-! ## Helpers -/

theorem qx1_e (n m : ℕ) (h : n = 2 * m) : qx1 3 n = m := by subst h; unfold qx1; split_ifs <;> omega
theorem qx1_o (n m : ℕ) (h : n = 2 * m + 1) : qx1 3 n = 3 * m + 2 := by
  subst h; unfold qx1; split_ifs <;> omega

theorem ok_unpack {n x : ℕ} (h : ok 3 [[false, false]] [[true, true]] n x = true) :
    (∀ i, i + 1 < n → x / 2 ^ i % 2 = 1 ∨ x / 2 ^ (i + 1) % 2 = 1) ∧
    (∀ i, i + 1 < n → (qx1 3)^[i] x % 2 = 0 ∨ (qx1 3)^[i + 1] x % 2 = 0) := by
  simp only [ok, occurs, itin] at h
  simp at h
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨j, hj, hb⟩ := h.1 i (by omega)
    interval_cases j <;> simp [Nat.testBit_eq_decide_div_mod_eq] at hb <;> omega
  · obtain ⟨j, hj, hb⟩ := h.2 i (by omega)
    interval_cases j <;> simp [-Function.iterate_succ] at hb <;> omega

theorem div_two_pow_succ (x m : ℕ) : x / 2 ^ (m + 1) = x / 2 ^ m / 2 := by
  rw [pow_succ, Nat.div_div_eq_div_mul]

theorem iter_add (m j x : ℕ) : (qx1 3)^[m + j] x = (qx1 3)^[j] ((qx1 3)^[m] x) := by
  rw [add_comm, Function.iterate_add_apply]

theorem qx1_cases (n : ℕ) : (n % 2 = 0 ∧ qx1 3 n = n / 2) ∨ (n % 2 = 1 ∧ qx1 3 n = (3 * n + 1) / 2) := by
  unfold qx1; split_ifs <;> omega

theorem bit_eq {x i : ℕ} {P : Prop} [Decidable P] (h : x / 2 ^ i % 2 = 1 ↔ P) :
    x.testBit i = decide P := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_decide.mpr h

example (x m : ℕ) (h : x / 2 ^ m % 4 = 3) (h2 : x / 2^(m+1) = x / 2^m / 2) : x / 2^(m+1) % 2 = 1 := by omega

/-- The two start moves into phase C.  Proof: `qx1` unfolds; parity by `omega`. -/
theorem start_one_zero (z : ℕ) : (qx1 3)^[2] (4 * z + 1) = 3 * z + 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [qx1_o (4 * z + 1) (2 * z) (by ring), qx1_e (3 * (2 * z) + 2) (3 * z + 1) (by ring)]

theorem start_zero_one_zero (z : ℕ) : (qx1 3)^[3] (8 * z + 2) = 3 * z + 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [qx1_e (8 * z + 2) (4 * z + 1) (by ring), qx1_o (4 * z + 1) (2 * z) (by ring),
    qx1_e (3 * (2 * z) + 2) (3 * z + 1) (by ring)]

/-- Phase C on digits `1 0`. -/
theorem phaseC_step (z : ℕ) : (qx1 3)^[2] (3 * (4 * z + 1) + 1) = 3 * z + 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [qx1_e (3 * (4 * z + 1) + 1) (6 * z + 2) (by ring), qx1_e (6 * z + 2) (3 * z + 1) (by ring)]

/-- Phase C on digits `1 1 0`: the defect, into phase `G_2`. -/
theorem phaseC_defect (z : ℕ) : (qx1 3)^[3] (3 * (8 * z + 3) + 1) = 3 ^ 2 * z + 3 ^ 1 + 1 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [qx1_e (3 * (8 * z + 3) + 1) (12 * z + 5) (by ring), qx1_o (12 * z + 5) (6 * z + 2) (by ring),
    qx1_e (3 * (6 * z + 2) + 2) (9 * z + 4) (by ring)]; ring

/-- Phase `G_k` on digits `1 0`.  English proof: the input is
`4 * 3 ^ k * z + 4 * 3 ^ (k - 1) + 1` (write `3 ^ k = 3 * 3 ^ (k - 1)`), odd; one step gives
`2 * 3 ^ (k + 1) * z + 2 * 3 ^ k + 2`, even; the next gives `3 ^ (k + 1) * z + 3 ^ k + 1`. -/
theorem phaseG_step (k z : ℕ) (hk : 1 ≤ k) :
    (qx1 3)^[2] (3 ^ k * (4 * z + 1) + 3 ^ (k - 1) + 1) = 3 ^ (k + 1) * z + 3 ^ k + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  have hc : 3 ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  generalize 3 ^ j = c at hc ⊢
  obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d + 1 := ⟨c / 2, by omega⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [qx1_o ((2 * d + 1) * 3 * (4 * z + 1) + (2 * d + 1) + 1) (12 * d * z + 6 * z + 4 * d + 2) (by ring),
    qx1_e (3 * (12 * d * z + 6 * z + 4 * d + 2) + 2) (18 * d * z + 9 * z + 6 * d + 4) (by ring)]; ring

/-- The digit pattern of a survivor: start parity `s`, defect position `p` (`p ≥ n` for none).
Digit `i` is `1` iff `i + s` is even, with the parity flipped after the doubled `1` at
positions `p, p + 1`. -/
def Shape (n x : ℕ) : Prop :=
  ∃ s p : ℕ, s ≤ 1 ∧ ((p + s) % 2 = 0 ∨ n ≤ p + 1) ∧
    ∀ i < n, x.testBit i = decide ((i + s + (if p < i then 1 else 0)) % 2 = 0)

/-- Phase `G_k` at position `m` (defect at `p`) forces `Shape`. -/
theorem shape_of_G {n x : ℕ}
    (hD : ∀ i, i + 1 < n → x / 2 ^ i % 2 = 1 ∨ x / 2 ^ (i + 1) % 2 = 1)
    (hI : ∀ i, i + 1 < n → (qx1 3)^[i] x % 2 = 0 ∨ (qx1 3)^[i + 1] x % 2 = 0) :
    ∀ fuel k m s p, n ≤ m + fuel → 2 ≤ k → s ≤ 1 → (p + s) % 2 = 0 → p + 3 ≤ m →
      (m + s + 1) % 2 = 0 → (qx1 3)^[m] x = 3 ^ k * (x / 2 ^ m) + 3 ^ (k - 1) + 1 →
      (∀ i < m, i < n → x.testBit i = decide ((i + s + (if p < i then 1 else 0)) % 2 = 0)) →
      Shape n x := by
  intro fuel
  induction fuel with
  | zero =>
    intro k m s p hf _ hs hps _ _ _ hpat
    exact ⟨s, p, hs, Or.inl hps, fun i hi => hpat i (by omega) hi⟩
  | succ fuel ih =>
    intro k m s p hf hk hs hps hpm hms hX hpat
    by_cases hmn : n ≤ m
    · exact ⟨s, p, hs, Or.inl hps, fun i hi => hpat i (by omega) hi⟩
    push Not at hmn
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hprev := hpat m' (by omega) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, if_pos (by omega)] at hprev
    have hprev' : x / 2 ^ m' % 2 = 0 := by
      by_contra hc; have : x / 2 ^ m' % 2 = 1 := by omega
      simp [this] at hprev; omega
    have hodd : x / 2 ^ (m' + 1) % 2 = 1 := by have := hD m' (by omega); omega
    set m := m' + 1 with hm
    have e1 := div_two_pow_succ x m
    have e2 : x / 2 ^ (m + 2) = x / 2 ^ (m + 1) / 2 := div_two_pow_succ x (m + 1)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hc : 3 ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    simp only [Nat.add_sub_cancel] at hX
    rcases (show x / 2 ^ m % 4 = 1 ∨ x / 2 ^ m % 4 = 3 by omega) with h1 | h3
    · have hq : x / 2 ^ m = 4 * (x / 2 ^ (m + 2)) + 1 := by omega
      have hX2 : (qx1 3)^[m + 2] x = 3 ^ (j + 1 + 1) * (x / 2 ^ (m + 2)) + 3 ^ (j + 1) + 1 := by
        have hG := phaseG_step (j + 1) (x / 2 ^ (m + 2)) (by omega)
        simp only [Nat.add_sub_cancel] at hG
        rw [iter_add, hX, hq, hG]
      refine ih (j + 1 + 1) (m + 2) s p (by omega) (by omega) hs hps (by omega) (by omega)
        (by simpa using hX2) ?_
      intro i hi hin
      rcases (show i < m ∨ i = m ∨ i = m + 1 by omega) with hi' | rfl | rfl
      · exact hpat i hi' hin
      · exact bit_eq (by rw [if_pos (by omega)]; omega)
      · exact bit_eq (by rw [if_pos (by omega)]; omega)
    · -- `x_m ≡ 3 (mod 4)`: itinerary `1 1` unless the window leaves `[0, n)`
      obtain ⟨a, ha⟩ : ∃ a, x / 2 ^ m = 4 * a + 3 := ⟨x / 2 ^ m / 4, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, 3 ^ j = 2 * d + 1 := ⟨3 ^ j / 2, by omega⟩
      have hX4 : (qx1 3)^[m] x = 4 * (6 * a * d + 5 * d + 3 * a + 2) + 3 := by
        rw [hX, ha, pow_succ, hd]; ring
      have hX1 : (qx1 3)^[m + 1] x = qx1 3 ((qx1 3)^[m] x) := Function.iterate_succ_apply' _ _ _
      by_cases hlast : m + 1 < n
      · exfalso
        have := hI m hlast
        rcases qx1_cases ((qx1 3)^[m] x) with ⟨h0, _⟩ | ⟨_, h⟩ <;> omega
      · exact ⟨s, p, hs, Or.inl hps, fun i hi => by
          rcases (show i < m ∨ i = m by omega) with hi' | rfl
          · exact hpat i hi' hi
          · exact bit_eq (by rw [if_pos (by omega)]; omega)⟩

/-- Phase C at position `m` forces `Shape`. -/
theorem shape_of_C {n x : ℕ}
    (hD : ∀ i, i + 1 < n → x / 2 ^ i % 2 = 1 ∨ x / 2 ^ (i + 1) % 2 = 1)
    (hI : ∀ i, i + 1 < n → (qx1 3)^[i] x % 2 = 0 ∨ (qx1 3)^[i + 1] x % 2 = 0) :
    ∀ fuel m s, n ≤ m + fuel → 1 ≤ m → s ≤ 1 → (m + s) % 2 = 0 →
      (qx1 3)^[m] x = 3 * (x / 2 ^ m) + 1 →
      (∀ i < m, i < n → x.testBit i = decide ((i + s) % 2 = 0)) → Shape n x := by
  have fin : ∀ s, s ≤ 1 → (∀ i < n, x.testBit i = decide ((i + s) % 2 = 0)) → Shape n x :=
    fun s hs h => ⟨s, n, hs, Or.inr (by omega), fun i hi => by
      rw [if_neg (by omega), Nat.add_zero]; exact h i hi⟩
  intro fuel
  induction fuel with
  | zero =>
    intro m s hf _ hs _ _ hpat
    exact fin s hs fun i hi => hpat i (by omega) hi
  | succ fuel ih =>
    intro m s hf hm1 hs hms hX hpat
    by_cases hmn : n ≤ m
    · exact fin s hs fun i hi => hpat i (by omega) hi
    push Not at hmn
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hprev := hpat m' (by omega) (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq] at hprev
    have hprev' : x / 2 ^ m' % 2 = 0 := by
      by_contra hc; have : x / 2 ^ m' % 2 = 1 := by omega
      simp [this] at hprev; omega
    have hodd : x / 2 ^ (m' + 1) % 2 = 1 := by have := hD m' (by omega); omega
    set m := m' + 1 with hm
    have e1 := div_two_pow_succ x m
    have e2 : x / 2 ^ (m + 2) = x / 2 ^ (m + 1) / 2 := div_two_pow_succ x (m + 1)
    have e3 : x / 2 ^ (m + 3) = x / 2 ^ (m + 2) / 2 := div_two_pow_succ x (m + 2)
    rcases (show x / 2 ^ m % 4 = 1 ∨ x / 2 ^ m % 4 = 3 by omega) with h1 | h3
    · have hq : x / 2 ^ m = 4 * (x / 2 ^ (m + 2)) + 1 := by omega
      have hX2 : (qx1 3)^[m + 2] x = 3 * (x / 2 ^ (m + 2)) + 1 := by
        rw [iter_add, hX, hq, phaseC_step]
      refine ih (m + 2) s (by omega) (by omega) hs (by omega) hX2 ?_
      intro i hi hin
      rcases (show i < m ∨ i = m ∨ i = m + 1 by omega) with hi' | rfl | rfl
      · exact hpat i hi' hin
      · exact bit_eq (by omega)
      · exact bit_eq (by omega)
    · obtain ⟨a, ha⟩ : ∃ a, x / 2 ^ m = 4 * a + 3 := ⟨x / 2 ^ m / 4, by omega⟩
      have hX1 : (qx1 3)^[m + 1] x = qx1 3 ((qx1 3)^[m] x) := Function.iterate_succ_apply' _ _ _
      have hX2 : (qx1 3)^[m + 2] x = qx1 3 ((qx1 3)^[m + 1] x) :=
        Function.iterate_succ_apply' _ _ _
      have hv1 : (qx1 3)^[m + 1] x = 6 * a + 5 := by
        rw [hX1]; rcases qx1_cases ((qx1 3)^[m] x) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hv2 : (qx1 3)^[m + 2] x = 9 * a + 8 := by
        rw [hX2]; rcases qx1_cases ((qx1 3)^[m + 1] x) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      by_cases hlong : m + 2 < n
      · have ha2 : a % 2 = 0 := by
          have := hI (m + 1) hlong
          rw [show m + 1 + 1 = m + 2 by omega] at this; omega
        have hq : x / 2 ^ m = 8 * (x / 2 ^ (m + 3)) + 3 := by omega
        have hX3 : (qx1 3)^[m + 3] x = 3 ^ 2 * (x / 2 ^ (m + 3)) + 3 ^ (2 - 1) + 1 := by
          rw [iter_add, hX, hq, phaseC_defect]
        refine shape_of_G hD hI fuel 2 (m + 3) s m (by omega) le_rfl hs (by omega) le_rfl
          (by omega) hX3 ?_
        intro i hi hin
        rcases (show i < m ∨ i = m ∨ i = m + 1 ∨ i = m + 2 by omega) with hi' | rfl | rfl | rfl
        · rw [if_neg (by omega), Nat.add_zero]; exact hpat i hi' hin
        · exact bit_eq (by rw [if_neg (by omega)]; omega)
        · exact bit_eq (by rw [if_pos (by omega)]; omega)
        · exact bit_eq (by rw [if_pos (by omega)]; omega)
      · refine ⟨s, m, hs, Or.inl (by omega), fun i hi => ?_⟩
        rcases (show i < m ∨ i = m ∨ i = m + 1 by omega) with hi' | rfl | rfl
        · rw [if_neg (by omega), Nat.add_zero]; exact hpat i hi' hi
        · exact bit_eq (by rw [if_neg (by omega)]; omega)
        · exact bit_eq (by rw [if_pos (by omega)]; omega)

/-- **The lock, proved.**  If the first `n` binary digits of `x` avoid `00` and the first `n`
bits of its `3x + 1` itinerary avoid `11`, the digits alternate with at most one doubled `1`.

English proof.  Unpack `ok` into: for `i + 1 < n`, digits `i, i + 1` are not
both `0`, and iterates `x_i, x_(i+1)` are not both odd (`itin 3 x i = decide (x_i % 2 = 1)`).
Write `z_m = x / 2 ^ m`, so digit `m` is `z_m % 2` and `z_m = 2 * z_(m+1) + digit m`
(`Nat.testBit`, `Nat.div_div_eq_div_mul`, `pow_succ`).  A constraint whose window leaves
`[0, n)` is simply unavailable; then fewer digits are forced and `Shape` is easier, because it
only speaks of `i < n`.  Prove by strong induction on `m` the two invariants
* `C m`: `x_m = 3 * z_m + 1`, and the digits below `m` are `i ↦ decide ((i + s) % 2 = 0)` with
  `(m + s) % 2 = 0`;
* `G k m` (`k ≥ 2`): `x_m = 3 ^ k * z_m + 3 ^ (k - 1) + 1`, digit `m - 1` is `0`, and the digits
  below `m` have the `Shape` pattern with a defect `p < m - 1`, `(m + s + 1) % 2 = 0`;
each implying the pattern on all of `[0, n)`.
Start (`x_0 = z_0`): mod 4, residue `0` is digits `0 0`; residue `3` is itinerary `1 1`
(`Transverse.first_one_window` or directly); residue `1` gives `C 2` with `s = 0`
(`start_one_zero`); residue `2` has `x_1 = z_0 / 2` odd, which must be `1 (mod 4)` when
`2 < n`, so `z_0 ≡ 2 (mod 8)` and `C 3` with `s = 1` (`start_zero_one_zero`).
`C m`: `z_m ≡ 1 (mod 4)` gives `C (m + 2)` (`phaseC_step`); `z_m ≡ 0 (mod 4)` is digits
`0 0`; `z_m ≡ 2 (mod 4)`
gives `x_m = 3 z_m + 1 ≡ 3 (mod 4)`, itinerary `1 1`; `z_m ≡ 3 (mod 4)` gives `x_m ≡ 2 (mod 4)`,
so `x_(m+1) = x_m / 2` is odd and must be `1 (mod 4)`, forcing `z_m ≡ 3 (mod 8)`, and
`phaseC_defect` gives `G 2 (m + 3)` with defect `p = m`.
`G k m`: digit `m - 1` is `0`, so `z_m` is odd; `z_m ≡ 3 (mod 4)` gives
`x_m ≡ 3 ^ (k + 1) + 3 ^ (k - 1) + 1 = 10 * 3 ^ (k - 1) + 1 ≡ 3 (mod 4)` (as `3 ^ j` is odd),
itinerary `1 1`; so `z_m ≡ 1 (mod 4)` and `phaseG_step` gives `G (k + 1) (m + 2)`.
When `m` is within two or three of `n` the remaining digits are read off the same case split
with whichever constraints are still in range. -/
theorem locked_shape (n x : ℕ)
    (h : ok 3 [[false, false]] [[true, true]] n x = true) : Shape n x := by
  obtain ⟨hD, hI⟩ := ok_unpack h
  have e0 : x / 2 ^ 0 = x := by simp
  have e1 : x / 2 ^ 1 = x / 2 := by simp
  have e2 : x / 2 ^ 2 = x / 2 ^ 1 / 2 := div_two_pow_succ x 1
  have e3 : x / 2 ^ 3 = x / 2 ^ 2 / 2 := div_two_pow_succ x 2
  have hX1 : (qx1 3)^[1] x = qx1 3 x := rfl
  have hX2 : (qx1 3)^[2] x = qx1 3 ((qx1 3)^[1] x) := Function.iterate_succ_apply' _ _ _
  by_cases hn : n ≤ 1
  · refine ⟨if x % 2 = 1 then 0 else 1, n, by split_ifs <;> omega, Or.inr (by omega),
      fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact bit_eq (by rw [if_neg (show ¬ n < 0 by omega), e0]; rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx])
  have hD0 := hD 0 (by omega)
  have hI0 := hI 0 (by omega)
  simp only [Function.iterate_zero_apply, zero_add] at hD0 hI0
  rw [e0] at hD0
  rcases (show x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with h1 | h2 | h3
  · have hq : x = 4 * (x / 2 ^ 2) + 1 := by omega
    have hX : (qx1 3)^[2] x = 3 * (x / 2 ^ 2) + 1 := by
      conv_lhs => rw [hq]
      exact start_one_zero _
    refine shape_of_C hD hI n 2 0 (by omega) (by omega) (by omega) rfl hX fun i hi _ => ?_
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact bit_eq (by rw [e0]; omega)
    · exact bit_eq (by rw [e1]; omega)
  · have hv1 : (qx1 3)^[1] x = x / 2 := by
      rw [hX1]; rcases qx1_cases x with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    by_cases hn2 : n = 2
    · subst hn2
      refine ⟨1, 2, le_rfl, Or.inr (by omega), fun i hi => ?_⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact bit_eq (by rw [if_neg (by decide), e0]; omega)
      · exact bit_eq (by rw [if_neg (by decide), e1]; omega)
    have hI1 := hI 1 (by omega)
    rw [show 1 + 1 = 2 from rfl] at hI1
    have hv2 : (qx1 3)^[2] x = (3 * (x / 2) + 1) / 2 := by
      rw [hX2]; rcases qx1_cases ((qx1 3)^[1] x) with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hq : x = 8 * (x / 2 ^ 3) + 2 := by omega
    have hX : (qx1 3)^[3] x = 3 * (x / 2 ^ 3) + 1 := by
      conv_lhs => rw [hq]
      exact start_zero_one_zero _
    refine shape_of_C hD hI n 3 1 (by omega) (by omega) le_rfl rfl hX fun i hi _ => ?_
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact bit_eq (by rw [e0]; omega)
    · exact bit_eq (by rw [e1]; omega)
    · exact bit_eq (by omega)
  · exfalso
    rcases qx1_cases x with ⟨_, h⟩ | ⟨_, h⟩
    · omega
    · rw [show (qx1 3)^[1] x = qx1 3 x from rfl] at hI0; omega

theorem shape_eq {n x y s p : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (hX : ∀ i < n, x.testBit i = decide ((i + s + (if p < i then 1 else 0)) % 2 = 0))
    (hY : ∀ i < n, y.testBit i = decide ((i + s + (if min p n < i then 1 else 0)) % 2 = 0)) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · rw [hX i hi, hY i hi]
    have : (p < i) ↔ (min p n < i) := by omega
    simp only [this]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]

open Classical in
/-- **Zero entropy.**  The locked cell has at most linearly many nodes per level.

English proof: by `locked_shape` and `ok_mod`-style counting, a survivor
`x < 2 ^ n` is determined by `(s, min p n)` (two numbers below `2 ^ n` with the same first `n`
digits are equal, `Nat.eq_of_testBit_eq`), and there are at most `2 * (n + 1)` such pairs. -/
theorem jointCount_le_linear (n : ℕ) :
    jointCount 3 [[false, false]] [[true, true]] n ≤ 2 * n + 2 := by
  unfold jointCount
  set l := (List.range (2 ^ n)).filter (ok 3 [[false, false]] [[true, true]] n)
  have hnd : l.Nodup := (List.nodup_range).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : ℕ → ℕ × ℕ := fun x =>
    if h : Shape n x then (h.choose, min h.choose_spec.choose n) else (0, 0)
  have key : ∀ x ∈ l.toFinset, ∃ s p, f x = (s, min p n) ∧ s ≤ 1 ∧ x < 2 ^ n ∧
      ∀ i < n, x.testBit i = decide ((i + s + (if p < i then 1 else 0)) % 2 = 0) := by
    intro x hx
    simp only [l, List.mem_toFinset, List.mem_filter, List.mem_range] at hx
    have h := locked_shape n x hx.2
    exact ⟨h.choose, h.choose_spec.choose, by simp only [f, dif_pos h],
      h.choose_spec.choose_spec.1, hx.1, h.choose_spec.choose_spec.2.2⟩
  calc l.toFinset.card ≤ (Finset.range 2 ×ˢ Finset.range (n + 1)).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · obtain ⟨s, p, hf, hs, -⟩ := key x hx
          rw [hf]
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]; omega
        · obtain ⟨s, p, hf, -, hxn, hX⟩ := key x hx
          obtain ⟨s', p', hf', -, hyn, hY⟩ := key y hy
          rw [hf, hf', Prod.mk.injEq] at hxy
          obtain ⟨rfl, hp⟩ := hxy
          refine shape_eq hxn hyn hX fun i hi => ?_
          rw [hY i hi, hp]
          have : (p' < i) ↔ (min p' n < i) := by omega
          simp only [this]
    _ = 2 * n + 2 := by simp; ring

end NormalNumbers.Emergence.LockedCell
