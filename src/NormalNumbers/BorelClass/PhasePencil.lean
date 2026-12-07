/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.MultiplierBlocks

/-!
# Phase pencils: the second block of a quadratic carries a rational phase

Lane E, lap 20.

Laps 16 and 17 read the second block of a root of `A x² + B x + C` through the relation
`m x ≡ A x² + (m + B) x (mod 1)`, with integer coefficients, and scanned the two-block sets
`ShiftedJoint A q` and `MultJoint m A q`.  The integer relation forgets something.  If the
polynomial is `d (A x² + B x) + C` with `d ∤ C`, then **exactly**

* `shift_of_root_phase`: `2^L x = A x² + (2^L + B) x + C/d`,

so the tail after `L` bits is the quadratic *plus the phase `C/d` mod 1*.  An `11`-free root lies
in `PhaseJoint A (2^L + B) (C/d)` (`mem_phaseJoint_of_root`), and for `d = 3` the lane's set
`MultJoint 3 (3A) (3q)` is the union of the three phase sets (`multJoint_three_eq`).  A scan of
the union cannot see that one of the three is closed.

**Closed residue classes** (all by the top gap: a tail of an `11`-free real is at most `2/3`):

* `phaseJoint_neg_one_one`: `PhaseJoint (-1) 1 ρ ⊆ {0}` for `2/3 ≤ ρ < 3/4`; hence
  `phasePencil_hit` and **`thirdPencil_hit`: every root in `(0,1)` of `3x² + 3(2^L - 1)x - c` with
  `c ≡ 2 (mod 3)` has an `11`, for every `L`** (tail `2/3 + x(1 - x)`).  In the lane's
  coordinates this is the pencil `(m, A, q) = (3, -3, 3)` of the box of
  `ShiftMultiplier.MultiplierWall` (`three_box_pencil_hit`): the wall's two-block set may be
  uncountable and a residue class of `c` is closed all the same.
* `phaseJoint_neg_three_two`: `PhaseJoint (-3) 2 (2/3) ⊆ {0, 1/3, 2/3}`; hence
  `thirdTangentPencil_hit`: every irrational root in `(0,1)` of `9x² + 3(2^L - 2)x - c`,
  `c ≡ 2 (mod 3)` (tail `1 - 3 (x - 1/3)²`).
* `phaseJoint_one_neg_one`: `PhaseJoint 1 (-1) ρ ⊆ {0, 1/2}` for `11/12 ≤ ρ < 1`; hence
  `twelfthPencil_hit`: every irrational root in `(0,1)` of `12x² - 12(2^L + 1)x + c`,
  `c ≡ 11 (mod 12)` (tail `2/3 + (x - 1/2)²`: a tangency, as in `tangentPencil_hit`).

Only the edge phases are new in kind: for `2/3 < ρ < 3/4` the phase itself starts `0.1011…`, so
the `11` sits in a fixed prefix of the tail.  At `ρ = 2/3` the first `11` of the tail is at depth
about `log₂ (1 / (x (1 - x)))`, anywhere in `[L, 2L + 3]`.  None of this is recurrence.

**A translation isolates `K`.**  `not_free_add_third`: an irrational `11`-free `z` has
`fract (z + 1/3)` not `11`-free (adding `0.010101…` makes no carry, so the pairs of digits of `z`
are `00`/`01` with no `00` before `01`).  Hence `add_third_recurrence`: for every irrational
`x ≥ 0`, `x` or `x + 1/3` has `11` at infinitely many positions.  It is also the degenerate
control for the phase split: `MultJoint 3 0 3` is all of `K` (`multJoint_three_zero_three`) while
its phase `1/3` has only rational points (`phaseJoint_zero_one_third`).

Probe: `experiments/ruler_zero/probe20_phase.js` (exact roots, `L ≤ 11`): in each closed class the
deepest first hit is `L + 8`, `L + 8`, `L + 20`; in the other classes of the same pencils it is
`L + 36` to `L + 94`, as in the dyadic control.
-/

namespace NormalNumbers.BorelClass.PhasePencil

open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.BandZero (occurs_of_nat_hit)
open NormalNumbers.BorelClass.ShiftedPencil
open NormalNumbers.BorelClass.ShiftMultiplier
open NormalNumbers.BorelClass.MultiplierBlocks

/-! ## The exact relation with a phase -/

/-- **Tail identity with a phase.**  For a root of `d (A x² + B x) + C` the shift by `L` bits is
the quadratic `A x² + (2^L + B) x` plus `C / d`, exactly. -/
theorem shift_of_root_phase {A B C : ℤ} {d : ℕ} (hd : 0 < d) {x : ℝ}
    (h : (d : ℝ) * ((A : ℝ) * x ^ 2 + B * x) + C = 0) (L : ℕ) :
    (2 : ℝ) ^ L * x = (A : ℝ) * x ^ 2 + ((2 : ℝ) ^ L + B) * x + (C : ℝ) / d := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have h2 : (A : ℝ) * x ^ 2 + B * x = -((C : ℝ) / d) := by
    rw [eq_neg_iff_add_eq_zero, ← mul_right_inj' hd', mul_add, mul_div_cancel₀ _ hd', mul_zero]
    exact h
  linear_combination (-1 : ℝ) * h2

/-- The two-block set of the pencils `d (A x² + (q - 2^L) x) + C` with `C / d ≡ ρ (mod 1)`: `x`
is `11`-free and so is `A x² + q x + ρ` mod `1`. -/
def PhaseJoint (A q : ℤ) (ρ : ℝ) : Set ℝ :=
  {x | 0 ≤ x ∧ x < 1 ∧ FreeReal x ∧ FreeReal (Int.fract ((A : ℝ) * x ^ 2 + q * x + ρ))}

/-- An `11`-free root in `[0, 1)` of `d (A x² + B x) + C` lies in
`PhaseJoint A (2^L + B) (C / d)` for every `L`. -/
theorem mem_phaseJoint_of_root {A B C : ℤ} {d : ℕ} (hd : 0 < d) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) (hroot : (d : ℝ) * ((A : ℝ) * x ^ 2 + B * x) + C = 0) (hf : FreeReal x)
    (L : ℕ) : x ∈ PhaseJoint A (2 ^ L + B) ((C : ℝ) / d) := by
  refine ⟨hx0, hx1, hf, ?_⟩
  have h := freeReal_fract_shift hx0 hf L
  rw [shift_of_root_phase hd hroot L] at h
  push_cast
  exact h

/-- The phase matters mod `1` only. -/
theorem phaseJoint_add_intCast (A q : ℤ) (ρ : ℝ) (k : ℤ) :
    PhaseJoint A q (ρ + k) = PhaseJoint A q ρ := by
  have e : ∀ x : ℝ, (A : ℝ) * x ^ 2 + q * x + (ρ + k) = (A : ℝ) * x ^ 2 + q * x + ρ + (k : ℝ) :=
    fun x => by ring
  ext x
  constructor
  · rintro ⟨h0, h1, hf, h⟩
    refine ⟨h0, h1, hf, ?_⟩
    rw [e, Int.fract_add_intCast] at h
    exact h
  · rintro ⟨h0, h1, hf, h⟩
    refine ⟨h0, h1, hf, ?_⟩
    rw [e, Int.fract_add_intCast]
    exact h

/-- Phase `0` is the lane's `ShiftedJoint`. -/
theorem phaseJoint_zero (A q : ℤ) : PhaseJoint A q 0 = ShiftedJoint A q := by
  ext x
  constructor
  · rintro ⟨h0, h1, hf, h⟩
    refine ⟨h0, h1, hf, ?_⟩
    rw [add_zero] at h
    exact h
  · rintro ⟨h0, h1, hf, h⟩
    refine ⟨h0, h1, hf, ?_⟩
    rw [add_zero]
    exact h

/-- A value strictly inside the top gap `(2/3, 1)` is not the tail of an `11`-free real. -/
theorem not_free_of_mem_gap {v : ℝ} (h1 : 2 / 3 < v) (h2 : v < 1) : ¬ FreeReal (Int.fract v) := by
  intro hf
  have e : Int.fract v = v := Int.fract_eq_self.2 ⟨by linarith, h2⟩
  have := le_two_thirds (Int.fract_lt_one _) hf
  rw [e] at this
  linarith

/-! ## The lane's `m = 3` set is the union of three phases -/

/-- Each phase set with denominator `3` lies in the lane's two-block set at the multiplier `3`. -/
theorem phaseJoint_subset_multJoint (A q r : ℤ) :
    PhaseJoint A q ((r : ℝ) / 3) ⊆ MultJoint 3 (3 * A) (3 * q) := by
  rintro x ⟨hx0, hx1, hf, h⟩
  refine ⟨hx0, hx1, hf, Int.fract ((A : ℝ) * x ^ 2 + q * x + (r : ℝ) / 3), Int.fract_nonneg _,
    Int.fract_lt_one _, h, ?_⟩
  rw [fract_intCast_mul_fract]
  have e : ((3 : ℤ) : ℝ) * ((A : ℝ) * x ^ 2 + q * x + (r : ℝ) / 3)
      = (((3 * A : ℤ) : ℝ) * x ^ 2 + ((3 * q : ℤ) : ℝ) * x) + (r : ℝ) := by
    push_cast; ring
  rw [e, Int.fract_add_intCast]

/-- **The phase split.**  `MultJoint 3 (3A) (3q)` is the union of the phase sets at `0`, `1/3`,
`2/3`.  A pencil `3 (A x² + (q - 2^L) x) + c` meets only the phase `c/3 mod 1`. -/
theorem multJoint_three_eq (A q : ℤ) :
    MultJoint 3 (3 * A) (3 * q)
      = PhaseJoint A q 0 ∪ PhaseJoint A q (1 / 3) ∪ PhaseJoint A q (2 / 3) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx0, hx1, hf, z, hz0, hz1, hzf, hz⟩
    rw [Int.fract_eq_fract] at hz
    obtain ⟨k, hk⟩ := hz
    have hzz : Int.fract z = z := Int.fract_eq_self.2 ⟨hz0, hz1⟩
    have hk3 : k = 3 * (k / 3) + k % 3 := by omega
    have hkR : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + ((k % 3 : ℤ) : ℝ) := by exact_mod_cast hk3
    have key : (A : ℝ) * x ^ 2 + q * x + ((k % 3 : ℤ) : ℝ) / 3 = z - ((k / 3 : ℤ) : ℝ) := by
      push_cast at hk
      linarith
    have hfree : FreeReal (Int.fract ((A : ℝ) * x ^ 2 + q * x + ((k % 3 : ℤ) : ℝ) / 3)) := by
      rw [key, Int.fract_sub_intCast, hzz]
      exact hzf
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · left; left
      refine ⟨hx0, hx1, hf, ?_⟩
      rw [h3] at hfree
      simpa using hfree
    · left; right
      refine ⟨hx0, hx1, hf, ?_⟩
      rw [h3] at hfree
      simpa using hfree
    · right
      refine ⟨hx0, hx1, hf, ?_⟩
      rw [h3] at hfree
      simpa using hfree
  · rintro x ((hx | hx) | hx)
    · have := phaseJoint_subset_multJoint A q 0
      simp only [Int.cast_zero, zero_div] at this
      exact this hx
    · have := phaseJoint_subset_multJoint A q 1
      simp only [Int.cast_one] at this
      exact this hx
    · have := phaseJoint_subset_multJoint A q 2
      simp only [Int.cast_ofNat] at this
      exact this hx

/-! ## The phase `2/3` with `x - x²`: the pencil `3x² + 3(2^L - 1)x - c`, `c ≡ 2 (mod 3)` -/

/-- **The two-block set at a phase in `[2/3, 3/4)` with the quadratic `x - x²` is `{0}`.**  The
second block is `ρ + x (1 - x)`, in the top gap. -/
theorem phaseJoint_neg_one_one {ρ : ℝ} (h1 : 2 / 3 ≤ ρ) (h2 : ρ < 3 / 4) :
    PhaseJoint (-1) 1 ρ ⊆ {0} := by
  rintro x ⟨hx0, hx1, -, h⟩
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
  have hpos : 0 < x * (1 - x) := mul_pos hx0' (by linarith)
  refine not_free_of_mem_gap ?_ ?_ h
  · push_cast; nlinarith
  · push_cast; nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Phase pencils, general denominator.**  Every root in `(0, 1)` of
`d x² + d (2^L - 1) x - c` with `(c mod d) / d ∈ [2/3, 3/4)` has an `11`. -/
theorem phasePencil_hit {d : ℕ} (hd : 0 < d) {L : ℕ} {c : ℤ}
    (h1 : 2 * (d : ℤ) ≤ 3 * (c % d)) (h2 : 4 * (c % d) < 3 * (d : ℤ)) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) (hroot : (d : ℝ) * x ^ 2 + d * (2 ^ L - 1) * x - c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : (d : ℝ) * (((-1 : ℤ) : ℝ) * x ^ 2 + ((1 - 2 ^ L : ℤ) : ℝ) * x) + (c : ℝ) = 0 := by
    push_cast
    linear_combination (-1 : ℝ) * hroot
  have hm := mem_phaseJoint_of_root hd hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + (1 - 2 ^ L) = 1 := by ring
  rw [e] at hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hcR : ((c % (d : ℤ) : ℤ) : ℝ) + (d : ℝ) * ((c / (d : ℤ) : ℤ) : ℝ) = c := by
    exact_mod_cast Int.emod_add_mul_ediv c d
  have hc : (c : ℝ) / d = ((c % (d : ℤ) : ℤ) : ℝ) / d + ((c / (d : ℤ) : ℤ) : ℝ) := by
    field_simp
    linarith
  rw [hc, phaseJoint_add_intCast] at hm
  have h1R : (2 : ℝ) * d ≤ 3 * ((c % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
  have h2R : (4 : ℝ) * ((c % (d : ℤ) : ℤ) : ℝ) < 3 * d := by exact_mod_cast h2
  have hm' := phaseJoint_neg_one_one (ρ := ((c % (d : ℤ) : ℤ) : ℝ) / d)
    (by rw [le_div_iff₀ hdR]; linarith) (by rw [div_lt_iff₀ hdR]; linarith) hm
  exact hx0.ne' hm'

/-- **The pencil `3x² + 3(2^L - 1)x - c`, `c ≡ 2 (mod 3)`.**  Every root in `(0, 1)` has an `11`,
for every `L`: `2^L x = c/3 + x - x²`, so the tail after `L` bits is `2/3 + x (1 - x) > 2/3`. -/
@[blueprint (title := "Every root in (0,1) of 3x^2 + 3(2^L - 1)x - c with c = 2 mod 3 has an 11 in base 2")]
theorem thirdPencil_hit {L : ℕ} {c : ℤ} (hc : c % 3 = 2) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : 3 * x ^ 2 + 3 * (2 ^ L - 1) * x - c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  refine phasePencil_hit (d := 3) (by norm_num) (L := L) (c := c) ?_ ?_ x hx0 hx1 ?_
  · push_cast; omega
  · push_cast; omega
  · push_cast; linarith

/-- No member of the pencil `3x² + 3(2^L - 1)x - c`, `c ≡ 2 (mod 3)`, is an
`Amplify.IsException`, at any height. -/
theorem thirdPencil_no_exception {L : ℕ} {c : ℤ} (hc : c % 3 = 2) (H : ℕ) (x : ℝ)
    (hroot : 3 * x ^ 2 + 3 * (2 ^ L - 1) * x - c = 0) : ¬ IsException H x := by
  rintro ⟨-, hx0, hx1, hfree, -⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (thirdPencil_hit hc x hx0 hx1 hroot)
  exact hfree n hn

/-- **The same pencil in the coordinates of `ShiftMultiplier.MultiplierWall`**
(`A x² + (q - m 2^L) x + c` with `(m, A, q) = (3, -3, 3)`, inside the wall's box): the residue
class `c ≡ 2 (mod 3)` has no `11`-free root in `(0, 1)`.  So "the two-block set is uncountable"
does not give "two blocks close no pencil of the box": the set is a union over the three phases
(`multJoint_three_eq`), and one phase is closed. -/
theorem three_box_pencil_hit {L : ℕ} {c : ℤ} (hc : c % 3 = 2) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : ((-3 : ℤ) : ℝ) * x ^ 2 + (((3 : ℤ) : ℝ) - ((3 : ℤ) : ℝ) * 2 ^ L) * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  apply thirdPencil_hit hc x hx0 hx1
  push_cast at hroot
  linarith

/-! ## The phase `2/3` with `2x - 3x²`: the pencil `9x² + 3(2^L - 2)x - c`, `c ≡ 2 (mod 3)` -/

/-- **The two-block set at the phase `2/3` with the quadratic `2x - 3x²` has at most three
points.**  For `0 < x < 2/3` the second block is `1 - 3 (x - 1/3)²`, in the top gap unless
`x = 1/3`. -/
theorem phaseJoint_neg_three_two : PhaseJoint (-3) 2 (2 / 3) ⊆ {0, 1 / 3, 2 / 3} := by
  rintro x ⟨hx0, hx1, hf, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hne
  rw [not_or, not_or] at hne
  obtain ⟨hne0, hne3, hne23⟩ := hne
  have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne0)
  have hx23 : x < 2 / 3 := lt_of_le_of_ne (le_two_thirds hx1 hf) hne23
  have hsq : 0 < (x - 1 / 3) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h'
    exact hne3 (by linarith)
  have hpos : 0 < x * (2 - 3 * x) := mul_pos hx0' (by linarith)
  refine not_free_of_mem_gap ?_ ?_ h
  · push_cast; nlinarith
  · push_cast; nlinarith

/-- **The pencil `9x² + 3(2^L - 2)x - c`, `c ≡ 2 (mod 3)`.**  Every root in `(0, 1)` other than
`1/3` and `2/3` has an `11`, for every `L`. -/
theorem thirdTangentPencil_hit {L : ℕ} {c : ℤ} (hc : c % 3 = 2) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) (h3 : x ≠ 1 / 3) (h23 : x ≠ 2 / 3)
    (hroot : 9 * x ^ 2 + 3 * (2 ^ L - 2) * x - c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : ((3 : ℕ) : ℝ) * (((-3 : ℤ) : ℝ) * x ^ 2 + ((2 - 2 ^ L : ℤ) : ℝ) * x) + (c : ℝ)
      = 0 := by
    push_cast
    linear_combination (-1 : ℝ) * hroot
  have hm := mem_phaseJoint_of_root (by norm_num) hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + (2 - 2 ^ L) = 2 := by ring
  rw [e] at hm
  have hc3 : c = 3 * (c / 3) + 2 := by omega
  have hcR : (c : ℝ) = 3 * ((c / 3 : ℤ) : ℝ) + 2 := by exact_mod_cast hc3
  have hph : (c : ℝ) / ((3 : ℕ) : ℝ) = 2 / 3 + ((c / 3 : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hph, phaseJoint_add_intCast] at hm
  have := phaseJoint_neg_three_two hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h
  · exact hx0.ne' h
  · exact h3 h
  · exact h23 h

/-- No member of the pencil `9x² + 3(2^L - 2)x - c`, `c ≡ 2 (mod 3)`, is an
`Amplify.IsException`, at any height. -/
theorem thirdTangentPencil_no_exception {L : ℕ} {c : ℤ} (hc : c % 3 = 2) (H : ℕ) (x : ℝ)
    (hroot : 9 * x ^ 2 + 3 * (2 ^ L - 2) * x - c = 0) : ¬ IsException H x := by
  rintro ⟨hirr, hx0, hx1, hfree, -⟩
  have h3 : x ≠ 1 / 3 := fun h => hirr ⟨1 / 3, by rw [h]; push_cast; ring⟩
  have h23 : x ≠ 2 / 3 := fun h => hirr ⟨2 / 3, by rw [h]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (thirdTangentPencil_hit hc x hx0 hx1 h3 h23 hroot)
  exact hfree n hn

/-! ## The phase `11/12` with `x² - x`: the pencil `12x² - 12(2^L + 1)x + c`, `c ≡ 11 (mod 12)` -/

/-- **The two-block set at a phase in `[11/12, 1)` with the quadratic `x² - x` has at most two
points.**  The second block is `ρ - 1/4 + (x - 1/2)²`, in the top gap unless `x = 1/2`. -/
theorem phaseJoint_one_neg_one {ρ : ℝ} (h1 : 11 / 12 ≤ ρ) (h2 : ρ < 1) :
    PhaseJoint 1 (-1) ρ ⊆ {0, 1 / 2} := by
  rintro x ⟨hx0, hx1, -, h⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hne0, hne2⟩ := hne
  have hx0' : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne0)
  have hsq : 0 < (x - 1 / 2) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h'
    exact hne2 (by linarith)
  have hpos : 0 < x * (1 - x) := mul_pos hx0' (by linarith)
  refine not_free_of_mem_gap ?_ ?_ h
  · push_cast; nlinarith
  · push_cast; nlinarith

/-- **The pencil `12x² - 12(2^L + 1)x + c`, `c ≡ 11 (mod 12)`.**  Every root in `(0, 1)` other
than `1/2` has an `11`, for every `L`: the tail after `L` bits is `2/3 + (x - 1/2)²`. -/
theorem twelfthPencil_hit {L : ℕ} {c : ℤ} (hc : c % 12 = 11) (x : ℝ) (hx0 : 0 < x)
    (hx1 : x < 1) (h2 : x ≠ 1 / 2) (hroot : 12 * x ^ 2 - 12 * (2 ^ L + 1) * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : ((12 : ℕ) : ℝ) * (((1 : ℤ) : ℝ) * x ^ 2 + ((-(2 ^ L + 1) : ℤ) : ℝ) * x) + (c : ℝ)
      = 0 := by
    push_cast
    linear_combination hroot
  have hm := mem_phaseJoint_of_root (by norm_num) hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + -(2 ^ L + 1) = -1 := by ring
  rw [e] at hm
  have hc12 : c = 12 * (c / 12) + 11 := by omega
  have hcR : (c : ℝ) = 12 * ((c / 12 : ℤ) : ℝ) + 11 := by exact_mod_cast hc12
  have hph : (c : ℝ) / ((12 : ℕ) : ℝ) = 11 / 12 + ((c / 12 : ℤ) : ℝ) := by
    push_cast; linarith
  rw [hph, phaseJoint_add_intCast] at hm
  have := phaseJoint_one_neg_one (le_refl _) (by norm_num) hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h
  · exact hx0.ne' h
  · exact h2 h

/-- No member of the pencil `12x² - 12(2^L + 1)x + c`, `c ≡ 11 (mod 12)`, is an
`Amplify.IsException`, at any height. -/
theorem twelfthPencil_no_exception {L : ℕ} {c : ℤ} (hc : c % 12 = 11) (H : ℕ) (x : ℝ)
    (hroot : 12 * x ^ 2 - 12 * (2 ^ L + 1) * x + c = 0) : ¬ IsException H x := by
  rintro ⟨hirr, hx0, hx1, hfree, -⟩
  have h2 : x ≠ 1 / 2 := fun h => hirr ⟨1 / 2, by rw [h]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (twelfthPencil_hit hc x hx0 hx1 h2 hroot)
  exact hfree n hn

/-! ## The translation by `1/3` isolates `K` -/

/-- `4^k = 3 N + 1`. -/
theorem four_pow_eq (k : ℕ) : ∃ N : ℕ, 4 ^ k = 3 * N + 1 := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    exact ⟨4 * N + 1, by rw [pow_succ, hN]; ring⟩

/-- **The translation by `1/3` isolates `K`.**  An irrational `11`-free `z ∈ [0, 1)` has
`fract (z + 1/3)` not `11`-free.  With `w_k = fract (4^k z)`: the even tails of `z + 1/3` are
`w_k + 1/3`, so `w_k < 1/3`; the odd tails give `w_k ≥ 1/6`; the tail `fract (4 w_k)` of `z`
gives `w_k ≥ 1/4`; then `1/3 - w_(k+1) = 4 (1/3 - w_k)` cannot stay below `1/12`. -/
theorem not_free_add_third {z : ℝ} (hirr : Irrational z) (h0 : 0 ≤ z) (h1 : z < 1)
    (hf : FreeReal z) : ¬ FreeReal (Int.fract (z + 1 / 3)) := by
  intro hy
  have hz23 : z < 2 / 3 := by
    refine lt_of_le_of_ne (le_two_thirds h1 hf) ?_
    intro h
    exact hirr ⟨2 / 3, by rw [h]; push_cast; ring⟩
  have hy' : Int.fract (z + 1 / 3) = z + 1 / 3 := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  rw [hy'] at hy
  have hy0 : (0 : ℝ) ≤ z + 1 / 3 := by linarith
  -- the even tails of `z`
  have hw : ∀ k : ℕ, FreeReal (Int.fract ((4 : ℝ) ^ k * z)) ∧
      Irrational (Int.fract ((4 : ℝ) ^ k * z)) := by
    intro k
    have e : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    rw [e]
    exact ⟨freeReal_fract_shift h0 hf _, irrational_fract_shift hirr _⟩
  have key : ∀ k : ℕ, 1 / 4 ≤ Int.fract ((4 : ℝ) ^ k * z) ∧
      Int.fract ((4 : ℝ) ^ k * z) < 1 / 3 := by
    intro k
    obtain ⟨hwf, hwi⟩ := hw k
    obtain ⟨N, hN⟩ := four_pow_eq k
    have hNR : (4 : ℝ) ^ k = 3 * (N : ℝ) + 1 := by exact_mod_cast hN
    have hfl := Int.fract_add_floor ((4 : ℝ) ^ k * z)
    set w := Int.fract ((4 : ℝ) ^ k * z) with hwdef
    set F := ⌊(4 : ℝ) ^ k * z⌋ with hFdef
    have hw0 : 0 ≤ w := Int.fract_nonneg _
    have hw1 : w < 1 := Int.fract_lt_one _
    have hne : ∀ r : ℚ, w ≠ (r : ℝ) := fun r h => hwi ⟨r, h.symm⟩
    have hw23 : w < 2 / 3 := by
      refine lt_of_le_of_ne (le_two_thirds hw1 hwf) ?_
      have := hne (2 / 3)
      push_cast at this
      exact this
    -- even tail of `z + 1/3`
    have heven : Int.fract ((2 : ℝ) ^ (2 * k) * (z + 1 / 3)) = w + 1 / 3 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, F + N, ?_⟩
      have e : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      rw [e]
      push_cast
      linear_combination (-1 : ℝ) * hfl + (1 / 3 : ℝ) * hNR
    have ha : w ≤ 1 / 3 := by
      have := tail_le_two_thirds hy0 hy (2 * k)
      rw [heven] at this
      linarith
    have ha' : w < 1 / 3 := by
      refine lt_of_le_of_ne ha ?_
      have := hne (1 / 3)
      push_cast at this
      exact this
    -- odd tail of `z + 1/3`
    have hb : 1 / 6 ≤ w := by
      by_contra hlt
      rw [not_le] at hlt
      have hodd : Int.fract ((2 : ℝ) ^ (2 * k + 1) * (z + 1 / 3)) = 2 * w + 2 / 3 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, 2 * F + 2 * N, ?_⟩
        have e : (2 : ℝ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
        rw [e]
        push_cast
        linear_combination (-2 : ℝ) * hfl + (2 / 3 : ℝ) * hNR
      have := tail_le_two_thirds hy0 hy (2 * k + 1)
      rw [hodd] at this
      have hw00 : w = 0 := by linarith
      have := hne 0
      push_cast at this
      exact this hw00
    -- the next even tail of `z`
    have hc : 1 / 4 ≤ w := by
      by_contra hlt
      rw [not_le] at hlt
      have hnext : Int.fract ((4 : ℝ) ^ (k + 1) * z) = 4 * w := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, 4 * F, ?_⟩
        rw [pow_succ]
        push_cast
        linear_combination (-4 : ℝ) * hfl
      have := le_two_thirds (Int.fract_lt_one _) (hw (k + 1)).1
      rw [hnext] at this
      have hw16 : w = 1 / 6 := by linarith
      have := hne (1 / 6)
      push_cast at this
      exact this hw16
    exact ⟨hc, ha'⟩
  -- the recurrence `w (k+1) = 4 w k - 1`
  have hrec : ∀ k : ℕ, 1 / 3 - Int.fract ((4 : ℝ) ^ k * z) = 4 ^ k * (1 / 3 - Int.fract z) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hfl := Int.fract_add_floor ((4 : ℝ) ^ k * z)
      obtain ⟨hk1, hk2⟩ := key k
      have hnext : Int.fract ((4 : ℝ) ^ (k + 1) * z) = 4 * Int.fract ((4 : ℝ) ^ k * z) - 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, 4 * ⌊(4 : ℝ) ^ k * z⌋ + 1, ?_⟩
        rw [pow_succ]
        push_cast
        linear_combination (-4 : ℝ) * hfl
      rw [hnext, pow_succ]
      linear_combination (4 : ℝ) * ih
  have hz0 : Int.fract z = z := Int.fract_eq_self.2 ⟨h0, h1⟩
  have hgap : 0 < 1 / 3 - z := by
    have := (key 0).2
    rw [pow_zero, one_mul, hz0] at this
    linarith
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 3 - z) * 12 by linarith)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have hprod : (4 : ℝ) ^ j * (1 / 4) ^ j = 1 := by
    rw [← mul_pow]; norm_num
  have hbig : 1 / 12 < (4 : ℝ) ^ j * (1 / 3 - z) := by
    have := mul_lt_mul_of_pos_left hj h4
    rw [hprod] at this
    linarith
  have := hrec j
  rw [hz0] at this
  have := (key j).1
  linarith

/-- **Translation pair recurrence.**  An irrational `x` and `x + 1/3` are not both eventually
`11`-free. -/
theorem add_third_pair {x : ℝ} (hirr : Irrational x) :
    ¬ (EventuallyFree x ∧ EventuallyFree (x + 1 / 3)) := by
  rintro ⟨⟨L₁, h1⟩, ⟨L₂, h2⟩⟩
  have hz := tail_free_of_le (show L₁ ≤ 2 * max L₁ L₂ by have := le_max_left L₁ L₂; omega) h1
  have hy := tail_free_of_le (show L₂ ≤ 2 * max L₁ L₂ by have := le_max_right L₁ L₂; omega) h2
  generalize max L₁ L₂ = k at hz hy
  apply not_free_add_third (irrational_fract_shift hirr (2 * k)) (Int.fract_nonneg _)
    (Int.fract_lt_one _) hz
  obtain ⟨N, hN⟩ := four_pow_eq k
  have hNR : (4 : ℝ) ^ k = 3 * (N : ℝ) + 1 := by exact_mod_cast hN
  have e4 : (2 : ℝ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
  have e : (2 : ℝ) ^ (2 * k) * (x + 1 / 3)
      = Int.fract ((2 : ℝ) ^ (2 * k) * x) + 1 / 3 + ((⌊(2 : ℝ) ^ (2 * k) * x⌋ + N : ℤ) : ℝ) := by
    have hfl := Int.fract_add_floor ((2 : ℝ) ^ (2 * k) * x)
    push_cast
    rw [e4] at hfl ⊢
    linear_combination (-1 : ℝ) * hfl + (1 / 3 : ℝ) * hNR
  rw [e, Int.fract_add_intCast] at hy
  exact hy

/-- **For every irrational `x ≥ 0`, `x` or `x + 1/3` has `11` infinitely often in base `2`.** -/
@[blueprint (title := "For irrational x >= 0, x or x + 1/3 has 11 infinitely often in base 2")]
theorem add_third_recurrence {x : ℝ} (hirr : Irrational x) (hx0 : 0 ≤ x) :
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * (x + 1 / 3)⌋₊ % 4 = 3) := by
  rw [← not_eventuallyFree_iff hx0, ← not_eventuallyFree_iff (by positivity), ← not_and_or]
  exact add_third_pair hirr

/-! ## The degenerate control for the phase split -/

/-- The linear phase set at `1/3` has only rational points. -/
theorem phaseJoint_zero_one_third {x : ℝ} (hx : x ∈ PhaseJoint 0 1 (1 / 3)) : ¬ Irrational x := by
  obtain ⟨hx0, hx1, hf, h⟩ := hx
  intro hirr
  apply not_free_add_third hirr hx0 hx1 hf
  have e : ((0 : ℤ) : ℝ) * x ^ 2 + ((1 : ℤ) : ℝ) * x + 1 / 3 = x + 1 / 3 := by push_cast; ring
  rw [e] at h
  exact h

/-- **Control.**  The lumped set `MultJoint 3 0 3` contains every `11`-free real of `[0, 1)`,
while its phase `1/3` has only rational points (`phaseJoint_zero_one_third`): a union over phases
can be as large as possible and still have a closed phase. -/
theorem multJoint_three_zero_three {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hf : FreeReal x) :
    x ∈ MultJoint 3 0 3 :=
  ⟨hx0, hx1, hf, x, hx0, hx1, hf, by push_cast; ring_nf⟩

end NormalNumbers.BorelClass.PhasePencil
