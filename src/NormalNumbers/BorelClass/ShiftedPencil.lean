/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.BandAll
import NormalNumbers.BorelClass.TopHausdorff

/-!
# Shifted pencils: the two-block set of every quadratic, and the pencils a borrow closes

Lane E, lap 16.

Lane E worked on the dyadic pencil `x² - 2^L x + c`, where the shift of a root by `L` bits is its
square.  The same exact relation exists for **every** integer quadratic `A x² + B x + C = 0` and
every `L`:

* `fract_shift_of_root`: `fract (2^L x) = fract (A x² + (2^L + B) x)`.

So a root with no `11` lies, for every `L`, in the two-block set
`ShiftedJoint A (2^L + B) = {x ∈ [0,1) : x and fract (A x² + q x) both 11-free}`
(`mem_shiftedJoint_of_root`); `ShiftedJoint 1 0` is the lane's `JointSet`
(`shiftedJoint_one_zero`).  The slope of `x ↦ A x² + q x` is about `q`, so the relation constrains
digits only when `B` is within a bounded distance of `-2^L`.

What a tail of an `11`-free real can be is the only input: it is at most `2/3`
(`tail_le_two_thirds`).  Consequences, all first-order:

* `shiftedJoint_one_neg_one`: `ShiftedJoint 1 (-1) = {0}`, hence `succPencil_hit`,
  `succPencil_no_exception`: **no root in `(0,1)` of `x² - (2^L + 1) x + c` is `11`-free, for every
  `L` and every integer `c`** (the whole pencil; a borrow: the second block is `1 - x(1-x) ≥ 3/4`).
* `shiftedJoint_three_neg_two`: `ShiftedJoint 3 (-2) ⊆ {0, 1/3, 2/3}`, hence `tangentPencil_hit`,
  `tangentPencil_no_exception`: **no irrational root in `(0,1)` of `3x² - (2^L + 2) x + c` is
  `11`-free, for every `L` and every integer `c`**.  Here the second block is
  `2/3 + 3 (x - 1/3)²`: the image parabola touches the edge `2/3` of the golden-mean set from the
  wrong side.  The `11` is not in a fixed window: its depth grows like `L - 2 log₂ |x - 1/3|`, and
  `x = 1/3` is itself a root when `L` is odd and `c = (2^L + 1)/3`.
* `plus_window`: an `11`-free root in `(0, 1)` of `x² + 2^L x - c` has `1/3 ≤ x²` and `x ≤ 2/3`;
  `plusPencil_hit`, `plusPencil_no_exception`: the pencil `x² + 2^L x - c` has no exception when
  `3c² < 4^L` or `6·2^L + 4 < 9c`, i.e. outside the window `c/2^L ∈ [1/√3, 2/3]`.  The zero range of
  this pencil has exponent `1` in `c`, against `1/2` proved for `x² - 2^L x + c`
  (`CubeBlock.cubePencil_no_exception`).

**Which pencils two blocks close** (probe, `experiments/ruler_zero/probe16_shifted.js`, exact
interval arithmetic, tables in `experiments/ruler_zero/scan16/`): in the box `0 < |A| ≤ 8`,
`|q| ≤ 10` the covering cells of `ShiftedJoint A q` away from `x = 0` are empty for `(1, -1)`, stay
within two half-length prefixes for `(3, -2)` (all next to `x = 1/3`: the cells within `2^(-n/2)`
of a tangency survive at depth `n`, about `fib (n/2)` of them, which a raw count misreads as
growth), and spread over a number of half-length prefixes that grows by a factor between `3.98`
and `7.41` from depth `28` to depth `40` for each of the other `334` pairs.  Control `(1, 0)`
reproduces the lane's `TopJ`-type counts.  So two blocks close a whole pencil only at these two
pairs of the box; node `TwoBlockWall`.  `jointSet_not_countable` is the proved instance `(1, 0)`.
-/

namespace NormalNumbers.BorelClass.ShiftedPencil

open NormalNumbers SqrtTwoRoutes
open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.Amplify
open NormalNumbers.BorelClass.BandZero (occurs_of_nat_hit)

/-! ## The exact relation -/

/-- **Tail identity.**  For a root of `A x² + B x + C` the shift by `L` bits is, mod `1`, the
quadratic `A x² + (2^L + B) x`. -/
theorem fract_shift_of_root {A B C : ℤ} {x : ℝ} (h : (A : ℝ) * x ^ 2 + B * x + C = 0) (L : ℕ) :
    Int.fract ((2 : ℝ) ^ L * x) = Int.fract ((A : ℝ) * x ^ 2 + ((2 : ℝ) ^ L + B) * x) := by
  have e : (2 : ℝ) ^ L * x = ((A : ℝ) * x ^ 2 + ((2 : ℝ) ^ L + B) * x) + (C : ℝ) := by linarith
  rw [e, Int.fract_add_intCast]

/-- The two-block set of the shifted pencils with leading coefficient `A` and offset `q`. -/
def ShiftedJoint (A q : ℤ) : Set ℝ :=
  {x | 0 ≤ x ∧ x < 1 ∧ FreeReal x ∧ FreeReal (Int.fract ((A : ℝ) * x ^ 2 + q * x))}

/-! ## Tails of an `11`-free real -/

/-- The tail of an `11`-free real after `L` bits is `11`-free. -/
theorem freeReal_fract_shift {x : ℝ} (hx0 : 0 ≤ x) (hf : FreeReal x) (L : ℕ) :
    FreeReal (Int.fract ((2 : ℝ) ^ L * x)) := by
  intro n
  have h0 : (0 : ℝ) ≤ 2 ^ L * x := by positivity
  have hfl : (⌊(2 : ℝ) ^ L * x⌋ : ℝ) = ((⌊(2 : ℝ) ^ L * x⌋₊ : ℕ) : ℝ) := by
    rw [← Int.natCast_floor_eq_floor h0]; push_cast; rfl
  set m := ⌊(2 : ℝ) ^ L * x⌋₊ with hm
  have e : (2 : ℝ) ^ (n + 2) * Int.fract ((2 : ℝ) ^ L * x)
      = (2 : ℝ) ^ (n + L + 2) * x - ((2 ^ (n + 2) * m : ℕ) : ℝ) := by
    rw [Int.fract, hfl]; push_cast; ring
  rw [e, Nat.floor_sub_natCast]
  have hle : 2 ^ (n + 2) * m ≤ ⌊(2 : ℝ) ^ (n + L + 2) * x⌋₊ := by
    apply Nat.le_floor
    have hm' : (m : ℝ) ≤ 2 ^ L * x := Nat.floor_le h0
    have : ((2 ^ (n + 2) * m : ℕ) : ℝ) = 2 ^ (n + 2) * (m : ℝ) := by push_cast; ring
    rw [this]
    calc (2 : ℝ) ^ (n + 2) * (m : ℝ) ≤ 2 ^ (n + 2) * (2 ^ L * x) :=
          mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = 2 ^ (n + L + 2) * x := by ring
  have h4 : 2 ^ (n + 2) * m = 4 * (2 ^ n * m) := by ring
  have := hf (n + L)
  generalize ⌊(2 : ℝ) ^ (n + L + 2) * x⌋₊ = N at hle this ⊢
  omega

/-- A real in `[3/4, 1)` shows `11` at its first two digits. -/
theorem hit_of_ge {y : ℝ} (h : 3 / 4 ≤ y) (h1 : y < 1) : ⌊(2 : ℝ) ^ (0 + 2) * y⌋₊ % 4 = 3 := by
  have : ⌊(2 : ℝ) ^ (0 + 2) * y⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num <;> linarith
  rw [this]

/-- A real above `2/3` by more than `(1/12)/4^j` shows `11`. -/
theorem hit_of_gt : ∀ (j : ℕ) (y : ℝ), 2 / 3 + 1 / 12 / 4 ^ j < y → y < 1 →
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * y⌋₊ % 4 = 3
  | 0, y, h, h1 => ⟨0, hit_of_ge (by norm_num at h; linarith) h1⟩
  | j + 1, y, h, h1 => by
    by_cases h34 : 3 / 4 ≤ y
    · exact ⟨0, hit_of_ge h34 h1⟩
    · rw [not_le] at h34
      have hp : (0 : ℝ) < 4 ^ j := by positivity
      have h' : 2 / 3 + 1 / 12 / 4 ^ j < 4 * y - 2 := by
        have e : (1 : ℝ) / 12 / 4 ^ (j + 1) = 1 / 12 / 4 ^ j / 4 := by
          rw [pow_succ]; field_simp
        rw [e] at h
        linarith
      obtain ⟨n, hn⟩ := hit_of_gt j (4 * y - 2) h' (by linarith)
      refine ⟨n + 2, ?_⟩
      have h0 : (0 : ℝ) ≤ 2 ^ (n + 2) * (4 * y - 2) := by
        have : (0 : ℝ) < 4 * y - 2 := by
          have : (0 : ℝ) < 1 / 12 / 4 ^ j := by positivity
          linarith
        positivity
      have e : (2 : ℝ) ^ (n + 2 + 2) * y
          = 2 ^ (n + 2) * (4 * y - 2) + ((8 * 2 ^ n : ℕ) : ℝ) := by
        push_cast; ring
      rw [e, Nat.floor_add_natCast h0]
      omega

/-- **Every tail is at most `2/3`.**  An `11`-free real in `[0, 1)` is at most `2/3`. -/
theorem le_two_thirds {y : ℝ} (h1 : y < 1) (hf : FreeReal y) : y ≤ 2 / 3 := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (y - 2 / 3) * 12 by linarith)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  have hp : (0 : ℝ) < 4 ^ j := by positivity
  have e : (1 : ℝ) / 12 / 4 ^ j = (1 / 4) ^ j / 12 := by
    rw [one_div_pow]; field_simp
  obtain ⟨n, hn⟩ := hit_of_gt j y (by rw [e]; linarith) h1
  exact hf n hn

/-- The tail of an `11`-free real after `L` bits is at most `2/3`. -/
theorem tail_le_two_thirds {x : ℝ} (hx0 : 0 ≤ x) (hf : FreeReal x) (L : ℕ) :
    Int.fract ((2 : ℝ) ^ L * x) ≤ 2 / 3 :=
  le_two_thirds (Int.fract_lt_one _) (freeReal_fract_shift hx0 hf L)

/-! ## The two-block set of a root -/

/-- An `11`-free root in `[0, 1)` of `A x² + B x + C` lies in `ShiftedJoint A (2^L + B)` for every
`L`. -/
theorem mem_shiftedJoint_of_root {A B C : ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hroot : (A : ℝ) * x ^ 2 + B * x + C = 0) (hf : FreeReal x) (L : ℕ) :
    x ∈ ShiftedJoint A (2 ^ L + B) := by
  refine ⟨hx0, hx1, hf, ?_⟩
  have := freeReal_fract_shift hx0 hf L
  rw [fract_shift_of_root hroot L] at this
  push_cast
  exact this

/-- The lane's joint set is the case `A = 1`, `q = 0`. -/
theorem shiftedJoint_one_zero : ShiftedJoint 1 0 = JointSet := by
  ext x
  have key : x < 1 → 0 ≤ x → Int.fract (((1 : ℤ) : ℝ) * x ^ 2 + ((0 : ℤ) : ℝ) * x) = x ^ 2 := by
    intro h1 h0
    have e : ((1 : ℤ) : ℝ) * x ^ 2 + ((0 : ℤ) : ℝ) * x = x ^ 2 := by push_cast; ring
    rw [e]
    exact Int.fract_eq_iff.2 ⟨by positivity, by nlinarith, 0, by simp⟩
  constructor
  · rintro ⟨h0, h1, hf, hf2⟩
    rw [key h1 h0] at hf2
    exact ⟨h0, h1, hf, hf2⟩
  · rintro ⟨h0, h1, hf, hf2⟩
    refine ⟨h0, h1, hf, ?_⟩
    rw [key h1 h0]
    exact hf2

/-- A member of a two-block set has its second block at most `2/3`. -/
theorem second_block_le {A q : ℤ} {x : ℝ} (hx : x ∈ ShiftedJoint A q) :
    Int.fract ((A : ℝ) * x ^ 2 + q * x) ≤ 2 / 3 :=
  le_two_thirds (Int.fract_lt_one _) hx.2.2.2

/-! ## The pencil `x² - (2^L + 1) x + c`: a borrow closes all of it -/

/-- For `0 < t < 1`, `fract (-t) = 1 - t`. -/
theorem fract_neg_of_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : Int.fract (-t) = 1 - t :=
  Int.fract_eq_iff.2 ⟨by linarith, by linarith, -1, by push_cast; ring⟩

/-- **The two-block set of the pencils `x² - (2^L + 1) x + c` is `{0}`.** -/
theorem shiftedJoint_one_neg_one : ShiftedJoint 1 (-1) = {0} := by
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hne
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne)
    have hx1 : x < 1 := hx.2.1
    have h2 := second_block_le hx
    have e : ((1 : ℤ) : ℝ) * x ^ 2 + ((-1 : ℤ) : ℝ) * x = -(x - x ^ 2) := by push_cast; ring
    rw [e, fract_neg_of_pos (by nlinarith) (by nlinarith)] at h2
    nlinarith [sq_nonneg (x - 1 / 2)]
  · rintro rfl
    refine ⟨le_refl _, by norm_num, freeReal_zero, ?_⟩
    simpa using freeReal_zero

/-- **The whole pencil `x² - (2^L + 1) x + c`.**  Every root in `(0, 1)` has an `11`, for every
`L` and every integer `c`. -/
theorem succPencil_hit {L : ℕ} {c : ℤ} (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - (2 ^ L + 1) * x + c = 0) : ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : ((1 : ℤ) : ℝ) * x ^ 2 + ((-(2 ^ L + 1) : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linarith
  have hm := mem_shiftedJoint_of_root hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + -(2 ^ L + 1) = -1 := by ring
  rw [e, shiftedJoint_one_neg_one] at hm
  exact hx0.ne' hm

/-- No member of the pencil `x² - (2^L + 1) x + c` is an `Amplify.IsException`, at any height. -/
theorem succPencil_no_exception {L : ℕ} {c : ℤ} (H : ℕ) (x : ℝ)
    (hroot : x ^ 2 - (2 ^ L + 1) * x + c = 0) : ¬ IsException H x := by
  rintro ⟨-, hx0, hx1, hfree, -⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (succPencil_hit x hx0 hx1 hroot)
  exact hfree n hn

/-! ## The pencil `3x² - (2^L + 2) x + c`: a tangency closes all of it -/

/-- **The two-block set of the pencils `3x² - (2^L + 2) x + c` has at most three points.**  For
`0 < x < 2/3` the second block is `2/3 + 3 (x - 1/3)²`, above `2/3` unless `x = 1/3`. -/
theorem shiftedJoint_three_neg_two : ShiftedJoint 3 (-2) ⊆ {0, 1 / 3, 2 / 3} := by
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hne
  rw [not_or, not_or] at hne
  obtain ⟨hne0, hne3, hne23⟩ := hne
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hne0)
  have hx23 : x < 2 / 3 := lt_of_le_of_ne (le_two_thirds hx.2.1 hx.2.2.1) hne23
  have h2 := second_block_le hx
  have e : ((3 : ℤ) : ℝ) * x ^ 2 + ((-2 : ℤ) : ℝ) * x = -(x * (2 - 3 * x)) := by push_cast; ring
  have ht0 : 0 < x * (2 - 3 * x) := mul_pos hx0 (by linarith)
  have ht1 : x * (2 - 3 * x) < 1 := by nlinarith [sq_nonneg (x - 1 / 3)]
  rw [e, fract_neg_of_pos ht0 ht1] at h2
  have hsq : 0 < (x - 1 / 3) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h
    exact hne3 (by linarith)
  nlinarith

/-- **The whole pencil `3x² - (2^L + 2) x + c`.**  Every root in `(0, 1)` other than `1/3` and
`2/3` has an `11`, for every `L` and every integer `c`. -/
theorem tangentPencil_hit {L : ℕ} {c : ℤ} (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (h3 : x ≠ 1 / 3) (h23 : x ≠ 2 / 3) (hroot : 3 * x ^ 2 - (2 ^ L + 2) * x + c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : ((3 : ℤ) : ℝ) * x ^ 2 + ((-(2 ^ L + 2) : ℤ) : ℝ) * x + (c : ℝ) = 0 := by
    push_cast; linarith
  have hm := mem_shiftedJoint_of_root hx0.le hx1 hroot' hf L
  have e : (2 : ℤ) ^ L + -(2 ^ L + 2) = -2 := by ring
  rw [e] at hm
  have := shiftedJoint_three_neg_two hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with h | h | h
  · exact hx0.ne' h
  · exact h3 h
  · exact h23 h

/-- No member of the pencil `3x² - (2^L + 2) x + c` is an `Amplify.IsException`, at any height. -/
theorem tangentPencil_no_exception {L : ℕ} {c : ℤ} (H : ℕ) (x : ℝ)
    (hroot : 3 * x ^ 2 - (2 ^ L + 2) * x + c = 0) : ¬ IsException H x := by
  rintro ⟨hirr, hx0, hx1, hfree, -⟩
  have h3 : x ≠ 1 / 3 := fun h => hirr ⟨1 / 3, by rw [h]; push_cast; ring⟩
  have h23 : x ≠ 2 / 3 := fun h => hirr ⟨2 / 3, by rw [h]; push_cast; ring⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (tangentPencil_hit x hx0 hx1 h3 h23 hroot)
  exact hfree n hn

/-! ## The pencil `x² + 2^L x - c`: exceptions only in a window -/

/-- **The window.**  An `11`-free root in `(0, 1)` of `x² + 2^L x - c` has `1/3 ≤ x²` and
`x ≤ 2/3`. -/
theorem plus_window {L : ℕ} {c : ℤ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 + 2 ^ L * x - c = 0) (hf : FreeReal x) : 1 / 3 ≤ x ^ 2 ∧ x ≤ 2 / 3 := by
  refine ⟨?_, le_two_thirds hx1 hf⟩
  have hroot' : ((1 : ℤ) : ℝ) * x ^ 2 + (((2 : ℤ) ^ L : ℤ) : ℝ) * x + ((-c : ℤ) : ℝ) = 0 := by
    push_cast; linarith
  have h2 := tail_le_two_thirds hx0.le hf 0
  have h3 := tail_le_two_thirds hx0.le hf L
  have e : (2 : ℝ) ^ L * x = -(x ^ 2) + (c : ℝ) := by linarith
  rw [e, Int.fract_add_intCast, fract_neg_of_pos (by positivity) (by nlinarith)] at h3
  linarith

/-- **Outside the window the pencil `x² + 2^L x - c` has no `11`-free root.** -/
theorem plusPencil_hit {L c : ℕ} (h : 3 * c ^ 2 < 4 ^ L ∨ 6 * 2 ^ L + 4 < 9 * c) (x : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) (hroot : x ^ 2 + 2 ^ L * x - c = 0) :
    ∃ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  by_contra hno
  have hf : FreeReal x := fun n hn => hno ⟨n, hn⟩
  have hroot' : x ^ 2 + 2 ^ L * x - ((c : ℤ) : ℝ) = 0 := by push_cast; exact hroot
  obtain ⟨hw1, hw2⟩ := plus_window hx0 hx1 hroot' hf
  have hp : (0 : ℝ) < 2 ^ L := by positivity
  have h4 : (4 : ℝ) ^ L = 2 ^ L * 2 ^ L := by
    rw [← mul_pow]; norm_num
  rcases h with h | h
  · have hc : 3 * (c : ℝ) ^ 2 < 4 ^ L := by exact_mod_cast h
    have hlt : 2 ^ L * x < (c : ℝ) := by nlinarith [sq_pos_of_pos hx0]
    have hsq : (2 ^ L * x) ^ 2 < (c : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 2 ^ L * x := by positivity
      nlinarith
    have : (4 : ℝ) ^ L * x ^ 2 < (c : ℝ) ^ 2 := by rw [h4]; nlinarith
    nlinarith
  · have hc : 6 * (2 : ℝ) ^ L + 4 < 9 * c := by exact_mod_cast h
    have hx2 : x ^ 2 ≤ 4 / 9 := by nlinarith
    have : (c : ℝ) = x ^ 2 + 2 ^ L * x := by linarith
    nlinarith

/-- No member of the pencil `x² + 2^L x - c` outside the window is an `Amplify.IsException`. -/
theorem plusPencil_no_exception {L c : ℕ} (H : ℕ)
    (h : 3 * c ^ 2 < 4 ^ L ∨ 6 * 2 ^ L + 4 < 9 * c) (x : ℝ)
    (hroot : x ^ 2 + 2 ^ L * x - c = 0) : ¬ IsException H x := by
  rintro ⟨-, hx0, hx1, hfree, -⟩
  obtain ⟨n, hn⟩ := occurs_of_nat_hit hx0.le (plusPencil_hit h x hx0 hx1 hroot)
  exact hfree n hn

/-! ## The wall: two blocks do not close a pencil unless a borrow does -/

/-- The proved instance: the two-block set of the dyadic pencil is uncountable (it has positive
Hausdorff dimension, `TopHausdorff.dimH_jointSet_pos`). -/
theorem jointSet_not_countable : ¬ (ShiftedJoint 1 0).Countable := by
  rw [shiftedJoint_one_zero]
  intro hc
  have := TopHausdorff.dimH_jointSet_pos
  rw [hc.dimH_zero] at this
  exact lt_irrefl _ this

/-- **Open node (two-block wall for shifted pencils).**  In the box `0 < |A| ≤ 8`, `|q| ≤ 10` the
two-block set is uncountable except at `(1, -1)` and `(3, -2)`, so no argument that reads two blocks
closes any other pencil of the box.

Conjectured for the whole box.  Evidence:
`experiments/ruler_zero/probe16_shifted.js` and the tables `experiments/ruler_zero/scan16/`: for
each of the `334` pairs the covering cells away from `x = 0` spread over a number of half-length
prefixes that grows by a factor between `3.98` and `7.41` from depth `28` to depth `40` (a tangency
artifact stays bounded: `(3, -2)` has `2` at both depths; `(1, -1)` has no cell).  Control `(1, 0)`
is the lane's joint set and `jointSet_not_countable` proves that case.  A covering count is an
upper bound for the set, so this is evidence, not a proof: a lower bound needs a robust tree as in
`TopGrow`.  Would imply: nothing (it is the obstruction).  Its failure at some `(A, q)` would give a
whole pencil `A x² + (q - 2^L) x + c` with at most countably many `11`-free roots over all `L`,
`c`, as `shiftedJoint_one_neg_one` and `shiftedJoint_three_neg_two` do. -/
def TwoBlockWall : Prop :=
  ∀ A q : ℤ, A ≠ 0 → |A| ≤ 8 → |q| ≤ 10 → (A, q) ≠ (1, -1) → (A, q) ≠ (3, -2) →
    ¬ (ShiftedJoint A q).Countable

end NormalNumbers.BorelClass.ShiftedPencil
