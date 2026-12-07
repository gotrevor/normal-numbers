/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.ShiftedPencil

/-!
# Shift multipliers: the pencils `A x² + (q - m·2^L) x + c`, and which multipliers isolate `K`

Lane E, lap 17.  `K` is the set of `11`-free reals in
`[0, 1)` (`TopDimension.FreeReal`).

Lap 16 read the second block of a root through the relation `2^L x ≡ A x² + (2^L + B) x (mod 1)`.
The same relation holds for every integer multiplier (`fract_mul_of_root`), and
`fract (m 2^L x) = fract (m z)` for the tail `z = fract (2^L x)` (`fract_intCast_mul_fract`).  So
an `11`-free root of `A x² + B x + C` lies, for every `m` and `L`, in
`MultJoint m A (m 2^L + B) = {x ∈ K : fract (A x² + q x) ∈ fract (m K)}`
(`mem_multJoint_of_root`); `MultJoint 1 = ShiftedPencil.ShiftedJoint` (`multJoint_one`).

**The multiplier `3`.**  Lap 16 proposed to freeze "`z ∈ K`, `fract (3z) ∈ K` ⟹ `z ∈ {0, 1/2}`".
That statement is false: `z = 1/3` (`three_mul_naive_false`, with `freeReal_one_third`); so are
`z = (2/3)/2^j` and `z = 1/2 + (2/3)/2^j`, `j ≥ 4`.  What is true:

* `not_free_three_mul`: **for an irrational `z ∈ K`, `fract (3z)` has an `11`.**  (`3z = z + 2z` has
  no carry; the proof is a scaling induction on `z ↦ 2z`.)
* `not_free_eleven_mul`: the same for the multiplier `11` (two expanding cycles, around `1/7` and
  `1/3`).
* `threeShift_block_hit`: an irrational `11`-free root of `A x² + (q - 3·2^L) x + c` has a second
  block `fract (A x² + q x)` that is **not** `11`-free: the opposite of the multiplier `1`,
  where the second block of an `11`-free root is `11`-free (`mem_shiftedJoint_of_root`).

**Which odd multipliers isolate `K`** (probe `experiments/ruler_zero/probe17_linear.js`, exact
transducer counts): among the odd `3 ≤ m ≤ 129`, the set `{z ∈ K : fract (m z) ∈ K}` has a bounded
number of new cells per depth exactly for `m = 3` and `m = 11` (`78` and `43` cells at depth `40`);
every other `m` grows by at least `1.196` per bit.  Control `m = 1`: `fib 42` exactly.  Node
`LinearIsolatedOnly`, proved in `MultiplierBlocks.linearIsolatedOnly` (lap 19).

**The pencils** (probe `experiments/ruler_zero/probe17_mult.js`, tables
`experiments/ruler_zero/scan17/`): for `m = 3, 5, 7` and every pair in the box `0 < |A| ≤ 8`,
`|q| ≤ 10` the covering cells of `MultJoint m A q` spread over a number of half-length prefixes
that grows by a factor between `4.2` and `7.2` from depth `28` to depth `40` (smallest count at
depth `40`: `231`, `193`, `824`).  Controls: `m = 1` finds lap 16's two closed pairs and no other.
So no pencil of the box is closed by two blocks at these multipliers: lap 16's guess that some
pencil of that kind closes is refuted in the box.  Node `MultiplierWall`.

**The top-gap mechanism, classified.**  `topGap_iff`: the image of `(0, 2/3)` under
`x ↦ A x² + q x` lies in `[-1/3, 0)` (the top gap of `K`, mod `1`) exactly for
`(A, q) = (1, -1)` and `(3, -2)`, the two pencils lap 16 closed.
-/

namespace NormalNumbers.BorelClass.ShiftMultiplier

open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.ShiftedPencil

/-! ## The relation for every integer multiplier -/

/-- For a root of `A x² + B x + C` and every integer `m`, `m x ≡ A x² + (m + B) x (mod 1)`. -/
theorem fract_mul_of_root {A B C : ℤ} {x : ℝ} (h : (A : ℝ) * x ^ 2 + B * x + C = 0) (m : ℤ) :
    Int.fract ((m : ℝ) * x) = Int.fract ((A : ℝ) * x ^ 2 + ((m : ℝ) + B) * x) := by
  have e : (m : ℝ) * x = ((A : ℝ) * x ^ 2 + ((m : ℝ) + B) * x) + (C : ℝ) := by linarith
  rw [e, Int.fract_add_intCast]

/-- An integer multiple of a real and of its fractional part agree mod `1`. -/
theorem fract_intCast_mul_fract (k : ℤ) (y : ℝ) :
    Int.fract ((k : ℝ) * Int.fract y) = Int.fract ((k : ℝ) * y) := by
  have e : (k : ℝ) * y = (k : ℝ) * Int.fract y + ((k * ⌊y⌋ : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(k : ℝ)) * Int.fract_add_floor y
  rw [e, Int.fract_add_intCast]

/-- The two-block set of the pencils `A x² + (q - m 2^L) x + c`: `x` is `11`-free and
`A x² + q x` is, mod `1`, `m` times an `11`-free real. -/
def MultJoint (m A q : ℤ) : Set ℝ :=
  {x | 0 ≤ x ∧ x < 1 ∧ FreeReal x ∧
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ FreeReal z ∧
      Int.fract ((m : ℝ) * z) = Int.fract ((A : ℝ) * x ^ 2 + q * x)}

/-- An `11`-free root in `[0, 1)` of `A x² + B x + C` lies in `MultJoint m A (m 2^L + B)` for
every integer `m` and every `L`; the witness is the tail `fract (2^L x)`. -/
theorem mem_multJoint_of_root {A B C : ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hroot : (A : ℝ) * x ^ 2 + B * x + C = 0) (hf : FreeReal x) (m : ℤ) (L : ℕ) :
    x ∈ MultJoint m A (m * 2 ^ L + B) := by
  refine ⟨hx0, hx1, hf, Int.fract ((2 : ℝ) ^ L * x), Int.fract_nonneg _, Int.fract_lt_one _,
    freeReal_fract_shift hx0 hf L, ?_⟩
  rw [fract_intCast_mul_fract]
  have h2 := fract_mul_of_root hroot (m * 2 ^ L)
  push_cast at h2 ⊢
  rw [← h2]
  congr 1
  ring

/-- The multiplier `1` gives lap 16's two-block set. -/
theorem multJoint_one (A q : ℤ) : MultJoint 1 A q = ShiftedJoint A q := by
  ext x
  constructor
  · rintro ⟨h0, h1, hf, z, hz0, hz1, hzf, he⟩
    refine ⟨h0, h1, hf, ?_⟩
    have e : Int.fract (((1 : ℤ) : ℝ) * z) = z := by
      push_cast
      rw [one_mul]
      exact Int.fract_eq_iff.2 ⟨hz0, hz1, 0, by simp⟩
    rw [← he, e]
    exact hzf
  · rintro ⟨h0, h1, hf, hf2⟩
    refine ⟨h0, h1, hf, _, Int.fract_nonneg _, Int.fract_lt_one _, hf2, ?_⟩
    push_cast
    rw [one_mul, Int.fract_fract]

/-! ## One-bit tails -/

/-- For `0 ≤ y < 1/2` the one-bit tail is `2y`. -/
theorem freeReal_two_mul {y : ℝ} (h0 : 0 ≤ y) (h : y < 1 / 2) (hf : FreeReal y) :
    FreeReal (2 * y) := by
  have h2 := freeReal_fract_shift h0 hf 1
  have e : Int.fract ((2 : ℝ) ^ 1 * y) = 2 * y := by
    rw [pow_one]
    exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, 0, by simp⟩
  rwa [e] at h2

/-- For `1/2 ≤ y < 1` the one-bit tail is `2y - 1`. -/
theorem freeReal_two_mul_sub_one {y : ℝ} (h : 1 / 2 ≤ y) (h1 : y < 1) (hf : FreeReal y) :
    FreeReal (2 * y - 1) := by
  have h2 := freeReal_fract_shift (by linarith) hf 1
  have e : Int.fract ((2 : ℝ) ^ 1 * y) = 2 * y - 1 := by
    rw [pow_one]
    exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  rwa [e] at h2

/-- An `11`-free real below `1/2` is at most `1/3`. -/
theorem le_third_of_lt_half {y : ℝ} (h0 : 0 ≤ y) (h : y < 1 / 2) (hf : FreeReal y) :
    y ≤ 1 / 3 := by
  have := le_two_thirds (by linarith) (freeReal_two_mul h0 h hf)
  linarith

/-- The tail of an irrational is irrational. -/
theorem irrational_fract_shift {x : ℝ} (hirr : Irrational x) (L : ℕ) :
    Irrational (Int.fract ((2 : ℝ) ^ L * x)) := by
  rintro ⟨r, hr⟩
  apply hirr
  refine ⟨(r + ⌊(2 : ℝ) ^ L * x⌋) / 2 ^ L, ?_⟩
  have h := Int.fract_add_floor ((2 : ℝ) ^ L * x)
  have hp : (2 : ℝ) ^ L ≠ 0 := by positivity
  push_cast
  rw [hr, h]
  exact mul_div_cancel_left₀ x hp

/-! ## The multiplier `3` -/

/-- Scaling induction: an irrational `z ∈ (0, 1/2)` cannot have `z` and `3z` both `11`-free.
Each step replaces `z` by `2z`, which is again below `1/2`. -/
theorem three_small : ∀ (n : ℕ) (z : ℝ), Irrational z → (1 / 2 : ℝ) ^ n ≤ z → z < 1 / 2 →
    FreeReal z → FreeReal (3 * z) → False
  | 0, z, _, hlo, hhi, _, _ => by
    norm_num at hlo
    linarith
  | n + 1, z, hirr, hlo, hhi, hf, hf3 => by
    have hpos : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    have hz0 : 0 ≤ z := by linarith
    have h13 : z ≤ 1 / 3 := le_third_of_lt_half hz0 hhi hf
    have hne3 : z ≠ 1 / 3 := fun h => hirr ⟨1 / 3, by rw [h]; push_cast; ring⟩
    have h3lt : 3 * z < 1 := by
      have : z < 1 / 3 := lt_of_le_of_ne h13 hne3
      linarith
    have h29 := le_two_thirds h3lt hf3
    have hf2 : FreeReal (2 * z) := freeReal_two_mul hz0 hhi hf
    have h16 : 2 * z ≤ 1 / 3 := le_third_of_lt_half (by linarith) (by linarith) hf2
    have hne6 : z ≠ 1 / 6 := fun h => hirr ⟨1 / 6, by rw [h]; push_cast; ring⟩
    have h6lt : z < 1 / 6 := lt_of_le_of_ne (by linarith) hne6
    have hf6 : FreeReal (3 * (2 * z)) := by
      have := freeReal_two_mul (by linarith) (show 3 * z < 1 / 2 by linarith) hf3
      have e : 2 * (3 * z) = 3 * (2 * z) := by ring
      rwa [e] at this
    have hirr2 : Irrational (2 * z) := by
      rintro ⟨r, hr⟩
      exact hirr ⟨r / 2, by push_cast; rw [hr]; ring⟩
    refine three_small n (2 * z) hirr2 ?_ (by linarith) hf2 hf6
    have e : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n * (1 / 2) := pow_succ _ _
    rw [e] at hlo
    linarith

/-- **The multiplier `3` isolates `K` up to rationals.**  If `z ∈ [0, 1)` is irrational and
`11`-free, then `fract (3z)` has an `11`. -/
@[blueprint (title := "For an irrational 11-free z in [0,1), frac(3z) is not 11-free")]
theorem not_free_three_mul {z : ℝ} (hirr : Irrational z) (h0 : 0 ≤ z) (h1 : z < 1)
    (hf : FreeReal z) : ¬ FreeReal (Int.fract (3 * z)) := by
  intro hf3
  by_cases hhalf : z < 1 / 2
  · have hz0 : 0 < z := lt_of_le_of_ne h0 (fun h => hirr ⟨0, by rw [← h]; simp⟩)
    have h13 : z ≤ 1 / 3 := le_third_of_lt_half h0 hhalf hf
    have hne3 : z ≠ 1 / 3 := fun h => hirr ⟨1 / 3, by rw [h]; push_cast; ring⟩
    have hlt : z < 1 / 3 := lt_of_le_of_ne h13 hne3
    have e : Int.fract (3 * z) = 3 * z :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, 0, by simp⟩
    rw [e] at hf3
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hz0 (show (1 / 2 : ℝ) < 1 by norm_num)
    exact three_small n z hirr hn.le hhalf hf hf3
  · rw [not_lt] at hhalf
    have h23 : z < 2 / 3 := lt_of_le_of_ne (le_two_thirds h1 hf)
      (fun h => hirr ⟨2 / 3, by rw [h]; push_cast; ring⟩)
    have hne2 : z ≠ 1 / 2 := fun h => hirr ⟨1 / 2, by rw [h]; push_cast; ring⟩
    have hgt : 1 / 2 < z := lt_of_le_of_ne hhalf (Ne.symm hne2)
    have e : Int.fract (3 * z) = 3 * z - 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [e] at hf3
    have h59 := le_two_thirds (by linarith) hf3
    -- the tails: `z' = 2z - 1` and `3z' = 2 (3z - 1) - 1`
    have hfz' : FreeReal (2 * z - 1) := freeReal_two_mul_sub_one hhalf h1 hf
    have hf3' : FreeReal (3 * (2 * z - 1)) := by
      have := freeReal_two_mul_sub_one (show 1 / 2 ≤ 3 * z - 1 by linarith) (by linarith) hf3
      have e' : 2 * (3 * z - 1) - 1 = 3 * (2 * z - 1) := by ring
      rwa [e'] at this
    have hirr' : Irrational (2 * z - 1) := by
      rintro ⟨r, hr⟩
      exact hirr ⟨(r + 1) / 2, by push_cast; rw [hr]; ring⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 * z - 1 by linarith)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    exact three_small n (2 * z - 1) hirr' hn.le (by linarith) hfz' hf3'

/-! ## The refuted form -/

/-- `1/3 = 0.010101…` is `11`-free. -/
theorem freeReal_one_third : FreeReal (1 / 3 : ℝ) := by
  intro n
  have e : (2 : ℝ) ^ (n + 2) * (1 / 3) = ((2 ^ (n + 2) : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e, Nat.floor_div_eq_div]
  have key : ∀ k : ℕ, 2 ^ (k + 2) % 12 = 4 ∨ 2 ^ (k + 2) % 12 = 8 := by
    intro k
    induction k with
    | zero => left; norm_num
    | succ k ih =>
      have e2 : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by ring
      rw [e2]
      omega
  have := key n
  generalize 2 ^ (n + 2) = N at this ⊢
  omega

/-- **Refuted (lap 16's statement to freeze).**  "`z` and `fract (3z)` both `11`-free forces
`z ∈ {0, 1/2}`" is false: `z = 1/3` has `3z = 1`.  The true form is `not_free_three_mul`
(irrational `z`); the rational solutions are `0`, `1/2`, `(2/3)/2^j` and `1/2 + (2/3)/2^j` for
`j ≥ 4` (not formalized). -/
theorem three_mul_naive_false :
    ¬ ∀ z : ℝ, 0 ≤ z → z < 1 → FreeReal z → FreeReal (Int.fract (3 * z)) → z = 0 ∨ z = 1 / 2 := by
  intro h
  have e : Int.fract (3 * (1 / 3 : ℝ)) = 0 := by norm_num
  have := h (1 / 3) (by norm_num) (by norm_num) freeReal_one_third (by rw [e]; exact freeReal_zero)
  norm_num at this

/-! ## The pencils `A x² + (q - 3·2^L) x + c` -/

/-- **Second block of the `3·2^L` pencils.**  An irrational `11`-free root in `[0, 1)` of
`A x² + (q - 3·2^L) x + c` has a second block `fract (A x² + q x)` with an `11`: it is `3` times
the tail `fract (2^L x)` mod `1`. -/
theorem threeShift_block_hit {A q c : ℤ} {L : ℕ} {x : ℝ} (hirr : Irrational x) (hx0 : 0 ≤ x)
    (hroot : (A : ℝ) * x ^ 2 + ((q : ℝ) - 3 * 2 ^ L) * x + c = 0) (hf : FreeReal x) :
    ¬ FreeReal (Int.fract ((A : ℝ) * x ^ 2 + q * x)) := by
  have hz := not_free_three_mul (irrational_fract_shift hirr L) (Int.fract_nonneg _)
    (Int.fract_lt_one _) (freeReal_fract_shift hx0 hf L)
  have e1 : Int.fract (3 * Int.fract ((2 : ℝ) ^ L * x)) = Int.fract (3 * ((2 : ℝ) ^ L * x)) := by
    have := fract_intCast_mul_fract 3 ((2 : ℝ) ^ L * x)
    push_cast at this
    exact this
  have e2 : 3 * ((2 : ℝ) ^ L * x) = ((A : ℝ) * x ^ 2 + q * x) + (c : ℝ) := by linarith
  rwa [e1, e2, Int.fract_add_intCast] at hz

/-! ## The top-gap mechanism, classified -/

/-- **Classification of the top-gap closures.**  The image of `(0, 2/3)` under
`x ↦ A x² + q x` lies in `[-1/3, 0)` exactly for `(A, q) = (1, -1)` and `(3, -2)`: the pencils of
`ShiftedPencil.succPencil_hit` and `ShiftedPencil.tangentPencil_hit`.  (Mod `1` the window
`[-1/3, 0)` is the top gap `[2/3, 1)` of `K`, by `ShiftedPencil.le_two_thirds`; `-1/3` itself is
attained only at the tangency `x = 1/3` of `(3, -2)`.) -/
@[blueprint (title := "Top-gap closures of shifted pencils: exactly (A,q) = (1,-1) and (3,-2)")]
theorem topGap_iff (A q : ℤ) :
    (∀ x : ℝ, 0 < x → x < 2 / 3 →
        -(1 / 3) ≤ (A : ℝ) * x ^ 2 + q * x ∧ (A : ℝ) * x ^ 2 + q * x < 0) ↔
      (A = 1 ∧ q = -1) ∨ (A = 3 ∧ q = -2) := by
  constructor
  · intro h
    obtain ⟨a1, b1⟩ := h (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨a2, b2⟩ := h (1 / 3) (by norm_num) (by norm_num)
    obtain ⟨a3, b3⟩ := h (3 / 5) (by norm_num) (by norm_num)
    have e1 : (-4 : ℤ) ≤ 3 * (A + 2 * q) := by
      have : ((-4 : ℤ) : ℝ) ≤ ((3 * (A + 2 * q) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e2 : A + 2 * q < 0 := by
      have : ((A + 2 * q : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e3 : (-3 : ℤ) ≤ A + 3 * q := by
      have : ((-3 : ℤ) : ℝ) ≤ ((A + 3 * q : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e4 : A + 3 * q < 0 := by
      have : ((A + 3 * q : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e5 : (-25 : ℤ) ≤ 3 * (9 * A + 15 * q) := by
      have : ((-25 : ℤ) : ℝ) ≤ ((3 * (9 * A + 15 * q) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have e6 : 9 * A + 15 * q < 0 := by
      have : ((9 * A + 15 * q : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx0 hx1
    · push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
    · push_cast
      constructor <;> nlinarith [sq_nonneg (x - 1 / 3)]

/-! ## The multiplier `11`

`Eleven.Good t`: `t` irrational in `[0, 1)` with `t` and `fract (11 t)` both `11`-free.  `Good` is
closed under the doubling map (`good_fract_two`) and lies in twelve intervals with endpoints in
`(1/66) ℤ` (`good_cases`).  The doubling map leaves those intervals except along `t ↦ 2t` next to
`0` (`small_aux`), a 3-cycle around `1/7` (`cycle3_aux`: `t ↦ 8t - 1` expands `|t - 1/7|`) and a
2-cycle next to `1/3` (`cycle2_aux`: `t ↦ 4t - 1` expands `1/3 - t`).  So `Good` is empty.  The
rational survivors are the tails `0`, `1/3`, `2/3`, `1/7`, `2/7`, `4/7`
(`11/7 = 1 + 4/7`, `11/3 = 3 + 2/3`). -/

namespace Eleven

/-- An irrational is not a rational. -/
theorem irr_ne {s : ℝ} (hirr : Irrational s) (q : ℚ) : s ≠ (q : ℝ) := fun h => hirr ⟨q, h.symm⟩

theorem irr_fract_two {t : ℝ} (hirr : Irrational t) : Irrational (Int.fract (2 * t)) := by
  rintro ⟨q, hq⟩
  refine hirr ⟨(q + ⌊2 * t⌋) / 2, ?_⟩
  have := Int.self_sub_floor (2 * t)
  push_cast
  linarith

theorem irr_fract_eleven {t : ℝ} (hirr : Irrational t) : Irrational (Int.fract (11 * t)) := by
  rintro ⟨q, hq⟩
  refine hirr ⟨(q + ⌊11 * t⌋) / 11, ?_⟩
  have := Int.self_sub_floor (11 * t)
  push_cast
  linarith

/-- An irrational `11`-free real in `[0, 1)` lies in `(0, 1/3) ∪ (1/2, 2/3)`. -/
theorem free_irr_cases {s : ℝ} (hirr : Irrational s) (h0 : 0 ≤ s) (h1 : s < 1)
    (hf : FreeReal s) : s < 1 / 3 ∨ (1 / 2 < s ∧ s < 2 / 3) := by
  have h23 := le_two_thirds h1 hf
  have hne23 : s ≠ 2 / 3 := by
    have := irr_ne hirr (2 / 3); push_cast at this; exact this
  have hne13 : s ≠ 1 / 3 := by
    have := irr_ne hirr (1 / 3); push_cast at this; exact this
  have hne12 : s ≠ 1 / 2 := by
    have := irr_ne hirr (1 / 2); push_cast at this; exact this
  by_cases hlt : s < 1 / 2
  · left
    have hfr : Int.fract ((2 : ℝ) ^ 1 * s) = 2 * s := by
      rw [pow_one]
      exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, 0, by simp⟩
    have hfree := freeReal_fract_shift h0 hf 1
    rw [hfr] at hfree
    have h2 := le_two_thirds (by linarith) hfree
    exact lt_of_le_of_ne (by linarith) hne13
  · right
    rw [not_lt] at hlt
    exact ⟨lt_of_le_of_ne hlt (Ne.symm hne12), lt_of_le_of_ne h23 hne23⟩

/-- `t` irrational in `[0, 1)` with `t` and `fract (11 t)` both `11`-free. -/
def Good (t : ℝ) : Prop :=
  Irrational t ∧ 0 ≤ t ∧ t < 1 ∧ FreeReal t ∧ FreeReal (Int.fract (11 * t))

/-- `Good` is closed under the doubling map. -/
theorem good_fract_two {t : ℝ} (hg : Good t) : Good (Int.fract (2 * t)) := by
  obtain ⟨hirr, h0, h1, hf, hf11⟩ := hg
  refine ⟨irr_fract_two hirr, Int.fract_nonneg _, Int.fract_lt_one _, ?_, ?_⟩
  · have := freeReal_fract_shift h0 hf 1
    rw [pow_one] at this
    exact this
  · have e1 : (11 : ℝ) * Int.fract (2 * t) = 22 * t - ((11 * ⌊2 * t⌋ : ℤ) : ℝ) := by
      have := Int.self_sub_floor (2 * t)
      push_cast
      linarith
    have e2 : (2 : ℝ) ^ 1 * Int.fract (11 * t) = 22 * t - ((2 * ⌊11 * t⌋ : ℤ) : ℝ) := by
      rw [pow_one]
      have := Int.self_sub_floor (11 * t)
      push_cast
      linarith
    rw [e1, Int.fract_sub_intCast]
    have := freeReal_fract_shift (Int.fract_nonneg _) hf11 1
    rw [e2, Int.fract_sub_intCast] at this
    exact this

theorem good_two_mul {t : ℝ} (hg : Good t) (h : t < 1 / 2) : Good (2 * t) := by
  have := good_fract_two hg
  have e : Int.fract (2 * t) = 2 * t :=
    Int.fract_eq_iff.2 ⟨by linarith [hg.2.1], by linarith, 0, by simp⟩
  rwa [e] at this

theorem good_two_mul_sub {t : ℝ} (hg : Good t) (h : 1 / 2 < t) : Good (2 * t - 1) := by
  have := good_fract_two hg
  have e : Int.fract (2 * t) = 2 * t - 1 :=
    Int.fract_eq_iff.2 ⟨by linarith, by linarith [hg.2.2.1], 1, by norm_num⟩
  rwa [e] at this

/-- The twelve intervals (endpoints in units of `1/66`) that contain every `Good` point. -/
def G1 (t : ℝ) : Prop :=
  (0 < t ∧ t < 2 / 66) ∨ (3 / 66 < t ∧ t < 4 / 66) ∨ (6 / 66 < t ∧ t < 8 / 66) ∨
  (9 / 66 < t ∧ t < 10 / 66) ∨ (12 / 66 < t ∧ t < 14 / 66) ∨ (15 / 66 < t ∧ t < 16 / 66) ∨
  (18 / 66 < t ∧ t < 20 / 66) ∨ (21 / 66 < t ∧ t < 22 / 66) ∨ (33 / 66 < t ∧ t < 34 / 66) ∨
  (36 / 66 < t ∧ t < 38 / 66) ∨ (39 / 66 < t ∧ t < 40 / 66) ∨ (42 / 66 < t ∧ t < 44 / 66)

theorem good_cases {t : ℝ} (hg : Good t) : G1 t := by
  obtain ⟨hirr, h0, h1, hf, hf11⟩ := hg
  have hF1 := free_irr_cases hirr h0 h1 hf
  have h23 := le_two_thirds h1 hf
  have hirr11 := irr_fract_eleven hirr
  have hu := free_irr_cases hirr11 (Int.fract_nonneg _) (Int.fract_lt_one _) hf11
  have hupos : 0 < Int.fract (11 * t) := by
    have hne := irr_ne hirr11 0
    push_cast at hne
    exact lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hne)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, j = ⌊11 * t⌋ := ⟨_, rfl⟩
  have hfr : Int.fract (11 * t) = 11 * t - j := by
    rw [hj]; exact (Int.self_sub_floor _).symm
  rw [hfr] at hu hupos
  have hj0 : 0 ≤ j := by rw [hj]; exact Int.floor_nonneg.2 (by linarith)
  have hj8 : j < 8 := by
    have : (j : ℝ) < 8 := by linarith
    exact_mod_cast this
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  have hjr : (j : ℝ) = 0 ∨ (j : ℝ) = 1 ∨ (j : ℝ) = 2 ∨ (j : ℝ) = 3 ∨ (j : ℝ) = 4 ∨
      (j : ℝ) = 5 ∨ (j : ℝ) = 6 ∨ (j : ℝ) = 7 := by
    rcases hjc with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  unfold G1
  rcases hjr with hjv | hjv | hjv | hjv | hjv | hjv | hjv | hjv <;>
  rcases hu with hu | ⟨hu, hu'⟩ <;>
  first
    | (exfalso; rcases hF1 with h | ⟨h, h'⟩ <;> linarith)
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith⟩)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith⟩))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith⟩)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨by linarith, by linarith⟩))))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨by linarith, by linarith⟩))))))))))

/-! ## Intervals the doubling map leaves -/

theorem dead_12_14 {t : ℝ} (hg : Good t) (ha : 12 / 66 < t) (hb : t < 14 / 66) : False := by
  have hg2 := good_two_mul hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem dead_15_16 {t : ℝ} (hg : Good t) (ha : 15 / 66 < t) (hb : t < 16 / 66) : False := by
  have hg2 := good_two_mul hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

theorem dead_39_40 {t : ℝ} (hg : Good t) (ha : 39 / 66 < t) (hb : t < 40 / 66) : False :=
  dead_12_14 (good_two_mul_sub hg (by linarith)) (by linarith) (by linarith)

theorem dead_6_8 {t : ℝ} (hg : Good t) (ha : 6 / 66 < t) (hb : t < 8 / 66) : False := by
  have hg2 := good_two_mul hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | linarith
    | exact dead_12_14 hg2 (by linarith) (by linarith)
    | exact dead_15_16 hg2 (by linarith) (by linarith)

theorem dead_3_4 {t : ℝ} (hg : Good t) (ha : 3 / 66 < t) (hb : t < 4 / 66) : False :=
  dead_6_8 (good_two_mul hg (by linarith)) (by linarith) (by linarith)

/-- Near `0` the doubling map is `t ↦ 2t`: no `Good` point below `2/66`. -/
theorem small_aux : ∀ (n : ℕ) (t : ℝ), Good t → (1 / 2 : ℝ) ^ n ≤ t → t < 2 / 66 → False
  | 0, t, _, h, hb => by norm_num at h; linarith
  | n + 1, t, hg, h, hb => by
    have hg2 := good_two_mul hg (by linarith)
    have h' : (1 / 2 : ℝ) ^ n ≤ 2 * t := by rw [pow_succ] at h; linarith
    rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact small_aux n _ hg2 h' h2
    · exact dead_3_4 hg2 h1 h2
    all_goals linarith

theorem dead_0_2 {t : ℝ} (hg : Good t) (hb : t < 2 / 66) : False := by
  have hne := irr_ne hg.1 0
  push_cast at hne
  have hpos : 0 < t := lt_of_le_of_ne hg.2.1 (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  exact small_aux n t hg hn.le hb

theorem dead_33_34 {t : ℝ} (hg : Good t) (ha : 33 / 66 < t) (hb : t < 34 / 66) : False :=
  dead_0_2 (good_two_mul_sub hg (by linarith)) (by linarith)

/-! ## The 3-cycle around `1/7` -/

theorem cycle3_step {t : ℝ} (hg : Good t) (ha : 9 / 66 < t) (hb : t < 10 / 66) :
    Good (8 * t - 1) ∧ 9 / 66 < 8 * t - 1 ∧ 8 * t - 1 < 10 / 66 := by
  have hg2 := good_two_mul hg (by linarith)
  have hg4 := good_two_mul hg2 (by linarith)
  have h4 : 36 / 66 < 2 * (2 * t) ∧ 2 * (2 * t) < 38 / 66 := by
    rcases good_cases hg4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
      | (exfalso; linarith)
      | exact ⟨by linarith, by linarith⟩
      | (exfalso; exact dead_39_40 hg4 (by linarith) (by linarith))
  have hg8 := good_two_mul_sub hg4 (by linarith)
  have e : 2 * (2 * (2 * t)) - 1 = 8 * t - 1 := by ring
  rw [e] at hg8
  refine ⟨hg8, ?_⟩
  rcases good_cases hg8 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | (exfalso; linarith)
    | exact ⟨by linarith, by linarith⟩
    | (exfalso; exact dead_6_8 hg8 (by linarith) (by linarith))

theorem cycle3_aux : ∀ (n : ℕ) (t : ℝ), Good t → 9 / 66 < t → t < 10 / 66 →
    (1 / 8 : ℝ) ^ n ≤ |t - 1 / 7| → False
  | 0, t, _, ha, hb, h => by
    have : |t - 1 / 7| < 1 := by rw [abs_lt]; constructor <;> linarith
    norm_num at h
    linarith
  | n + 1, t, hg, ha, hb, h => by
    obtain ⟨hg8, ha8, hb8⟩ := cycle3_step hg ha hb
    apply cycle3_aux n (8 * t - 1) hg8 ha8 hb8
    have e : 8 * t - 1 - 1 / 7 = 8 * (t - 1 / 7) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    rw [pow_succ] at h
    linarith

theorem dead_9_10 {t : ℝ} (hg : Good t) (ha : 9 / 66 < t) (hb : t < 10 / 66) : False := by
  have hne := irr_ne hg.1 (1 / 7)
  push_cast at hne
  have hpos : 0 < |t - 1 / 7| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 8 : ℝ) < 1 by norm_num)
  exact cycle3_aux n t hg ha hb hn.le

theorem dead_36_38 {t : ℝ} (hg : Good t) (ha : 36 / 66 < t) (hb : t < 38 / 66) : False := by
  have hg2 := good_two_mul_sub hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | linarith
    | exact dead_6_8 hg2 (by linarith) (by linarith)
    | exact dead_9_10 hg2 (by linarith) (by linarith)

theorem dead_18_20 {t : ℝ} (hg : Good t) (ha : 18 / 66 < t) (hb : t < 20 / 66) : False := by
  have hg2 := good_two_mul hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | linarith
    | exact dead_36_38 hg2 (by linarith) (by linarith)
    | exact dead_39_40 hg2 (by linarith) (by linarith)

/-! ## The 2-cycle next to `1/3` -/

theorem cycle2_step {t : ℝ} (hg : Good t) (ha : 21 / 66 < t) (hb : t < 22 / 66) :
    Good (4 * t - 1) ∧ 21 / 66 < 4 * t - 1 ∧ 4 * t - 1 < 22 / 66 := by
  have hg2 := good_two_mul hg (by linarith)
  have hg4 := good_two_mul_sub hg2 (by linarith)
  have e : 2 * (2 * t) - 1 = 4 * t - 1 := by ring
  rw [e] at hg4
  refine ⟨hg4, ?_⟩
  rcases good_cases hg4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | (exfalso; linarith)
    | exact ⟨by linarith, by linarith⟩
    | (exfalso; exact dead_18_20 hg4 (by linarith) (by linarith))

theorem cycle2_aux : ∀ (n : ℕ) (t : ℝ), Good t → 21 / 66 < t → t < 22 / 66 →
    (1 / 4 : ℝ) ^ n ≤ 1 / 3 - t → False
  | 0, t, _, ha, hb, h => by norm_num at h; linarith
  | n + 1, t, hg, ha, hb, h => by
    obtain ⟨hg4, ha4, hb4⟩ := cycle2_step hg ha hb
    apply cycle2_aux n (4 * t - 1) hg4 ha4 hb4
    rw [pow_succ] at h
    linarith

theorem dead_21_22 {t : ℝ} (hg : Good t) (ha : 21 / 66 < t) (hb : t < 22 / 66) : False := by
  have hpos : (0 : ℝ) < 1 / 3 - t := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 4 : ℝ) < 1 by norm_num)
  exact cycle2_aux n t hg ha hb hn.le

theorem dead_42_44 {t : ℝ} (hg : Good t) (ha : 42 / 66 < t) (hb : t < 44 / 66) : False := by
  have hg2 := good_two_mul_sub hg (by linarith)
  rcases good_cases hg2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  first
    | linarith
    | exact dead_18_20 hg2 (by linarith) (by linarith)
    | exact dead_21_22 hg2 (by linarith) (by linarith)

/-- No point is `Good`. -/
theorem not_good {t : ℝ} (hg : Good t) : False := by
  rcases good_cases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact dead_0_2 hg h2
  · exact dead_3_4 hg h1 h2
  · exact dead_6_8 hg h1 h2
  · exact dead_9_10 hg h1 h2
  · exact dead_12_14 hg h1 h2
  · exact dead_15_16 hg h1 h2
  · exact dead_18_20 hg h1 h2
  · exact dead_21_22 hg h1 h2
  · exact dead_33_34 hg h1 h2
  · exact dead_36_38 hg h1 h2
  · exact dead_39_40 hg h1 h2
  · exact dead_42_44 hg h1 h2

/-- **Eleven times an `11`-free irrational is not `11`-free.**  For irrational `z ∈ [0, 1)` with
no `11` in binary, `fract (11 z)` has an `11`. -/
theorem not_free_eleven_mul {z : ℝ} (hirr : Irrational z) (h0 : 0 ≤ z) (h1 : z < 1)
    (hf : FreeReal z) : ¬ FreeReal (Int.fract (11 * z)) :=
  fun h => not_good ⟨hirr, h0, h1, hf, h⟩

end Eleven

/-- **The multiplier `11` isolates `K` up to rationals.**  If `z ∈ [0, 1)` is irrational and
`11`-free, then `fract (11 z)` has an `11`. -/
@[blueprint (title := "For an irrational 11-free z in [0,1), frac(11 z) is not 11-free")]
theorem not_free_eleven_mul {z : ℝ} (hirr : Irrational z) (h0 : 0 ≤ z) (h1 : z < 1)
    (hf : FreeReal z) : ¬ FreeReal (Int.fract (11 * z)) :=
  Eleven.not_free_eleven_mul hirr h0 h1 hf

/-! ## The walls -/

/-- `m` isolates `K` up to rationals: no irrational `11`-free `z` has `fract (m z)` `11`-free. -/
def LinearIsolated (m : ℤ) : Prop :=
  ∀ z : ℝ, Irrational z → 0 ≤ z → z < 1 → FreeReal z → ¬ FreeReal (Int.fract ((m : ℝ) * z))

/-- The multiplier `3` isolates `K`. -/
theorem linearIsolated_three : LinearIsolated 3 := by
  intro z hirr h0 h1 hf
  have := not_free_three_mul hirr h0 h1 hf
  push_cast
  exact this

/-- The multiplier `11` isolates `K`. -/
theorem linearIsolated_eleven : LinearIsolated 11 := by
  intro z hirr h0 h1 hf
  have := not_free_eleven_mul hirr h0 h1 hf
  push_cast
  exact this

/-- There is an irrational `11`-free real in `[0, 1)` (the joint set is uncountable). -/
theorem exists_irrational_free : ∃ x : ℝ, Irrational x ∧ 0 ≤ x ∧ x < 1 ∧ FreeReal x := by
  by_contra h
  apply jointSet_not_countable
  refine (Set.countable_range (fun r : ℚ => (r : ℝ))).mono ?_
  intro x hx
  by_contra hirr
  exact h ⟨x, hirr, hx.1, hx.2.1, hx.2.2.1⟩

/-- **Degenerate case of `LinearIsolated`.**  The multiplier `1` does not isolate `K`: the
content of `LinearIsolated m` is in the carries of `m z`, absent at `m = 1`.  (Rests on
`TopGrow.cert` through `ShiftedPencil.jointSet_not_countable`.) -/
theorem not_linearIsolated_one : ¬ LinearIsolated 1 := by
  intro h
  obtain ⟨x, hirr, h0, h1, hf⟩ := exists_irrational_free
  apply h x hirr h0 h1 hf
  have e : Int.fract (((1 : ℤ) : ℝ) * x) = x := by
    push_cast
    rw [one_mul]
    exact Int.fract_eq_iff.2 ⟨h0, h1, 0, by simp⟩
  rw [e]
  exact hf

/-- **Proved node (which odd multipliers isolate `K`).**  Among the odd `3 ≤ m ≤ 129`, exactly `3`
and `11` isolate `K`.

Proved in lap 19: `MultiplierBlocks.linearIsolatedOnly`.  The direction `←` is
`linearIsolated_three`, `linearIsolated_eleven`; the direction `→` is a table of 62 witnesses
(`MultiplierBlocks.table_cert`), each a pair of `11`-free return blocks at one carry, through
`MultiplierBlocks.not_linearIsolated_of_blocks`.  The statement for every odd `m` is the node
`MultiplierBlocks.LinearIsolatedAll`.  Earlier evidence, kept for the record:
`experiments/ruler_zero/probe17_linear.js 129 40` counts, by an exact transducer (carry, last
digit of `z`, last digit of the product), the depth-`40` cells of `{z ∈ K : fract (m z) ∈ K}`:
`78` for `m = 3`, `43` for `m = 11`, and for every other odd `m ≤ 129` a count growing by at least
`1.196` per bit (the smallest: `m = 27`, `14270` cells).  Control `m = 1`: `fib 42` exactly.
Implies nothing for the ruler (an `11`-free quadratic irrational `x` has `3x` and `11x` not
`11`-free mod `1`, which bounds no count). -/
def LinearIsolatedOnly : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 129 → (LinearIsolated (m : ℤ) ↔ m = 3 ∨ m = 11)

/-- **Content locator for `MultiplierWall`.**  At the multiplier `1` the wall's statement is false:
`MultJoint 1 1 (-1) = {0}` (lap 16's borrow pencil). -/
theorem multJoint_one_one_neg_one : MultJoint 1 1 (-1) = {0} := by
  rw [multJoint_one, shiftedJoint_one_neg_one]

/-- **Degenerate case of `MultiplierWall` (`A = 0`).**  The linear two-block set `MultJoint 3 0 1`
has only rational points, by `not_free_three_mul`; so the wall is stated for `A ≠ 0`, where the
curvature of `A x² + q x` spreads the image over `fract (3 K)`. -/
theorem multJoint_three_linear {x : ℝ} (hx : x ∈ MultJoint 3 0 1) : ¬ Irrational x := by
  obtain ⟨h0, h1, hf, z, hz0, hz1, hzf, he⟩ := hx
  intro hirr
  have ex : Int.fract (((0 : ℤ) : ℝ) * x ^ 2 + ((1 : ℤ) : ℝ) * x) = x := by
    push_cast
    rw [zero_mul, zero_add, one_mul]
    exact Int.fract_eq_iff.2 ⟨h0, h1, 0, by simp⟩
  rw [ex] at he
  push_cast at he
  by_cases hzirr : Irrational z
  · exact not_free_three_mul hzirr hz0 hz1 hzf (by rw [he]; exact hf)
  · have hzr : z ∈ Set.range ((↑) : ℚ → ℝ) := by
      by_contra hc
      exact hzirr hc
    obtain ⟨r, hr⟩ := hzr
    apply hirr
    refine ⟨3 * r - ⌊3 * z⌋, ?_⟩
    have := Int.self_sub_floor (3 * z)
    push_cast
    rw [hr]
    linarith

/-- The linear two-block set `MultJoint 3 0 1` is countable. -/
theorem multJoint_three_linear_countable : (MultJoint 3 0 1).Countable := by
  refine (Set.countable_range (fun r : ℚ => (r : ℝ))).mono ?_
  intro x hx
  by_contra hirr
  exact multJoint_three_linear hx hirr

/-- **Open node (two-block wall at the multipliers `3`, `5`, `7`).**  In the box `0 < |A| ≤ 8`,
`|q| ≤ 10` no two-block set `MultJoint m A q`, `m ∈ {3, 5, 7}`, is countable, so the two-block
test closes no whole pencil `A x² + (q - m 2^L) x + c` (all `c`) of the box.

**Correction (lane E lap 20, recorded lap 21).**  An earlier version of this docstring said "two
blocks close no pencil of the box".  That is false for residue classes of `c`.  The set
`MultJoint m A q` lumps the phases `C/d` that the second block of a root of `d (A x² + B x) + C`
carries (`PhasePencil.shift_of_root_phase`, `PhasePencil.multJoint_three_eq`).  Inside the box,
the class `c ≡ 2 (mod 3)` of `(m, A, q) = (3, -3, 3)` is closed for every `L`
(`PhasePencil.three_box_pencil_hit`: phase `2/3`, top gap).  The statement below is about sets
and is not refuted.

Conjectured for the whole box.  Evidence: `experiments/ruler_zero/probe17_mult.js` and the
tables `experiments/ruler_zero/scan17/` (exact interval arithmetic; the target `fract (m K)` is
read by an automaton): for each of the `3 × 336` triples the covering cells away from `x = 0`
spread over a number of half-length prefixes that grows by a factor between `4.2` and `7.2` from
depth `28` to depth `40`; the smallest count at depth `40` is `231` (`m = 3`, `(1, 0)`), `193`
(`m = 5`, `(1, -1)`), `824` (`m = 7`, `(3, -2)`).  Control: with `m = 1` the same probe finds
`ShiftedPencil.shiftedJoint_one_neg_one` (no cell) and `shiftedJoint_three_neg_two` (three
half-prefixes) and no other closed pair.  A covering count is an upper bound, so this is evidence
and not a proof.  Would imply: nothing (it is the obstruction).  Its failure at some `(m, A, q)`
would close a whole pencil. -/
def MultiplierWall : Prop :=
  ∀ m A q : ℤ, (m = 3 ∨ m = 5 ∨ m = 7) → A ≠ 0 → |A| ≤ 8 → |q| ≤ 10 →
    ¬ (MultJoint m A q).Countable

end NormalNumbers.BorelClass.ShiftMultiplier
