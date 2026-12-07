/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Architect
import NormalNumbers.BorelClass.ShiftMultiplier
import NormalNumbers.BorelClass.GoldenDim

/-!
# Return blocks: which odd multipliers isolate `K`

Lane E, laps 18 and 19.  `K` is the set of `11`-free reals
in `[0, 1)` (`TopDimension.FreeReal`), and `ShiftMultiplier.LinearIsolated m` says that no irrational
`z ∈ K` has `fract (m z) ∈ K`.

**The mechanism.**  A *return block* for `m` at the carry `c` is a word `u` of `ℓ` bits with
`m u + c = c 2^ℓ + o`: multiplying the block by `m` with the carry `c` coming in from the right
puts out the word `o` and hands the same carry `c` on to the left.  If two different `11`-free
blocks with `11`-free outputs (all four with top bit `0`) return at one carry (`Blocks`), every
infinite concatenation `z` of them is `11`-free and so is `fract (m z)`, the concatenation of the
outputs (`pre_rel`, `mul_point`); the concatenations are uncountably many, so one is irrational:
`not_linearIsolated_of_blocks`.

**Results.**
* `linearIsolatedOnly`: among the odd `3 ≤ m ≤ 129` exactly `3` and `11` isolate `K`
  (`ShiftMultiplier.LinearIsolatedOnly` is a theorem).  The 62 witnesses are in `table`, checked by
  `decide +kernel` (`table_cert`).
* Uniform families: `not_linearIsolated_of_finite_witness` (some `11`-free `w > 0` has `m w`
  `11`-free: carry `0`), `not_linearIsolated_of_free` (`m` itself `11`-free), and
  `not_linearIsolated_mersenne` (`m = 2^k - 1`, `k ≥ 3`: carry `2`, blocks `2^k + 1`, `2^k + 2` of
  `2k - 1` bits, outputs `1`, `2^k`).
* The 2-adic obstruction: `not_free_mul_of_three_mod_four` (for `m ≡ 3 (mod 4)` no `11`-free
  `w > 0` has `m w` `11`-free), hence `Blocks.carry_pos`: every witness for such an `m` has a
  nonzero carry.  The real set has room where the 2-adic one is isolated only because the carry
  never ends.
* Pair recurrence: `pair_recurrence` and its digit form `recurrence_of_isolated`: if `m` isolates
  `K` and `x ≥ 0` is irrational, then `x` or `m x` shows `11` at infinitely many positions.
  Instances `three_recurrence`, `eleven_recurrence`, `sqrt_two_recurrence`.
* `linearIsolated_two_mul_iff`: a factor `2` does not matter, which is why the nodes speak of odd
  multipliers.
* Node `LinearIsolatedAll` (every odd `m ≥ 3`).

Probe: `experiments/ruler_zero/probe19_blocks.js 20001 26` finds a witness for every odd
`m ≤ 20001` other than `3` and `11` (block length at most `21`); the controls `3` and `11` fail.
-/

namespace NormalNumbers.BorelClass.MultiplierBlocks

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopDimension
open NormalNumbers.BorelClass.ShiftedPencil
open NormalNumbers.BorelClass.ShiftMultiplier

/-! ## Concatenating words with top bit `0` -/

/-- A free number followed by a free word of `b` bits whose top bit is `0` is free. -/
theorem free_concat_top {Z w b : ℕ} (hZ : Free Z) (hw : Free w) (hwb : w < 2 ^ (b - 1)) :
    Free (2 ^ b * Z + w) := by
  have hwb' : w < 2 ^ b :=
    lt_of_lt_of_le hwb (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le b 1))
  rw [free_iff_testBit] at hZ hw ⊢
  intro i ⟨h1, h2⟩
  rw [Nat.testBit_two_pow_mul_add Z hwb'] at h1 h2
  by_cases hi : i + 1 < b
  · have hib : i < b := by omega
    simp only [hi, hib, ite_true] at h1 h2
    exact hw i ⟨h1, h2⟩
  · by_cases hib : i < b
    · simp only [hib, ite_true] at h1
      have e : i = b - 1 := by omega
      rw [e, Nat.testBit_lt_two_pow hwb] at h1
      exact Bool.false_ne_true h1
    · simp only [hi, hib, ite_false] at h1 h2
      have e : i + 1 - b = (i - b) + 1 := by omega
      rw [e] at h2
      exact hZ (i - b) ⟨h1, h2⟩

/-- The prefix after `k` blocks of `ℓ` bits, the `j`-th block being `w (a j)`. -/
def pre (ℓ : ℕ) (w : Bool → ℕ) (a : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ ℓ * pre ℓ w a k + w (a k)

theorem word_lt {ℓ : ℕ} {w : Bool → ℕ} (hw : ∀ b, w b < 2 ^ (ℓ - 1)) (b : Bool) : w b < 2 ^ ℓ :=
  lt_of_lt_of_le (hw b) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ℓ 1))

theorem pre_free {ℓ : ℕ} {w : Bool → ℕ} (hw : ∀ b, w b < 2 ^ (ℓ - 1)) (hf : ∀ b, Free (w b))
    (a : ℕ → Bool) : ∀ k, Free (pre ℓ w a k)
  | 0 => show Free 0 by decide
  | k + 1 => free_concat_top (pre_free hw hf a k) (hf _) (hw _)

theorem depth_mono {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : StrictMono fun k : ℕ => ℓ * k :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h hℓ

theorem pre_nest {ℓ : ℕ} {w : Bool → ℕ} (hw : ∀ b, w b < 2 ^ (ℓ - 1)) (a : ℕ → Bool) (k : ℕ) :
    pre ℓ w a (k + 1) / 2 ^ (ℓ * (k + 1) - ℓ * k) = pre ℓ w a k := by
  rw [show ℓ * (k + 1) - ℓ * k = ℓ by rw [Nat.mul_succ]; omega]
  show (2 ^ ℓ * pre ℓ w a k + w (a k)) / 2 ^ ℓ = pre ℓ w a k
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (word_lt hw _), add_zero]

/-- **The carry relation telescopes over blocks.**  If every block returns at the carry `c`, so
does every concatenation. -/
theorem pre_rel {m ℓ c : ℕ} {u o : Bool → ℕ} (h : ∀ b, m * u b + c = c * 2 ^ ℓ + o b)
    (a : ℕ → Bool) : ∀ k, m * pre ℓ u a k + c = c * 2 ^ (ℓ * k) + pre ℓ o a k
  | 0 => by simp [pre]
  | k + 1 => by
    have ih := pre_rel h a k
    have hb := h (a k)
    have e : 2 ^ (ℓ * (k + 1)) = 2 ^ ℓ * 2 ^ (ℓ * k) := by rw [Nat.mul_succ, pow_add, mul_comm]
    rw [e]
    calc m * (2 ^ ℓ * pre ℓ u a k + u (a k)) + c
        = 2 ^ ℓ * (m * pre ℓ u a k) + (m * u (a k) + c) := by ring
      _ = 2 ^ ℓ * (m * pre ℓ u a k) + (c * 2 ^ ℓ + o (a k)) := by rw [hb]
      _ = 2 ^ ℓ * (m * pre ℓ u a k + c) + o (a k) := by ring
      _ = 2 ^ ℓ * (c * 2 ^ (ℓ * k) + pre ℓ o a k) + o (a k) := by rw [ih]
      _ = c * (2 ^ ℓ * 2 ^ (ℓ * k)) + (2 ^ ℓ * pre ℓ o a k + o (a k)) := by ring

/-- Different choice sequences have different prefixes. -/
theorem pre_inj {ℓ : ℕ} {w : Bool → ℕ} (hne : w false ≠ w true) {a a' : ℕ → Bool}
    (h : ∀ k, pre ℓ w a k = pre ℓ w a' k) : a = a' := by
  funext k
  have h1 := h (k + 1)
  change 2 ^ ℓ * pre ℓ w a k + w (a k) = 2 ^ ℓ * pre ℓ w a' k + w (a' k) at h1
  rw [h k] at h1
  have hw : w (a k) = w (a' k) := Nat.add_left_cancel h1
  have key : ∀ p q : Bool, w p = w q → p = q := by
    intro p q hpq
    cases p <;> cases q
    · rfl
    · exact absurd hpq hne
    · exact absurd hpq.symm hne
    · rfl
  exact key _ _ hw

/-- The point whose expansion is the concatenation of the blocks `w (a 0), w (a 1), …`. -/
theorem exists_point {ℓ : ℕ} {w : Bool → ℕ} (hℓ : 1 ≤ ℓ) (hw : ∀ b, w b < 2 ^ (ℓ - 1))
    (hf : ∀ b, Free (w b)) (a : ℕ → Bool) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ (∀ k, ⌊(2 : ℝ) ^ (ℓ * k) * z⌋₊ = pre ℓ w a k) ∧ FreeReal z := by
  obtain ⟨z, h0, hfl, hfr⟩ :
      ∃ z : ℝ, 0 ≤ z ∧ (∀ k, ⌊(2 : ℝ) ^ (ℓ * k) * z⌋₊ = pre ℓ w a k) ∧ FreeReal z :=
    GoldenDim.nested_point (depth_mono hℓ) (pre_free hw hf a) (pre_nest hw a)
  refine ⟨z, h0, ?_, hfl, hfr⟩
  have h := hfl 0
  simp only [mul_zero, pow_zero, one_mul] at h
  exact Nat.floor_eq_zero.mp (h.trans rfl)

/-- **The product of a concatenation.**  If `z` is the concatenation of the blocks and `y` of
their outputs, then `m z = c + y`. -/
theorem mul_point {m ℓ c : ℕ} {u o : Bool → ℕ} (hℓ : 1 ≤ ℓ)
    (hrel : ∀ b, m * u b + c = c * 2 ^ ℓ + o b) (a : ℕ → Bool) {z y : ℝ} (hz0 : 0 ≤ z)
    (hy0 : 0 ≤ y) (hz : ∀ k, ⌊(2 : ℝ) ^ (ℓ * k) * z⌋₊ = pre ℓ u a k)
    (hy : ∀ k, ⌊(2 : ℝ) ^ (ℓ * k) * y⌋₊ = pre ℓ o a k) : (m : ℝ) * z = c + y := by
  by_contra hne
  have hpos : 0 < |(m : ℝ) * z - c - y| := abs_pos.mpr (fun h => hne (by linarith))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((m : ℝ) + c + 1) / |(m : ℝ) * z - c - y| < 2 ^ k :=
    pow_unbounded_of_one_lt _ (by norm_num)
  have hD : (2 : ℝ) ^ k ≤ 2 ^ (ℓ * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left k hℓ)
  have hDpos : (0 : ℝ) < 2 ^ (ℓ * k) := by positivity
  have hzl : (pre ℓ u a k : ℝ) ≤ 2 ^ (ℓ * k) * z := by
    rw [← hz k]; exact Nat.floor_le (by positivity)
  have hzu : 2 ^ (ℓ * k) * z < (pre ℓ u a k : ℝ) + 1 := by
    rw [← hz k]; exact Nat.lt_floor_add_one _
  have hyl : (pre ℓ o a k : ℝ) ≤ 2 ^ (ℓ * k) * y := by
    rw [← hy k]; exact Nat.floor_le (by positivity)
  have hyu : 2 ^ (ℓ * k) * y < (pre ℓ o a k : ℝ) + 1 := by
    rw [← hy k]; exact Nat.lt_floor_add_one _
  have hr : (m : ℝ) * pre ℓ u a k + c = c * 2 ^ (ℓ * k) + pre ℓ o a k := by
    exact_mod_cast pre_rel hrel a k
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 := mul_le_mul_of_nonneg_left hzl hm0
  have h2 := mul_le_mul_of_nonneg_left hzu.le hm0
  generalize (2 : ℝ) ^ (ℓ * k) = D at *
  generalize (pre ℓ u a k : ℝ) = P at *
  generalize (pre ℓ o a k : ℝ) = O at *
  have e : D * ((m : ℝ) * z - c - y) = m * (D * z) - c * D - D * y := by ring
  have habs : D * |(m : ℝ) * z - c - y| < m + c + 1 := by
    rw [← abs_of_pos hDpos, ← abs_mul, e, abs_lt]
    constructor <;> linarith
  have hk' := (div_lt_iff₀ hpos).mp hk
  have := mul_le_mul_of_nonneg_right hD hpos.le
  linarith

/-! ## Two return blocks at one carry -/

/-- **Two return blocks at one carry.**  `u false ≠ u true` are `11`-free words of `ℓ` bits with
top bit `0`; multiplying either by `m` with the carry `c` coming in puts out an `11`-free word
`o` with top bit `0` and hands the carry `c` on: `m u + c = c 2^ℓ + o`. -/
structure Blocks (m ℓ c : ℕ) (u o : Bool → ℕ) : Prop where
  pos : 1 ≤ ℓ
  u_lt : ∀ b, u b < 2 ^ (ℓ - 1)
  o_lt : ∀ b, o b < 2 ^ (ℓ - 1)
  u_free : ∀ b, Free (u b)
  o_free : ∀ b, Free (o b)
  rel : ∀ b, m * u b + c = c * 2 ^ ℓ + o b
  ne : u false ≠ u true

/-- Cantor's diagonal: the choice sequences are uncountable. -/
theorem not_countable_paths : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have := congrFun hn n
  cases h' : f n n <;> simp [h'] at this

/-- **Two return blocks at one carry give an irrational `z ∈ K` with `fract (m z) ∈ K`.** -/
@[blueprint (title := "Two return blocks at one carry: m does not isolate K")]
theorem not_linearIsolated_of_blocks {m ℓ c : ℕ} {u o : Bool → ℕ} (h : Blocks m ℓ c u o) :
    ¬ LinearIsolated (m : ℤ) := by
  intro hiso
  choose zf hz0 hz1 hzfl hzfr using fun a => exists_point h.pos h.u_lt h.u_free a
  choose yf hy0 hy1 hyfl hyfr using fun a => exists_point h.pos h.o_lt h.o_free a
  have hinj : Function.Injective zf := by
    intro a a' he
    apply pre_inj h.ne
    intro k
    rw [← hzfl a k, ← hzfl a' k, he]
  have hrat : ∀ a, zf a ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro a
    by_contra hirr
    apply hiso (zf a) hirr (hz0 a) (hz1 a) (hzfr a)
    have e : Int.fract (((m : ℤ) : ℝ) * zf a) = yf a := by
      rw [Int.fract_eq_iff]
      refine ⟨hy0 a, hy1 a, c, ?_⟩
      have := mul_point h.pos h.rel a (hz0 a) (hy0 a) (hzfl a) (hyfl a)
      push_cast
      linarith
    rw [e]
    exact hyfr a
  apply not_countable_paths
  have hc : (zf ⁻¹' Set.range ((↑) : ℚ → ℝ)).Countable :=
    (Set.countable_range _).preimage_of_injOn hinj.injOn
  have hu : (Set.univ : Set (ℕ → Bool)) ⊆ zf ⁻¹' Set.range ((↑) : ℚ → ℝ) := fun a _ => hrat a
  exact Set.countable_univ_iff.mp (hc.mono hu)

/-! ## The witness table for odd `m ≤ 129` -/

/-- Boolean check of one return block. -/
def blockOK (m ℓ c u : ℕ) : Bool :=
  decide (u < 2 ^ (ℓ - 1)) && decide (Free u) && decide (c * 2 ^ ℓ ≤ m * u + c) &&
    decide (m * u + c - c * 2 ^ ℓ < 2 ^ (ℓ - 1)) && decide (Free (m * u + c - c * 2 ^ ℓ))

/-- Boolean check of a witness: length `ℓ`, carry `c`, blocks `u₁ ≠ u₂`. -/
def witOK (m ℓ c u₁ u₂ : ℕ) : Bool :=
  decide (1 ≤ ℓ) && decide (u₁ ≠ u₂) && blockOK m ℓ c u₁ && blockOK m ℓ c u₂

theorem blocks_of_witOK {m ℓ c u₁ u₂ : ℕ} (h : witOK m ℓ c u₁ u₂ = true) :
    Blocks m ℓ c (fun b => cond b u₂ u₁)
      (fun b => cond b (m * u₂ + c - c * 2 ^ ℓ) (m * u₁ + c - c * 2 ^ ℓ)) := by
  simp only [witOK, blockOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hℓ, hne⟩, ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := h
  refine ⟨hℓ, ?_, ?_, ?_, ?_, ?_, hne⟩
  · rintro (_ | _)
    · exact a1
    · exact b1
  · rintro (_ | _)
    · exact a4
    · exact b4
  · rintro (_ | _)
    · exact a2
    · exact b2
  · rintro (_ | _)
    · exact a5
    · exact b5
  · rintro (_ | _)
    · exact (Nat.add_sub_cancel' a3).symm
    · exact (Nat.add_sub_cancel' b3).symm

/-- Witnesses `(m, ℓ, c, u₁, u₂)` for every odd `5 ≤ m ≤ 129` other than `11`
(`experiments/ruler_zero/probe18_blocks.js 129 22`: the first witness in the order length, carry,
block). -/
def table : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(5, 4, 0, 0, 1), (7, 5, 2, 9, 10), (9, 5, 0, 0, 1), (13, 6, 4, 20, 21), (15, 7, 2, 17, 18),
    (17, 6, 0, 0, 1), (19, 6, 6, 20, 21), (21, 6, 0, 0, 1), (23, 7, 3, 17, 18),
    (25, 7, 8, 41, 42), (27, 13, 2, 645, 650), (29, 9, 0, 0, 5), (31, 7, 10, 41, 42),
    (33, 7, 0, 0, 1), (35, 8, 10, 73, 74), (37, 7, 0, 0, 1), (39, 8, 11, 73, 74),
    (41, 7, 0, 0, 1), (43, 8, 14, 84, 85), (45, 10, 3, 69, 74), (47, 8, 3, 17, 18),
    (49, 8, 13, 68, 69), (51, 12, 2, 161, 162), (53, 9, 15, 145, 146), (55, 10, 18, 336, 341),
    (57, 9, 4, 36, 37), (59, 8, 2, 9, 10), (61, 10, 20, 336, 341), (63, 8, 18, 73, 74),
    (65, 8, 0, 0, 1), (67, 8, 21, 80, 81), (69, 8, 0, 0, 1), (71, 9, 5, 36, 37),
    (73, 8, 0, 0, 1), (75, 9, 6, 41, 42), (77, 15, 0, 0, 133), (79, 9, 26, 169, 170),
    (81, 8, 0, 0, 1), (83, 11, 6, 148, 149), (85, 8, 0, 0, 1), (87, 11, 6, 148, 149),
    (89, 9, 7, 41, 42), (91, 10, 13, 148, 149), (93, 11, 3, 69, 73), (95, 9, 6, 33, 34),
    (97, 9, 32, 169, 170), (99, 10, 7, 73, 74), (101, 11, 8, 165, 168), (103, 9, 34, 169, 170),
    (105, 10, 28, 273, 276), (107, 10, 15, 145, 146), (109, 9, 7, 33, 34),
    (111, 14, 2, 337, 338), (113, 9, 32, 145, 146), (115, 9, 38, 169, 170), (117, 11, 0, 0, 5),
    (119, 11, 17, 293, 297), (121, 9, 40, 169, 170), (123, 13, 33, 2208, 2217),
    (125, 9, 8, 33, 34), (127, 9, 42, 169, 170), (129, 9, 0, 0, 1)]

/-- The table covers every odd `5 ≤ m ≤ 129` other than `11`, and every entry passes the check. -/
theorem table_cert : ∀ m ∈ List.range 130, m % 2 = 1 → 5 ≤ m → m ≠ 11 →
    ∃ t ∈ table, t.1 = m ∧ witOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true := by
  decide +kernel

/-- **Degenerate case of the check.**  `3` and `11` have no witness of length `ℓ ≤ 6` at any
carry `c < 11`, as `linearIsolated_three` and `linearIsolated_eleven` require (the check is not
vacuously passable). -/
theorem table_control : ∀ ℓ ∈ List.range 7, ∀ c ∈ List.range 11, ∀ u₁ ∈ List.range (2 ^ (ℓ - 1)),
    ∀ u₂ ∈ List.range (2 ^ (ℓ - 1)), witOK 3 ℓ c u₁ u₂ = false ∧ witOK 11 ℓ c u₁ u₂ = false := by
  decide +kernel

/-- Every odd `5 ≤ m ≤ 129` other than `11` does not isolate `K`. -/
theorem not_linearIsolated_of_table {m : ℕ} (hodd : m % 2 = 1) (h5 : 5 ≤ m) (h129 : m ≤ 129)
    (h11 : m ≠ 11) : ¬ LinearIsolated (m : ℤ) := by
  obtain ⟨t, -, rfl, hw⟩ := table_cert m (List.mem_range.mpr (by omega)) hodd h5 h11
  exact not_linearIsolated_of_blocks (blocks_of_witOK hw)

/-- **`ShiftMultiplier.LinearIsolatedOnly` is a theorem**: among the odd `3 ≤ m ≤ 129`, exactly
`3` and `11` isolate `K` up to rationals. -/
@[blueprint (title := "Among odd 3 <= m <= 129 exactly 3 and 11 isolate the 11-free set")]
theorem linearIsolatedOnly : LinearIsolatedOnly := by
  intro m hodd h3 h129
  constructor
  · intro hiso
    by_contra hne
    rw [not_or] at hne
    have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
    exact not_linearIsolated_of_table hm (by omega) h129 hne.2 hiso
  · rintro (rfl | rfl)
    · exact_mod_cast linearIsolated_three
    · exact_mod_cast linearIsolated_eleven

/-! ## Uniform families -/

/-- **Carry `0`.**  If some `11`-free `w > 0` has `m w` `11`-free, then `m` does not isolate `K`:
the blocks are `0` and `w`. -/
theorem not_linearIsolated_of_finite_witness {m w : ℕ} (hw : 0 < w) (hf : Free w)
    (hmf : Free (m * w)) : ¬ LinearIsolated (m : ℤ) := by
  have hbig : m * w + w < 2 ^ (m * w + w + 1 - 1) := by
    rw [Nat.add_sub_cancel]; exact Nat.lt_two_pow_self
  refine not_linearIsolated_of_blocks (ℓ := m * w + w + 1) (c := 0)
    (u := fun b => cond b w 0) (o := fun b => cond b (m * w) 0) ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact lt_of_le_of_lt (Nat.zero_le _) hbig
    · exact lt_of_le_of_lt (Nat.le_add_left _ _) hbig
  · rintro (_ | _)
    · exact lt_of_le_of_lt (Nat.zero_le _) hbig
    · exact lt_of_le_of_lt (Nat.le_add_right _ _) hbig
  · rintro (_ | _)
    · exact (by decide : Free 0)
    · exact hf
  · rintro (_ | _)
    · exact (by decide : Free 0)
    · exact hmf
  · rintro (_ | _) <;> simp
  · exact fun h => absurd h.symm (Nat.pos_iff_ne_zero.mp hw)

/-- **An `11`-free multiplier does not isolate `K`.** -/
theorem not_linearIsolated_of_free {m : ℕ} (hf : Free m) : ¬ LinearIsolated (m : ℤ) :=
  not_linearIsolated_of_finite_witness (w := 1) Nat.one_pos (by decide) (by rwa [mul_one])

/-- **The multipliers `2^k - 1`, `k ≥ 3`, do not isolate `K`.**  Carry `2`, blocks `2^k + 1` and
`2^k + 2` of `2k - 1` bits, outputs `1` and `2^k`:
`(2^k - 1)(2^k + 1) + 2 = 2·2^(2k-1) + 1`.  (For `k = 2` the multiplier is `3`, which isolates.) -/
theorem not_linearIsolated_mersenne {k : ℕ} (hk : 3 ≤ k) :
    ¬ LinearIsolated ((2 ^ k - 1 : ℕ) : ℤ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have h8 : 8 * 2 ^ j = 2 ^ (j + 3) := by rw [pow_add]; ring
  have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hhalf : 2 ^ (2 * (j + 3) - 1 - 1) = 2 ^ (j + 3) * (2 * 2 ^ j) := by
    rw [show 2 * (j + 3) - 1 - 1 = (j + 3) + (1 + j) by omega, pow_add, pow_add 2 1 j, pow_one]
  have hsmall : 2 ^ (j + 3) + 2 < 2 ^ (2 * (j + 3) - 1 - 1) := by
    rw [hhalf]; nlinarith
  have hfull : 2 * 2 ^ (2 * (j + 3) - 1) = 2 ^ (j + 3) * 2 ^ (j + 3) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (j + 3) = Q + 1 := ⟨2 ^ (j + 3) - 1, by omega⟩
  have hw1 : (1 : ℕ) < 2 ^ (j + 3 - 1) := by
    rw [show j + 3 - 1 = j + 2 by omega, pow_add]; omega
  have hw2 : (2 : ℕ) < 2 ^ (j + 3 - 1) := by
    rw [show j + 3 - 1 = j + 2 by omega, pow_add]; omega
  have hw0 : (0 : ℕ) < 2 ^ (j + 3 - 1) := by positivity
  have f1 : Free (2 ^ (j + 3) + 1) := by
    simpa using free_concat_top (Z := 1) (w := 1) (b := j + 3) (by decide) (by decide) hw1
  have f2 : Free (2 ^ (j + 3) + 2) := by
    simpa using free_concat_top (Z := 1) (w := 2) (b := j + 3) (by decide) (by decide) hw2
  have f0 : Free (2 ^ (j + 3)) := by
    simpa using free_concat_top (Z := 1) (w := 0) (b := j + 3) (by decide) (by decide) hw0
  refine not_linearIsolated_of_blocks (ℓ := 2 * (j + 3) - 1) (c := 2)
    (u := fun b => cond b (2 ^ (j + 3) + 2) (2 ^ (j + 3) + 1))
    (o := fun b => cond b (2 ^ (j + 3)) 1) ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _)
    · exact lt_trans (show 2 ^ (j + 3) + 1 < 2 ^ (j + 3) + 2 by omega) hsmall
    · exact hsmall
  · rintro (_ | _)
    · exact lt_trans (show 1 < 2 ^ (j + 3) + 2 by omega) hsmall
    · exact lt_trans (show 2 ^ (j + 3) < 2 ^ (j + 3) + 2 by omega) hsmall
  · rintro (_ | _)
    · exact f1
    · exact f2
  · rintro (_ | _)
    · exact (by decide : Free 1)
    · exact f0
  · rintro (_ | _)
    · show (2 ^ (j + 3) - 1) * (2 ^ (j + 3) + 1) + 2 = 2 * 2 ^ (2 * (j + 3) - 1) + 1
      rw [mul_comm 2 (2 ^ (2 * (j + 3) - 1)), mul_comm _ 2, hfull, hQ, Nat.add_sub_cancel]
      ring
    · show (2 ^ (j + 3) - 1) * (2 ^ (j + 3) + 2) + 2
          = 2 * 2 ^ (2 * (j + 3) - 1) + 2 ^ (j + 3)
      rw [mul_comm 2 (2 ^ (2 * (j + 3) - 1)), mul_comm _ 2, hfull, hQ, Nat.add_sub_cancel]
      ring
  · show 2 ^ (j + 3) + 1 ≠ 2 ^ (j + 3) + 2
    omega

/-! ## The 2-adic obstruction -/

/-- **No finite witness for `m ≡ 3 (mod 4)`.**  If `w > 0` is `11`-free then `m w` is not: the odd
part of `w` is `1 (mod 4)`, so the odd part of `m w` is `3 (mod 4)`. -/
theorem not_free_mul_of_three_mod_four {m : ℕ} (hm : m % 4 = 3) :
    ∀ w : ℕ, 0 < w → Free w → ¬ Free (m * w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hpos hf hmw
    rcases Nat.even_or_odd w with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hv' : w = 2 * v := by omega
      subst hv'
      have h1 : Free v := by
        have := hf.div 1
        rwa [pow_one, Nat.mul_div_cancel_left v (by norm_num : 0 < 2)] at this
      have h2 : Free (m * v) := by
        have := hmw.div 1
        rwa [pow_one, show m * (2 * v) = 2 * (m * v) by ring,
          Nat.mul_div_cancel_left (m * v) (by norm_num : 0 < 2)] at this
      exact ih v (by omega) (by omega) h1 h2
    · have h1 := hf.mod_four_ne
      have h3 : (m * w) % 4 = 3 := by
        have hw1 : w % 4 = 1 := by omega
        rw [Nat.mul_mod, hm, hw1]
      exact hmw.mod_four_ne h3

/-- **A witness for `m ≡ 3 (mod 4)` has a nonzero carry.** -/
theorem Blocks.carry_pos {m ℓ c : ℕ} {u o : Bool → ℕ} (h : Blocks m ℓ c u o) (hm : m % 4 = 3) :
    0 < c := by
  by_contra hc
  have hc0 : c = 0 := by omega
  subst hc0
  have key : ∀ b, u b = 0 := by
    intro b
    by_contra hb
    have hr := h.rel b
    simp only [add_zero, zero_mul, zero_add] at hr
    exact not_free_mul_of_three_mod_four hm (u b) (Nat.pos_of_ne_zero hb) (h.u_free b)
      (hr ▸ h.o_free b)
  exact h.ne ((key false).trans (key true).symm)

/-! ## Pair recurrence -/

/-- Some tail of the binary expansion of `x` has no `11`. -/
def EventuallyFree (x : ℝ) : Prop := ∃ L : ℕ, FreeReal (Int.fract ((2 : ℝ) ^ L * x))

/-- Digits of a tail are digits of the number. -/
theorem floor_tail_mod_four {x : ℝ} (hx0 : 0 ≤ x) (L n : ℕ) :
    ⌊(2 : ℝ) ^ (n + 2) * Int.fract ((2 : ℝ) ^ L * x)⌋₊ % 4
      = ⌊(2 : ℝ) ^ (n + L + 2) * x⌋₊ % 4 := by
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
  generalize ⌊(2 : ℝ) ^ (n + L + 2) * x⌋₊ = N at hle ⊢
  omega

/-- `EventuallyFree` in digits: from some position on, no `11`. -/
theorem eventuallyFree_iff {x : ℝ} (hx0 : 0 ≤ x) :
    EventuallyFree x ↔ ∃ N : ℕ, ∀ n, N ≤ n → ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3 := by
  constructor
  · rintro ⟨L, h⟩
    refine ⟨L, fun n hn => ?_⟩
    have := h (n - L)
    rw [floor_tail_mod_four hx0, Nat.sub_add_cancel hn] at this
    exact this
  · rintro ⟨N, h⟩
    refine ⟨N, fun n => ?_⟩
    rw [floor_tail_mod_four hx0]
    exact h (n + N) (Nat.le_add_left N n)

/-- Not eventually `11`-free: `11` at infinitely many positions. -/
theorem not_eventuallyFree_iff {x : ℝ} (hx0 : 0 ≤ x) :
    ¬ EventuallyFree x ↔ ∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3 := by
  rw [eventuallyFree_iff hx0]
  constructor
  · intro h N
    by_contra hN
    exact h ⟨N, fun n hn h3 => hN ⟨n, hn, h3⟩⟩
  · rintro h ⟨N, hN⟩
    obtain ⟨n, hn, h3⟩ := h N
    exact hN n hn h3

/-- A later tail of an `11`-free tail is `11`-free. -/
theorem tail_free_of_le {x : ℝ} {L L' : ℕ} (hle : L ≤ L')
    (h : FreeReal (Int.fract ((2 : ℝ) ^ L * x))) : FreeReal (Int.fract ((2 : ℝ) ^ L' * x)) := by
  have h1 := freeReal_fract_shift (Int.fract_nonneg _) h (L' - L)
  have e := fract_intCast_mul_fract ((2 : ℤ) ^ (L' - L)) ((2 : ℝ) ^ L * x)
  push_cast at e
  rw [e, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at h1
  exact h1

/-- **Pair recurrence.**  If `m` isolates `K` and `x` is irrational, then `x` and `m x` are not
both eventually `11`-free. -/
@[blueprint (title := "If m isolates K, an irrational x and m x are not both eventually 11-free")]
theorem pair_recurrence {m : ℤ} (hm : LinearIsolated m) {x : ℝ} (hirr : Irrational x) :
    ¬ (EventuallyFree x ∧ EventuallyFree ((m : ℝ) * x)) := by
  rintro ⟨⟨L₁, h1⟩, ⟨L₂, h2⟩⟩
  have hz := tail_free_of_le (le_max_left L₁ L₂) h1
  have hy := tail_free_of_le (le_max_right L₁ L₂) h2
  generalize max L₁ L₂ = L at hz hy
  apply hm (Int.fract ((2 : ℝ) ^ L * x)) (irrational_fract_shift hirr L) (Int.fract_nonneg _)
    (Int.fract_lt_one _) hz
  rw [fract_intCast_mul_fract]
  rwa [show (m : ℝ) * ((2 : ℝ) ^ L * x) = (2 : ℝ) ^ L * ((m : ℝ) * x) by ring]

/-- **Pair recurrence in digits.**  If `m` isolates `K` and `x ≥ 0` is irrational, then `x` or
`m x` shows `11` at infinitely many positions of its binary expansion. -/
theorem recurrence_of_isolated {m : ℕ} (hm : LinearIsolated (m : ℤ)) {x : ℝ}
    (hirr : Irrational x) (hx0 : 0 ≤ x) :
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * ((m : ℝ) * x)⌋₊ % 4 = 3) := by
  rw [← not_eventuallyFree_iff hx0, ← not_eventuallyFree_iff (by positivity), ← not_and_or]
  have := pair_recurrence hm hirr
  push_cast at this
  exact this

/-- **For every irrational `x ≥ 0`, `x` or `3x` has `11` infinitely often in base `2`.** -/
@[blueprint (title := "For irrational x >= 0, x or 3x has 11 infinitely often in base 2")]
theorem three_recurrence {x : ℝ} (hirr : Irrational x) (hx0 : 0 ≤ x) :
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * (3 * x)⌋₊ % 4 = 3) := by
  have := recurrence_of_isolated (m := 3) (by exact_mod_cast linearIsolated_three) hirr hx0
  push_cast at this
  exact this

/-- **For every irrational `x ≥ 0`, `x` or `11x` has `11` infinitely often in base `2`.** -/
theorem eleven_recurrence {x : ℝ} (hirr : Irrational x) (hx0 : 0 ≤ x) :
    (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * (11 * x)⌋₊ % 4 = 3) := by
  have := recurrence_of_isolated (m := 11) (by exact_mod_cast linearIsolated_eleven) hirr hx0
  push_cast at this
  exact this

/-- **`√2` or `3√2` has `11` infinitely often in base `2`** (and likewise `√2` or `11√2`).  The
lane's first recurrence statement that names `√2`; it does not say which of the two. -/
theorem sqrt_two_recurrence :
    ((∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * Real.sqrt 2⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * (3 * Real.sqrt 2)⌋₊ % 4 = 3)) ∧
    ((∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * Real.sqrt 2⌋₊ % 4 = 3) ∨
      (∀ N : ℕ, ∃ n, N ≤ n ∧ ⌊(2 : ℝ) ^ (n + 2) * (11 * Real.sqrt 2)⌋₊ % 4 = 3)) :=
  ⟨three_recurrence irrational_sqrt_two (Real.sqrt_nonneg 2),
    eleven_recurrence irrational_sqrt_two (Real.sqrt_nonneg 2)⟩

/-! ## A factor `2` does not matter -/

/-- Half of an `11`-free real in `[0, 1)` is `11`-free. -/
theorem freeReal_half {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (hf : FreeReal z) : FreeReal (z / 2) := by
  intro n
  rcases n with _ | n
  · have e : (2 : ℝ) ^ (0 + 2) * (z / 2) = 2 * z := by ring
    rw [e]
    have hlt : ⌊2 * z⌋₊ < 2 := by
      rw [Nat.floor_lt (by positivity)]; push_cast; linarith
    omega
  · have e : (2 : ℝ) ^ (n + 1 + 2) * (z / 2) = 2 ^ (n + 2) * z := by ring
    rw [e]
    exact hf n

/-- **`2m` isolates `K` iff `m` does.** -/
theorem linearIsolated_two_mul_iff (m : ℤ) : LinearIsolated (2 * m) ↔ LinearIsolated m := by
  constructor
  · intro h z hirr h0 h1 hf hy
    have hirr2 : Irrational (z / 2) := by
      have := hirr.div_natCast (m := 2) (by norm_num)
      exact_mod_cast this
    apply h (z / 2) hirr2 (by positivity) (by linarith) (freeReal_half h0 h1 hf)
    have e : ((2 * m : ℤ) : ℝ) * (z / 2) = (m : ℝ) * z := by push_cast; ring
    rw [e]
    exact hy
  · intro h z hirr h0 h1 hf hy
    have hz := freeReal_fract_shift h0 hf 1
    have hirr2 := irrational_fract_shift hirr 1
    apply h _ hirr2 (Int.fract_nonneg _) (Int.fract_lt_one _) hz
    rw [fract_intCast_mul_fract]
    have e : (m : ℝ) * ((2 : ℝ) ^ 1 * z) = ((2 * m : ℤ) : ℝ) * z := by push_cast; ring
    rw [e]
    exact hy

/-! ## The node for every odd multiplier -/

/-- **Open node (every odd multiplier).**  Among all odd `m ≥ 3`, exactly `3` and `11` isolate `K`
up to rationals.

Proved: the direction `←` (`ShiftMultiplier.linearIsolated_three`,
`linearIsolated_eleven`); `→` for `m ≤ 129` (`linearIsolatedOnly`), for every `11`-free `m`
(`not_linearIsolated_of_free`), for every `m` with an `11`-free multiple by an `11`-free number
(`not_linearIsolated_of_finite_witness`) and for `m = 2^k - 1`, `k ≥ 3`
(`not_linearIsolated_mersenne`).  Evidence for the rest:
`experiments/ruler_zero/probe19_blocks.js 20001 26` finds two return blocks at one carry for
every odd `m ≤ 20001` other than `3` and `11`, with block length at most `21` (about
`log₂ m + 6`); the controls `3` and `11` fail.  Mechanism for the unproved part: none uniform.
For `m ≡ 3 (mod 4)` a witness needs a nonzero carry (`Blocks.carry_pos`), and the probe's
witnesses there are mostly pairs `u, u + 1` with outputs `o, o + m`, where `u` is the inverse of
`m` times `o` modulo `2^ℓ - 1`, which no argument here controls.  (Paper remark, not in Lean: the
Newhouse thickness of `K` is `1`, the borderline of the gap lemma, so no general theorem on
intersections of thick Cantor sets decides whether `K ∩ (K + c)/m` is uncountable; the two
exceptions are where it is not.)  Would imply: nothing for the ruler; it would say that
`pair_recurrence` has exactly two odd instances. -/
def LinearIsolatedAll : Prop :=
  ∀ m : ℕ, Odd m → 3 ≤ m → (LinearIsolated (m : ℤ) ↔ m = 3 ∨ m = 11)

/-- The node restricted to `m ≤ 129` is `linearIsolatedOnly`. -/
theorem linearIsolatedOnly_of_all (h : LinearIsolatedAll) : LinearIsolatedOnly :=
  fun m hodd h3 _ => h m hodd h3

end NormalNumbers.BorelClass.MultiplierBlocks
