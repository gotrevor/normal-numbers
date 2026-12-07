/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib
import NormalNumbers.Disjunctive
import NormalNumbers.SqrtTwoRoutes.IntermittentLink

/-!
# Pattern-class rigidity for the word set {11, 000} (edge E6)

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` (E6).

E4 showed that the classes "no `11` in `x`" and "no `00` in `x²`" admit an irrational sibling, so
they cannot prove `11` infinitely often in `√2`.  The heuristic sibling dimension for a forbidden
word set `W` is `2·h(W) − 1`.  For `W = {11}` it is `+0.388`.  For `W = {11, 000}`, with `h` the log
of the plastic number (`0.4057`), it is `−0.189`: there the pattern classes are heuristically
**rigid**.

* `sqrtTwo_linkedAt` (kernel): `T = √2 − 1` satisfies the digit link `LinkedAt T i` at every
  position, because `T² = 1 − 2T`.
* `PlasticRigid` (open node): no real `x` eventually avoids `11` and `000` while `x²`
  eventually avoids `00` and `111`.
* `sqrtTwo_eleven_or_triple_zero` (kernel): `PlasticRigid` implies that binary `√2` contains
  `11` or `000` at arbitrarily late positions.

Evidence (`experiments/word_sibling.py`, conservative pruning so counts are upper bounds): with
both classes imposed from position `M0`, the prefix tree dies completely for every
`M0 ∈ {6, 8, …, 20}`, at depth about `6.3·M0`.  Controls: `W = {11}` grows `1.31` per bit and
`W = {11, 0000}` (`h = 0.5515`, dimension `+0.103`) grows `1.073` per bit, both as predicted.
No rational sibling with odd denominator part `≤ 1500` (`experiments/e6_rational_check.py`).
Finite evidence only; the death depth grows with `M0`, so no finite computation settles it.
-/

namespace NormalNumbers.SqrtTwoRoutes.PlasticRigidity

open NormalNumbers IntermittentLink

/-- Digit `i` of `1 − w` is the complement of digit `i` of `w`, for irrational `w ∈ (0, 1)`. -/
theorem digitOf_one_sub {w : ℝ} (hw : Irrational w) (h0 : 0 < w) (h1 : w < 1) (i : ℕ) :
    digitOf 2 (1 - w) i = 1 - digitOf 2 w i := by
  unfold digitOf
  simp only [Nat.cast_ofNat]
  set y : ℝ := w * (2 : ℝ) ^ (i + 1) with hy
  set f : ℤ := ⌊y⌋ with hf
  have hy0 : 0 ≤ y := by positivity
  have hylt : y < (2 : ℝ) ^ (i + 1) := by
    rw [hy]; have : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    nlinarith
  have hne : y ≠ (f : ℝ) := by
    intro h
    apply hw
    refine ⟨(f : ℚ) / 2 ^ (i + 1), ?_⟩
    push_cast
    rw [← h, hy]
    field_simp
  have hfle : (f : ℝ) ≤ y := Int.floor_le y
  have hflt : (f : ℝ) < y := lt_of_le_of_ne hfle (Ne.symm hne)
  have hyf : y < f + 1 := Int.lt_floor_add_one y
  have hf0 : 0 ≤ f := Int.floor_nonneg.2 hy0
  have hfN : f < 2 ^ (i + 1) := by
    have : (f : ℝ) < (2 : ℝ) ^ (i + 1) := lt_of_le_of_lt hfle hylt
    exact_mod_cast this
  have key : ⌊(1 - w) * (2 : ℝ) ^ (i + 1)⌋ = 2 ^ (i + 1) - 1 - f := by
    rw [Int.floor_eq_iff]
    push_cast
    have e : (1 - w) * (2 : ℝ) ^ (i + 1) = 2 ^ (i + 1) - y := by rw [hy]; ring
    rw [e]
    constructor <;> linarith
  rw [key]
  -- reduce to integer arithmetic on `f`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f = n := ⟨f.toNat, (Int.toNat_of_nonneg hf0).symm⟩
  have hn2 : n < 2 ^ (i + 1) := by exact_mod_cast (hn ▸ hfN)
  rw [hn]
  have hpow : ((2 : ℤ) ^ (i + 1)) = ((2 ^ (i + 1) : ℕ) : ℤ) := by push_cast; rfl
  rw [hpow, show ((2 ^ (i + 1) : ℕ) : ℤ) - 1 - (n : ℤ) = ((2 ^ (i + 1) - 1 - n : ℕ) : ℤ) by
    push_cast [Nat.sub_sub, Nat.cast_sub (by omega : 1 + n ≤ 2 ^ (i + 1))]; ring]
  rw [Int.toNat_natCast, Int.toNat_natCast]
  have hev : 2 ^ (i + 1) % 2 = 0 := by
    rw [pow_succ]; exact Nat.mul_mod_left _ _
  omega

/-- Shifting: digit `i` of `2w` is digit `i + 1` of `w`. -/
theorem digitOf_two_mul (w : ℝ) (i : ℕ) : digitOf 2 (2 * w) i = digitOf 2 w (i + 1) := by
  unfold digitOf
  congr 3
  push_cast
  ring

/-- **The full digit link for `√2 − 1`**: digit `i` of `T²` is `1 −` digit `i + 1` of `T`. -/
theorem sqrtTwo_linkedAt (i : ℕ) : LinkedAt (Real.sqrt 2 - 1) i := by
  set T := Real.sqrt 2 - 1 with hT
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hT0 : 0 < T := by rw [hT]; linarith
  have hT1 : T < 1 := by rw [hT]; linarith
  have h2T : 2 * T < 1 := by rw [hT]; linarith
  have hsq : T ^ 2 = 1 - 2 * T := by rw [hT]; nlinarith
  have hirr : Irrational (2 * T) := by
    rintro ⟨q, hq⟩
    apply irrational_sqrt_two
    exact ⟨q / 2 + 1, by push_cast; rw [hq, hT]; ring⟩
  unfold LinkedAt
  rw [Int.fract_eq_self.2 ⟨hT0.le, hT1⟩, hsq,
    Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
    digitOf_one_sub hirr (by linarith) h2T, digitOf_two_mul]

/-- `x` eventually avoids `11` and `000`. -/
def AvoidsPlastic (x : ℝ) : Prop :=
  ∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 x [1, 1] n ∧ ¬ OccursAt 2 x [0, 0, 0] n

/-- `y` eventually avoids `00` and `111` (the complemented word set). -/
def AvoidsPlasticCompl (y : ℝ) : Prop :=
  ∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 y [0, 0] n ∧ ¬ OccursAt 2 y [1, 1, 1] n

/-- **Open node (E6, believed true): pattern-class rigidity for `{11, 000}`.**  No real `x`
eventually avoids `11` and `000` while `x²` eventually avoids `00` and `111`.  Heuristic
dimension `2·log₂(plastic) − 1 ≈ −0.19`. -/
def PlasticRigid : Prop := ∀ x : ℝ, AvoidsPlastic x → ¬ AvoidsPlasticCompl (x ^ 2)

theorem digitOf_two_lt (x : ℝ) (i : ℕ) : digitOf 2 x i < 2 := Nat.mod_lt _ (by norm_num)

/-- Under the full link, `x` avoiding `{11, 000}` makes `x²` avoid `{00, 111}`. -/
theorem compl_of_linked {x : ℝ} (hl : ∀ i, LinkedAt x i) (hx : AvoidsPlastic x) :
    AvoidsPlasticCompl (x ^ 2) := by
  obtain ⟨M, hM⟩ := hx
  refine ⟨M, fun n hn => ⟨fun h => ?_, fun h => ?_⟩⟩
  · apply (hM (n + 1) (by omega)).1
    intro j hj
    have hd := hl (n + j)
    have hy := h j (by simpa using hj)
    have hlt := digitOf_two_lt (Int.fract x) (n + j + 1)
    unfold LinkedAt at hd
    rw [show n + 1 + j = n + j + 1 by ring]
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;>
      simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hy hd hlt ⊢ <;> omega
  · apply (hM (n + 1) (by omega)).2
    intro j hj
    have hd := hl (n + j)
    have hy := h j (by simpa using hj)
    have hlt := digitOf_two_lt (Int.fract x) (n + j + 1)
    unfold LinkedAt at hd
    rw [show n + 1 + j = n + j + 1 by ring]
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;>
      simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hy hd hlt ⊢ <;> omega

/-- **Rigidity for `{11, 000}` would give a theorem about `√2`**: its binary expansion contains
`11` or `000` at arbitrarily late positions. -/
theorem sqrtTwo_eleven_or_triple_zero (h : PlasticRigid) (M : ℕ) :
    ∃ n, M ≤ n ∧ (OccursAt 2 (Real.sqrt 2) [1, 1] n ∨ OccursAt 2 (Real.sqrt 2) [0, 0, 0] n) := by
  by_contra hno
  push Not at hno
  have hfr : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 := by
    have h1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
  have hocc : ∀ w n, OccursAt 2 (Real.sqrt 2) w n ↔ OccursAt 2 (Real.sqrt 2 - 1) w n := by
    intro w n
    unfold OccursAt
    have : Int.fract (Real.sqrt 2 - 1) = Real.sqrt 2 - 1 := by
      rw [← hfr, Int.fract_fract]
    rw [hfr, this]
  have hav : AvoidsPlastic (Real.sqrt 2 - 1) :=
    ⟨M, fun n hn => ⟨fun h1 => (hno n hn).1 ((hocc _ _).2 h1),
      fun h2 => (hno n hn).2 ((hocc _ _).2 h2)⟩⟩
  exact h _ hav (compl_of_linked sqrtTwo_linkedAt hav)

end NormalNumbers.SqrtTwoRoutes.PlasticRigidity
