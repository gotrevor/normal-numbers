/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Tactic

/-!
# Carries of one extra multiplier over a periodic input word

Read `../../../MAZE.md` and `FiveCycleTriple.lean`.

Reading the bits `y₀, y₁, …` of `x` in order, the stream `m x` carries `c ↦ ⌊(m y + c)/2⌋` and
emits `(m y + c) mod 2`.

* `cOut`, `dList`, `val`: the carry after a word, the output digits, and the value
  `Σ bᵢ 2^i` of a bit word in read order.
* **`carry_identity`**: `2^p · cOut + val dList = m · val ys + c` for a word of length `p`.
* `val_lt`, `val_ne_of_zero`: a bit word of length `p` has value `< 2^p`, and value `2^p − 1`
  only if it is all ones.
* **`fixed_unique`**: two fixed carries of the same word whose outputs each contain a `0` are
  equal; `ambiguity` shows the hypothesis is needed.  (A fixed carry `c` satisfies
  `(2^p − 1) c = m Y − D`; `D mod (2^p − 1)` fixes the output,
  with `0` versus all ones the only ambiguity.)  A cyclically no-`11` output of length `≥ 1`
  contains a `0`, which covers period `1`.
* `cOut_append`, `dList_append`, **`lift_period`**: a fixed carry of the `k`-fold repeated word
  whose output contains a `0` is already a fixed carry of the word itself, so a lifted cycle has
  the base period.

**Weight.**  The arithmetic core of the projection bound: over a base cyclic component that is a
single deterministic cycle, an extra multiplier carries at most one legal cycle, so distinct
extended cyclic components project to distinct base ones and `r(menu + m) ≤ r(menu)`.  The
graph-level corollary is stated in prose, not in Lean.  It needs every base cyclic SCC to be a
single cycle, and it does not exclude `r = 5` for larger menus: a fourth multiplier could
preserve an `r = 5` triple.
-/

namespace NormalNumbers.SqrtTwoRoutes.CarryProjection

/-- The carry of `m x` after reading the word `ys`. -/
def cOut (m c : ℕ) : List ℕ → ℕ
  | [] => c
  | y :: ys => cOut m ((m * y + c) / 2) ys

/-- The output digits of `m x` while reading `ys`. -/
def dList (m c : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => (m * y + c) % 2 :: dList m ((m * y + c) / 2) ys

/-- The value of a bit word in read order. -/
def val : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * val bs

theorem dList_length (m c : ℕ) (ys : List ℕ) : (dList m c ys).length = ys.length := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih => simp [dList, ih]

theorem dList_bits (m c : ℕ) (ys : List ℕ) : ∀ b ∈ dList m c ys, b < 2 := by
  induction ys generalizing c with
  | nil => simp [dList]
  | cons y ys ih =>
    intro b hb
    simp only [dList, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Nat.mod_lt _ (by norm_num)
    · exact ih _ b hb

/-- **Carry identity** for one word. -/
theorem carry_identity (m c : ℕ) (ys : List ℕ) :
    2 ^ ys.length * cOut m c ys + val (dList m c ys) = m * val ys + c := by
  induction ys generalizing c with
  | nil => simp [cOut, dList, val]
  | cons y ys ih =>
    have h := ih ((m * y + c) / 2)
    have dm := Nat.div_add_mod (m * y + c) 2
    simp only [cOut, dList, val, List.length_cons, pow_succ]
    nlinarith [h, dm]

theorem val_lt (bs : List ℕ) (hb : ∀ b ∈ bs, b < 2) : val bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [val]
  | cons b bs ih =>
    have h1 := hb b (by simp)
    have h2 := ih fun x hx => hb x (by simp [hx])
    simp only [val, List.length_cons, pow_succ]
    omega

/-- A bit word with a `0` has value below `2^p − 1`. -/
theorem val_ne_of_zero (bs : List ℕ) (hb : ∀ b ∈ bs, b < 2) (hz : 0 ∈ bs) :
    val bs + 2 ≤ 2 ^ bs.length := by
  induction bs with
  | nil => simp at hz
  | cons b bs ih =>
    have hb' : ∀ x ∈ bs, x < 2 := fun x hx => hb x (by simp [hx])
    have lt := val_lt bs hb'
    simp only [val, List.length_cons, pow_succ]
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · omega
    · have := ih hb' hz
      have := hb b (by simp)
      omega

/-- **Uniqueness of the legal fixed carry** for one periodic word. -/
theorem fixed_unique {m c c' : ℕ} (ys : List ℕ) (hc : cOut m c ys = c) (hc' : cOut m c' ys = c')
    (hz : 0 ∈ dList m c ys) (hz' : 0 ∈ dList m c' ys) : c = c' := by
  have e := carry_identity m c ys
  have e' := carry_identity m c' ys
  rw [hc] at e
  rw [hc'] at e'
  have b := val_ne_of_zero _ (dList_bits m c ys) hz
  have b' := val_ne_of_zero _ (dList_bits m c' ys) hz'
  rw [dList_length] at b b'
  set P := 2 ^ ys.length
  set D := val (dList m c ys)
  set D' := val (dList m c' ys)
  rcases Nat.lt_trichotomy c c' with h | h | h
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith
  · exact h
  · exfalso
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    nlinarith

/-- Teeth: without the `0` hypothesis uniqueness fails.  For `m = 1` and the word `1`, carries `0`
and `1` are both fixed, and carry `0` emits all ones (the double expansion `0.111… = 1.000…`). -/
theorem ambiguity : cOut 1 0 [1] = 0 ∧ cOut 1 1 [1] = 1 ∧ dList 1 0 [1] = [1] ∧
    dList 1 1 [1] = [0] := by decide

theorem cOut_append (m c : ℕ) (ys zs : List ℕ) :
    cOut m c (ys ++ zs) = cOut m (cOut m c ys) zs := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih => exact ih _

theorem dList_append (m c : ℕ) (ys zs : List ℕ) :
    dList m c (ys ++ zs) = dList m c ys ++ dList m (cOut m c ys) zs := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih => simp [dList, cOut, ih]

/-- The word `ys` repeated `k` times. -/
def rep (ys : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => ys ++ rep ys k

theorem cOut_rep (m c : ℕ) (ys : List ℕ) (k : ℕ) :
    cOut m c (rep ys k) = (fun c => cOut m c ys)^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [rep, cOut_append, ih, Function.iterate_succ_apply]

/-- Repeating one more block on the right equals one more block on the left. -/
theorem rep_succ' (ys : List ℕ) (k : ℕ) : rep ys (k + 1) = rep ys k ++ ys := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    show ys ++ rep ys (k + 1) = (ys ++ rep ys k) ++ ys
    rw [ih, List.append_assoc]

/-- **Lifted cycles have the base period**: a fixed carry of the `k`-fold word whose output
contains a `0` is a fixed carry of the word itself. -/
theorem lift_period {m c : ℕ} (ys : List ℕ) (k : ℕ)
    (hfix : cOut m c (rep ys (k + 1)) = c) (hz : 0 ∈ dList m c (rep ys (k + 1))) :
    cOut m c ys = c := by
  set f := fun c => cOut m c ys
  have hf : f^[k + 1] c = c := by rw [← cOut_rep]; exact hfix
  -- `f c` is also a fixed carry of the repeated word
  have fix2 : cOut m (f c) (rep ys (k + 1)) = f c := by
    rw [cOut_rep]
    show f^[k + 1] (f c) = f c
    rw [← Function.iterate_succ_apply f (k + 1) c, Function.iterate_succ_apply', hf]
  -- its output is a rotation of the output from `c`
  have rot : 0 ∈ dList m (f c) (rep ys (k + 1)) := by
    have e1 : dList m c (rep ys (k + 1)) = dList m c ys ++ dList m (f c) (rep ys k) := by
      rw [rep, dList_append]
    have e2 : dList m (f c) (rep ys (k + 1)) =
        dList m (f c) (rep ys k) ++ dList m (cOut m (f c) (rep ys k)) ys := by
      rw [rep_succ', dList_append]
    have back : cOut m (f c) (rep ys k) = c := by
      rw [cOut_rep]
      show f^[k] (f c) = c
      rw [← Function.iterate_succ_apply f k c]; exact hf
    rw [e1] at hz
    rw [e2, back]
    rcases List.mem_append.1 hz with h | h
    · exact List.mem_append.2 (Or.inr h)
    · exact List.mem_append.2 (Or.inl h)
  exact (fixed_unique (rep ys (k + 1)) fix2 hfix rot hz)

end NormalNumbers.SqrtTwoRoutes.CarryProjection
