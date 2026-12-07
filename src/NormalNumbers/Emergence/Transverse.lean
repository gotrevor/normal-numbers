/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.Parallels

/-!
# Are the binary shift and the `3x + 1` map transverse?

Furstenberg's `×2, ×3` philosophy says a number cannot be simple in base 2 and in base 3 at once:
for closed invariant sets `A` (base 2) and `B` (base 3), `dim (A ∩ B) ≤ max 0 (dim A + dim B - 1)`
(Shmerkin, Wu), and conjecturally only rationals have both orbit closures small.  The binary shift
and the `qx + 1` map are two numeration systems on one space `ℤ₂`, so the same question can be
asked of them.  It has a finite, exactly computable form.

**The joint tree.**  The first `n` itinerary bits of `x` depend only on `x mod 2ⁿ`
(`itin_mod`), so for forbidden-word sets `F` (binary digits) and `F'` (itinerary) the residues
`x mod 2ⁿ` whose two length-`n` prefixes avoid `F` and `F'` form a tree; `jointCount q F F' n`
is the size of level `n`.  If the two systems were independent the growth rate would be
`ρ(F) ρ(F') / 2`, with `ρ` the growth rate of each subshift, and the tree would die when
`h(F) + h(F') < 1` (`h = log₂ ρ`).

**What the numerics show** (`experiments/conjugate_drift/transverse.py`, `transverse_matrix.py`,
`transverse_threshold.py`; predictions registered in the scripts).
* *All or nothing.*  Across 192 single-word cells (`q = 3, 5, 7`, eight words on each side) and
  15 multi-word cells, every observed rate is either the independence value to three digits
  (e.g. `q = 3`, `{11} ∣ {11}`: `1.3099` against `φ² / 2 = 1.3090`; `{101, 010} ∣ {11, 000}`:
  `1.0717` against `1.0717`) or a collapse to bounded or linear counts.  No intermediate rate was
  seen.
* *Sub-critical pairs collapse.*  All four tested pairs with `h + h' < 1` die or stay bounded.
* *Locked cells.*  Some super-critical pairs collapse too: `q = 3`, `{00} ∣ {11}` has count
  exactly `n - 1` to depth 400 and every surviving point is rational; `q = 5`, `{11} ∣ {11}` and
  `q = 7`, `{11} ∣ {00}` have count `2`.  One registered prediction FAILED here: the prediction was
  `q = 5`, `{11} ∣ {11}` at rate `1.309`.  The cause is exact and local (`first_one_window`):
  at the first `1` of `x` the binary 2-window determines the itinerary 2-window.  The other
  locked cells have no explanation yet, and "unless locked" is not yet a criterion.
* *Control.*  `q = 1`, `d = 1` (the itinerary is the binary expansion of `-x`) fails
  independence completely, as it must.

**Weight.**  An exactly computable object, three easy theorems, and conjectures read off a
probe.  The empirical dichotomy is the find; nothing is proved about growth rates, and the
Furstenberg-type rigidity statement (sub-critical joint constraints force a rational point) is a
conjecture in prose only, since the general entropy of a forbidden-word set is not formalized
here.  It does not touch the Collatz conjecture, although "eventually periodic itinerary implies
rational" is its entropy-zero corner.
-/

namespace NormalNumbers.Emergence.Transverse

open NormalNumbers.ConjugateDrift.Parallels

/-- The `qx + 1` itinerary of a natural number. -/
def itin (q x i : ℕ) : Bool := (qx1 q)^[i] x % 2 == 1

/-- Does the word `w` occur among the first `n` terms of `s`? -/
def occurs (s : ℕ → Bool) (w : List Bool) (n : ℕ) : Bool :=
  (List.range (n + 1 - w.length)).any fun i =>
    (List.range w.length).all fun j => s (i + j) == w.getD j false

/-- The first `n` binary digits of `x` avoid `F` and the first `n` itinerary bits avoid `F'`. -/
def ok (q : ℕ) (F F' : List (List Bool)) (n x : ℕ) : Bool :=
  (F.all fun w => !occurs (fun i => x.testBit i) w n) &&
    (F'.all fun w => !occurs (itin q x) w n)

/-- Level `n` of the joint tree. -/
def jointCount (q : ℕ) (F F' : List (List Bool)) (n : ℕ) : ℕ :=
  ((List.range (2 ^ n)).filter (ok q F F' n)).length

/-! Anchors against the Python probe. -/

-- `q = 3`, `{11} ∣ {11}`: the independent cell.
#guard (List.range 13).map (jointCount 3 [[true, true]] [[true, true]]) =
  [1, 2, 3, 5, 7, 11, 15, 22, 30, 43, 58, 80, 109]
-- `q = 3`, `{00} ∣ {11}`: locked, count `n - 1`.
#guard (List.range 13).map (jointCount 3 [[false, false]] [[true, true]]) =
  [1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
-- `q = 5`, `{11} ∣ {11}`: locked, count `2`.
#guard (List.range 13).map (jointCount 5 [[true, true]] [[true, true]]) =
  [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
-- `q = 3`, `{11, 000} ∣ {00, 111}`: sub-critical, dead at depth 6.
#guard jointCount 3 [[true, true], [false, false, false]] [[false, false], [true, true, true]] 6
  = 0

/-- Helper. -/
theorem qx1_step (q k x y : ℕ) (h : x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) :
    qx1 q x % 2 ^ k = qx1 q y % 2 ^ k := by
  have hp : x % 2 = y % 2 := by
    have := congrArg (· % 2) h
    simpa [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (Nat.succ_ne_zero k))] using this
  have key : ∀ a b : ℕ, a % (2 * 2 ^ k) = b % (2 * 2 ^ k) → a / 2 % 2 ^ k = b / 2 % 2 ^ k := by
    intro a b hab
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hab]
  rw [pow_succ, mul_comm] at h
  unfold qx1
  rw [hp]
  split_ifs
  · exact key _ _ h
  · exact key _ _ (Nat.ModEq.add_right 1 (Nat.ModEq.mul_left q h))

/-- Helper. -/
theorem iter_mod (q i : ℕ) : ∀ k x y, x % 2 ^ (i + k) = y % 2 ^ (i + k) →
    (qx1 q)^[i] x % 2 ^ k = (qx1 q)^[i] y % 2 ^ k := by
  induction i with
  | zero => intro k x y h; simpa using h
  | succ i ih =>
    intro k x y h
    simp only [Function.iterate_succ_apply]
    exact ih k _ _ (qx1_step q _ x y (by rwa [show i + k + 1 = i + 1 + k by omega]))

/-- Helper. -/
theorem occurs_congr (s t : ℕ → Bool) (w : List Bool) (n : ℕ) (h : ∀ i < n, s i = t i) :
    occurs s w n = occurs t w n := by
  unfold occurs
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, fun j hj' => by rw [← h (i + j) (by omega)]; exact hj j hj'⟩
  · rintro ⟨i, hi, hj⟩
    exact ⟨i, hi, fun j hj' => by rw [h (i + j) (by omega)]; exact hj j hj'⟩

/-- Helper. -/
theorem iter_halve (q k m : ℕ) : (qx1 q)^[k] (2 ^ k * m) = m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have : qx1 q (2 ^ (k + 1) * m) = 2 ^ k * m := by
      unfold qx1; rw [pow_succ]
      rw [if_pos (by rw [mul_comm (2^k), mul_assoc]; exact Nat.mul_mod_right _ _)]
      rw [mul_comm (2^k), mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this, ih]

/-- **The itinerary prefix depends only on the residue.**  For odd `q`, the first `n` itinerary
bits of `x` are those of `x % 2 ^ n`.

English proof: show by induction on `i` that
`x ≡ y [MOD 2 ^ (i + k)] → (qx1 q)^[i] x ≡ (qx1 q)^[i] y [MOD 2 ^ k]`: one step maps a class
mod `2 ^ (k + 1)` into a class mod `2 ^ k` (same parity, then `/ 2` or `(q x + 1) / 2`).  With
`k = 1` the parities at step `i < n` agree. -/
theorem itin_mod (q : ℕ) (hq : q % 2 = 1) (n x i : ℕ) (hi : i < n) :
    itin q (x % 2 ^ n) i = itin q x i := by
  have h1 := iter_mod q i 1 (x % 2 ^ n) x (Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by omega)))
  rw [pow_one] at h1
  unfold itin
  rw [h1]

/-- So `ok` depends only on the residue.  English proof: `itin_mod` for the
itinerary windows (all indices `< n`) and `Nat.testBit_mod_two_pow` for the digits. -/
theorem ok_mod (q : ℕ) (hq : q % 2 = 1) (F F' : List (List Bool)) (n x : ℕ) :
    ok q F F' n (x % 2 ^ n) = ok q F F' n x := by
  unfold ok
  congr 1
  · apply List.all_congr rfl; intro w
    rw [occurs_congr _ (fun i => x.testBit i) w n (fun i hi => Nat.testBit_mod_two_pow x n i ▸ by simp [hi])]
  · apply List.all_congr rfl; intro w
    rw [occurs_congr _ (itin q x) w n (fun i hi => itin_mod q hq n x i hi)]

/-- **An empty intersection.**  No natural number (hence, by density and `itin_mod`, no 2-adic
integer) has binary digits avoiding `11` and `000` and a `3x + 1` itinerary avoiding `00` and
`111`: one of the four words shows up within six steps.  Here `h + h' = 0.81 < 1`.

English proof: `ok_mod` reduces to `x < 64`; `decide` (the last anchor above
is this computation). -/
theorem no_joint_point (x : ℕ) :
    ok 3 [[true, true], [false, false, false]] [[false, false], [true, true, true]] 6 x
      = false := by
  rw [← ok_mod 3 rfl]
  have hlt := Nat.mod_lt x (show 0 < 2 ^ 6 by norm_num)
  generalize x % 2 ^ 6 = y at hlt ⊢
  interval_cases y <;> rfl

/-- **The local lock.**  At an odd `x` the second binary digit decides the second itinerary bit:
equal when `q ≡ 3 (mod 4)`, opposite when `q ≡ 1 (mod 4)`.

English proof: `x` odd, so `qx1 q x = (q x + 1) / 2`, which is odd iff
`q x + 1 ≡ 2 (mod 4)` iff `q x ≡ 1 (mod 4)`; with `x ≡ 1` or `3 (mod 4)` according to
`x.testBit 1`, and `q ≡ 1` or `3 (mod 4)`, check the four cases. -/
theorem first_one_window (q x : ℕ) (hq : q % 2 = 1) (hx : x % 2 = 1) :
    itin q x 1 = (x.testBit 1 == decide (q % 4 = 3)) := by
  have hx4 : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have e1 : (q * x + 1) / 2 % 2 = (q * x + 1) % 4 / 2 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, Nat.mod_mul_right_div_self]
  have e2 : (q * x + 1) % 4 = ((q % 4) * (x % 4) + 1) % 4 := by
    simp [Nat.add_mod, Nat.mul_mod]
  have e3 : x.testBit 1 = decide (x % 4 / 2 = 1) := by
    rw [Nat.testBit, show (4:ℕ) = 2 * 2 from rfl, Nat.mod_mul_right_div_self]
    simp [Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    by_cases h : x / 2 % 2 = 1 <;> simp [h]
  simp only [itin, Function.iterate_one, qx1, hx, e3]
  simp only [show ¬ (1 = 0) from by omega, if_false, e1, e2]
  rcases hx4 with h | h <;> rcases hq4 with h' | h' <;> simp [h, h']

/-- **Why `q ≡ 1 (mod 4)`, `{11} ∣ {11}` is locked.**  Every positive `x` has `11` in its binary
digits or `11` in its itinerary.

English proof: write `x = 2 ^ k * m` with `m` odd.  The first `k` steps halve,
so `itin q x (k + j) = itin q m j` and `x.testBit (k + j) = m.testBit j`.  By
`first_one_window`, `itin q m 0 = true = m.testBit 0` and `itin q m 1 = !m.testBit 1`, so one of
the two sequences reads `1 1` at positions `k, k + 1`.  Take `n = k + 2`. -/
theorem locked_one_mod_four (q x : ℕ) (hq : q % 4 = 1) (hx : 0 < x) :
    ∃ n, ok q [[true, true]] [[true, true]] n x = false := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hit : ∀ j, itin q (2 ^ k * m) (k + j) = itin q m j := by
    intro j; unfold itin; rw [add_comm, Function.iterate_add_apply, iter_halve]
  have hbit : ∀ j, (2 ^ k * m).testBit (k + j) = m.testBit j := by
    intro j; rw [mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp
  have h0 : itin q m 0 = true := by simp [itin, hm2]
  have hb0 : m.testBit 0 = true := by simp [Nat.testBit_zero, hm2]
  have h1 := first_one_window q m (by omega) hm2
  refine ⟨k + 2, ?_⟩
  have hwin : ∀ s : ℕ → Bool, s k = true → s (k + 1) = true → occurs s [true, true] (k + 2) = true := by
    intro s a b
    unfold occurs
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
    refine ⟨k, by simp, fun j hj => ?_⟩
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp [a, b]
  cases hb1 : m.testBit 1
  · have := hwin (itin q (2 ^ k * m)) (by simpa using (hit 0).trans h0)
      (by rw [hit 1, h1, hb1]; simp [hq])
    simp [ok, this]
  · have := hwin (fun i => (2 ^ k * m).testBit i) (by simpa using (hbit 0).trans hb0)
      (by show (2 ^ k * m).testBit (k + 1) = true; rw [hbit 1, hb1])
    simp [ok, this]

/-- **Open node (independence in the golden-mean cell).**  For `q = 3` and `{11} ∣ {11}` the
joint tree grows at rate `φ² / 2`.  Numerics: `1.3099` over levels 38 to 48.  No
mechanism. -/
def GoldenTransverse : Prop :=
  Filter.Tendsto
    (fun n : ℕ => ((jointCount 3 [[true, true]] [[true, true]] n : ℝ)) ^ ((1 : ℝ) / n))
    Filter.atTop (nhds (((1 + Real.sqrt 5) / 2) ^ 2 / 2))

/-- **Open node (a locked cell).**  For `q = 3` and `{00} ∣ {11}` level `n` of the joint tree has
exactly `n - 1` nodes.  Checked to depth 400; the surviving 2-adic points are rational (binary
expansion eventually alternating).  No proof, and unlike `locked_one_mod_four`
no local explanation. -/
def LockedZeroZeroOneOne : Prop :=
  ∀ n : ℕ, 3 ≤ n → jointCount 3 [[false, false]] [[true, true]] n = n - 1

end NormalNumbers.Emergence.Transverse
