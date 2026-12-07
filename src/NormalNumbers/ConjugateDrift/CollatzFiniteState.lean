/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.CollatzUnits

/-!
# The finite-state transfer stops at the units

`CollatzUnits.lean` identifies the `q = ±1` members of the Collatz family with the 2-adic Borel
statement.  In both cases the conjugacy to the binary shift is computed by a finite-state (Mealy)
machine reading binary digits: the identity for `q = 1, d = -1` and the two-state Gray-code machine
for `q = -1, d = -1`.  This file shows that this mechanism cannot reach any other odd `q`.

* `FiniteStateItinerary q d` : a Mealy machine with finitely many states outputs the `qx + d`
  itinerary of `x` while reading the binary digits of `x`.
* `finiteStateItinerary_one`, `finiteStateItinerary_neg_one` : it holds at the two units.
* `not_finiteStateItinerary` : it fails for every odd `q ≠ ±1` and odd `d`.  In particular the
  `3x + 1` itinerary is not a finite-state function of the binary digits.

**Proof of the obstruction.**  Let `x* = -d / (q - 2)`, the fixed point (itinerary all `1`).  For
`x = x* + 2ⁿ z` the first `n` binary digits are those of `x*`, the shift orbit reaches
`yₙ(x*) + z`, and the `qx + d` orbit reaches `x* + qⁿ z` (`shift_congr`, `fixed_congr`: both are
the same one-step congruence `step_congr`).  If the machine is in the same state after reading
`n` and `n'` digits of `x*`, feed it the two points whose unread digits are those of an arbitrary
`v`: from there on inputs, states and outputs coincide, so the two orbit tails have the same
itinerary and hence the same starting point (`itinerary_injective`):
`qⁿ (v - yₙ) = qⁿ' (v - yₙ')` for every `v`, so `qⁿ = qⁿ'` and `n = n'`.  Infinitely many states
are needed: the *sections* of the conjugacy are `x ↦ Φ(qᵗ x + r)` and `t` is unbounded.

**Weight.**  An obstruction to one mechanism, not to the Maze row's REOPEN condition: a transfer
between the `q = 1` and `q = 3` dichotomies need not be a letter-to-letter machine, nor a
conjugacy.  What is closed is the exact route by which `q = -1` was reduced to Borel.
-/

namespace NormalNumbers.ConjugateDrift.CollatzFiniteState

open Function
open NormalNumbers.ConjugateDrift.CollatzBorel NormalNumbers.ConjugateDrift.CollatzFamily
  NormalNumbers.ConjugateDrift.GrayNormal NormalNumbers.ConjugateDrift.CollatzUnits

/-! ## Mealy machines -/

/-- State of a Mealy machine after reading `c 0, …, c (k - 1)`. -/
def run {Q : Type*} (step : Q → Bool → Q) (init : Q) (c : ℕ → Bool) : ℕ → Q
  | 0 => init
  | k + 1 => step (run step init c k) (c k)

/-- **Finite-state conjugacy.**  Some Mealy machine with finitely many states outputs the
`qx + d` itinerary `b` of a 2-adic integer while reading its binary digits `c`. -/
def FiniteStateItinerary (q d : ℤ) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (init : Q) (step : Q → Bool → Q) (out : Q → Bool → Bool),
    ∀ (y o : ℕ → ℤ_[2]) (c b : ℕ → Bool), IsOrbit (1 : ℤ_[2]) (-1) y c →
      IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b → y 0 = o 0 →
      ∀ k, b k = out (run step init c k) (c k)

theorem run_add {Q : Type*} (step : Q → Bool → Q) (init : Q) (c : ℕ → Bool) (n k : ℕ) :
    run step init c (n + k) = run step (run step init c n) (fun j => c (n + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (run step init c (n + k)) (c (n + k)) =
      step (run step (run step init c n) (fun j => c (n + j)) k) (c (n + k))
    rw [ih]

theorem run_congr {Q : Type*} (step : Q → Bool → Q) (init : Q) (c c' : ℕ → Bool) (k : ℕ)
    (h : ∀ j < k, c j = c' j) : run step init c k = run step init c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step (run step init c k) (c k) = step (run step init c' k) (c' k)
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-! ## One step, two nearby points -/

/-- **One-step congruence.**  If `x ≡ x'` mod 2 the two steps have the same parity, and the
difference `x - x' = 2t` becomes `t` (even step) or `q t` (odd step).  Only `d` odd is used. -/
theorem step_congr (d : ℤ) (hd : Odd d) (q x x' y y' t : ℤ_[2]) (β β' : Bool)
    (h : 2 * y = if β then q * x + d else x) (h' : 2 * y' = if β' then q * x' + d else x')
    (hx : x = x' + 2 * t) : β = β' ∧ y = y' + (if β then q else 1) * t := by
  have h2 : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
  have hd1 := toZMod_intCast_of_odd hd
  cases β <;> cases β' <;> simp only [Bool.false_eq_true, if_false, if_true] at h h'
  · refine ⟨rfl, mul_left_cancel₀ h2 ?_⟩
    simp only [Bool.false_eq_true, if_false]
    linear_combination h + hx - h'
  · exfalso
    have e : (2 : ℤ_[2]) * (y' - q * (y - t)) = d := by
      linear_combination h' - q * h - q * hx
    have := congrArg PadicInt.toZMod e
    rw [toZMod_two_mul, hd1] at this
    exact absurd this (by decide)
  · exfalso
    have e : (2 : ℤ_[2]) * (y - q * (y' + t)) = d := by
      linear_combination h - q * h' + q * hx
    have := congrArg PadicInt.toZMod e
    rw [toZMod_two_mul, hd1] at this
    exact absurd this (by decide)
  · refine ⟨rfl, mul_left_cancel₀ h2 ?_⟩
    simp only [if_true]
    linear_combination h - h' + q * hx

theorem isOrbit_tail {R : Type*} [CommRing R] {q d : R} {o : ℕ → R} {b : ℕ → Bool}
    (h : IsOrbit q d o b) (n : ℕ) : IsOrbit q d (fun j => o (n + j)) (fun j => b (n + j)) :=
  fun k => h (n + k)

/-- An orbit is determined by its starting point (`d` odd). -/
theorem orbit_unique (d : ℤ) (hd : Odd d) {q : ℤ_[2]} {o o' : ℕ → ℤ_[2]} {b b' : ℕ → Bool}
    (h : IsOrbit q (d : ℤ_[2]) o b) (h' : IsOrbit q (d : ℤ_[2]) o' b') (h0 : o 0 = o' 0) :
    ∀ k, o k = o' k ∧ b k = b' k := by
  have hk : ∀ k, o k = o' k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have := (step_congr d hd q (o k) (o' k) (o (k + 1)) (o' (k + 1)) 0 (b k) (b' k) (h k) (h' k)
        (by rw [ih]; ring)).2
      simpa using this
  intro k
  exact ⟨hk k, (step_congr d hd q (o k) (o' k) (o (k + 1)) (o' (k + 1)) 0 (b k) (b' k) (h k)
    (h' k) (by rw [hk k]; ring)).1⟩

theorem neg_one_cast : ((-1 : ℤ) : ℤ_[2]) = -1 := by norm_num

theorem shift_unique {y y' : ℕ → ℤ_[2]} {c c' : ℕ → Bool} (h : IsOrbit (1 : ℤ_[2]) (-1) y c)
    (h' : IsOrbit (1 : ℤ_[2]) (-1) y' c') (h0 : y 0 = y' 0) : ∀ k, y k = y' k ∧ c k = c' k :=
  orbit_unique (-1) (by decide) (by rw [neg_one_cast]; exact h) (by rw [neg_one_cast]; exact h') h0

/-- Binary digits: if `y 0 = y' 0 + 2ⁿ z` the first `n` digits agree and the shift orbits differ
by `z` at time `n`. -/
theorem shift_congr (n : ℕ) : ∀ (y y' : ℕ → ℤ_[2]) (c c' : ℕ → Bool) (z : ℤ_[2]),
    IsOrbit (1 : ℤ_[2]) (-1) y c → IsOrbit (1 : ℤ_[2]) (-1) y' c' → y 0 = y' 0 + 2 ^ n * z →
    y n = y' n + z ∧ ∀ j < n, c j = c' j := by
  induction n with
  | zero =>
    intro y y' c c' z _ _ h0
    exact ⟨by simpa using h0, fun j hj => absurd hj (by omega)⟩
  | succ n ih =>
    intro y y' c c' z h h' h0
    have hs := step_congr (-1) (by decide) 1 (y 0) (y' 0) (y 1) (y' 1) (2 ^ n * z) (c 0) (c' 0)
      (by rw [neg_one_cast]; exact h 0) (by rw [neg_one_cast]; exact h' 0)
      (by rw [h0, pow_succ]; ring)
    have h1 : y 1 = y' 1 + 2 ^ n * z := by
      rw [hs.2]; split_ifs <;> ring
    have e : y (1 + n) = y' (1 + n) + z ∧ ∀ j < n, c (1 + j) = c' (1 + j) :=
      ih (fun j => y (1 + j)) (fun j => y' (1 + j)) (fun j => c (1 + j)) (fun j => c' (1 + j)) z
        (isOrbit_tail h 1) (isOrbit_tail h' 1) h1
    rw [Nat.add_comm 1 n] at e
    refine ⟨e.1, fun j hj => ?_⟩
    cases j with
    | zero => exact hs.1
    | succ j =>
      have := e.2 j (by omega)
      rwa [Nat.add_comm 1 j] at this

/-- At a fixed point `x*` of the odd branch: if `o 0 = x* + 2ⁿ z` then `o n = x* + qⁿ z`. -/
theorem fixed_congr (d : ℤ) (hd : Odd d) (q xs : ℤ_[2]) (hfix : 2 * xs = q * xs + d) (n : ℕ) :
    ∀ (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (z : ℤ_[2]), IsOrbit q (d : ℤ_[2]) o b →
      o 0 = xs + 2 ^ n * z → o n = xs + q ^ n * z := by
  induction n with
  | zero =>
    intro o b z _ h0
    simpa using h0
  | succ n ih =>
    intro o b z h h0
    have hs := step_congr d hd q (o 0) xs (o 1) xs (2 ^ n * z) (b 0) true (h 0)
      (by rw [if_pos rfl]; exact hfix) (by rw [h0, pow_succ]; ring)
    have h1 : o 1 = xs + 2 ^ n * (q * z) := by
      rw [hs.2, hs.1, if_pos rfl]; ring
    have e : o (1 + n) = xs + q ^ n * (q * z) :=
      ih (fun j => o (1 + j)) (fun j => b (1 + j)) (q * z) (isOrbit_tail h 1) h1
    rw [Nat.add_comm 1 n] at e
    rw [e, pow_succ]; ring

theorem norm_two : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  have := PadicInt.norm_p (p := 2)
  norm_num at this ⊢
  exact this

/-- **The itinerary determines the point** (`q` odd): two orbits with the same itinerary start at
the same point. -/
theorem itinerary_injective (q d : ℤ) (hq : Odd q) {o o' : ℕ → ℤ_[2]} {b : ℕ → Bool}
    (h : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b) (h' : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o' b) :
    o 0 = o' 0 := by
  have hdiff : ∀ k, ∃ t : ℕ,
      (2 : ℤ_[2]) ^ k * (o k - o' k) = (q : ℤ_[2]) ^ t * (o 0 - o' 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      have hk := h k
      have hk' := h' k
      cases hb : b k <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hk hk'
      · exact ⟨t, by rw [pow_succ]; linear_combination ht + (2 : ℤ_[2]) ^ k * (hk - hk')⟩
      · exact ⟨t + 1, by
          rw [pow_succ, pow_succ]
          linear_combination (q : ℤ_[2]) * ht + (2 : ℤ_[2]) ^ k * (hk - hk')⟩
  by_contra hne
  have hpos : 0 < ‖o 0 - o' 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : ((2 : ℝ)⁻¹) < 1)
  obtain ⟨t, ht⟩ := hdiff j
  have hq1 : ‖(q : ℤ_[2])‖ = 1 := PadicInt.isUnit_iff.mp (isUnit_intCast_of_odd hq)
  have hn := congrArg norm ht
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hq1, one_pow, one_mul, norm_two] at hn
  have hle : ‖o 0 - o' 0‖ ≤ ((2 : ℝ)⁻¹) ^ j := by
    rw [← hn]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  linarith

/-! ## The units are finite-state -/

/-- `q = 1`, `d = -1`: the identity machine. -/
theorem finiteStateItinerary_one : FiniteStateItinerary 1 (-1) := by
  refine ⟨Unit, inferInstance, (), fun _ _ => (), fun _ x => x, ?_⟩
  intro y o c b hy ho h0 k
  have ho' : IsOrbit (1 : ℤ_[2]) (-1) o b := by simpa using ho
  exact ((shift_unique ho' hy h0.symm) k).2

/-- `q = -1`, `d = -1`: the two-state Gray-code machine (remember the previous digit, output the
xor). -/
theorem finiteStateItinerary_neg_one : FiniteStateItinerary (-1) (-1) := by
  refine ⟨Bool, inferInstance, false, fun _ x => x, fun s x => Bool.xor x s, ?_⟩
  intro y o c b hy ho h0 k
  have hrun : ∀ k, run (fun (_ : Bool) x => x) false c k = prev c k := by
    intro k; cases k <;> rfl
  rw [hrun]
  have hg := isOrbit_gray y c hy
  have hu := orbit_unique (-1) (by decide) (q := ((-1 : ℤ) : ℤ_[2])) ho
    (by rw [neg_one_cast]; exact hg) (by rw [twist_zero]; exact h0.symm)
  exact (hu k).2

/-! ## No other odd `q` is -/

/-- **The finite-state transfer stops at the units.**  For odd `q ≠ ±1` and odd `d`, no
finite-state machine computes the `qx + d` itinerary from the binary digits. -/
theorem not_finiteStateItinerary (q d : ℤ) (hq : Odd q) (hd : Odd d) (hq1 : q ≠ 1)
    (hq2 : q ≠ -1) : ¬ FiniteStateItinerary q d := by
  rintro ⟨Q, hQ, init, step, out, hM⟩
  have : Finite Q := hQ
  have habs : 1 < q.natAbs := by
    obtain ⟨k, hk⟩ := hq
    omega
  -- the fixed point of the odd branch
  have hq2' : Odd (q - 2) := by
    obtain ⟨k, hk⟩ := hq
    exact ⟨k - 1, by rw [hk]; ring⟩
  obtain ⟨u, hu⟩ := (isUnit_intCast_of_odd hq2').exists_right_inv
  have hu' : ((q : ℤ_[2]) - 2) * u = 1 := by
    push_cast at hu; exact hu
  set xs : ℤ_[2] := -(d : ℤ_[2]) * u with hxs
  have hfix : 2 * xs = (q : ℤ_[2]) * xs + d := by
    rw [hxs]; linear_combination (d : ℤ_[2]) * hu'
  obtain ⟨ys, cs, hys0, hys⟩ := exists_orbit 1 (-1) (by decide) (by decide) xs
  have hys' : IsOrbit (1 : ℤ_[2]) (-1) ys cs := by simpa using hys
  -- two prefixes of the digits of the fixed point leave the machine in the same state
  obtain ⟨n, n', hne, hσ⟩ := Finite.exists_ne_map_eq_of_infinite (fun n => run step init cs n)
  have hσ' : run step init cs n = run step init cs n' := hσ
  have key : ∀ v : ℤ_[2],
      (q : ℤ_[2]) ^ n * (v - ys n) = (q : ℤ_[2]) ^ n' * (v - ys n') := by
    intro v
    have build : ∀ m : ℕ, ∃ (o : ℕ → ℤ_[2]) (b : ℕ → Bool) (c : ℕ → Bool) (y : ℕ → ℤ_[2]),
        IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) o b ∧ IsOrbit (1 : ℤ_[2]) (-1) y c ∧ y 0 = o 0 ∧
        o m = xs + (q : ℤ_[2]) ^ m * (v - ys m) ∧ y m = v ∧ (∀ j < m, c j = cs j) := by
      intro m
      obtain ⟨o, b, ho0, ho⟩ := exists_orbit q d hq hd (xs + 2 ^ m * (v - ys m))
      obtain ⟨y, c, hy0, hy⟩ :=
        exists_orbit 1 (-1) (by decide) (by decide) (xs + 2 ^ m * (v - ys m))
      have hy' : IsOrbit (1 : ℤ_[2]) (-1) y c := by simpa using hy
      have hsc := shift_congr m y ys c cs (v - ys m) hy' hys' (by rw [hy0, hys0])
      exact ⟨o, b, c, y, ho, hy', by rw [hy0, ho0],
        fixed_congr d hd q xs hfix m o b _ ho ho0, by rw [hsc.1]; ring, hsc.2⟩
    obtain ⟨o, b, c, y, ho, hy, hyo, hom, hym, hc⟩ := build n
    obtain ⟨o', b', c', y', ho', hy', hyo', hom', hym', hc'⟩ := build n'
    -- the unread digits agree
    have htail := shift_unique (isOrbit_tail hy n) (isOrbit_tail hy' n')
      (by show y n = y' n'; rw [hym, hym'])
    have hcj : ∀ j, c (n + j) = c' (n' + j) := fun j => (htail j).2
    -- so do the states
    have hst : ∀ j, run step init c (n + j) = run step init c' (n' + j) := by
      intro j
      rw [run_add, run_add, run_congr step init c cs n hc, run_congr step init c' cs n' hc', hσ']
      exact run_congr _ _ _ _ j (fun i _ => hcj i)
    -- and the outputs
    have hb : ∀ j, b (n + j) = b' (n' + j) := by
      intro j
      rw [hM y o c b hy ho hyo (n + j), hM y' o' c' b' hy' ho' hyo' (n' + j), hst j, hcj j]
    have hsame : IsOrbit (q : ℤ_[2]) (d : ℤ_[2]) (fun j => o' (n' + j)) (fun j => b (n + j)) := by
      have h1 := isOrbit_tail ho' n'
      have e : (fun j => b' (n' + j)) = (fun j => b (n + j)) := funext fun j => (hb j).symm
      rwa [e] at h1
    have hpt : o n = o' n' := itinerary_injective q d hq (isOrbit_tail ho n) hsame
    rw [hom, hom'] at hpt
    linear_combination hpt
  have hpow : (q : ℤ_[2]) ^ n = (q : ℤ_[2]) ^ n' := by
    linear_combination key 1 - key 0
  have hpowZ : q ^ n = q ^ n' := by exact_mod_cast hpow
  exact hne (Int.pow_right_injective habs hpowZ)

/-- The `3x + 1` itinerary is not a finite-state function of the binary digits. -/
theorem not_finiteStateItinerary_three : ¬ FiniteStateItinerary 3 1 :=
  not_finiteStateItinerary 3 1 (by decide) (by decide) (by decide) (by decide)

/-- **Open node (the REOPEN condition of the unit-members row).**  A transfer from the unit member
to the `3x + 1` member: the 2-adic Borel statement implies the Collatz-Borel dichotomy at `q = 3`.

Believed true (it holds as soon as its conclusion does, and both
sides are believed).  No mechanism is known, and by `not_finiteStateItinerary_three` a mechanism cannot
be a finite-state recoding of binary digits, which is how `q = -1` was reduced to Borel
(`CollatzUnits.algebraicDichotomyAt_neg_one_iff`).  Its consequence would be large:
with `CollatzBorel.threeX_noDivergence_of_dichotomy`, the 2-adic Borel statement would give the
no-divergence half of the Collatz conjecture. -/
def BorelTransfersToThree : Prop := TwoAdicBorel → AlgebraicDichotomy 3

/-- What the open node would buy.  Proof: composition of two proved edges. -/
theorem threeX_noDivergence_of_transfer (hT : BorelTransfersToThree) (hB : TwoAdicBorel)
    (o : ℕ → ℤ) (b : ℕ → Bool) (horb : IsOrbit (3 : ℤ) 1 o b) : ¬ Injective o :=
  threeX_noDivergence_of_dichotomy (hT hB) o b horb

end NormalNumbers.ConjugateDrift.CollatzFiniteState
