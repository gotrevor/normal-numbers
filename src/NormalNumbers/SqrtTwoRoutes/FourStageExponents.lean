/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib.Tactic

/-!
# A conditional exponent envelope for the four-stage `{1, 31, 33}` splice

Read `FourStageCompatibility.lean` and `ResultantIsolation.lean`.

All variables are binary logarithms: `s, t, u` the three splice scales (`S, T, U` of
`FourStageCompatibility.splice_formula`), `e` the agreement depth, `h = log₂ H`, and `C` a shared
nonnegative slack for multiplicative constants.

* **`envelope`**: from the zero-run bound `s ≤ h + C`, the Liouville step `t ≤ h + s + C`, the last
  Liouville step `e ≤ h + 2(s + t + u) + C`, the last-pair bound
  `e ≤ max(2h + 3(s + t), 3h + 2(s + t)) + C`, and the resultant size dichotomy (either the
  isolation test fails, `2 min(2s, t) + min(t, u) ≤ 2h + s + max(s, t) + C`, or the radius bound
  `e ≤ 2h + 2s + t + max(s, t) − 2 min(2s, t) + C` holds), it follows that `2e ≤ 19h + 20C`.
* `boundary_example`: the relaxed system is attained at `(s, t, u, e)/h = (1, 3/2, 7/4, 19/2)`.

**Weight.**  CONDITIONAL: every hypothesis is an inequality between logarithms, and the dichotomy
for a nonproportional polynomial on this splice is the input supplied by `ResultantIsolation`.  The
uniform bridge from the automaton (an 11-free run of a quadratic) to these inequalities is OPEN, so
this is not an upper bound for the menu.  The `19/2` point is a stress test of the relaxed system,
not a realized quadratic; `QuadraticCoefficientRounding.stress_distance` excludes it at its exact
shape.
-/

namespace NormalNumbers.SqrtTwoRoutes.FourStageExponents

/-- Conditional exponent bound for a particular four-stage rational splice.
All variables are binary logarithms. The shared nonnegative slack C accommodates
multiplicative constants in the underlying inequalities. -/
theorem envelope {s t u e h C : ℝ} (s0 : 0≤s) (t0 : 0≤t) (h0 : 0≤h) (c0 : 0≤C)
    (first : s≤h+C) (second : t≤h+s+C)
    (last : e≤h+2*(s+t+u)+C)
    (pair : e≤max (2*h+3*(s+t)) (3*h+2*(s+t))+C)
    (res : 2*min (2*s) t+min t u≤2*h+s+max s t+C ∨
        e≤2*h+2*s+t+max s t-2*min (2*s) t+C) :
    2*e≤19*h+20*C := by
  rcases le_total t s with ts|st
  · rcases max_cases (2*h+3*(s+t)) (3*h+2*(s+t)) with h|h <;>
      rw [h.1] at pair <;> linarith
  rw [max_eq_right st] at res
  rcases le_total t (2*s) with t2|s2
  · rw [min_eq_right t2] at res
    rcases res with cost|rad
    · by_cases lim : 2*t≤2*h+s+C
      · rcases max_cases (2*h+3*(s+t)) (3*h+2*(s+t)) with h|h <;>
          rw [h.1] at pair <;> linarith
      · rcases le_total u t with ut|tu
        · rw [min_eq_right ut] at cost; linarith
        · rw [min_eq_left tu] at cost; linarith
    · linarith
  · rw [min_eq_left s2] at res
    rcases res with cost|rad
    · by_cases lim : 3*s≤2*h+C
      · rcases max_cases (2*h+3*(s+t)) (3*h+2*(s+t)) with h|h <;>
          rw [h.1] at pair <;> linarith
      · rcases le_total u t with ut|tu
        · rw [min_eq_right ut] at cost; linarith
        · rw [min_eq_left tu] at cost; linarith
    · linarith

/-- These relaxed size inequalities alone allow the endpoint 19/2 at height 1. -/
theorem boundary_example :
    let s : ℝ := 1
    let t : ℝ := 3/2
    let u : ℝ := 7/4
    let e : ℝ := 19/2
    let h : ℝ := 1
    s≤h ∧ t≤h+s ∧ e≤h+2*(s+t+u) ∧
      e≤max (2*h+3*(s+t)) (3*h+2*(s+t)) ∧
      2*min (2*s) t+min t u≤2*h+s+max s t := by norm_num

end NormalNumbers.SqrtTwoRoutes.FourStageExponents
