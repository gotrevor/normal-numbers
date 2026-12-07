/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TriplePinCert

/-!
# Rigid ratios of the golden-mean shift

Read `../../../MAZE.md` and `docs/sqrt-two-routes/square-runs.md` ("Rigid ratios").

A positive rational `r` is **rigid** if no irrational `x` has both `x` and `r·x` eventually
`11`-free.  `experiments/multiplier_rigidity_exact.py` decides rigidity exactly for `r = b/a`
(zero entropy of the joint carry graph ⇔ every SCC is a simple cycle).  Up to powers of `2` and
inversion the only rigid ratios found are `3`, `11` and `5/3` (odd `m ≤ 8193`; odd `a ≤ 31`,
`b ≤ 513`; odd `a ≤ 63`, `b ≤ 255`).

This file proves the `m = 3` case: `three_rigid`.  The carry of `x + 2x` is `0` or `1`.  A late
carry `1` propagates to every deeper position and forces `x` to alternate, so `x` is rational.
Otherwise digit `i` of `3x` is `xᵢ + xᵢ₊₁`, and any late `1` of `x` makes an `11` in `3x`.

Consequence for the family floor F (`FamilyFloor`): `√2 − 1` and `3√2 − 3 ≡ √18 − 1` (mod 1)
cannot both be eventually `11`-free.  This does not reach √2 itself: the only digit-linked images
of √2 are `±2^k x`.
-/

namespace NormalNumbers.SqrtTwoRoutes.RigidRatio

open NormalNumbers NormalNumbers.Adder MultiImageRigidity TriplePin

/-- The ratio `b/a` is **rigid**: no irrational `y` has both `a·y` and `b·y` eventually `11`-free. -/
def Rigid (a b : ℕ) : Prop :=
  ∀ y : ℝ, Irrational y → Avoids11 (a * y) → Avoids11 (b * y) → False

/-- `11` is a rigid ratio.  **Proved** in `RigidCert.rigid_eleven` (kernel rank certificate on the
multiplier automaton; its recurrent pieces are the cycles of `0`, `1/7`, `1/3`). -/
def ElevenRigid : Prop := Rigid 1 11

/-- `5/3` is a rigid ratio.  **Proved** in `RigidCert.rigid_five_thirds` (pair-automaton rank certificate;
recurrent pieces: zero, the `3/7` cycle with two `1`s per window, the `1/3` cycle). -/
def FiveThirdsRigid : Prop := Rigid 3 5

/-- Carry of `x + 2x`. -/
noncomputable def c3 (x : ℝ) (i : ℕ) : ℤ := carryT 1 1 x (2 * x) i

theorem c3_bounds (x : ℝ) (i : ℕ) : 0 ≤ c3 x i ∧ c3 x i ≤ 1 := by
  have h := carryT_le 1 1 x (2 * x) i (by norm_num)
  exact ⟨carryT_nonneg _ _ _ _ _, by unfold c3; simpa using h⟩

/-- Column identity for `x + 2x = 3x`. -/
theorem col_three (x : ℝ) (i : ℕ) :
    (dg x i : ℤ) + dg x (i + 1) + c3 x (i + 1) = dg (3 * x) i + 2 * c3 x i := by
  have h := carry_column 1 1 x (2 * x) i
  simp only [Nat.cast_one, one_mul] at h
  rw [rdigit_two_mul, show x + 2 * x = 3 * x by ring] at h
  rw [dg_eq, dg_eq, dg_eq]
  exact h

/-- An irrational number has a `1` at or beyond every position. -/
theorem exists_one_digit {x : ℝ} (hx : Irrational x) (n : ℕ) : ∃ p, n ≤ p ∧ dg x p = 1 := by
  obtain ⟨j, hj, hne⟩ := irrational_no_period_two hx n
  have a := dg_le x j
  have b := dg_le x (j + 2)
  by_cases h : dg x j = 1
  · exact ⟨j, hj, h⟩
  · exact ⟨j + 2, by omega, by omega⟩

/-- **`3` is a rigid ratio**: no irrational `x` has both `x` and `3x` eventually `11`-free. -/
theorem three_rigid {x : ℝ} (hx : Irrational x) (h1 : Avoids11 x) (h3 : Avoids11 (3 * x)) :
    False := by
  obtain ⟨M1, H1⟩ := h1
  obtain ⟨M3, H3⟩ := h3
  set M := M1 + M3
  have L1 : ∀ i, M ≤ i → ¬(dg x i = 1 ∧ dg x (i + 1) = 1) := fun i hi =>
    (occursAt_pair_iff x 1 1 i).not.mp (H1 i (by omega))
  have L3 : ∀ i, M ≤ i → ¬(dg (3 * x) i = 1 ∧ dg (3 * x) (i + 1) = 1) := fun i hi =>
    (occursAt_pair_iff (3 * x) 1 1 i).not.mp (H3 i (by omega))
  by_cases hc : ∃ i, M ≤ i ∧ c3 x i = 1
  · -- a late carry propagates and forces alternation
    obtain ⟨i, hi, hci⟩ := hc
    have prop : ∀ k, c3 x (i + k) = 1 ∧ (dg x (i + k) : ℤ) + dg x (i + k + 1) = 1 := by
      intro k
      induction k with
      | zero =>
        have col := col_three x i
        have := L1 i hi
        have := dg_le x i; have := dg_le x (i + 1); have := dg_le (3 * x) i
        have := c3_bounds x (i + 1)
        simp only [Nat.add_zero]
        refine ⟨hci, ?_⟩
        omega
      | succ k ih =>
        have col := col_three x (i + k)
        have col' := col_three x (i + (k + 1))
        have := L1 (i + k) (by omega)
        have := L1 (i + (k + 1)) (by omega)
        have := dg_le x (i + k); have := dg_le x (i + k + 1); have := dg_le (3 * x) (i + k)
        have := dg_le x (i + (k + 1) + 1); have := dg_le (3 * x) (i + (k + 1))
        have := c3_bounds x (i + k + 1); have := c3_bounds x (i + (k + 1) + 1)
        rw [show i + k + 1 = i + (k + 1) by ring] at *
        have hc1 : c3 x (i + (k + 1)) = 1 := by omega
        exact ⟨hc1, by omega⟩
    obtain ⟨j, hj, hne⟩ := irrational_no_period_two hx i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have a := (prop k).2
    have b := (prop (k + 1)).2
    rw [show i + (k + 1) = i + k + 1 by ring, show i + k + 1 + 1 = i + k + 2 by ring] at b
    apply hne
    have := dg_le x (i + k); have := dg_le x (i + k + 2)
    omega
  · -- no late carry: digit `i` of `3x` is `xᵢ + xᵢ₊₁`
    push Not at hc
    have c0 : ∀ i, M ≤ i → c3 x i = 0 := fun i hi => by
      have := c3_bounds x i; have := hc i hi; omega
    obtain ⟨p, hp, hp1⟩ := exists_one_digit hx (M + 1)
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    have colA := col_three x i
    have colB := col_three x (i + 1)
    rw [c0 i (by omega), c0 (i + 1) (by omega), c0 (i + 1 + 1) (by omega)] at *
    have := dg_le (3 * x) i; have := dg_le (3 * x) (i + 1)
    have := dg_le x i; have := dg_le x (i + 1 + 1)
    apply L3 i (by omega)
    constructor <;> omega

theorem rigid_one_three : Rigid 1 3 := fun y hy h1 h3 =>
  three_rigid hy (by simpa using h1) (by simpa using h3)

/-- Family form: `√2 − 1` and `3√2 − 3` (digits of `√18 − 1`) are not both eventually `11`-free. -/
theorem sqrtTwo_or_three_sqrtTwo :
    ¬(Avoids11 (Real.sqrt 2 - 1) ∧ Avoids11 (3 * (Real.sqrt 2 - 1))) := fun ⟨h1, h3⟩ =>
  three_rigid (by simpa using irrational_sqrt_two.sub_intCast 1) h1 h3

/-! ## Transfer: an eventually `11`-free `x` makes `3x` eventually `010`-free -/

/-- `y` eventually avoids the word `010`. -/
def Avoids010 (y : ℝ) : Prop := ∃ M, ∀ n, M ≤ n → ¬ OccursAt 2 y [0, 1, 0] n

theorem occursAt_triple_iff (y : ℝ) (a b c n : ℕ) :
    OccursAt 2 y [a, b, c] n ↔ dg y n = a ∧ dg y (n + 1) = b ∧ dg y (n + 2) = c := by
  unfold OccursAt dg
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp), by simpa using h 2 (by simp)⟩
  · rintro ⟨ha, hb, hc⟩ j hj
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · simpa using ha
    · simpa using hb
    · simpa using hc

/-- For irrational eventually-`11`-free `x`, the carry of `x + 2x` is eventually `0`. -/
theorem carry_eventually_zero {x : ℝ} (hx : Irrational x) (h1 : Avoids11 x) :
    ∃ M, ∀ i, M ≤ i → c3 x i = 0 := by
  obtain ⟨M, H1⟩ := h1
  have L1 : ∀ i, M ≤ i → ¬(dg x i = 1 ∧ dg x (i + 1) = 1) := fun i hi =>
    (occursAt_pair_iff x 1 1 i).not.mp (H1 i hi)
  refine ⟨M, fun i hi => ?_⟩
  by_contra hne
  have hci : c3 x i = 1 := by have := c3_bounds x i; omega
  have prop : ∀ k, c3 x (i + k) = 1 ∧ (dg x (i + k) : ℤ) + dg x (i + k + 1) = 1 := by
    intro k
    induction k with
    | zero =>
      have col := col_three x i
      have := L1 i hi
      have := dg_le x i; have := dg_le x (i + 1); have := dg_le (3 * x) i
      have := c3_bounds x (i + 1)
      simp only [Nat.add_zero]
      exact ⟨hci, by omega⟩
    | succ k ih =>
      have col := col_three x (i + k)
      have := L1 (i + k) (by omega)
      have := dg_le x (i + k); have := dg_le x (i + k + 1); have := dg_le (3 * x) (i + k)
      have := c3_bounds x (i + k + 1)
      have hc1 : c3 x (i + k + 1) = 1 := by omega
      have col' := col_three x (i + k + 1)
      have := L1 (i + k + 1) (by omega)
      have := dg_le x (i + k + 1 + 1); have := dg_le (3 * x) (i + k + 1)
      have := c3_bounds x (i + k + 1 + 1)
      rw [show i + (k + 1) = i + k + 1 by ring]
      exact ⟨hc1, by omega⟩
  obtain ⟨j, hj, hne'⟩ := irrational_no_period_two hx i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have a := (prop k).2
  have b := (prop (k + 1)).2
  rw [show i + (k + 1) = i + k + 1 by ring, show i + k + 1 + 1 = i + k + 2 by ring] at b
  apply hne'
  have := dg_le x (i + k); have := dg_le x (i + k + 2)
  omega

/-- **Transfer.**  If irrational `x` is eventually `11`-free, then `3x` is eventually `010`-free
(digit `i` of `3x` is eventually `xᵢ ∨ xᵢ₊₁`, which has no isolated `1`). -/
theorem avoids010_three {x : ℝ} (hx : Irrational x) (h1 : Avoids11 x) : Avoids010 (3 * x) := by
  obtain ⟨M, hM⟩ := carry_eventually_zero hx h1
  refine ⟨M, fun n hn h => ?_⟩
  rw [occursAt_triple_iff] at h
  obtain ⟨h0, h1', h2⟩ := h
  have cA := col_three x n
  have cB := col_three x (n + 1)
  have cC := col_three x (n + 2)
  have e0 := hM n hn
  have e1 := hM (n + 1) (by omega)
  have e2 := hM (n + 1 + 1) (by omega)
  have e3 := hM (n + 2 + 1) (by omega)
  have e2' := hM (n + 2) (by omega)
  have := dg_le x n; have := dg_le x (n + 1); have := dg_le x (n + 1 + 1)
  have := dg_le x (n + 2 + 1)
  have hnn : n + 1 + 1 = n + 2 := by ring
  rw [hnn] at cB e2 this
  omega

/-- **Reduction to a sibling target**: if `3(√2 − 1)` (the digits of `√18 − 1`) contains `010`
at arbitrarily late positions, then `√2 − 1` contains `11` at arbitrarily late positions. -/
theorem sqrtTwo_eleven_of_sqrt18_010 (h : ¬ Avoids010 (3 * (Real.sqrt 2 - 1))) :
    ¬ Avoids11 (Real.sqrt 2 - 1) := fun h1 =>
  h (avoids010_three (by simpa using irrational_sqrt_two.sub_intCast 1) h1)

/-! ## The rigid spectrum (open nodes, periodic-certificate evidence) -/

/-- The `p`-bit word `w` has no `11`, read cyclically. -/
def cycFree (p w : ℕ) : Bool :=
  (w &&& ((w >>> 1) ||| ((w &&& 1) <<< (p - 1)))) == 0

/-- **Periodic certificate of non-rigidity** for the multiplier `m`: two cyclically `11`-free
`p`-bit blocks `U ≠ U'` whose products `m·U = k(2^p − 1) + V`, `m·U' = k(2^p − 1) + V'` share the
same `k`, with `V`, `V'` cyclically `11`-free and all four mixed junctions `11`-free.  Then every
block sequence `x = Σ B_j 2^{−p(j+1)}` with `B_j ∈ {U, U'}` has `m·x = k + Σ V_j 2^{−p(j+1)}`, so a
non-periodic sequence gives an irrational `x` with `x` and `m·x` both `11`-free. -/
def PeriodicCert (m p U U' : ℕ) : Bool :=
  let M := 2 ^ p - 1
  let V := m * U % M
  let V' := m * U' % M
  U ≠ U' && 0 < U && U < M && 0 < U' && U' < M && m * U / M == m * U' / M &&
    cycFree p U && cycFree p U' && cycFree p V && cycFree p V' &&
    (U % 2 * (U' >>> (p - 1)) == 0) && (U' % 2 * (U >>> (p - 1)) == 0) &&
    (V % 2 * (V' >>> (p - 1)) == 0) && (V' % 2 * (V >>> (p - 1)) == 0)

/-- **Soundness of the certificate.**  PROVED in `PeriodicSound.periodicCertSound`
(block reals with `U'` at the powers of two; axiom-clean 2026-11-23). -/
def PeriodicCertSound : Prop :=
  ∀ m p U U', PeriodicCert m p U U' = true → ¬ Rigid 1 m

/-- **Open node (the rigid spectrum conjecture)**: an odd multiplier is rigid exactly for `3` and
`11`.  Evidence: the exact SCC test (`multiplier_rigidity_exact.py`, odd `m ≤ 8193`) and periodic
certificates for every odd `5 ≤ m ≤ 2049`, `m ≠ 11`, with period `≤ 17`
(`rigid_periodic_cert.py`). -/
def RigidSpectrum : Prop :=
  ∀ m : ℕ, m % 2 = 1 → (Rigid 1 m ↔ m = 3 ∨ m = 11)

/-- A sample certificate, kernel-checked: `m = 7`, period `5`, blocks `01001`, `01010`
(`7·9 = 2·31 + 1`, `7·10 = 2·31 + 8`). -/
theorem cert_seven : PeriodicCert 7 5 9 10 = true := by decide

/-- Teeth: the certificate checker rejects a pair whose products have different `k`. -/
theorem cert_teeth : PeriodicCert 7 5 9 5 = false := by decide

end NormalNumbers.SqrtTwoRoutes.RigidRatio
