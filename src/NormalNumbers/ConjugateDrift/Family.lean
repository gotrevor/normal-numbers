/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.ConjugateDrift.Basic

/-!
# The two-regime conjectures for the whole family

A *system* is a list of slopes `γ₀, γ₁, …` in `ℤ[√2]`, each `> 1` in the first embedding, with
`∑ 1 / γⱼ = 1`.  It acts on `[0, 1)` by full linear branches laid left to right: on the `j`-th
interval, of length `1 / γⱼ`, the map is `x ↦ γⱼ (x - left endpoint)`.

`conjDrift γ = ∑ (1 / γⱼ) log |γⱼ'|` is the Lebesgue average of the conjugate exponent.

* `CollatzRegime`: negative drift ⟹ every point of `ℚ(√2) ∩ [0, 1)` is eventually periodic.
* `BorelRegime`: positive drift ⟹ every point of `ℚ(√2) ∩ [0, 1)` that is not eventually
  periodic has digit frequencies equal to the branch lengths.

Base 2 is the system `[2, 2]` with drift `log 2`; `BorelRegime` for it is simple normality of
every quadratic irrational of `ℚ(√2)` in base 2, which is open.  `Basic.drift_nonneg` is the
provable hinge between the two.

## Evidence (exact arithmetic, `experiments/conjugate_drift/family.py`, `nearcrit.py`)

Prediction registered before the run: all starting points periodic iff drift `< 0`.
Scan: every system with 2 to 4 slopes `a + b √2`, `|a| ≤ 10`, `|b| ≤ 7` (the last slope
unrestricted), drift in `[-0.6, 0.12]`; 80 irrational starting points `a + b √2 ∈ [0, 1)`,
`0 < |b| ≤ 40`; periodicity by Brent's cycle detection.

* 36 systems with negative drift, from `-0.475` to `-0.0004`: all 80 points periodic in each.
  Two of them needed long runs: drift `-0.0235` showed 69/80 at 1500 steps and 80/80 at 60000;
  drift `-0.0004` (slopes `2, 1+√2, 7+4√2, 74+52√2`) showed 79/80 at 60000 and 80/80 at 2000000.
* 16 systems with drift in `(0, 0.12]`: between 29 and 80 of 80 periodic within 1500 steps; the one
  at 80/80 has drift `+0.0105`.  For larger drift the periodic count falls to 0 or 1
  (e.g. `[2, 2+√2, 2+2√2]`, drift `+0.151`: 1/80).
* Control: base 2, nothing periodic.

A finite cap cannot distinguish "not periodic" from "periodic later", so the positive-drift
counts are upper bounds on escape, and the first table at 1500 steps mislabelled two
negative-drift systems until the cap was raised.

**Weight.**  Numerics and two conjectures.  Nothing about base 2 is proved or made easier.
-/

namespace NormalNumbers.ConjugateDrift

open Filter Topology Function

/-- One step of the full-branch system with real slopes `g₀, g₁, …`: on the first interval, of
length `1 / g₀`, multiply by `g₀`; otherwise shift left by `1 / g₀` and recurse. -/
noncomputable def sysStep : List ℝ → ℝ → ℝ
  | [], x => x
  | g :: rest, x => if x < 1 / g then g * x else sysStep rest (x - 1 / g)

/-- The digit (branch index) of `x` in the system with slopes `g₀, g₁, …`. -/
noncomputable def sysDigit : List ℝ → ℝ → ℕ
  | [], _ => 0
  | g :: rest, x => if x < 1 / g then 0 else sysDigit rest (x - 1 / g) + 1

/-- A list of slopes in `ℤ[√2]` is a system: each is `> 1` and the reciprocals sum to `1`. -/
def IsSystem (γ : List (Zsqrtd 2)) : Prop :=
  (∀ g ∈ γ, 1 < σ₁ g) ∧ (γ.map fun g => 1 / σ₁ g).sum = 1

/-- The Lebesgue-average conjugate exponent `∑ (1 / γⱼ) log |γⱼ'|`. -/
noncomputable def conjDrift (γ : List (Zsqrtd 2)) : ℝ :=
  (γ.map fun g => 1 / σ₁ g * Real.log |σ₂ g|).sum

/-- The orbit of `x` is eventually periodic. -/
def EventuallyPeriodic (T : ℝ → ℝ) (x : ℝ) : Prop := ∃ m n : ℕ, m < n ∧ T^[m] x = T^[n] x

/-- The points of `ℚ(√2)` in `[0, 1)`. -/
def FieldPoint (x : ℝ) : Prop :=
  0 ≤ x ∧ x < 1 ∧ ∃ a b q : ℤ, q ≠ 0 ∧ x = (a + b * Real.sqrt 2) / q

theorem σ₁_intCast (n : ℤ) : σ₁ (n : Zsqrtd 2) = n := by simp [σ₁]

/-- `ℤ[√2]` has a common denominator for the reciprocals of finitely many nonzero slopes:
`1 / g = σ₁ (star g) / norm g`. -/
theorem exists_common_denom : ∀ γ : List (Zsqrtd 2), (∀ g ∈ γ, g ≠ 0) →
    ∃ D : ℤ, D ≠ 0 ∧ ∀ g ∈ γ, ∃ w : Zsqrtd 2, σ₁ w * σ₁ g = D
  | [], _ => ⟨1, one_ne_zero, fun g hg => by simp at hg⟩
  | g :: rest, h0 => by
    obtain ⟨D, hD, H⟩ := exists_common_denom rest (fun h hh => h0 h (List.mem_cons_of_mem _ hh))
    have hns : ∀ n : ℤ, (2:ℤ) ≠ n * n := by
      intro n h
      have h1 : n ≤ 1 := by nlinarith
      have h2 : -1 ≤ n := by nlinarith
      interval_cases n <;> omega
    refine ⟨g.norm * D, mul_ne_zero ((Zsqrtd.norm_eq_zero hns g).not.2 (h0 g List.mem_cons_self))
      hD, fun h hh => ?_⟩
    rcases List.mem_cons.1 hh with rfl | hh
    · refine ⟨star h * D, ?_⟩
      have : star h * (D : Zsqrtd 2) * h = ((h.norm * D : ℤ) : Zsqrtd 2) := by
        rw [Int.cast_mul, Zsqrtd.norm_eq_mul_conj]; ring
      rw [← σ₁_mul, this, σ₁_intCast]
    · obtain ⟨w, hw⟩ := H h hh
      exact ⟨(g.norm : Zsqrtd 2) * w, by rw [σ₁_mul, σ₁_intCast, mul_assoc, hw]; push_cast; ring⟩

/-- **One step in lattice coordinates.**  Points `σ₁ z / Q` of `[0, ∑ 1 / g)` step to points of
the same lattice in `[0, 1)`, and the conjugate obeys `|z'| ≤ ρ |z| + K` with `ρ < 1`. -/
theorem step_lift (Q : ℝ) (hQ : Q ≠ 0) : ∀ γ : List (Zsqrtd 2), (∀ g ∈ γ, 1 < σ₁ g) →
    (∀ g ∈ γ, |σ₂ g| < 1) → (∀ g ∈ γ, ∃ w : Zsqrtd 2, σ₁ w * σ₁ g = Q) →
    ∃ ρ K : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ K ∧ ∀ z : Zsqrtd 2, 0 ≤ σ₁ z / Q →
      σ₁ z / Q < (γ.map fun g => 1 / σ₁ g).sum →
      ∃ z' : Zsqrtd 2, 0 ≤ σ₁ z' / Q ∧ σ₁ z' / Q < 1 ∧
        σ₁ z' / Q = sysStep (γ.map σ₁) (σ₁ z / Q) ∧ |σ₂ z'| ≤ ρ * |σ₂ z| + K
  | [], _, _, _ => ⟨0, 0, le_rfl, by norm_num, le_rfl, fun z h0 h1 => by simp at h1; linarith⟩
  | g :: rest, h1, hp, hQw => by
    obtain ⟨ρ, K, hρ0, hρ1, hK, H⟩ := step_lift Q hQ rest
      (fun h hh => h1 h (List.mem_cons_of_mem _ hh)) (fun h hh => hp h (List.mem_cons_of_mem _ hh))
      (fun h hh => hQw h (List.mem_cons_of_mem _ hh))
    obtain ⟨w, hw⟩ := hQw g List.mem_cons_self
    have hg1 := h1 g List.mem_cons_self
    have hgp := hp g List.mem_cons_self
    have hg0 : 0 < σ₁ g := by linarith
    have hwq : Q / σ₁ g = σ₁ w := by rw [← hw]; field_simp
    have hM0 : 0 ≤ max |σ₂ g| ρ := le_max_of_le_right hρ0
    refine ⟨max |σ₂ g| ρ, max |σ₂ g| ρ * |σ₂ w| + K, hM0, max_lt hgp hρ1, by positivity,
      fun z h0 hs => ?_⟩
    simp only [List.map_cons, List.sum_cons, sysStep] at hs ⊢
    split_ifs with hlt
    · have he : σ₁ (g * z) / Q = σ₁ g * (σ₁ z / Q) := by rw [σ₁_mul]; ring
      refine ⟨g * z, ?_, ?_, he, ?_⟩
      · rw [he]; positivity
      · rw [he]
        calc σ₁ g * (σ₁ z / Q) < σ₁ g * (1 / σ₁ g) := mul_lt_mul_of_pos_left hlt hg0
          _ = 1 := by field_simp
      · rw [σ₂_mul, abs_mul]
        have := mul_le_mul_of_nonneg_right (le_max_left |σ₂ g| ρ) (abs_nonneg (σ₂ z))
        have : 0 ≤ max |σ₂ g| ρ * |σ₂ w| := by positivity
        linarith
    · have hy : σ₁ (z - w) / Q = σ₁ z / Q - 1 / σ₁ g := by
        rw [σ₁_sub, sub_div, ← hwq]; field_simp
      obtain ⟨z', ha, hb, hc, hd⟩ := H (z - w) (by rw [hy]; linarith [not_lt.1 hlt])
        (by rw [hy]; linarith)
      refine ⟨z', ha, hb, by rw [hc, hy], ?_⟩
      rw [σ₂_sub] at hd
      have h3 := abs_sub (σ₂ z) (σ₂ w)
      have h4 := mul_le_mul_of_nonneg_right (le_max_right |σ₂ g| ρ)
        (add_nonneg (abs_nonneg (σ₂ z)) (abs_nonneg (σ₂ w)))
      have h5 := mul_le_mul_of_nonneg_left h3 hρ0
      nlinarith

/-- **The uniformly contracting case is a theorem.**  If every conjugate slope has absolute
value below `1`, every field point is eventually periodic.  Example: `[1 + √2, 1 + √2, 3 + 2 √2]`
(reciprocals `2 (√2 - 1) + (3 - 2 √2) = 1`).  This is the mixed-slope form of Schmidt's theorem
for Pisot bases.

English proof: with `D` a common denominator of the cut points and `q` the
denominator of `x`, the orbit stays in the lattice `(1 / (q D)) ℤ[√2]` and in `[0, 1)`.  Its
conjugate obeys `x' ↦ γⱼ' (x' - tⱼ')` with `|γⱼ'| ≤ ρ < 1`, so `|x'_n| ≤ max |x'_0| (ρ C / (1 - ρ))`
with `C = max |tⱼ'|`.  A bounded box holds finitely many lattice points; pigeonhole. -/
theorem eventuallyPeriodic_of_all_pisot (γ : List (Zsqrtd 2)) (hγ : IsSystem γ)
    (hp : ∀ g ∈ γ, |σ₂ g| < 1) (x : ℝ) (hx : FieldPoint x) :
    EventuallyPeriodic (sysStep (γ.map σ₁)) x := by
  obtain ⟨h1, hsum⟩ := hγ
  obtain ⟨hx0, hx1, a, b, q, hq, rfl⟩ := hx
  obtain ⟨D, hD, HD⟩ := exists_common_denom γ (fun g hg h => by
    have := h1 g hg; subst h; simp [σ₁] at this; linarith)
  set Q : ℝ := ((q * D : ℤ) : ℝ) with hQdef
  have hQ : Q ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero hq hD)
  obtain ⟨ρ, K, hρ0, hρ1, hK, H⟩ := step_lift Q hQ γ h1 hp (fun g hg => by
    obtain ⟨w, hw⟩ := HD g hg
    exact ⟨(q : Zsqrtd 2) * w, by rw [σ₁_mul, σ₁_intCast, mul_assoc, hw, hQdef]; push_cast; ring⟩)
  rw [hsum] at H
  set T := sysStep (γ.map σ₁)
  set z0 : Zsqrtd 2 := (D : Zsqrtd 2) * ⟨a, b⟩
  have hz0 : σ₁ z0 / Q = (a + b * Real.sqrt 2) / q := by
    have hD' : (D : ℝ) ≠ 0 := Int.cast_ne_zero.2 hD
    have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
    simp only [z0, σ₁_mul, σ₁_intCast, hQdef]
    simp only [σ₁]; push_cast; field_simp
  let S := {z : Zsqrtd 2 // 0 ≤ σ₁ z / Q ∧ σ₁ z / Q < 1}
  choose f hf1 hf2 hf3 hf4 using fun z : S => H z.1 z.2.1 z.2.2
  let F : S → S := fun z => ⟨f z, hf1 z, hf2 z⟩
  let s : ℕ → S := fun n => F^[n] ⟨z0, by rw [hz0]; exact hx0, by rw [hz0]; exact hx1⟩
  have hsucc : ∀ n, s (n + 1) = F (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hs : ∀ n, σ₁ (s n).1 / Q = T^[n] ((a + b * Real.sqrt 2) / q) := by
    intro n
    induction n with
    | zero => exact hz0
    | succ n ih => rw [hsucc, Function.iterate_succ_apply', ← ih]; exact hf3 (s n)
  set B := max |σ₂ z0| (K / (1 - ρ))
  have hb : ∀ n, |σ₂ (s n).1| ≤ B := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      rw [hsucc]
      have h4 := hf4 (s n)
      have hKB : K ≤ (1 - ρ) * B := by
        have := le_max_right |σ₂ z0| (K / (1 - ρ))
        rwa [div_le_iff₀ (by linarith), mul_comm] at this
      have := mul_le_mul_of_nonneg_left ih hρ0
      show |σ₂ (f (s n))| ≤ B
      nlinarith
  by_contra hne
  have hinj : Injective (fun n => (s n).1) := by
    intro m n hmn
    by_contra hmn'
    apply hne
    rcases lt_or_gt_of_ne hmn' with h | h
    · exact ⟨m, n, h, by rw [← hs, ← hs]; simp only at hmn; rw [hmn]⟩
    · exact ⟨n, m, h, by rw [← hs, ← hs]; simp only at hmn; rw [hmn]⟩
  have htend := conj_tendsto_atTop _ |Q| hinj (fun n => by
    have e : σ₁ (s n).1 = σ₁ (s n).1 / Q * Q := by field_simp
    rw [e, abs_mul]
    have : |σ₁ (s n).1 / Q| ≤ 1 := abs_le.2 ⟨by linarith [(s n).2.1], by linarith [(s n).2.2]⟩
    nlinarith [abs_nonneg Q])
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop B).exists
  linarith [hb n]

/-- **Open node: the Collatz regime.**  Negative conjugate drift forces every field point to be
eventually periodic.

Conjectural (numerics only): 36 systems with drift in `[-0.475, -0.0004]`, 80 starting points
each, all periodic; see the module docstring.  The conjugate performs a walk with negative drift
on a lattice, as in `3x + 1`; no proof mechanism is known.  The uniformly contracting case is
`eventuallyPeriodic_of_all_pisot`. -/
def CollatzRegime : Prop :=
  ∀ γ : List (Zsqrtd 2), IsSystem γ → conjDrift γ < 0 →
    ∀ x, FieldPoint x → EventuallyPeriodic (sysStep (γ.map σ₁)) x

/-- **Open node: the Borel regime.**  Positive conjugate drift forces every field point that is
not eventually periodic to visit each branch with its Lebesgue frequency.  For `γ = [2, 2]` this
is simple normality in base 2 of every irrational of `ℚ(√2)`.

Conjectural (numerics only): one escaping orbit of the system `[2 + √2, √2]` has second-digit
frequency `0.70716` against `0.70711` at 300000 steps.  No single algebraic irrational is known
to be simply normal in base 2. -/
def BorelRegime : Prop :=
  ∀ γ : List (Zsqrtd 2), IsSystem γ → 0 < conjDrift γ →
    ∀ x, FieldPoint x → ¬ EventuallyPeriodic (sysStep (γ.map σ₁)) x →
      ∀ j (hj : j < γ.length), Tendsto
        (fun n : ℕ => (((Finset.range n).filter
          (fun m => sysDigit (γ.map σ₁) ((sysStep (γ.map σ₁))^[m] x) = j)).card : ℝ) / n)
        atTop (𝓝 (1 / σ₁ (γ.get ⟨j, hj⟩)))

end NormalNumbers.ConjugateDrift
