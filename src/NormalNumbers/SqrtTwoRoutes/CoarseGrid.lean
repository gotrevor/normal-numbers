/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.ModGrid

/-!
# Coarse grids of denominator `P` and their lifts (four-run design, pieces 3 and 4)

Read `../../../MAZE.md` (row "All-phase Newton certificate at dyadic cuts", fibbinary cover).

`Coarse σ P E N`: every `r / P` is within `E` (mod 1) of the phase `F / σ` of a legal `F < 2^N`.

* `coarse_one`: `Coarse 1 0 0`.
* `lift`: legal labels `G i < 2^M` whose NORMALIZED phases `P · 2^(N+1) G i / σ` form an
  `η`-net of the circle, on top of `Coarse P E N`, give every target within `η / P + E` from a
  legal label below `2^(N+1+M)`.
* `refine`: if at a raw position `u' > N` the normalized rotation is rational up to `e`,
  `P 2^u' / σ = (p + e) / h + n`, with `h` odd and `p` coprime to `h`, `h ≤ 2^b`, then the
  modular grid (`ModGrid.mod_grid`) placed at `u'` refines `Coarse P E N` to
  `Coarse (P h) (E + 2^(b(b+3)) |e| / P) (u' + b(b+3))`.

**POSITIVE (kernel), elementary, any phase denominator `σ > 0`** (the `1/√2` route takes
`σ = √2`).  Scope: bookkeeping of the coarse
grid; the existence of good or bad positions and all length budgets are separate.
-/

namespace NormalNumbers.SqrtTwoRoutes.CoarseGrid

open Finset FibCover ModGrid

variable {σ : ℝ}

/-- Every `r / P` is within `E` (mod 1) of the phase of a legal label below `2^N`. -/
def Coarse (σ : ℝ) (P : ℕ) (E : ℝ) (N : ℕ) : Prop :=
  ∀ r : ℤ, ∃ F : ℕ, F < 2 ^ N ∧ Fib F ∧ ∃ k : ℤ, |(F : ℝ) / σ - r / P - k| ≤ E

theorem coarse_one : Coarse σ 1 0 0 := by
  intro r
  refine ⟨0, by norm_num, by decide, -r, ?_⟩
  simp

/-- **Lift.**  A normalized `η`-net above position `N + 1` plus `Coarse P E N` gives a cover of
radius `η / P + E`. -/
theorem lift {P N M : ℕ} (hP : 0 < P) {E η : ℝ} (hC : Coarse σ P E N) {ι : Type*} (G : ι → ℕ)
    (hG : ∀ i, Fib (G i) ∧ G i < 2 ^ M)
    (hnet : ∀ y : ℝ, ∃ i, ∃ k : ℤ, |(P : ℝ) * ((2 ^ (N + 1) * G i : ℕ) / σ) - y - k| ≤ η)
    (x : ℝ) : ∃ F : ℕ, F < 2 ^ (N + 1 + M) ∧ Fib F ∧ ∃ k : ℤ,
      |(F : ℝ) / σ - x - k| ≤ η / P + E := by
  obtain ⟨i, k, hk⟩ := hnet (P * x)
  obtain ⟨C, hCN, hCf, k', hk'⟩ := hC (-k)
  obtain ⟨hGf, hGM⟩ := hG i
  refine ⟨2 ^ (N + 1) * G i + C, ?_, SwitchGrid.concat hCf hGf hCN, k', ?_⟩
  · have : 2 ^ (N + 1) * G i + 2 ^ (N + 1) ≤ 2 ^ (N + 1) * 2 ^ M := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hGM
    have : C < 2 ^ (N + 1) := lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_add 2 (N + 1) M]; omega
  · have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    set φ : ℝ := ((2 ^ (N + 1) * G i : ℕ) : ℝ) / σ
    have h1 : |φ - x - k / P| ≤ η / P := by
      have : φ - x - k / P = ((P : ℝ) * φ - P * x - k) / P := by field_simp
      rw [this, abs_div, abs_of_pos hPr]
      exact div_le_div_of_nonneg_right hk hPr.le
    have e : ((2 ^ (N + 1) * G i + C : ℕ) : ℝ) / σ = φ + (C : ℝ) / σ := by
      simp only [φ]; push_cast; ring
    rw [e]
    have : φ + (C : ℝ) / σ - x - k' =
        (φ - x - k / P) + ((C : ℝ) / σ - ((-k : ℤ) : ℝ) / P - k') := by
      push_cast; ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add h1 hk')

/-- **Refinement through a near-rational position.** -/
theorem refine {P N u' b h p : ℕ} (hσ : 0 < σ) (hP : 0 < P) {E e : ℝ} (n : ℤ) (hC : Coarse σ P E N)
    (hNu : N + 1 ≤ u') (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b)
    (hrat : (P : ℝ) * (2 ^ u' / σ) = (p + e) / h + n) :
    Coarse σ (P * h) (E + 2 ^ (b * (b + 3)) * |e| / P) (u' + b * (b + 3)) := by
  intro r
  have hh0 : 0 < h := hh.pos
  obtain ⟨lo, hi, hlh, hgrid⟩ := mod_grid h p b hh hp hb
  obtain ⟨S, -, hS⟩ := hgrid (r : ZMod h)
  set g := gval lo hi b S
  obtain ⟨hgf, hgb⟩ := gval_legal lo hi b hlh S
  -- p g = r + h j
  have hdvd : (h : ℤ) ∣ (p * g : ℕ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hS ⊢; rw [hS]; ring
  obtain ⟨j, hj⟩ := hdvd
  obtain ⟨C, hCN, hCf, k', hk'⟩ := hC (-(j + g * n))
  refine ⟨2 ^ u' * g + C, ?_, ?_, k', ?_⟩
  · have : 2 ^ u' * g + 2 ^ u' ≤ 2 ^ u' * 2 ^ (b * (b + 3)) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hgb
    have : C < 2 ^ u' := lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_add]; omega
  · obtain ⟨w, hw⟩ : ∃ w, u' = w + 1 := ⟨u' - 1, by omega⟩
    rw [hw]
    exact SwitchGrid.concat hCf hgf
      (lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have hσ0 : σ ≠ 0 := hσ.ne'
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
    have hjr : ((p * g : ℕ) : ℝ) = r + h * j := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hj; push_cast at this ⊢; linarith
    -- the phase of the new block
    have hphase : ((2 ^ u' * g : ℕ) : ℝ) / σ =
        r / (P * h) + (j + g * n) / P + g * e / (h * P) := by
      have : ((2 ^ u' * g : ℕ) : ℝ) / σ = g * ((P : ℝ) * (2 ^ u' / σ)) / P := by
        push_cast; field_simp
      rw [this, hrat]
      have hpg : (g : ℝ) * p = r + h * j := by rw [← hjr]; push_cast; ring
      field_simp
      linear_combination hpg
    have e1 : ((2 ^ u' * g + C : ℕ) : ℝ) / σ = ((2 ^ u' * g : ℕ) : ℝ) / σ + (C : ℝ) / σ := by
      push_cast; ring
    rw [e1, hphase]
    push_cast
    have key : r / (P * h) + (j + g * n) / P + g * e / (h * P) + (C : ℝ) / σ -
        r / ((P : ℝ) * h) - k' =
        g * e / (h * P) + ((C : ℝ) / σ - ((-(j + g * n) : ℤ) : ℝ) / P - k') := by
      push_cast; ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm E]
    refine add_le_add ?_ hk'
    have hg2 : (g : ℝ) ≤ 2 ^ (b * (b + 3)) := by exact_mod_cast hgb.le
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g),
      abs_of_pos (by positivity : (0 : ℝ) < h * P)]
    rw [div_le_div_iff₀ (by positivity) hPr]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
    have h0 : (0 : ℝ) ≤ 2 ^ (b * (b + 3)) * |e| := by positivity
    calc (g : ℝ) * |e| * P ≤ 2 ^ (b * (b + 3)) * |e| * P := by gcongr
      _ ≤ 2 ^ (b * (b + 3)) * |e| * (h * P) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPr.le h1) h0

/-- `Coarse` with a predicate `Q0` on the witnessing labels. -/
def CoarseQ (σ : ℝ) (P : ℕ) (E : ℝ) (N : ℕ) (Q0 : ℕ → Prop) : Prop :=
  ∀ r : ℤ, ∃ F : ℕ, F < 2 ^ N ∧ Fib F ∧ Q0 F ∧ ∃ k : ℤ, |(F : ℝ) / σ - r / P - k| ≤ E

theorem coarse_of_coarseQ {P N : ℕ} {E : ℝ} {Q0 : ℕ → Prop} (h : CoarseQ σ P E N Q0) :
    Coarse σ P E N := fun r => by
  obtain ⟨F, h1, h2, -, h4⟩ := h r; exact ⟨F, h1, h2, h4⟩

theorem coarseQ_one (Q0 : ℕ → Prop) (h0 : Q0 0) : CoarseQ σ 1 0 0 Q0 := by
  intro r
  refine ⟨0, by norm_num, by decide, h0, -r, ?_⟩
  simp

/-- **Refinement carrying a label predicate** `Q0` to `Q'`, closed under adding the new block. -/
theorem refineQ {P N u' b h p : ℕ} (hσ : 0 < σ) (hP : 0 < P) {E e : ℝ} (n : ℤ) {Q0 Q' : ℕ → Prop}
    (hC : CoarseQ σ P E N Q0)
    (hcl : ∀ C g, C < 2 ^ N → g < 2 ^ (b * (b + 3)) → Q0 C → Q' (2 ^ u' * g + C))
    (hNu : N + 1 ≤ u') (hh : Odd h) (hp : Nat.Coprime p h) (hb : h ≤ 2 ^ b)
    (hrat : (P : ℝ) * (2 ^ u' / σ) = (p + e) / h + n) :
    CoarseQ σ (P * h) (E + 2 ^ (b * (b + 3)) * |e| / P) (u' + b * (b + 3)) Q' := by
  intro r
  have hh0 : 0 < h := hh.pos
  obtain ⟨lo, hi, hlh, hgrid⟩ := mod_grid h p b hh hp hb
  obtain ⟨S, -, hS⟩ := hgrid (r : ZMod h)
  set g := gval lo hi b S
  obtain ⟨hgf, hgb⟩ := gval_legal lo hi b hlh S
  -- p g = r + h j
  have hdvd : (h : ℤ) ∣ (p * g : ℕ) - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hS ⊢; rw [hS]; ring
  obtain ⟨j, hj⟩ := hdvd
  obtain ⟨C, hCN, hCf, hCQ, k', hk'⟩ := hC (-(j + g * n))
  refine ⟨2 ^ u' * g + C, ?_, ?_, hcl C g hCN hgb hCQ, k', ?_⟩
  · have : 2 ^ u' * g + 2 ^ u' ≤ 2 ^ u' * 2 ^ (b * (b + 3)) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hgb
    have : C < 2 ^ u' := lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [pow_add]; omega
  · obtain ⟨w, hw⟩ : ∃ w, u' = w + 1 := ⟨u' - 1, by omega⟩
    rw [hw]
    exact SwitchGrid.concat hCf hgf
      (lt_of_lt_of_le hCN (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · have hσ0 : σ ≠ 0 := hσ.ne'
    have hPr : (0 : ℝ) < P := by exact_mod_cast hP
    have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
    have hjr : ((p * g : ℕ) : ℝ) = r + h * j := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hj; push_cast at this ⊢; linarith
    -- the phase of the new block
    have hphase : ((2 ^ u' * g : ℕ) : ℝ) / σ =
        r / (P * h) + (j + g * n) / P + g * e / (h * P) := by
      have : ((2 ^ u' * g : ℕ) : ℝ) / σ = g * ((P : ℝ) * (2 ^ u' / σ)) / P := by
        push_cast; field_simp
      rw [this, hrat]
      have hpg : (g : ℝ) * p = r + h * j := by rw [← hjr]; push_cast; ring
      field_simp
      linear_combination hpg
    have e1 : ((2 ^ u' * g + C : ℕ) : ℝ) / σ = ((2 ^ u' * g : ℕ) : ℝ) / σ + (C : ℝ) / σ := by
      push_cast; ring
    rw [e1, hphase]
    push_cast
    have key : r / (P * h) + (j + g * n) / P + g * e / (h * P) + (C : ℝ) / σ -
        r / ((P : ℝ) * h) - k' =
        g * e / (h * P) + ((C : ℝ) / σ - ((-(j + g * n) : ℤ) : ℝ) / P - k') := by
      push_cast; ring
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm E]
    refine add_le_add ?_ hk'
    have hg2 : (g : ℝ) ≤ 2 ^ (b * (b + 3)) := by exact_mod_cast hgb.le
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ g),
      abs_of_pos (by positivity : (0 : ℝ) < h * P)]
    rw [div_le_div_iff₀ (by positivity) hPr]
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
    have h0 : (0 : ℝ) ≤ 2 ^ (b * (b + 3)) * |e| := by positivity
    calc (g : ℝ) * |e| * P ≤ 2 ^ (b * (b + 3)) * |e| * P := by gcongr
      _ ≤ 2 ^ (b * (b + 3)) * |e| * (h * P) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPr.le h1) h0

end NormalNumbers.SqrtTwoRoutes.CoarseGrid
