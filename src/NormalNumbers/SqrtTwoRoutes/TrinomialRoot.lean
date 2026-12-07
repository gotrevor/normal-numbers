/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.TrinomialDegreeDigits
import NormalNumbers.SqrtTwoRoutes.TrinomialFloor
import NormalNumbers.SqrtTwoRoutes.TrinomialMinpoly

/-!
# The canonical small root of `X^d - 4X + 2`

Read `../../../MAZE.md` (row "Trinomial family: every word in the small root").

Contents: `root d hd`, the unique
real root in `[0, 1]` (`root_spec`, `root_unique`), of exact degree `d` (`exact_degree`), and
`eventual_root_block`, the floor bridge phrased for this root.
-/

namespace NormalNumbers.SqrtTwoRoutes.TrinomialRoot
open Filter

/-- The unique root in the unit interval, chosen independently of every target word. -/
noncomputable def root (d : ℕ) (hd : 8≤d) : ℝ :=
  (TrinomialDegreeDigits.small_branch d hd).choose / 2

theorem root_spec (d : ℕ) (hd : 8≤d) :
    root d hd ∈ Set.Icc 0 1 ∧ (root d hd)^d-4*root d hd+2=0 ∧
    (2*root d hd)^d≤2 ∧ 1≤2*root d hd := by
  let z := (TrinomialDegreeDigits.small_branch d hd).choose
  obtain ⟨hz1,hz2,hpow,he⟩ := (TrinomialDegreeDigits.small_branch d hd).choose_spec
  change 1≤z at hz1
  change z≤2 at hz2
  change z^d≤2 at hpow
  change z^d=2^(d+1)*(z-1) at he
  change z/2 ∈ Set.Icc 0 1 ∧ (z/2)^d-4*(z/2)+2=0 ∧ (2*(z/2))^d≤2 ∧ 1≤2*(z/2)
  rw [show 2*(z/2)=z by ring]
  refine ⟨⟨by linarith,by linarith⟩,?_,hpow,hz1⟩
  rw [div_pow,he,pow_succ]
  field_simp
  ring

theorem root_unique (d : ℕ) (hd : 8≤d) {x : ℝ} (hx : x ∈ Set.Icc 0 1) (h : x^d-4*x+2=0) :
    x = root d hd :=
  TrinomialMinpoly.unique_unit_root d hx (root_spec d hd).1 h (root_spec d hd).2.1

theorem exact_degree (d : ℕ) (hd : 8≤d) : (minpoly ℚ (root d hd)).natDegree=d :=
  TrinomialMinpoly.root_degree (by omega) (root_spec d hd).2.1

/-- For each fixed coefficient order, read it in the unscaled root of every
sufficiently large degree by taking one binary shift and one remainder. -/
theorem eventual_root_block (r : ℕ) : ∀ᶠ d : ℕ in atTop, ∀ hd : 8≤d,
    ⌊(2:ℝ)^(1+(d+1)*(r+1))*root d hd⌋₊ % 2^(d+1) =
      ((d*(r+1)).choose r/(r+1)) % 2^(d+1) := by
  filter_upwards [TrinomialFloor.eventually_size (r+1)] with d hsize hd
  obtain ⟨hx,he,hpow,h1⟩ := root_spec d hd
  have hb : (2*root d hd)^d = (2^(d+1):ℕ)*(2*root d hd-1) := by
    push_cast
    rw [mul_pow,pow_succ]
    linear_combination (2:ℝ)^d * he
  have h := TrinomialFloor.block_residue d r (by omega) hb h1 (by linarith [hx.2]) hpow hsize
  rw [pow_add,pow_one,pow_mul]
  rwa [show 2*((2:ℝ)^(d+1))^(r+1)*root d hd = ((2:ℝ)^(d+1))^(r+1)*(2*root d hd) by ring]

end NormalNumbers.SqrtTwoRoutes.TrinomialRoot
