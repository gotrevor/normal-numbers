/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.SqrtTwoRoutes.HoleEntropyWall

/-!
# Three `11`-free irrationals with sum exactly `1`: the linear-trace control

The target here is any algebraic irrational.  The three real conjugates
of a totally real cubic satisfy the trace relation `x + y + z = Tr ∈ ℚ`.  This file shows that
the trace relation alone cannot force `11` in any one of them.

Construction, in base `4` (`blockReal 2`), with `c : ℕ → Bool` choosing block pair `j`:

| block | `x` | `y` | `z` |
|---|---|---|---|
| `2j`, `c j` | `10` | `00` | `01` |
| `2j`, `¬ c j` | `00` | `01` | `10` |
| `2j + 1` | `10` | `01` | `00` |

Each block triple sums to `3`, and `0.333…₄ = 1`, so `x + y + z = 1` with no carries
(`trace_sum`).  A block real with blocks `≤ 2` is `11`-free once every odd block (`01`) is
followed by a block `< 2` (`no11_of_blocks`).  The only forbidden transition, `z`-block `01` then
`10`, never occurs, because every odd-indexed block of `z` is `00`.  Each coordinate reads `c`
off one digit, so all three maps are injective, and the cocountably many `c` with three irrational
coordinates give uncountably many triples.

* **`trace_family_not_countable`**: the triples `(x, y, z)` of irrationals with no `11` anywhere,
  pairwise distinct, and `x + y + z = 1`, form an uncountable set.
* `exists_trace_elevenFree`: in particular one exists.

**Weight: a scoped wall (calibration).**  An argument whose only input about an algebraic
irrational is a *linear* rational relation with other `11`-free reals (a trace or another
rational linear form among conjugates) cannot force `11`.  These three numbers are not
algebraic, and they satisfy none of the nonlinear constraints `e₂, e₃ ∈ ℚ`.  So the file says
nothing about arguments that use the full minimal polynomial (the norm and `x² = 2` routes of
this lane).  It supports the map's statement that linear set relations are walled.
-/

namespace NormalNumbers.SqrtTwoRoutes.TraceElevenFree

open NormalNumbers TriplePin PeriodicSound HoleEntropyWall

/-! ## `11`-freeness of base-`4` block reals -/

/-- **Blocks `≤ 2` with every odd block followed by a block `< 2` give no `11`.** -/
theorem no11_of_blocks (B : ℕ → ℕ) (hB : ∀ k, B k ≤ 2)
    (hodd : ∀ k, B k % 2 = 1 → B (k + 1) < 2) (n : ℕ) :
    ¬ OccursAt 2 (blockReal 2 B) [1, 1] n := by
  intro h
  have hB' : ∀ k, B k + 2 ≤ 2 ^ 2 := fun k => by have := hB k; norm_num; omega
  have h0 : dg (blockReal 2 B) n = 1 := h 0 (by simp)
  have h1 : dg (blockReal 2 B) (n + 1) = 1 := h 1 (by simp)
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k = 2 * k + 0 by ring, dg_blockReal (by norm_num) hB' k 0 (by norm_num)] at h0
    rw [show 2 * k + 0 + 1 = 2 * k + 1 by ring,
      dg_blockReal (by norm_num) hB' k 1 (by norm_num)] at h1
    have := hB k
    norm_num at h0 h1
    omega
  · rw [dg_blockReal (by norm_num) hB' k 1 (by norm_num)] at h0
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) + 0 by ring,
      dg_blockReal (by norm_num) hB' (k + 1) 0 (by norm_num)] at h1
    have := hodd k (by norm_num at h0; omega)
    norm_num at h1
    omega

/-! ## The three block sequences -/

/-- Blocks of `x`. -/
def bx (c : ℕ → Bool) (k : ℕ) : ℕ := if k % 2 = 0 then (if c (k / 2) then 2 else 0) else 2
/-- Blocks of `y`. -/
def bY (c : ℕ → Bool) (k : ℕ) : ℕ := if k % 2 = 0 then (if c (k / 2) then 0 else 1) else 1
/-- Blocks of `z`. -/
def bz (c : ℕ → Bool) (k : ℕ) : ℕ := if k % 2 = 0 then (if c (k / 2) then 1 else 2) else 0

/-- The three coordinates. -/
noncomputable def tx (c : ℕ → Bool) : ℝ := blockReal 2 (bx c)
noncomputable def ty (c : ℕ → Bool) : ℝ := blockReal 2 (bY c)
noncomputable def tz (c : ℕ → Bool) : ℝ := blockReal 2 (bz c)

theorem bx_le (c : ℕ → Bool) (k : ℕ) : bx c k ≤ 2 := by unfold bx; split_ifs <;> norm_num
theorem bY_le (c : ℕ → Bool) (k : ℕ) : bY c k ≤ 2 := by unfold bY; split_ifs <;> norm_num
theorem bz_le (c : ℕ → Bool) (k : ℕ) : bz c k ≤ 2 := by unfold bz; split_ifs <;> norm_num

theorem bound_of_le {B : ℕ → ℕ} (h : ∀ k, B k ≤ 2) (k : ℕ) : B k + 2 ≤ 2 ^ 2 := by
  have := h k; norm_num; omega

theorem tx_no11 (c : ℕ → Bool) (n : ℕ) : ¬ OccursAt 2 (tx c) [1, 1] n :=
  no11_of_blocks _ (bx_le c) (fun k hk => by
    unfold bx at hk ⊢
    split_ifs at hk ⊢) n

theorem ty_no11 (c : ℕ → Bool) (n : ℕ) : ¬ OccursAt 2 (ty c) [1, 1] n :=
  no11_of_blocks _ (bY_le c) (fun k _ => by
    unfold bY
    split_ifs
    all_goals omega) n

theorem tz_no11 (c : ℕ → Bool) (n : ℕ) : ¬ OccursAt 2 (tz c) [1, 1] n :=
  no11_of_blocks _ (bz_le c) (fun k hk => by
    unfold bz at hk ⊢
    split_ifs at hk ⊢
    all_goals omega) n

/-! ## The trace relation -/

theorem summable_of_le {B : ℕ → ℕ} (h : ∀ k, B k ≤ 2) :
    Summable fun j => (B j : ℝ) / (2 ^ 2) ^ (j + 1) :=
  summable_block (by norm_num) (bound_of_le h)

/-- **`x + y + z = 1`.** -/
theorem trace_sum (c : ℕ → Bool) : tx c + ty c + tz c = 1 := by
  unfold tx ty tz blockReal
  rw [← (summable_of_le (bx_le c)).tsum_add (summable_of_le (bY_le c)),
    ← ((summable_of_le (bx_le c)).add (summable_of_le (bY_le c))).tsum_add
      (summable_of_le (bz_le c))]
  have h3 : ∀ j, (bx c j : ℝ) / (2 ^ 2) ^ (j + 1) + (bY c j : ℝ) / (2 ^ 2) ^ (j + 1) +
      (bz c j : ℝ) / (2 ^ 2) ^ (j + 1) = 3 / (2 ^ 2) ^ (j + 1) := by
    intro j
    have : (bx c j : ℝ) + bY c j + bz c j = 3 := by
      have : bx c j + bY c j + bz c j = 3 := by unfold bx bY bz; split_ifs <;> rfl
      exact_mod_cast this
    rw [← this]; ring
  simp_rw [h3]
  rw [tsum_geom_c (by norm_num)]
  norm_num

/-! ## Distinctness and injectivity -/

theorem dg_eq_block {B : ℕ → ℕ} (h : ∀ k, B k ≤ 2) (k r : ℕ) (hr : r < 2) :
    dg (blockReal 2 B) (2 * k + r) = B k / 2 ^ (1 - r) % 2 :=
  dg_blockReal (by norm_num) (bound_of_le h) k r hr

theorem pairwise_ne (c : ℕ → Bool) : tx c ≠ ty c ∧ ty c ≠ tz c ∧ tx c ≠ tz c := by
  have ex := dg_eq_block (bx_le c) 1 0 (by norm_num)
  have ey := dg_eq_block (bY_le c) 1 0 (by norm_num)
  have ey' := dg_eq_block (bY_le c) 1 1 (by norm_num)
  have ez := dg_eq_block (bz_le c) 1 0 (by norm_num)
  have ez' := dg_eq_block (bz_le c) 1 1 (by norm_num)
  simp only [bx, bY, bz] at ex ey ey' ez ez'
  norm_num at ex ey ey' ez ez'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold tx ty at h; rw [h] at ex; omega
  · unfold ty tz at h; rw [h] at ey'; omega
  · unfold tx tz at h; rw [h] at ex; omega

/-- A map reading each `c j` off a fixed digit is injective. -/
theorem injective_of_digit (f : (ℕ → Bool) → ℝ) (pos : ℕ → ℕ) (a b : ℕ) (hab : a ≠ b)
    (h : ∀ c j, dg (f c) (pos j) = if c j then a else b) : Function.Injective f := by
  intro c c' hcc
  funext j
  have e := h c j
  rw [hcc, h c' j] at e
  cases hc : c j <;> cases hc' : c' j <;> simp_all

theorem tx_injective : Function.Injective tx := by
  refine injective_of_digit tx (fun j => 2 * (2 * j) + 0) 1 0 (by norm_num) fun c j => ?_
  unfold tx; rw [dg_eq_block (bx_le c) _ 0 (by norm_num)]; unfold bx
  simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  split_ifs <;> norm_num

theorem ty_injective : Function.Injective ty := by
  refine injective_of_digit ty (fun j => 2 * (2 * j) + 1) 0 1 (by norm_num) fun c j => ?_
  unfold ty; rw [dg_eq_block (bY_le c) _ 1 (by norm_num)]; unfold bY
  simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  split_ifs <;> norm_num

theorem tz_injective : Function.Injective tz := by
  refine injective_of_digit tz (fun j => 2 * (2 * j) + 0) 0 1 (by norm_num) fun c j => ?_
  unfold tz; rw [dg_eq_block (bz_le c) _ 0 (by norm_num)]; unfold bz
  simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  split_ifs <;> norm_num

/-! ## Uncountably many irrational triples -/

theorem countable_not_irrational : Set.Countable {x : ℝ | ¬ Irrational x} := by
  have : {x : ℝ | ¬ Irrational x} = Set.range ((↑) : ℚ → ℝ) := by
    ext x; simp [Irrational]
  rw [this]; exact Set.countable_range _

/-- The set of the theorem. -/
def TraceTriples : Set (ℝ × ℝ × ℝ) :=
  {t | Irrational t.1 ∧ Irrational t.2.1 ∧ Irrational t.2.2 ∧ t.1 + t.2.1 + t.2.2 = 1 ∧
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
    (∀ n, ¬ OccursAt 2 t.1 [1, 1] n) ∧ (∀ n, ¬ OccursAt 2 t.2.1 [1, 1] n) ∧
    (∀ n, ¬ OccursAt 2 t.2.2 [1, 1] n)}

/-- **Uncountably many `11`-free irrational triples with sum `1`.** -/
theorem trace_family_not_countable : ¬ TraceTriples.Countable := by
  intro hT
  set bad := tx ⁻¹' {x | ¬ Irrational x} ∪ ty ⁻¹' {x | ¬ Irrational x} ∪
    tz ⁻¹' {x | ¬ Irrational x}
  have hbad : bad.Countable :=
    ((countable_not_irrational.preimage tx_injective).union
      (countable_not_irrational.preimage ty_injective)).union
      (countable_not_irrational.preimage tz_injective)
  set f : (ℕ → Bool) → ℝ × ℝ × ℝ := fun c => (tx c, ty c, tz c)
  have hf : Function.Injective f := fun c c' h => tx_injective (congrArg Prod.fst h)
  have hgood : (f ⁻¹' TraceTriples).Countable := hT.preimage hf
  have huniv : (Set.univ : Set (ℕ → Bool)) ⊆ f ⁻¹' TraceTriples ∪ bad := by
    intro c _
    by_cases hx : Irrational (tx c)
    · by_cases hy : Irrational (ty c)
      · by_cases hz : Irrational (tz c)
        · left
          obtain ⟨n1, n2, n3⟩ := pairwise_ne c
          exact ⟨hx, hy, hz, trace_sum c, n1, n2, n3, tx_no11 c, ty_no11 c, tz_no11 c⟩
        · right; right; exact hz
      · right; left; right; exact hy
    · right; left; left; exact hx
  exact not_countable_cantor (Set.countable_univ_iff.mp ((hgood.union hbad).mono huniv))

theorem exists_trace_elevenFree : ∃ t, t ∈ TraceTriples := by
  by_contra h
  push Not at h
  exact trace_family_not_countable (by
    rw [Set.eq_empty_of_forall_notMem h]; exact Set.countable_empty)

end NormalNumbers.SqrtTwoRoutes.TraceElevenFree
