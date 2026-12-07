/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopGrowPoint

/-!
# The joint set `{x : x and x² both 11-free}` is large: `JointSetCellsGrow` is a theorem

Lane E, lap 10; see `TopGrowCert.lean` (the robust-choice
tree, integer part) and `TopGrowPoint.lean` (a chain of nodes is a point of the joint set).

* `cells_grow`: `2^m ≤ #cells (40 + 15 m)`: the number of dyadic cells of side `2^(-n)` meeting
  `TopDimension.JointSet` grows at least like `2^(n/15)`.  With
  `TopDimension.cells_ncard_below_golden` (`O((8/5)^n)`): the box dimension of the joint set lies
  in `[1/15, log₂ (8/5)] ≈ [0.067, 0.678]`.
* `jointSetCellsGrow : TopDimension.JointSetCellsGrow` (rate `101/100`, every `n`).

**How.**  Every node of the tree (`TopGrow.Node`) has two children with distinct `x`-cells at most
15 bits deeper (`node_step`), whatever the low bits are; a path of the tree is a chain, hence a
point of the joint set (`chain_point`) whose floors are the `x`-cells of the path.  Two paths that
differ at step `i` have different floors at the depth of step `i + 1`.

**The carry.**  The certificate is a statement about carries: the multiplier `w = x` is
non-resonant (the resonant `w = 1/2`, where the square is a shift, fails the same check), and the
freedom in the next block of `x` is used to steer the carry of `x²` into the target window.
Kernel-checked modulo one compiled finite computation (`TopGrow.cert`).
-/

namespace NormalNumbers.BorelClass.TopGrow

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopSquare
open NormalNumbers.BorelClass.TopDimension

/-- A node, bundled. -/
structure St where
  n : ℕ
  X : ℕ
  Y : ℕ
  node : Node n X Y

/-- The root of the tree. -/
def root : St := ⟨40, X0, Y0, node_root⟩

theorem div_append {X h s : ℕ} (hh : h < 2 ^ s) : (X * 2 ^ s + h) / 2 ^ s = X := by
  rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hh, add_zero]

/-- Two children of a node, as bundled nodes. -/
theorem exists_children (σ : St) : ∃ s : ℕ, ∃ τ₁ τ₂ : St, 1 ≤ s ∧ s ≤ 15 ∧
    τ₁.n = σ.n + s ∧ τ₂.n = σ.n + s ∧ τ₁.X / 2 ^ s = σ.X ∧ τ₂.X / 2 ^ s = σ.X ∧
    τ₁.Y / 2 ^ s = σ.Y ∧ τ₂.Y / 2 ^ s = σ.Y ∧ τ₁.X ≠ τ₂.X := by
  obtain ⟨s, h₁, h₂, j₁, j₂, hs1, hs15, hne, hh1, hh2, hj1, hj2, N1, N2⟩ := node_step σ.node
  refine ⟨s, ⟨_, _, _, N1⟩, ⟨_, _, _, N2⟩, hs1, hs15, rfl, rfl, div_append hh1, div_append hh2,
    div_append hj1, div_append hj2, ?_⟩
  show σ.X * 2 ^ s + h₁ ≠ σ.X * 2 ^ s + h₂
  intro e
  exact hne (Nat.add_left_cancel e)

/-- The block length chosen at a node. -/
noncomputable def blk (σ : St) : ℕ := (exists_children σ).choose

/-- The two children chosen at a node. -/
noncomputable def kid (σ : St) : Bool → St
  | true => (exists_children σ).choose_spec.choose
  | false => (exists_children σ).choose_spec.choose_spec.choose

theorem kid_spec (σ : St) : 1 ≤ blk σ ∧ blk σ ≤ 15 ∧ (∀ b, (kid σ b).n = σ.n + blk σ) ∧
    (∀ b, (kid σ b).X / 2 ^ blk σ = σ.X) ∧ (∀ b, (kid σ b).Y / 2 ^ blk σ = σ.Y) ∧
    (kid σ true).X ≠ (kid σ false).X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    (exists_children σ).choose_spec.choose_spec.choose_spec
  refine ⟨h1, h2, fun b => ?_, fun b => ?_, fun b => ?_, h9⟩
  · cases b
    · exact h4
    · exact h3
  · cases b
    · exact h6
    · exact h5
  · cases b
    · exact h8
    · exact h7

/-- The path of the tree that follows the choices `β`. -/
noncomputable def path (β : ℕ → Bool) : ℕ → St
  | 0 => root
  | k + 1 => kid (path β k) (β k)

theorem path_succ (β : ℕ → Bool) (k : ℕ) : path β (k + 1) = kid (path β k) (β k) := rfl

theorem path_congr {β β' : ℕ → Bool} : ∀ {k : ℕ}, (∀ i < k, β i = β' i) → path β k = path β' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [path_succ, path_succ, path_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

theorem path_n_le (β : ℕ → Bool) : ∀ k, (path β k).n ≤ 40 + 15 * k
  | 0 => le_rfl
  | k + 1 => by
    have h1 := (kid_spec (path β k)).2.2.1 (β k)
    have h2 := (kid_spec (path β k)).2.1
    have h3 := path_n_le β k
    rw [path_succ, h1]
    omega

/-- The chain of a path. -/
noncomputable def chainOf (β : ℕ → Bool) : Chain where
  n k := (path β k).n
  X k := (path β k).X
  Y k := (path β k).Y
  s k := blk (path β k)
  node k := (path β k).node
  hs k := (kid_spec (path β k)).1
  hn k := (kid_spec (path β k)).2.2.1 (β k)
  hX k := (kid_spec (path β k)).2.2.2.1 (β k)
  hY k := (kid_spec (path β k)).2.2.2.2.1 (β k)

theorem exists_point (β : ℕ → Bool) :
    ∃ x ∈ JointSet, ∀ k, ⌊(2 : ℝ) ^ (path β k).n * x⌋₊ = (path β k).X :=
  chain_point (chainOf β)

/-- The point of the joint set at the end of a path. -/
noncomputable def pt (β : ℕ → Bool) : ℝ := (exists_point β).choose

theorem pt_mem (β : ℕ → Bool) : pt β ∈ JointSet := (exists_point β).choose_spec.1

theorem pt_floor (β : ℕ → Bool) (k : ℕ) : ⌊(2 : ℝ) ^ (path β k).n * pt β⌋₊ = (path β k).X :=
  (exists_point β).choose_spec.2 k

/-- Floors at a coarser depth are right shifts. -/
theorem floor_shift (x : ℝ) {n D : ℕ} (h : n ≤ D) :
    ⌊(2 : ℝ) ^ D * x⌋₊ / 2 ^ (D - n) = ⌊(2 : ℝ) ^ n * x⌋₊ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h2 : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel_left, ← Nat.floor_div_natCast]
  congr 1
  push_cast
  rw [pow_add, mul_right_comm, mul_div_assoc, div_self h2, mul_one]

theorem cells_finite (n : ℕ) : (cells n).Finite :=
  (Finset.finite_toSet (TopJ n)).subset (cells_subset n)

/-- **The cells of the joint set grow exponentially**: at least `2^m` dyadic cells of side
`2^(-(40 + 15 m))` meet `{x : x and x² both 11-free}`.  Kernel-checked modulo the one compiled
finite computation `TopGrow.cert`. -/
@[blueprint (title := "x and x^2 both 11-free: at least 2^m dyadic cells at depth 40 + 15 m (robust-choice tree)")]
theorem cells_grow (m : ℕ) : 2 ^ m ≤ (cells (40 + 15 * m)).ncard := by
  classical
  set D := 40 + 15 * m with hD
  let ext : (Fin m → Bool) → ℕ → Bool := fun b k => if h : k < m then b ⟨k, h⟩ else false
  let f : (Fin m → Bool) → ℕ := fun b => ⌊(2 : ℝ) ^ D * pt (ext b)⌋₊
  have hf_mem : ∀ b, f b ∈ cells D := fun b => ⟨pt (ext b), pt_mem _, rfl⟩
  have hf_inj : Function.Injective f := by
    intro b b' hbb
    by_contra hne
    have hex : ∃ i : ℕ, ∃ hi : i < m, b ⟨i, hi⟩ ≠ b' ⟨i, hi⟩ := by
      by_contra hcon
      push Not at hcon
      exact hne (funext fun ⟨i, hi⟩ => hcon i hi)
    obtain ⟨hi, hbi⟩ := Nat.find_spec hex
    have hmin : ∀ k < Nat.find hex, ext b k = ext b' k := by
      intro k hk
      have hnot := Nat.find_min hex hk
      push Not at hnot
      have hkm : k < m := lt_trans hk hi
      show (if h : k < m then b ⟨k, h⟩ else false) = (if h : k < m then b' ⟨k, h⟩ else false)
      rw [dif_pos hkm, dif_pos hkm]
      exact hnot hkm
    generalize Nat.find hex = i at hi hbi hmin
    have hpath : path (ext b') i = path (ext b) i := (path_congr hmin).symm
    have hbb' : ext b i ≠ ext b' i := by
      show (if h : i < m then b ⟨i, h⟩ else false) ≠ (if h : i < m then b' ⟨i, h⟩ else false)
      rw [dif_pos hi, dif_pos hi]
      exact hbi
    have hk := kid_spec (path (ext b) i)
    have hX : (path (ext b) (i + 1)).X ≠ (path (ext b') (i + 1)).X := by
      rw [path_succ, path_succ, hpath]
      cases h1 : ext b i <;> cases h2 : ext b' i
      · exact absurd (h1.trans h2.symm) hbb'
      · exact hk.2.2.2.2.2.symm
      · exact hk.2.2.2.2.2
      · exact absurd (h1.trans h2.symm) hbb'
    have hn : (path (ext b') (i + 1)).n = (path (ext b) (i + 1)).n := by
      rw [path_succ, path_succ, hpath, hk.2.2.1, hk.2.2.1]
    have hle : (path (ext b) (i + 1)).n ≤ D := le_trans (path_n_le _ _) (by omega)
    apply hX
    have e1 := pt_floor (ext b) (i + 1)
    have e2 := pt_floor (ext b') (i + 1)
    rw [hn] at e2
    rw [← e1, ← e2, ← floor_shift _ hle, ← floor_shift _ hle]
    exact congrArg (· / 2 ^ (D - (path (ext b) (i + 1)).n)) hbb
  have h1 : (Set.range f).ncard = 2 ^ m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    simp
  calc 2 ^ m = (Set.range f).ncard := h1.symm
    _ ≤ (cells D).ncard :=
      Set.ncard_le_ncard (Set.range_subset_iff.mpr hf_mem) (cells_finite D)

/-- Finer cells are at least as many. -/
theorem cells_ncard_mono (n : ℕ) : (cells n).ncard ≤ (cells (n + 1)).ncard := by
  have hsub : cells n ⊆ (fun X => X / 2) '' cells (n + 1) := by
    rintro X ⟨x, hx, rfl⟩
    refine ⟨⌊(2 : ℝ) ^ (n + 1) * x⌋₊, ⟨x, hx, rfl⟩, ?_⟩
    have h := floor_shift x (show n ≤ n + 1 by omega)
    rw [show n + 1 - n = 1 by omega, pow_one] at h
    exact h
  calc (cells n).ncard ≤ ((fun X => X / 2) '' cells (n + 1)).ncard :=
        Set.ncard_le_ncard hsub ((cells_finite (n + 1)).image _)
    _ ≤ (cells (n + 1)).ncard := Set.ncard_image_le (cells_finite (n + 1))

theorem cells_ncard_mono_add (n r : ℕ) : (cells n).ncard ≤ (cells (n + r)).ncard :=
  monotone_nat_of_le_succ (f := fun n => (cells n).ncard) cells_ncard_mono (Nat.le_add_right n r)

theorem one_le_cells (n : ℕ) : 1 ≤ (cells n).ncard := by
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos (cells_finite n)]
  exact ⟨⌊(2 : ℝ) ^ n * 0⌋₊, 0, zero_mem_jointSet, rfl⟩

theorem two_le_cells {n : ℕ} (hn : 1 ≤ n) : 2 ≤ (cells n).ncard := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h0 : (0 : ℕ) ∈ cells (k + 1) := ⟨0, zero_mem_jointSet, by simp⟩
  have h1 : 2 ^ k ∈ cells (k + 1) := by
    refine ⟨1 / 2, half_mem_jointSet, ?_⟩
    have e : (2 : ℝ) ^ (k + 1) * (1 / 2) = ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [e, Nat.floor_natCast]
  have hne : (0 : ℕ) ≠ 2 ^ k := (Nat.pos_iff_ne_zero.mp (by positivity)).symm
  calc 2 = ({0, 2 ^ k} : Set ℕ).ncard := (Set.ncard_pair hne).symm
    _ ≤ (cells (k + 1)).ncard :=
      Set.ncard_le_ncard (Set.insert_subset h0 (Set.singleton_subset_iff.mpr h1))
        (cells_finite (k + 1))

/-! ## The node `JointSetCellsGrow` -/

theorem pow_small : ∀ n < 55, 101 ^ n ≤ 2 * 100 ^ n := by decide

theorem pow_big_aux : ∀ k, 101 ^ (69 + 15 * k) ≤ 2 ^ (k + 1) * 100 ^ (69 + 15 * k) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have h15 : (101 : ℕ) ^ 15 ≤ 2 * 100 ^ 15 := by decide
    calc 101 ^ (69 + 15 * (k + 1)) = 101 ^ (69 + 15 * k) * 101 ^ 15 := by
          rw [← pow_add]; congr 1
      _ ≤ (2 ^ (k + 1) * 100 ^ (69 + 15 * k)) * (2 * 100 ^ 15) := Nat.mul_le_mul ih h15
      _ = 2 ^ (k + 1 + 1) * (100 ^ (69 + 15 * k) * 100 ^ 15) := by ring
      _ = 2 ^ (k + 1 + 1) * 100 ^ (69 + 15 * (k + 1)) := by rw [← pow_add]; congr 2

theorem pow_big (m r : ℕ) (hm : 1 ≤ m) (hr : r < 15) :
    101 ^ (40 + 15 * m + r) ≤ 2 ^ m * 100 ^ (40 + 15 * m + r) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hK := pow_big_aux k
  obtain ⟨d, hd⟩ : ∃ d, 40 + 15 * (k + 1) + r + d = 69 + 15 * k := ⟨14 - r, by omega⟩
  generalize 40 + 15 * (k + 1) + r = e at hd ⊢
  have h1 : 101 ^ e * 100 ^ d ≤ 101 ^ (e + d) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
  rw [hd] at h1
  have h2 : 101 ^ e * 100 ^ d ≤ 2 ^ (k + 1) * 100 ^ e * 100 ^ d := by
    calc 101 ^ e * 100 ^ d ≤ 101 ^ (69 + 15 * k) := h1
      _ ≤ 2 ^ (k + 1) * 100 ^ (69 + 15 * k) := hK
      _ = 2 ^ (k + 1) * 100 ^ e * 100 ^ d := by rw [← hd, pow_add (100 : ℕ) e d, mul_assoc]
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-- **`TopDimension.JointSetCellsGrow` holds**: the number of dyadic cells of side `2^(-n)`
meeting `{x : x and x² both 11-free}` is at least `(101/100)^n`, for every `n`.  (The tree gives
`2^(n/15)` asymptotically, `cells_grow`; the constant `101/100` absorbs the first `55` levels.)
Kernel-checked modulo the one compiled finite computation `TopGrow.cert`. -/
@[blueprint (title := "JointSetCellsGrow: the cells of {x : x, x^2 both 11-free} grow exponentially (positive lower box dimension)")]
theorem jointSetCellsGrow : JointSetCellsGrow := by
  refine ⟨101, 100, by norm_num, fun n => ?_⟩
  rcases Nat.lt_or_ge n 55 with h | h
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using one_le_cells 0
    · calc 101 ^ n ≤ 2 * 100 ^ n := pow_small n h
        _ ≤ (cells n).ncard * 100 ^ n := Nat.mul_le_mul_right _ (two_le_cells hpos)
  · obtain ⟨m, r, hr, rfl, hm⟩ : ∃ m r, r < 15 ∧ n = 40 + 15 * m + r ∧ 1 ≤ m :=
      ⟨(n - 40) / 15, (n - 40) % 15, Nat.mod_lt _ (by norm_num), by omega, by omega⟩
    have h1 : 2 ^ m ≤ (cells (40 + 15 * m + r)).ncard :=
      le_trans (cells_grow m) (cells_ncard_mono_add _ r)
    exact le_trans (pow_big m r hm hr) (Nat.mul_le_mul_right _ h1)

end NormalNumbers.BorelClass.TopGrow
