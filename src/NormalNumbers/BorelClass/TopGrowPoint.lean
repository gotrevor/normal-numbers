/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.TopDimension
import NormalNumbers.BorelClass.TopGrowCert

/-!
# Robust choices: an infinite chain of nodes is a point of the joint set

Lane E, lap 10; see `TopGrowCert.lean`.

* `freeReal_of_nested`: nested free dyadic cells around a real `z` pin its floors and make it
  `11`-free.  The closed upper end of a cell is excluded because a free number cannot end in
  `11`: if `z` were the right end of the cell at step `k`, the cell at step `k + 2` would be
  `…11`.
* `chain_point`: an infinite chain of nodes (`TopGrow.Node`), each a refinement of the last,
  contains exactly one real `x`; it lies in `TopDimension.JointSet`, and `⌊2^(n k) x⌋ = X k` at
  every step.
-/

namespace NormalNumbers.BorelClass.TopGrow

open NormalNumbers.BorelClass.SquareWindow
open NormalNumbers.BorelClass.TopDimension

/-- `X / D = Q` as two inequalities. -/
private theorem div_bounds {X D Q : ℕ} (hD : 0 < D) (h : X / D = Q) :
    Q * D ≤ X ∧ X + 1 ≤ (Q + 1) * D := by
  subst h
  refine ⟨Nat.div_mul_le_self X D, ?_⟩
  have h1 := Nat.div_add_mod X D
  have h2 := Nat.mod_lt X hD
  nlinarith

/-- Nested cells: the cell at a later step refines the cell at an earlier one. -/
theorem nested_div {m Z : ℕ → ℕ} (hm : StrictMono m)
    (hnest : ∀ k, Z (k + 1) / 2 ^ (m (k + 1) - m k) = Z k) {k i : ℕ} (hki : k ≤ i) :
    Z i / 2 ^ (m i - m k) = Z k := by
  induction i, hki using Nat.le_induction with
  | base => simp
  | succ i hki ih =>
    have h1 : m k ≤ m i := hm.monotone hki
    have h2 : m i < m (i + 1) := hm (Nat.lt_succ_self i)
    have e : m (i + 1) - m k = (m (i + 1) - m i) + (m i - m k) := by omega
    rw [e, pow_add, ← Nat.div_div_eq_div_mul, hnest i, ih]

/-- **Nested free cells pin a real and make it `11`-free.** -/
theorem freeReal_of_nested {z : ℝ} {m Z : ℕ → ℕ} (hm : StrictMono m)
    (hfree : ∀ k, Free (Z k)) (hnest : ∀ k, Z (k + 1) / 2 ^ (m (k + 1) - m k) = Z k)
    (hlo : ∀ k, (Z k : ℝ) ≤ 2 ^ m k * z) (hhi : ∀ k, 2 ^ m k * z ≤ (Z k : ℝ) + 1) :
    (∀ k, ⌊(2 : ℝ) ^ m k * z⌋₊ = Z k) ∧ FreeReal z := by
  have hstrict : ∀ k, (2 : ℝ) ^ m k * z < (Z k : ℝ) + 1 := by
    intro k
    by_contra hcon
    have heq : (2 : ℝ) ^ m k * z = (Z k : ℝ) + 1 := le_antisymm (hhi k) (not_lt.mp hcon)
    have h1 : m k < m (k + 1) := hm (Nat.lt_succ_self k)
    have h2 : m (k + 1) < m (k + 2) := hm (Nat.lt_succ_self (k + 1))
    obtain ⟨d, hd⟩ : ∃ d, m (k + 2) = m k + (d + 2) := ⟨m (k + 2) - m k - 2, by omega⟩
    have hdiv : Z (k + 2) / 2 ^ (d + 2) = Z k := by
      have := nested_div hm hnest (show k ≤ k + 2 by omega)
      rwa [show m (k + 2) - m k = d + 2 by omega] at this
    obtain ⟨_, hub⟩ := div_bounds (by positivity) hdiv
    have hreal : ((Z k : ℝ) + 1) * 2 ^ (d + 2) ≤ (Z (k + 2) : ℝ) + 1 := by
      have := hhi (k + 2)
      rw [hd, pow_add] at this
      calc ((Z k : ℝ) + 1) * 2 ^ (d + 2) = 2 ^ m k * z * 2 ^ (d + 2) := by rw [heq]
        _ = 2 ^ m k * 2 ^ (d + 2) * z := by ring
        _ ≤ _ := this
    have hnat : (Z k + 1) * 2 ^ (d + 2) ≤ Z (k + 2) + 1 := by exact_mod_cast hreal
    have heqn : Z (k + 2) + 1 = (Z k + 1) * 2 ^ (d + 2) := le_antisymm hub hnat
    have hq : Z (k + 2) + 1 = 4 * ((Z k + 1) * 2 ^ d) := by rw [heqn, pow_add]; ring
    have hpos : 0 < (Z k + 1) * 2 ^ d := by positivity
    have hne := (hfree (k + 2)).mod_four_ne
    generalize (Z k + 1) * 2 ^ d = q at hq hpos
    omega
  have hfloor : ∀ k, ⌊(2 : ℝ) ^ m k * z⌋₊ = Z k := by
    intro k
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) (hlo k))]
    exact ⟨hlo k, hstrict k⟩
  refine ⟨hfloor, ?_⟩
  intro N
  have hk : N + 2 ≤ m (N + 2) := hm.id_le (N + 2)
  obtain ⟨e, he⟩ : ∃ e, m (N + 2) = N + 2 + e := ⟨m (N + 2) - (N + 2), by omega⟩
  have key : ⌊(2 : ℝ) ^ (N + 2) * z⌋₊ = Z (N + 2) / 2 ^ e := by
    rw [← hfloor (N + 2), he, ← Nat.floor_div_natCast]
    congr 1
    push_cast
    rw [pow_add, eq_div_iff (by positivity)]
    ring
  rw [key]
  exact ((hfree (N + 2)).div e).mod_four_ne

/-- An infinite chain of nodes, each refining the last by `s k ≥ 1` bits. -/
structure Chain where
  n : ℕ → ℕ
  X : ℕ → ℕ
  Y : ℕ → ℕ
  s : ℕ → ℕ
  node : ∀ k, Node (n k) (X k) (Y k)
  hs : ∀ k, 1 ≤ s k
  hn : ∀ k, n (k + 1) = n k + s k
  hX : ∀ k, X (k + 1) / 2 ^ s k = X k
  hY : ∀ k, Y (k + 1) / 2 ^ s k = Y k

/-- **A chain of nodes is a point of the joint set**, and the chain reads off its floors. -/
theorem chain_point (c : Chain) :
    ∃ x ∈ JointSet, ∀ k, ⌊(2 : ℝ) ^ c.n k * x⌋₊ = c.X k := by
  have hnmono : StrictMono c.n := strictMono_nat_of_lt_succ (fun k => by
    have := c.hn k; have := c.hs k; omega)
  have hn40 : ∀ k, 40 ≤ c.n k := fun k => (c.node k).hn
  have hXnest : ∀ k, c.X (k + 1) / 2 ^ (c.n (k + 1) - c.n k) = c.X k := by
    intro k
    rw [show c.n (k + 1) - c.n k = c.s k by have := c.hn k; omega]
    exact c.hX k
  -- any cell's left end is below any cell's right end
  have hcmp : ∀ i k, (c.X i : ℝ) / 2 ^ c.n i ≤ ((c.X k : ℝ) + 1) / 2 ^ c.n k := by
    intro i k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total i k with hik | hki
    · have hd := nested_div hnmono hXnest hik
      obtain ⟨hl, _⟩ := div_bounds (by positivity) hd
      have hle : c.n i ≤ c.n k := hnmono.monotone hik
      have e : (2 : ℝ) ^ c.n k = 2 ^ c.n i * 2 ^ (c.n k - c.n i) := by
        rw [← pow_add]; congr 1; omega
      have hl' : (c.X i : ℝ) * 2 ^ (c.n k - c.n i) ≤ c.X k := by exact_mod_cast hl
      have hp : (0 : ℝ) < 2 ^ c.n i := by positivity
      have hmul := mul_le_mul_of_nonneg_left hl' hp.le
      rw [e]
      nlinarith
    · have hd := nested_div hnmono hXnest hki
      obtain ⟨_, hu⟩ := div_bounds (by positivity) hd
      have hle : c.n k ≤ c.n i := hnmono.monotone hki
      have e : (2 : ℝ) ^ c.n i = 2 ^ c.n k * 2 ^ (c.n i - c.n k) := by
        rw [← pow_add]; congr 1; omega
      have hu' : (c.X i : ℝ) + 1 ≤ ((c.X k : ℝ) + 1) * 2 ^ (c.n i - c.n k) := by
        exact_mod_cast hu
      have hp : (0 : ℝ) < 2 ^ c.n k := by positivity
      have hmul := mul_le_mul_of_nonneg_left hu' hp.le
      rw [e]
      nlinarith
  have hbdd : BddAbove (Set.range fun k => (c.X k : ℝ) / 2 ^ c.n k) :=
    ⟨((c.X 0 : ℝ) + 1) / 2 ^ c.n 0, by rintro _ ⟨i, rfl⟩; exact hcmp i 0⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ⨆ k, (c.X k : ℝ) / 2 ^ c.n k := ⟨_, rfl⟩
  have hlo : ∀ k, (c.X k : ℝ) ≤ 2 ^ c.n k * x := by
    intro k
    have h1 : (c.X k : ℝ) / 2 ^ c.n k ≤ x := by rw [hx]; exact le_ciSup hbdd k
    have hp : (0 : ℝ) < 2 ^ c.n k := by positivity
    have := (div_le_iff₀ hp).mp h1
    linarith
  have hhi : ∀ k, 2 ^ c.n k * x ≤ (c.X k : ℝ) + 1 := by
    intro k
    have h1 : x ≤ ((c.X k : ℝ) + 1) / 2 ^ c.n k := by
      rw [hx]; exact ciSup_le (fun i => hcmp i k)
    have hp : (0 : ℝ) < 2 ^ c.n k := by positivity
    have := (le_div_iff₀ hp).mp h1
    linarith
  have hx0 : 0 ≤ x := by
    have h1 := hlo 0
    have hp : (0 : ℝ) < 2 ^ c.n 0 := by positivity
    have h0 : (0 : ℝ) ≤ c.X 0 := Nat.cast_nonneg _
    by_contra hneg
    rw [not_le] at hneg
    have := mul_pos hp (neg_pos.mpr hneg)
    linarith
  have hx1 : x < 1 := by
    have h1 := hhi 0
    have h2 : (c.X 0 : ℝ) + 1 < 2 ^ c.n 0 := by exact_mod_cast node_lt (c.node 0)
    have hp : (0 : ℝ) < 2 ^ c.n 0 := by positivity
    by_contra hge
    rw [not_lt] at hge
    have := mul_le_mul_of_nonneg_left hge hp.le
    linarith
  -- the square lies in the `y`-cells
  have hY : ∀ k, (c.Y k : ℝ) ≤ 2 ^ (c.n k - 1) * x ^ 2 ∧
      2 ^ (c.n k - 1) * x ^ 2 ≤ (c.Y k : ℝ) + 1 := by
    intro k
    obtain ⟨hc1, hc2⟩ := node_cell (c.node k)
    have hn := hn40 k
    have hl := hlo k
    have hh := hhi k
    have hc1' : (c.Y k : ℝ) * 2 ^ (c.n k + 1) ≤ (c.X k : ℝ) * c.X k := by exact_mod_cast hc1
    have hc2' : ((c.X k : ℝ) + 1) * ((c.X k : ℝ) + 1) ≤ ((c.Y k : ℝ) + 1) * 2 ^ (c.n k + 1) := by
      exact_mod_cast hc2
    have hX0 : (0 : ℝ) ≤ c.X k := Nat.cast_nonneg _
    have hp : (0 : ℝ) < 2 ^ (c.n k + 1) := by positivity
    have e : ((2 : ℝ) ^ c.n k * x) * (2 ^ c.n k * x)
        = 2 ^ (c.n k + 1) * (2 ^ (c.n k - 1) * x ^ 2) := by
      have h2 : (2 : ℝ) ^ c.n k * 2 ^ c.n k = 2 ^ (c.n k + 1) * 2 ^ (c.n k - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc ((2 : ℝ) ^ c.n k * x) * (2 ^ c.n k * x) = (2 ^ c.n k * 2 ^ c.n k) * x ^ 2 := by ring
        _ = 2 ^ (c.n k + 1) * (2 ^ (c.n k - 1) * x ^ 2) := by rw [h2]; ring
    have hu0 : (0 : ℝ) ≤ 2 ^ c.n k * x := le_trans hX0 hl
    have hu1 := mul_self_le_mul_self hX0 hl
    have hu2 := mul_self_le_mul_self hu0 hh
    rw [e] at hu1 hu2
    constructor
    · exact le_of_mul_le_mul_left (by linarith) hp
    · exact le_of_mul_le_mul_left (by linarith) hp
  have hmY : StrictMono (fun k => c.n k - 1) := by
    intro a b hab
    have h1 := hnmono hab
    have h2 := hn40 a
    show c.n a - 1 < c.n b - 1
    omega
  have hYnest : ∀ k, c.Y (k + 1) / 2 ^ (c.n (k + 1) - 1 - (c.n k - 1)) = c.Y k := by
    intro k
    have h1 := c.hn k
    have h2 := hn40 k
    rw [show c.n (k + 1) - 1 - (c.n k - 1) = c.s k by omega]
    exact c.hY k
  obtain ⟨hfl, hfx⟩ := freeReal_of_nested hnmono (fun k => (c.node k).fX) hXnest hlo hhi
  obtain ⟨_, hfx2⟩ := freeReal_of_nested (z := x ^ 2) (m := fun k => c.n k - 1) (Z := c.Y) hmY
    (fun k => (c.node k).fY) hYnest (fun k => (hY k).1) (fun k => (hY k).2)
  exact ⟨x, ⟨hx0, hx1, hfx, hfx2⟩, hfl⟩

end NormalNumbers.BorelClass.TopGrow
