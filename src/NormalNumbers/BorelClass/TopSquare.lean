/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareWindow
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# The joint square rate read from the top: the whole pencil `x² - 2^L x + c`

Lane E, lap 6; see `SquareRate.lean` (the 2-adic count).

The 2-adic count `SquareRate.J_card_le` reaches the pencil `x² - 2^L x + c` only where its
Catalan blocks are displayed, `c < 2^(2L/3)` (`CubeBlock.SquareJointRate`).  For every `c` the
small root satisfies `2^L x = c + x²` with `0 < x² < 1`, so the binary expansion of `x²` is the
shift by `L` of that of `x`: an exception of the pencil is a point `x` with `x` and `x²` both
`11`-free.  Read at precision `2^(-L)`, its first `L` bits are `c` and the first `L` bits of `x²`
are the top half of `c²`, up to a carry `0, 1, 2` from below.  So the regime past the display is
the top-half (real) analogue of the 2-adic joint count.

* `TopJ n`: `X < 2^n` free whose top half `X·X / 2^n` is free after adding `0`, `1` or `2`.
* `free_floor`: if `⌊2^(n+2) x⌋ mod 4 ≠ 3` for all `n` (no `11` in `x`), every `⌊2^N x⌋` is free.
* `pencil_mem_topJ` (**the edge**): an `11`-free root `x ∈ (0, 1)` of `x² - 2^L x + c` has
  `c ∈ TopJ L`.  No display hypothesis: every `c`.
* `TopJointRate` (**open node**, the top-half joint rate `3/2`) and `pencilSet_ncard_le`: under
  it, the pencil at level `L` (height `2^L`) has `O((3/2)^L) = O(H^0.585)` exceptions, against
  the `fib (L + 2) ≈ H^0.694` free `c` (`TopJ_card_le_fib`).

**The carry.**  Over `𝔽₂((1/X))` the square of a series is its spread (Frobenius), so the top half
of a free square is free and the sibling count is all `fib (n + 2)` free `X`; the probe's control
(carry-less square) reproduces `fib (n + 2)` exactly.  A rate below `φ` here is a statement about
carries that run **down** the expansion (from deeper bits into the current window), the mirror of
the 2-adic tree, where they run up.
-/

namespace NormalNumbers.BorelClass.TopSquare

open NormalNumbers.BorelClass.SquareWindow

/-! ## The top-half joint set -/

/-- `X < 2^n`, `X` free, and the top half `X·X / 2^n` free after adding `0`, `1` or `2` (the carry
that the bits below precision `2^(-n)` can add). -/
def TopJ (n : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun X =>
    Free X ∧ (Free (X * X / 2 ^ n) ∨ Free (X * X / 2 ^ n + 1) ∨ Free (X * X / 2 ^ n + 2))

theorem mem_TopJ {n X : ℕ} : X ∈ TopJ n ↔ X < 2 ^ n ∧ Free X ∧
    (Free (X * X / 2 ^ n) ∨ Free (X * X / 2 ^ n + 1) ∨ Free (X * X / 2 ^ n + 2)) := by
  simp [TopJ]

theorem TopJ_subset_F (n : ℕ) : TopJ n ⊆ F n := by
  intro X hX
  rw [mem_TopJ] at hX
  exact mem_F.2 ⟨hX.1, hX.2.1⟩

/-- The trivial bound: every member of `TopJ n` is free. -/
theorem TopJ_card_le_fib (n : ℕ) : (TopJ n).card ≤ Nat.fib (n + 2) :=
  (Finset.card_le_card (TopJ_subset_F n)).trans (card_F_le n)

/-- **Open node: the joint square rate read from the top.**
`#{X < 2^n : X free, X·X / 2^n (+0, 1 or 2) free} = O((3/2)^n)`.

Evidence (`experiments/ruler_zero/probe6_topjoint.py`, exact integers, sound pruning, leaves
checked exactly): `#TopJ n` for `n = 20, 28, 36` is `3970, 59812, 764836`, rate per bit falling
`1.429, 1.388, 1.367` (from `n - 2` to `n`); without the carry fuzz the rate is `1.360` at
`n = 36`, and `1.327` on `X ≥ 2^(n-1)`.  Control: with the carry-less square the same count is
`fib (n + 2)` exactly (`n ≤ 22`).  The 2-adic tree (`SquareRate.J`) has rate `1.376` at `k = 32`.
Conjectured for `3/2`.

Why a proof is not immediate: in the 2-adic tree a window of `r²` is `T + u h` with `u` the low
part of `r`, and the carry runs from the bits already chosen into the new window (causal), which
is what the tile inequality of `SquareTile` consumes.  Here a window of `X²` is `A + σ h` with
`σ = 2x` read from the top bits, and the carry into it comes from the bits **below** it (not yet
chosen); a top-down tile has to carry the expected carry as state and check it one row later.
The multiplier `σ` is real, so its deep bits spill into the next window (an adversarial `d`, as
in `SquareTile`).  The strata are the distance of `x` to `1/2` (`x = 1/2 + 2^(-α-1) u`), the
mirror of `r ≡ 1 + 2^α`.

Status (lane E lap 11): still open at `3/2`.  Proved: rate `8/5` (`TopQueue.topJ_below_golden`)
and the floor `fib (n/2 + 2) ≤ #TopJ n` (`TopFloor.topJ_card_ge`).  The route to `3/2` by product
queue tiles is retired: `TopQueue.not_qTile32_four` is a theorem. -/
def TopJointRate : Prop := ∃ C : ℕ, ∀ n, 2 ^ n * (TopJ n).card ≤ C * 3 ^ n

/-! ## Floors of an `11`-free real -/

theorem free_of_mod_four {n : ℕ} (h : ∀ i, n / 2 ^ i % 4 ≠ 3) : Free n := by
  rw [free_iff_testBit]
  rintro i ⟨h1, h2⟩
  apply h i
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1 h2
  have : n / 2 ^ (i + 1) = n / 2 ^ i / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  omega

/-- No `11` in `x ∈ [0, 1)` (read as `⌊2^(n+2) x⌋ mod 4 ≠ 3` for every `n`): every `⌊2^N x⌋` is
free. -/
theorem free_floor {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hfree : ∀ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3) (N : ℕ) :
    Free ⌊(2 : ℝ) ^ N * x⌋₊ := by
  apply free_of_mod_four
  intro i
  have hmlt : ⌊(2 : ℝ) ^ N * x⌋₊ < 2 ^ N := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    nlinarith
  by_cases hi : i + 2 ≤ N
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 + i := ⟨N - i - 2, by omega⟩
    have key : ⌊(2 : ℝ) ^ (n + 2 + i) * x⌋₊ / 2 ^ i = ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ := by
      rw [← Nat.floor_div_natCast]
      congr 1
      push_cast
      rw [pow_add]
      field_simp
    rw [key]
    exact hfree n
  · have h1 : ⌊(2 : ℝ) ^ N * x⌋₊ < 2 ^ (i + 1) :=
      lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : ⌊(2 : ℝ) ^ N * x⌋₊ / 2 ^ i < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rw [pow_succ] at h1
      linarith
    generalize ⌊(2 : ℝ) ^ N * x⌋₊ / 2 ^ i = q at h2 ⊢
    omega

/-! ## The edge: the whole pencil -/

/-- **The edge.**  If `x ∈ (0, 1)` is a root of `x² - 2^L x + c` with no `11` in its binary
expansion, then `c ∈ TopJ L`: `c = ⌊2^L x⌋` is free, and `⌊2^L x²⌋` (bits `L … 2L` of `x`) is free
and lies in `[c²/2^L, c²/2^L + 2]`.  No hypothesis on the size of `c`. -/
@[blueprint (title := "Edge: an 11-free root of x^2 - 2^L x + c has c in TopJ L (every c)")]
theorem pencil_mem_topJ {L c : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hroot : x ^ 2 - 2 ^ L * x + c = 0)
    (hfree : ∀ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3) : c ∈ TopJ L := by
  have hfr := free_floor hx0.le hx1 hfree
  have hL : (0 : ℝ) < 2 ^ L := by positivity
  have hsq0 : 0 < x ^ 2 := by positivity
  have hsq1 : x ^ 2 < 1 := by nlinarith
  have hxe : (2 : ℝ) ^ L * x = c + x ^ 2 := by linarith
  -- `c = ⌊2^L x⌋`
  have hc : ⌊(2 : ℝ) ^ L * x⌋₊ = c := by
    rw [Nat.floor_eq_iff (by positivity), hxe]
    constructor <;> linarith
  have hcfree : Free c := hc ▸ hfr L
  have hcx : (c : ℝ) ≤ 2 ^ L * x := by rw [hxe]; linarith
  have hcx1 : (2 : ℝ) ^ L * x < c + 1 := by rw [hxe]; linarith
  have hcL : c < 2 ^ L := by
    have : (c : ℝ) < 2 ^ L := by nlinarith
    exact_mod_cast this
  -- `Y = ⌊2^L x²⌋` is bits `L … 2L` of `x`
  set Y := ⌊(2 : ℝ) ^ L * x ^ 2⌋₊ with hY
  have hY2 : ⌊(2 : ℝ) ^ (2 * L) * x⌋₊ = c * 2 ^ L + Y := by
    have : (2 : ℝ) ^ (2 * L) * x = 2 ^ L * x ^ 2 + ((c * 2 ^ L : ℕ) : ℝ) := by
      rw [two_mul, pow_add, mul_assoc, hxe]; push_cast; ring
    rw [this, Nat.floor_add_natCast (by positivity), add_comm]
  have hYlt : Y < 2 ^ L := by
    rw [hY, Nat.floor_lt (by positivity)]
    push_cast
    nlinarith
  have hYfree : Free Y := by
    have h := (hfr (2 * L)).mod L
    rwa [hY2, Nat.mul_add_mod_of_lt hYlt] at h
  -- `c² / 2^L ≤ Y ≤ c² / 2^L + 2`
  have hsqlo : (c : ℝ) ^ 2 ≤ (2 ^ L * x) ^ 2 := by
    have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    nlinarith
  have hsqhi : (2 ^ L * x) ^ 2 < ((c : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ 2 ^ L * x := by positivity
    nlinarith
  have hYle : (Y : ℝ) ≤ 2 ^ L * x ^ 2 := Nat.floor_le (by positivity)
  have hYgt : 2 ^ L * x ^ 2 < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsplit : (2 ^ L * x) ^ 2 = 2 ^ L * (2 ^ L * x ^ 2) := by ring
  have hlo : c * c < 2 ^ L * (Y + 1) := by
    have : (c : ℝ) * c < 2 ^ L * ((Y : ℝ) + 1) := by nlinarith
    exact_mod_cast this
  have hhi : 2 ^ L * Y < (c + 1) * (c + 1) := by
    have : (2 : ℝ) ^ L * Y < ((c : ℝ) + 1) * (c + 1) := by nlinarith
    exact_mod_cast this
  have hq1 : c * c / 2 ^ L ≤ Y := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have := Nat.lt_of_lt_of_le hlo (le_refl _)
    rw [mul_add, mul_one] at this
    have hp : 0 < 2 ^ L := by positivity
    omega
  have hq2 : Y ≤ c * c / 2 ^ L + 2 := by
    have hdm := Nat.div_add_mod (c * c) (2 ^ L)
    have hmlt := Nat.mod_lt (c * c) (show 0 < 2 ^ L by positivity)
    have h3 : 2 ^ L * Y < 2 ^ L * (c * c / 2 ^ L + 3) := by
      have : (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
      rw [mul_add]
      omega
    have := Nat.lt_of_mul_lt_mul_left h3
    omega
  rw [mem_TopJ]
  refine ⟨hcL, hcfree, ?_⟩
  obtain ⟨e, he, hYe⟩ : ∃ e, e ≤ 2 ∧ Y = c * c / 2 ^ L + e := ⟨Y - c * c / 2 ^ L, by omega, by omega⟩
  rw [hYe] at hYfree
  interval_cases e
  · left; simpa using hYfree
  · right; left; exact hYfree
  · right; right; exact hYfree

/-- The `c` whose pencil `x² - 2^L x + c` has an `11`-free root in `(0, 1)`. -/
def pencilSet (L : ℕ) : Set ℕ :=
  {c | ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x ^ 2 - 2 ^ L * x + c = 0 ∧
    ∀ n : ℕ, ⌊(2 : ℝ) ^ (n + 2) * x⌋₊ % 4 ≠ 3}

theorem pencilSet_subset (L : ℕ) : pencilSet L ⊆ ↑(TopJ L) := by
  rintro c ⟨x, hx0, hx1, hroot, hfree⟩
  exact Finset.mem_coe.2 (pencil_mem_topJ hx0 hx1 hroot hfree)

/-- Unconditional: at most `fib (L + 2)` pencil exceptions (the free `c`). -/
theorem pencilSet_ncard_le_fib (L : ℕ) : (pencilSet L).ncard ≤ Nat.fib (L + 2) := by
  calc (pencilSet L).ncard ≤ (↑(TopJ L) : Set ℕ).ncard :=
        Set.ncard_le_ncard (pencilSet_subset L) (Finset.finite_toSet _)
    _ = (TopJ L).card := Set.ncard_coe_finset _
    _ ≤ _ := TopJ_card_le_fib L

/-- **Conditional count.**  Under `TopJointRate`, the pencil `x² - 2^L x + c` (height `2^L`) has
`O((3/2)^L)` exceptions over all `c`. -/
@[blueprint (title := "Under TopJointRate the whole pencil x^2 - 2^L x + c has O((3/2)^L) exceptions")]
theorem pencilSet_ncard_le (h : TopJointRate) :
    ∃ C : ℕ, ∀ L, 2 ^ L * (pencilSet L).ncard ≤ C * 3 ^ L := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun L => le_trans (Nat.mul_le_mul_left _ ?_) (hC L)⟩
  calc (pencilSet L).ncard ≤ (↑(TopJ L) : Set ℕ).ncard :=
        Set.ncard_le_ncard (pencilSet_subset L) (Finset.finite_toSet _)
    _ = (TopJ L).card := Set.ncard_coe_finset _

end NormalNumbers.BorelClass.TopSquare
