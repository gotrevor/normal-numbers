/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import NormalNumbers.BorelClass.SquareWindow
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Tiles: a weighted row inequality for the square tree that multiplies across row pieces

Lane E, lap 5; see `SquareWindow.lean` (window identity)
and `SquareRate.lean` (where the tiles are applied to the tree).

In the stratum `r ≡ 1 (mod 2^α)` of the square tree, a new row `h` of `α` bits of `r` produces
the output row `(c + κ + h) mod 2^α` of `r²`, where `c` is the current look-ahead (the next `α`
bits of the square of the bits already fixed) and `κ` a pending carry, and replaces the
look-ahead by `(v h + d) mod 2^α`, where `v` is the row of `r` above the leading `1` and `d`
comes from further up (so `d` is treated as adversarial).  `SquareWindow` bounded the number of
admissible rows by its maximum.  Here a row is weighed.

* `Tile b v w num den` (**the tile inequality**): for every look-ahead `c`, every `d`, every
  pending carry `κ` and every pair `p, q` of last bits (of the previous row and of the previous
  output row),
  `den · ∑_{h admissible} ξ(top h, top o) · w((v h + d) mod 2^b) ≤ num · ξ(p, q) · w(c)`,
  with `ξ = 3` if both last bits are `0` and `2` otherwise.
* `Tile.mul` (**tiles multiply**): tile inequalities for rows of `b₁` and `b₂` bits give one for
  rows of `b₁ + b₂` bits with the product weight.  The low piece hands its carry, its last bit
  and the last bit of its output to the high piece; the boundary weight `ξ` is what makes the
  hand-over exact, and it is why the inequality carries `κ, p, q`.
* `certT_4 … certT_7` (`native_decide`): for rows of `4, 5, 6, 7` bits and every odd free
  multiplier (`3 + 5 + 8 + 13 = 29` tables) the tile inequality holds at rate `(3/2)^b` with an
  explicit integer weight whose ratio `max/min` is below `2`.
* `tileOK_all`: hence **every row length `α ≥ 4` and every odd free multiplier has a tile
  inequality at rate `(3/2)^α`** with weight ratio at most `(5/4)^α`.

**Why weights.**  The unweighted count of `t` consecutive rows is `C λ^t` with `C > 1`, and
`λ^(1/b)` is about `1.41` per bit while the count itself only gets below `(3/2)^(tb)` for long
windows.  A weight `w` with `B w ≤ Λ w` removes the constant: it is a Lyapunov function for the
row map, with the unknown high bits `d` adversarial.  The tables were found by iterating
`w ← max(B w / Λ, 1)` in floating point (`experiments/ruler_zero/probe5_mkcert.py`) and are
checked here exactly.

**The carry.**  Over `𝔽₂` the square of a free residue is free (`CharTwoCount.sq_no_adjacent`), so
the sibling tree is all of `F k` and grows like `φ^k`; a tile inequality at rate `(3/2)^b` is
therefore a statement about `+` and its carries (inference from the sibling count; the carry-less
tile system itself is not formalized).
-/

namespace NormalNumbers.BorelClass.SquareTile

open NormalNumbers.BorelClass.SquareWindow

/-! ## Bits -/

theorem _root_.NormalNumbers.BorelClass.SquareWindow.Free.not_bits {n : ℕ} (h : Free n) (i : ℕ) :
    ¬ (n / 2 ^ i % 2 = 1 ∧ n / 2 ^ (i + 1) % 2 = 1) := by
  rw [free_iff_testBit] at h
  rintro ⟨h1, h2⟩
  apply h i
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  simp [h1, h2]

/-- The top bit of a `b`-bit row. -/
def top (b x : ℕ) : ℕ := x / 2 ^ (b - 1)

theorem top_mod (b x : ℕ) (hb : 1 ≤ b) : top b (x % 2 ^ b) = x / 2 ^ (b - 1) % 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
  unfold top
  rw [show e + 1 - 1 = e by omega, pow_succ, Nat.mod_mul_right_div_self]

theorem top_of_lt (b x : ℕ) (hb : 1 ≤ b) (hx : x < 2 ^ b) : top b x = x / 2 ^ (b - 1) % 2 := by
  rw [← top_mod b x hb, Nat.mod_eq_of_lt hx]

theorem bit_mod (x n i : ℕ) (hi : i < n) : x % 2 ^ n / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  obtain ⟨e, rfl⟩ : ∃ e, n = i + (e + 1) := ⟨n - i - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]

theorem mod_two_of_mod_pow (x n : ℕ) (hn : 1 ≤ n) : x % 2 ^ n % 2 = x % 2 :=
  Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))

/-! ## The tile inequality -/

/-- Boundary weight: `3` if neither the previous row nor the previous output row ends in a one,
else `2`. -/
def xi (p q : ℕ) : ℕ := if p = 0 ∧ q = 0 then 3 else 2

theorem xi_le (p q : ℕ) : xi p q ≤ 3 := by unfold xi; split_ifs <;> omega
theorem two_le_xi (p q : ℕ) : 2 ≤ xi p q := by unfold xi; split_ifs <;> omega

/-- Admissible rows: free `h < 2^b`, compatible with the bit `p` below it, whose output row
`(c + κ + h) mod 2^b` is free and compatible with the bit `q` below it. -/
def Adm (b c κ p q : ℕ) : Finset ℕ :=
  (F b).filter fun h => ¬ (p = 1 ∧ h % 2 = 1) ∧ Free ((c + κ + h) % 2 ^ b) ∧
    ¬ (q = 1 ∧ (c + κ + h) % 2 ^ b % 2 = 1)

theorem mem_Adm {b c κ p q h : ℕ} : h ∈ Adm b c κ p q ↔
    (h < 2 ^ b ∧ Free h) ∧ ¬ (p = 1 ∧ h % 2 = 1) ∧ Free ((c + κ + h) % 2 ^ b) ∧
      ¬ (q = 1 ∧ (c + κ + h) % 2 ^ b % 2 = 1) := by
  simp [Adm, mem_F]

/-- **The tile inequality** for rows of `b` bits with multiplier `v` and weight `w`. -/
def Tile (b v : ℕ) (w : ℕ → ℕ) (num den : ℕ) : Prop :=
  ∀ c < 2 ^ b, ∀ d < 2 ^ b, ∀ κ ≤ 1, ∀ p ≤ 1, ∀ q ≤ 1,
    den * ∑ h ∈ Adm b c κ p q,
        xi (top b h) (top b ((c + κ + h) % 2 ^ b)) * w ((v * h + d) % 2 ^ b)
      ≤ num * (xi p q * w c)

theorem sum_le_sum_of_inj {s t : Finset ℕ} (e : ℕ → ℕ) (f G : ℕ → ℕ)
    (hmaps : ∀ x ∈ s, e x ∈ t) (hinj : Set.InjOn e s) (hle : ∀ x ∈ s, f x ≤ G (e x)) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, G y :=
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, G (e x) := Finset.sum_le_sum hle
    _ = ∑ y ∈ s.image e, G y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ t, G y := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hmaps)

theorem split_add (b c κ h : ℕ) :
    c + κ + h = (c % 2 ^ b + κ + h % 2 ^ b) + 2 ^ b * (c / 2 ^ b + h / 2 ^ b) := by
  have h1 := Nat.mod_add_div c (2 ^ b)
  have h2 := Nat.mod_add_div h (2 ^ b)
  rw [mul_add]
  omega

theorem split_mul (b v h d : ℕ) :
    v * h + d = (v * (h % 2 ^ b) + d) + 2 ^ b * (v * (h / 2 ^ b)) := by
  have h2 := Nat.mod_add_div h (2 ^ b)
  nth_rewrite 1 [← h2]
  ring

theorem mod_add_mod_pow (X b₁ b₂ : ℕ) : X % 2 ^ (b₁ + b₂) % 2 ^ b₁ = X % 2 ^ b₁ :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

theorem mod_add_div_pow (X b₁ b₂ : ℕ) : X % 2 ^ (b₁ + b₂) / 2 ^ b₁ = X / 2 ^ b₁ % 2 ^ b₂ := by
  rw [pow_add, Nat.mod_mul_right_div_self]

/-- **Tiles multiply.**  Two tile inequalities with the same multiplier give the tile inequality
for the concatenated rows, with the product weight: the carry, the last bit of the row and the
last bit of the output row pass from the low piece to the high piece. -/
@[blueprint (title := "Tiles multiply: tile inequalities for rows of b1 and b2 bits give one for b1 + b2 bits")]
theorem Tile.mul {b₁ b₂ v : ℕ} {w₁ w₂ : ℕ → ℕ} {n₁ d₁ n₂ d₂ : ℕ}
    (h₁ : Tile b₁ v w₁ n₁ d₁) (h₂ : Tile b₂ v w₂ n₂ d₂) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    Tile (b₁ + b₂) v (fun c => w₁ (c % 2 ^ b₁) * w₂ (c / 2 ^ b₁)) (n₁ * n₂) (d₁ * d₂) := by
  intro c hc d hd κ hκ p hp q hq
  have hpos₁ : 0 < 2 ^ b₁ := by positivity
  have hpos₂ : 0 < 2 ^ b₂ := by positivity
  set c₁ := c % 2 ^ b₁ with hc₁
  set c₂ := c / 2 ^ b₁ with hc₂
  have hc₁lt : c₁ < 2 ^ b₁ := Nat.mod_lt _ hpos₁
  have hc₂lt : c₂ < 2 ^ b₂ := by
    rw [hc₂, Nat.div_lt_iff_lt_mul hpos₁, ← pow_add, add_comm]; exact hc
  -- data passed from the low piece to the high piece
  set κ₁ : ℕ → ℕ := fun h₁ => (c₁ + κ + h₁) / 2 ^ b₁ with hκ₁
  set p₁ : ℕ → ℕ := fun h₁ => top b₁ h₁ with hp₁
  set q₁ : ℕ → ℕ := fun h₁ => top b₁ ((c₁ + κ + h₁) % 2 ^ b₁) with hq₁
  set e₂ : ℕ → ℕ := fun h₁ => (v * h₁ + d) / 2 ^ b₁ % 2 ^ b₂ with he₂
  set g : ℕ → ℕ → ℕ := fun h₁ h₂ =>
    xi (top b₂ h₂) (top b₂ ((c₂ + κ₁ h₁ + h₂) % 2 ^ b₂)) *
      (w₁ ((v * h₁ + d % 2 ^ b₁) % 2 ^ b₁) * w₂ ((v * h₂ + e₂ h₁) % 2 ^ b₂)) with hg
  -- Step A: the sum over rows is at most the iterated sum over pieces
  have hA : ∑ h ∈ Adm (b₁ + b₂) c κ p q,
        xi (top (b₁ + b₂) h) (top (b₁ + b₂) ((c + κ + h) % 2 ^ (b₁ + b₂))) *
          (w₁ ((v * h + d) % 2 ^ (b₁ + b₂) % 2 ^ b₁) * w₂ ((v * h + d) % 2 ^ (b₁ + b₂) / 2 ^ b₁))
      ≤ ∑ h₁ ∈ Adm b₁ c₁ κ p q, ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁), g h₁ h₂ := by
    have key : ∀ h ∈ Adm (b₁ + b₂) c κ p q,
        h % 2 ^ b₁ ∈ Adm b₁ c₁ κ p q ∧
        h / 2 ^ b₁ ∈ Adm b₂ c₂ (κ₁ (h % 2 ^ b₁)) (p₁ (h % 2 ^ b₁)) (q₁ (h % 2 ^ b₁)) ∧
        xi (top (b₁ + b₂) h) (top (b₁ + b₂) ((c + κ + h) % 2 ^ (b₁ + b₂))) *
          (w₁ ((v * h + d) % 2 ^ (b₁ + b₂) % 2 ^ b₁) * w₂ ((v * h + d) % 2 ^ (b₁ + b₂) / 2 ^ b₁))
          = g (h % 2 ^ b₁) (h / 2 ^ b₁) := by
      intro h hh
      rw [mem_Adm] at hh
      obtain ⟨⟨hlt, hf⟩, hpc, hof, hqc⟩ := hh
      have hsp := split_add b₁ c κ h
      -- low and high parts of the output row
      have ho₁ : (c + κ + h) % 2 ^ (b₁ + b₂) % 2 ^ b₁ = (c₁ + κ + h % 2 ^ b₁) % 2 ^ b₁ := by
        rw [mod_add_mod_pow, hsp, Nat.add_mul_mod_self_left]
      have ho₂ : (c + κ + h) % 2 ^ (b₁ + b₂) / 2 ^ b₁
          = (c₂ + κ₁ (h % 2 ^ b₁) + h / 2 ^ b₁) % 2 ^ b₂ := by
        rw [mod_add_div_pow, hsp, Nat.add_mul_div_left _ _ hpos₁]
        congr 1
        simp only [hκ₁, hc₁, hc₂]
        omega
      have hh₂lt : h / 2 ^ b₁ < 2 ^ b₂ := by
        rw [Nat.div_lt_iff_lt_mul hpos₁, ← pow_add, add_comm]; exact hlt
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_Adm]
        refine ⟨⟨Nat.mod_lt _ hpos₁, hf.mod b₁⟩, ?_, ?_, ?_⟩
        · rw [mod_two_of_mod_pow _ _ hb₁]; exact hpc
        · rw [← ho₁]; exact hof.mod b₁
        · rw [← ho₁, mod_two_of_mod_pow _ _ hb₁]; exact hqc
      · rw [mem_Adm]
        refine ⟨⟨hh₂lt, hf.div b₁⟩, ?_, ?_, ?_⟩
        · simp only [hp₁]
          rw [top_mod _ _ hb₁]
          have := hf.not_bits (b₁ - 1)
          rw [show b₁ - 1 + 1 = b₁ by omega] at this
          exact this
        · rw [← ho₂]; exact hof.div b₁
        · simp only [hq₁]
          rw [← ho₂, ← ho₁, top_mod _ _ hb₁, mod_add_div_pow,
            Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
          have := hof.not_bits (b₁ - 1)
          rw [show b₁ - 1 + 1 = b₁ by omega] at this
          rw [bit_mod _ _ _ (by omega)] at this ⊢
          rw [bit_mod _ _ _ (by omega)] at this
          exact this
      · simp only [hg]
        have ht1 : top (b₁ + b₂) h = top b₂ (h / 2 ^ b₁) := by
          unfold top
          rw [Nat.div_div_eq_div_mul, ← pow_add]
          congr 2
          omega
        have ht2 : top (b₁ + b₂) ((c + κ + h) % 2 ^ (b₁ + b₂))
            = top b₂ ((c₂ + κ₁ (h % 2 ^ b₁) + h / 2 ^ b₁) % 2 ^ b₂) := by
          rw [← ho₂]
          unfold top
          rw [Nat.div_div_eq_div_mul, ← pow_add]
          congr 2
          omega
        have hw1 : (v * h + d) % 2 ^ (b₁ + b₂) % 2 ^ b₁
            = (v * (h % 2 ^ b₁) + d % 2 ^ b₁) % 2 ^ b₁ := by
          rw [mod_add_mod_pow, split_mul b₁ v h d, Nat.add_mul_mod_self_left, Nat.add_mod,
            Nat.add_mod (v * (h % 2 ^ b₁)) (d % 2 ^ b₁), Nat.mod_mod]
        have hw2 : (v * h + d) % 2 ^ (b₁ + b₂) / 2 ^ b₁
            = (v * (h / 2 ^ b₁) + e₂ (h % 2 ^ b₁)) % 2 ^ b₂ := by
          rw [mod_add_div_pow, split_mul b₁ v h d, Nat.add_mul_div_left _ _ hpos₁]
          simp only [he₂]
          rw [Nat.add_mod, Nat.add_mod (v * (h / 2 ^ b₁)), Nat.mod_mod, add_comm]
        rw [ht1, ht2, hw1, hw2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h => h % 2 ^ b₁) (fun h hh => (key h hh).1)]
    apply Finset.sum_le_sum
    intro h₁ hh₁
    refine sum_le_sum_of_inj (fun h => h / 2 ^ b₁) _ (g h₁) ?_ ?_ ?_
    · intro h hh
      rw [Finset.mem_filter] at hh
      have := (key h hh.1).2.1
      rw [hh.2] at this
      exact this
    · intro h hh h' hh' heq
      rw [Finset.mem_coe, Finset.mem_filter] at hh hh'
      have a1 := Nat.mod_add_div h (2 ^ b₁)
      have a2 := Nat.mod_add_div h' (2 ^ b₁)
      simp only at heq
      rw [hh.2, heq] at a1
      rw [hh'.2] at a2
      omega
    · intro h hh
      rw [Finset.mem_filter] at hh
      have := (key h hh.1).2.2
      rw [hh.2] at this
      exact this.le
  -- Step B: the high piece
  have hB : ∀ h₁ ∈ Adm b₁ c₁ κ p q,
      d₂ * ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁), g h₁ h₂
        ≤ w₁ ((v * h₁ + d % 2 ^ b₁) % 2 ^ b₁) * (n₂ * (xi (p₁ h₁) (q₁ h₁) * w₂ c₂)) := by
    intro h₁ hh₁
    rw [mem_Adm] at hh₁
    obtain ⟨⟨hlt, hf⟩, -, -, -⟩ := hh₁
    have hκ₁le : κ₁ h₁ ≤ 1 := by
      simp only [hκ₁]
      have : (c₁ + κ + h₁) / 2 ^ b₁ < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpos₁]; omega
      omega
    have hp₁le : p₁ h₁ ≤ 1 := by
      simp only [hp₁]
      rw [top_of_lt _ _ hb₁ hlt]
      omega
    have hq₁le : q₁ h₁ ≤ 1 := by
      simp only [hq₁]
      rw [top_mod _ _ hb₁]
      omega
    have h2 := h₂ c₂ hc₂lt (e₂ h₁) (Nat.mod_lt _ hpos₂) (κ₁ h₁) hκ₁le (p₁ h₁) hp₁le (q₁ h₁) hq₁le
    calc d₂ * ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁), g h₁ h₂
        = w₁ ((v * h₁ + d % 2 ^ b₁) % 2 ^ b₁) * (d₂ * ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁),
            xi (top b₂ h₂) (top b₂ ((c₂ + κ₁ h₁ + h₂) % 2 ^ b₂)) *
              w₂ ((v * h₂ + e₂ h₁) % 2 ^ b₂)) := by
          simp only [hg]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intros
          ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  -- Step C: the low piece
  have hC := h₁ c₁ hc₁lt (d % 2 ^ b₁) (Nat.mod_lt _ hpos₁) κ hκ p hp q hq
  calc d₁ * d₂ * ∑ h ∈ Adm (b₁ + b₂) c κ p q,
        xi (top (b₁ + b₂) h) (top (b₁ + b₂) ((c + κ + h) % 2 ^ (b₁ + b₂))) *
          (w₁ ((v * h + d) % 2 ^ (b₁ + b₂) % 2 ^ b₁) * w₂ ((v * h + d) % 2 ^ (b₁ + b₂) / 2 ^ b₁))
      ≤ d₁ * d₂ * ∑ h₁ ∈ Adm b₁ c₁ κ p q, ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁), g h₁ h₂ :=
        Nat.mul_le_mul_left _ hA
    _ = d₁ * ∑ h₁ ∈ Adm b₁ c₁ κ p q,
          d₂ * ∑ h₂ ∈ Adm b₂ c₂ (κ₁ h₁) (p₁ h₁) (q₁ h₁), g h₁ h₂ := by
        rw [mul_assoc, Finset.mul_sum]
    _ ≤ d₁ * ∑ h₁ ∈ Adm b₁ c₁ κ p q,
          w₁ ((v * h₁ + d % 2 ^ b₁) % 2 ^ b₁) * (n₂ * (xi (p₁ h₁) (q₁ h₁) * w₂ c₂)) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum hB)
    _ = n₂ * w₂ c₂ * (d₁ * ∑ h₁ ∈ Adm b₁ c₁ κ p q,
          xi (top b₁ h₁) (top b₁ ((c₁ + κ + h₁) % 2 ^ b₁)) *
            w₁ ((v * h₁ + d % 2 ^ b₁) % 2 ^ b₁)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros
        simp only [hp₁, hq₁]
        ring
    _ ≤ n₂ * w₂ c₂ * (n₁ * (xi p q * w₁ c₁)) := Nat.mul_le_mul_left _ hC
    _ = n₁ * n₂ * (xi p q * (w₁ c₁ * w₂ c₂)) := by ring

/-! ## Certificates (evaluated by `native_decide`) -/

/-- Boolean form of the admissibility conditions. -/
def admB (b c κ p q h : ℕ) : Bool :=
  !(p == 1 && h % 2 == 1) && freeB ((c + κ + h) % 2 ^ b) &&
    !(q == 1 && (c + κ + h) % 2 ^ b % 2 == 1)

theorem Adm_eq (b c κ p q : ℕ) :
    Adm b c κ p q = ((freeList b).filter (admB b c κ p q)).toFinset := by
  ext h
  rw [mem_Adm, List.mem_toFinset, List.mem_filter, mem_freeList, mem_F]
  simp only [admB, Bool.and_eq_true, Bool.not_eq_true', freeB_iff, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl ?_)))
  · cases hp : (p == 1) <;> cases hh : (h % 2 == 1) <;> simp_all
  · cases hq : (q == 1) <;> cases hh : ((c + κ + h) % 2 ^ b % 2 == 1) <;> simp_all

/-- The tile inequality at rate `(3/2)^b` for the weight table `t`, as a Boolean. -/
def tileB (b v : ℕ) (t : Array ℕ) : Bool :=
  (List.range (2 ^ b)).all fun c => [0, 1].all fun κ => [0, 1].all fun p => [0, 1].all fun q =>
    let L := (freeList b).filter (admB b c κ p q)
    (List.range (2 ^ b)).all fun d =>
      Nat.ble (2 ^ b * (L.map fun h =>
        xi (top b h) (top b ((c + κ + h) % 2 ^ b)) * t.getD ((v * h + d) % 2 ^ b) 0).sum)
        (3 ^ b * (xi p q * t.getD c 0))

theorem mem_zero_one {x : ℕ} (hx : x ≤ 1) : x ∈ [0, 1] := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> simp

theorem tile_of_tileB (b v : ℕ) (t : Array ℕ) (h : tileB b v t = true) :
    Tile b v (fun c => t.getD c 0) (3 ^ b) (2 ^ b) := by
  intro c hc d hd κ hκ p hp q hq
  unfold tileB at h
  have h1 := List.all_eq_true.1 h c (List.mem_range.2 hc)
  have h2 := List.all_eq_true.1 h1 κ (mem_zero_one hκ)
  have h3 := List.all_eq_true.1 h2 p (mem_zero_one hp)
  have h4 := List.all_eq_true.1 h3 q (mem_zero_one hq)
  have h5 := List.all_eq_true.1 h4 d (List.mem_range.2 hd)
  rw [Adm_eq, List.sum_toFinset _ ((nodup_freeList b).filter _)]
  exact Nat.le_of_ble_eq_true h5

/-- All entries of the table are in `[lo, hi]`. -/
def boundsB (b lo hi : ℕ) (t : Array ℕ) : Bool :=
  (List.range (2 ^ b)).all fun c => Nat.ble lo (t.getD c 0) && Nat.ble (t.getD c 0) hi

/-- Certificate: every odd free multiplier `v < 2^b` has a table in `tabs` satisfying the tile
inequality at rate `(3/2)^b`, with all entries in `[lo, hi]`. -/
def certT (b lo hi : ℕ) (tabs : List (ℕ × Array ℕ)) : Bool :=
  (List.range (2 ^ b)).all fun v =>
    !(freeB v && v % 2 == 1) ||
      tabs.any fun e => e.1 == v && tileB b v e.2 && boundsB b lo hi e.2

/-- Rows of `b` bits with multiplier `v` satisfy a tile inequality at rate `(3/2)^b` with a
weight taking values in `[lo, hi]`. -/
def TileOK (b v lo hi : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, Tile b v w (3 ^ b) (2 ^ b) ∧ ∀ c < 2 ^ b, lo ≤ w c ∧ w c ≤ hi

theorem Tile.of_mod {b v : ℕ} {w : ℕ → ℕ} {n d : ℕ} (h : Tile b (v % 2 ^ b) w n d) :
    Tile b v w n d := by
  intro c hc d' hd κ hκ p hp q hq
  have := h c hc d' hd κ hκ p hp q hq
  have e : ∀ x, (v * x + d') % 2 ^ b = (v % 2 ^ b * x + d') % 2 ^ b := fun x =>
    ((Nat.mod_modEq v (2 ^ b)).mul_right x).add_right d' |>.symm
  simp only [e]
  exact this

theorem tileOK_of_cert (b lo hi : ℕ) (tabs : List (ℕ × Array ℕ)) (hb : 1 ≤ b)
    (h : certT b lo hi tabs = true) (v : ℕ) (hodd : v % 2 = 1) (hf : Free v) :
    TileOK b v lo hi := by
  have hpos : 0 < 2 ^ b := by positivity
  unfold certT at h
  have h1 := List.all_eq_true.1 h (v % 2 ^ b) (List.mem_range.2 (Nat.mod_lt _ hpos))
  have hfb : freeB (v % 2 ^ b) = true := (freeB_iff _).2 (hf.mod b)
  have hodd' : v % 2 ^ b % 2 = 1 := by rw [mod_two_of_mod_pow _ _ hb]; exact hodd
  simp only [hfb, hodd', Bool.true_and, beq_self_eq_true, Bool.not_true, Bool.false_or,
    List.any_eq_true, Bool.and_eq_true] at h1
  obtain ⟨e, -, ⟨-, ht⟩, hbd⟩ := h1
  refine ⟨fun c => e.2.getD c 0, (tile_of_tileB b _ e.2 ht).of_mod, ?_⟩
  intro c hc
  have := List.all_eq_true.1 hbd c (List.mem_range.2 hc)
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩

theorem TileOK.add {b₁ b₂ v lo₁ hi₁ lo₂ hi₂ : ℕ} (h₁ : TileOK b₁ v lo₁ hi₁)
    (h₂ : TileOK b₂ v lo₂ hi₂) (hb₁ : 1 ≤ b₁) (hb₂ : 1 ≤ b₂) :
    TileOK (b₁ + b₂) v (lo₁ * lo₂) (hi₁ * hi₂) := by
  obtain ⟨w₁, ht₁, hbd₁⟩ := h₁
  obtain ⟨w₂, ht₂, hbd₂⟩ := h₂
  refine ⟨fun c => w₁ (c % 2 ^ b₁) * w₂ (c / 2 ^ b₁), ?_, ?_⟩
  · have := ht₁.mul ht₂ hb₁ hb₂
    rwa [← pow_add, ← pow_add] at this
  · intro c hc
    have hpos₁ : 0 < 2 ^ b₁ := by positivity
    have a1 := hbd₁ (c % 2 ^ b₁) (Nat.mod_lt _ hpos₁)
    have a2 := hbd₂ (c / 2 ^ b₁) (by
      rw [Nat.div_lt_iff_lt_mul hpos₁, ← pow_add, add_comm]; exact hc)
    exact ⟨Nat.mul_le_mul a1.1 a2.1, Nat.mul_le_mul a1.2 a2.2⟩

/-- Weight tables for rows of `4` bits: `(v, w)` for each odd free multiplier `v < 2^4`. -/
def tabs4 : List (ℕ × Array ℕ) := [
  (1, #[
      171, 115, 105, 100, 100, 100, 100, 101, 101, 100, 100, 100, 100, 105, 115, 171]),
  (5, #[
      168, 113, 103, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 113, 168]),
  (9, #[
      160, 106, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 160])]

/-- Weight tables for rows of `5` bits: `(v, w)` for each odd free multiplier `v < 2^5`. -/
def tabs5 : List (ℕ × Array ℕ) := [
  (1, #[
      172, 112, 103, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 103,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 112, 172]),
  (5, #[
      166, 108, 101, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 108, 166]),
  (9, #[
      170, 112, 102, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 102, 112, 170]),
  (17, #[
      166, 108, 101, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 101,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 108, 166]),
  (21, #[
      171, 112, 103, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 101, 101,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 103, 112, 171])]

/-- Weight tables for rows of `6` bits: `(v, w)` for each odd free multiplier `v < 2^6`. -/
def tabs6 : List (ℕ × Array ℕ) := [
  (1, #[
      178, 115, 106, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 106, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 115, 178]),
  (5, #[
      176, 114, 104, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 104, 114, 176]),
  (9, #[
      178, 115, 106, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 104, 104, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 115, 178]),
  (17, #[
      177, 114, 104, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 104, 114, 177]),
  (21, #[
      178, 115, 106, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 105, 105, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 106, 115, 178]),
  (33, #[
      175, 112, 105, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 105, 105, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 105, 112, 175]),
  (37, #[
      176, 114, 104, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 104, 114, 176]),
  (41, #[
      175, 112, 105, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 104, 104, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 105, 112, 175])]

/-- Weight tables for rows of `7` bits: `(v, w)` for each odd free multiplier `v < 2^7`. -/
def tabs7 : List (ℕ × Array ℕ) := [
  (1, #[
      188, 119, 111, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 111, 119, 188]),
  (5, #[
      185, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 110, 110, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 185]),
  (9, #[
      185, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 185]),
  (17, #[
      187, 119, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 110, 110, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 119, 187]),
  (21, #[
      185, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 185]),
  (33, #[
      186, 119, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 107, 107, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 119, 186]),
  (37, #[
      185, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 110, 110, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 185]),
  (41, #[
      186, 119, 109, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 107, 107, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 109, 119, 186]),
  (65, #[
      186, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 186]),
  (69, #[
      187, 119, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 110, 110, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 119, 187]),
  (73, #[
      187, 119, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 119, 187]),
  (81, #[
      185, 118, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 110, 110, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 118, 185]),
  (85, #[
      187, 119, 110, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 111, 111, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
      100, 100, 100, 100, 100, 100, 110, 119, 187])]

theorem certT_4 : certT 4 100 171 tabs4 = true := by native_decide
theorem certT_5 : certT 5 100 172 tabs5 = true := by native_decide
theorem certT_6 : certT 6 100 178 tabs6 = true := by native_decide
theorem certT_7 : certT 7 100 188 tabs7 = true := by native_decide

/-- **Every row length `α ≥ 4` and every odd free multiplier has a tile inequality at rate
`(3/2)^α`**, by concatenating pieces of `4` bits onto a row of `4, 5, 6` or `7` bits.  The
weights take values in a range `[lo, hi]` that depends only on `α`, with
`hi / lo ≤ (5/4)^α`. -/
@[blueprint (title := "Every row length alpha >= 4, every odd 11-free multiplier: tile inequality at rate (3/2)^alpha")]
theorem tileOK_all (α : ℕ) (hα : 4 ≤ α) :
    ∃ lo hi, 0 < lo ∧ hi * 4 ^ α ≤ lo * 5 ^ α ∧
      ∀ v, v % 2 = 1 → Free v → TileOK α v lo hi := by
  induction α using Nat.strong_induction_on with
  | _ α ih =>
    by_cases h8 : 8 ≤ α
    · obtain ⟨lo, hi, hlo, hR, H⟩ := ih (α - 4) (by omega) (by omega)
      refine ⟨lo * 100, hi * 171, by positivity, ?_, ?_⟩
      · obtain ⟨β, rfl⟩ : ∃ β, α = β + 4 := ⟨α - 4, by omega⟩
        rw [show β + 4 - 4 = β by omega] at hR
        calc hi * 171 * 4 ^ (β + 4) = (hi * 4 ^ β) * 43776 := by rw [pow_add]; ring
          _ ≤ (lo * 5 ^ β) * 62500 := Nat.mul_le_mul hR (by norm_num)
          _ = lo * 100 * 5 ^ (β + 4) := by rw [pow_add]; ring
      · intro v hodd hf
        have := (H v hodd hf).add
          (tileOK_of_cert 4 100 171 tabs4 (by norm_num) certT_4 v hodd hf) (by omega) (by norm_num)
        rwa [show α - 4 + 4 = α by omega] at this
    · have hcases : α = 4 ∨ α = 5 ∨ α = 6 ∨ α = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ⟨100, 171, by norm_num, by norm_num,
          fun v hodd hf => tileOK_of_cert 4 100 171 tabs4 (by norm_num) certT_4 v hodd hf⟩
      · exact ⟨100, 172, by norm_num, by norm_num,
          fun v hodd hf => tileOK_of_cert 5 100 172 tabs5 (by norm_num) certT_5 v hodd hf⟩
      · exact ⟨100, 178, by norm_num, by norm_num,
          fun v hodd hf => tileOK_of_cert 6 100 178 tabs6 (by norm_num) certT_6 v hodd hf⟩
      · exact ⟨100, 188, by norm_num, by norm_num,
          fun v hodd hf => tileOK_of_cert 7 100 188 tabs7 (by norm_num) certT_7 v hodd hf⟩

end NormalNumbers.BorelClass.SquareTile
